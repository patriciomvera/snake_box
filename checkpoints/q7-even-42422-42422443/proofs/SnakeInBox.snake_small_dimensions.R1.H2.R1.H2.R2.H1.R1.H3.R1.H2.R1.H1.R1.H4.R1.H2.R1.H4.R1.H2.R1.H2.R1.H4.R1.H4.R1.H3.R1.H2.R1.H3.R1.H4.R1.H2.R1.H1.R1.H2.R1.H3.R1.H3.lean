import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s38041 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506487) (lf 801717702841630732) (lf 57349)) (node (lf 1319065) (lf 8043465042451602014224) (lf 828760195219259442) (lf 1319065)) (node (lf 12027736546106338197510) (lf 1135039055815114804) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16712081641) (lf 122607894986788) (lf 16712081641) (lf 16712081641))) (node (node (lf 10268778631) (lf 3342697) (lf 9002920912068589207564) (lf 10268778631)) (node (lf 7315365925) (lf 8855419019271705673744) (lf 945859283089244220) (lf 7315365925)) (node (lf 131405532717255) (lf 8265105220901695832128) (lf 131405532717255) (lf 131405532717255)) (node (lf 2007157) (lf 860288695843356722) (lf 2007157) (lf 2007157))) (node (node (lf 9731940489) (lf 1116999920173121560) (lf 7748542319452104507412) (lf 9731940489)) (node (lf 64325255864341) (lf 1135017067461705752) (lf 64325255864341) (lf 64325255864341)) (node (lf 794711) (lf 9150566962934502342742) (lf 794711) (lf 794711)) (node (lf 16846119099) (lf 122608700719172) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269787) (lf 13422395459) (lf 1098986069003108388) (lf 1269787)) (node (lf 138001394393259) (lf 9298086850338686091310) (lf 138001394393259) (lf 138001394393259)) (node (lf 106994141370981130044981282) (lf 1004410478438940684) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050817) (lf 9002641686692668473352) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1597575) (lf 3195205) (lf 7748380185467472363532) (lf 1597575)) (node (lf 1466531) (lf 819734300642934800) (lf 9002920932959310135346) (lf 1466531)) (node (lf 13490512009) (lf 963870381587398710) (lf 13490512009) (lf 13490512009)) (node (lf 68727060930637) (lf 122610311200804) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5033517067) (lf 3375485) (lf 882786895388770324) (lf 5033517067)) (node (lf 11745419407) (lf 8043564126041450856472) (lf 9002956971651933814852) (lf 11745419407)) (node (lf 131956429357200) (lf 136352864600140) (lf 131956429357200) (lf 131956429357200)) (node (lf 138555110105316) (lf 1099000916571226162) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 12013723795) (lf 100066497314868) (lf 882796790993436708) (lf 12013723795)) (node (lf 101717107957911) (lf 9298122867041077215256) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357961242) (lf 1004379691844468744) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067049149) (lf 1004418179181199434) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12684845197) (lf 117658683621452) (lf 134148204101668) (lf 12684845197)) (node (lf 4362575925) (lf 1116992771199516724) (lf 4362575925) (lf 4362575925)) (node (lf 1876069) (lf 105012756578316) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 891787497707962376) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3457357) (lf 8117369110137863028748) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 7084387473004291375120) (lf 7453367412465659838520) (lf 8486322024707295297670)) (node (lf 129207314800843) (lf 8265006138411358617658) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943823) (lf 891817740720455718) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731940491) (lf 837759150552727568) (lf 9002776801278559600660) (lf 9731940491)) (node (lf 1466419) (lf 6863008534118911098904) (lf 1098989367538319434) (lf 1466419)) (node (lf 680005) (lf 1135030264822464608) (lf 680005) (lf 680005)) (node (lf 2039929) (lf 882808887433527356) (lf 2039929) (lf 2039929))) (node (node (lf 5838921751) (lf 963870386754863158) (lf 93465736462372) (lf 5838921751)) (node (lf 66524279136309) (lf 1135002771930906670) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555817037) (lf 1004413776705437704) (lf 53332555817037) (lf 53332555817037)) (node (lf 974959) (lf 115455969452114) (lf 974959) (lf 974959))) (node (node (lf 990895282853200012) (lf 1135020368882270286) (lf 1044926380263669798) (lf 990895282853200012)) (node (lf 1564847) (lf 1135012667535654964) (lf 1564847) (lf 1564847)) (node (lf 7449944167) (lf 1004403881905946644) (lf 7449944167) (lf 7449944167)) (node (lf 3293461) (lf 828737105475076104) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355786375) (lf 3490139) (lf 7748479264659274694668) (lf 13355786375)) (node (lf 102816082649227) (lf 927820693310636048) (lf 9003056044246666379320) (lf 102816082649227)) (node (lf 59928551661581) (lf 1008916280579457088) (lf 59928551661581) (lf 59928551661581)) (node (lf 1974505) (lf 882810541734133802) (lf 1974505) (lf 1974505))) (node (node (lf 11745222791) (lf 837759151089598488) (lf 9002839851673342902292) (lf 11745222791)) (node (lf 8929061901273685835922) (lf 9297996766251510611992) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6241689621) (lf 1135026961187029068) (lf 6241689621) (lf 6241689621)) (node (lf 1153058410315186360) (lf 1099000917242314812) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 3825410069) (lf 107215269232704) (lf 1044936275599491108) (lf 3825410069)) (node (lf 12953526425) (lf 9298023799943902789678) (lf 12953526425) (lf 12953526425)) (node (lf 778331) (lf 1004384090159480844) (lf 778331) (lf 778331)) (node (lf 1958079) (lf 1099005867393450088) (lf 1958079) (lf 1958079))) (node (node (lf 1826977) (lf 1135030262339436640) (lf 8560136020396645777450) (lf 1826977)) (node (lf 614467) (lf 1008919572671742004) (lf 614467) (lf 614467)) (node (lf 13282196226605860044900) (lf 1004423673115541524) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326251) (lf 1098953083654602760) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 90119) (lf 3359035) (lf 891789696731217932) (lf 90119)) (node (lf 10805780625) (lf 9297843639466133225488) (lf 8560136024794692288562) (lf 10805780625)) (node (lf 113812943986823) (lf 900825490804703286) (lf 113812943986823) (lf 113812943986823)) (node (lf 7315742795) (lf 107758515421220) (lf 7315742795) (lf 7315742795))) (node (node (lf 110511187370117) (lf 3408241) (lf 9002956940865608237068) (lf 110511187370117)) (node (lf 1351139265865924644) (lf 9150593946049359642640) (lf 9003002003250161090620) (lf 1351139265865924644)) (node (lf 13893181585) (lf 9298140903429819285568) (lf 13893181585) (lf 13893181585)) (node (lf 7852679221) (lf 1004406082942500914) (lf 7852679221) (lf 7852679221))) (node (node (lf 1187977) (lf 819750800632234030) (lf 8117513229723985657876) (lf 1187977)) (node (lf 64324987297813) (lf 1008889885857775640) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510272537) (lf 9150666042126304673878) (lf 6510272537) (lf 6510272537)) (node (lf 68727329366109) (lf 1004413780866187334) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1269907) (lf 119860190535770) (lf 990902974870536228) (lf 1269907)) (node (lf 7010609527555859234970) (lf 8855446057362144362542) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876163) (lf 909832137485139980) (lf 1876163) (lf 1876163)) (node (lf 17248952545) (lf 6789068426640514777096) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1335443) (lf 3162439) (lf 6567806579146423091212) (lf 1335443)) (node (lf 1368103) (lf 79169937899536) (lf 990889781804892210) (lf 1368103)) (node (lf 128106595131529) (lf 9150512902146787754038) (lf 128106595131529) (lf 128106595131529)) (node (lf 8389501005) (lf 12818677796) (lf 8389501005) (lf 8389501005))) (node (node (lf 13624254603) (lf 3473789) (lf 990873288056274964) (lf 13624254603)) (node (lf 131403384971431) (lf 9297942723055982067736) (lf 1044942872938086468) (lf 131403384971431)) (node (lf 6107586579) (lf 1117005970708299854) (lf 6107586579) (lf 6107586579)) (node (lf 7986896951) (lf 1004411580903374904) (lf 7986896951) (lf 7986896951))) (node (node (lf 14161436819) (lf 10939367476) (lf 990883183660941348) (lf 14161436819)) (node (lf 100617327796375) (lf 9298140881439586730008) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733439131) (lf 105012487553032) (lf 121510733439131) (lf 121510733439131)) (node (lf 139104664395965) (lf 1044946171204460618) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12684894357) (lf 123156241842252) (lf 6936777503711955402790) (lf 12684894357)) (node (lf 12953559227) (lf 1008908577555300404) (lf 12953559227) (lf 12953559227)) (node (lf 7047258149) (lf 1098955282677751820) (lf 7047258149) (lf 7047258149)) (node (lf 3260681) (lf 1044909887320260616) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221568645) (lf 3408207) (lf 6936804511016068513804) (lf 13221568645)) (node (lf 15637880999) (lf 7600923328666862616592) (lf 891813888537444408) (lf 15637880999)) (node (lf 981897982089117834) (lf 1080973874214862906) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040714415) (lf 1004418176765280294) (lf 16040714415) (lf 16040714415))) (node (node (lf 1140973579) (lf 89619861962768) (lf 7305712375291212873748) (lf 1140973579)) (node (lf 63225475784723) (lf 7600878297068635340824) (lf 1044956067077619804) (lf 63225475784723)) (node (lf 7852499027) (lf 963883575726948428) (lf 7852499027) (lf 7852499027)) (node (lf 8121131065) (lf 945859282216828988) (lf 8121131065) (lf 8121131065))) (node (node (lf 14429659287) (lf 1135007172595253302) (lf 882803388063301668) (lf 14429659287)) (node (lf 35737953542169) (lf 7084387489496965791790) (lf 35737953542169) (lf 35737953542169)) (node (lf 68725718605901) (lf 990866691188293640) (lf 68725718605901) (lf 68725718605901)) (node (lf 2105591) (lf 1099000918718709842) (lf 2105591) (lf 2105591))) (node (node (lf 270351) (lf 1117010368419266646) (lf 8117369126630537445418) (lf 270351)) (node (lf 96718788228421268288241696) (lf 119860189937716) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040927463) (lf 882786897200971796) (lf 16040927463) (lf 16040927463)) (node (lf 3522847) (lf 8117414143935113560072) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355901063) (lf 3440993) (lf 7453367388276404027404) (lf 13355901063)) (node (lf 837765199679471754) (lf 1116971880478769168) (lf 7748515319844572790844) (lf 837765199679471754)) (node (lf 12249124504285601153036) (lf 927847081589702720) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7852679219) (lf 1004413778987139114) (lf 7852679219) (lf 7852679219))) (node (node (lf 1187857) (lf 83567984271384) (lf 7748479269057321205780) (lf 1187857)) (node (lf 64325255864371) (lf 7896071238244798824472) (lf 64325255864371) (lf 64325255864371)) (node (lf 5839151175) (lf 1117024657037197388) (lf 5839151175) (lf 5839151175)) (node (lf 8389615707) (lf 909834883244310596) (lf 8389615707) (lf 8389615707))) (node (node (lf 84122774184073) (lf 963877535526600768) (lf 891816085010481188) (lf 84122774184073)) (node (lf 1116998273120780440) (lf 1008916279371497518) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1827035) (lf 860278797688422412) (lf 1827035) (lf 1827035)) (node (lf 8658067569) (lf 5460866824533992112136) (lf 8658067569) (lf 8658067569))) (node (node (lf 1826971) (lf 1135039058432458864) (lf 891806191956049962) (lf 1826971)) (node (lf 1663171) (lf 981902372551442484) (lf 1663171) (lf 1663171)) (node (lf 1621361844068098148) (lf 105013293449236) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3408175) (lf 6567707499954620760076) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 1044912086343516172) (lf 1106053)) (node (lf 15101075617) (lf 900815592649768976) (lf 882803390747803698) (lf 15101075617)) (node (lf 7896134315035445444742) (lf 8855301946572114755638) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040943787) (lf 122608834625572) (lf 16040943787) (lf 16040943787))) (node (node (lf 13490069641) (lf 3506545) (lf 1044912086612508684) (lf 13490069641)) (node (lf 1433647) (lf 783709901536215064) (lf 9002902928456405270596) (lf 1433647)) (node (lf 15101141137) (lf 9150666030031676768320) (lf 15101141137) (lf 15101141137)) (node (lf 8389566517) (lf 1004413779524010034) (lf 8389566517) (lf 8389566517))) (node (node (lf 5570207763) (lf 109962841055278) (lf 990873289130475540) (lf 5570207763)) (node (lf 1499191) (lf 7896134288639582126104) (lf 1499191) (lf 1499191)) (node (lf 991257) (lf 9298276025712291807322) (lf 991257) (lf 991257)) (node (lf 114852675792889672658419804) (lf 990900776048754758) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12550627475) (lf 131954818441328) (lf 1044950569250865188) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 9298239972726016966702) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892547) (lf 945832893937762316) (lf 1892547) (lf 1892547)) (node (lf 3162371) (lf 666607518889443336) (lf 3162371) (lf 3162371)))) (node (node (node (lf 872488965) (lf 3342663) (lf 7305676342096147333132) (lf 872488965)) (node (lf 10847144907794593103878) (lf 1080943082922737680) (lf 1098976173398786098) (lf 10847144907794593103878)) (node (lf 50033081294923) (lf 8855446061760190873654) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584211047) (lf 134155384815652) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624369291) (lf 3383707) (lf 6567788569145960087572) (lf 13624369291)) (node (lf 1974447) (lf 83567984410648) (lf 1044943972449714246) (lf 1974447)) (node (lf 133605361377491) (lf 1080981571735781462) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130775) (lf 1004423675531460664) (lf 16712130775) (lf 16712130775))) (node (node (lf 10268876947) (lf 131952334995508) (lf 828755793682972708) (lf 10268876947)) (node (lf 7010591510958326464662) (lf 9150666008041444212760) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120410684874907) (lf 1004400582565707784) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153060609606779068) (lf 122609103372362) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 14832607393) (lf 136352529055820) (lf 8560136018197622521894) (lf 14832607393)) (node (lf 138551351550138) (lf 109964048203828) (lf 138551351550138) (lf 138551351550138)) (node (lf 7852564549) (lf 860278798225293332) (lf 7852564549) (lf 7852564549)) (node (lf 3326221) (lf 6789167505832317108232) (lf 3326221) (lf 3326221)))) (node (node (node (lf 882786900221427845) (lf 3227987) (lf 7748461250260765179916) (lf 882786900221427845)) (node (lf 1908873) (lf 9150449830861283524624) (lf 909828287046959160) (lf 1908873)) (node (lf 51132458688581) (lf 1008908577555447866) (lf 51132458688581) (lf 51132458688581)) (node (lf 70926084186217) (lf 1044940128051331110) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 3154239495) (lf 1008895936393117712) (lf 801722104780570644) (lf 3154239495)) (node (lf 92487031319406406334308386) (lf 9150404799263056248856) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 7852417045) (lf 1135020364117164108) (lf 7852417045) (lf 7852417045)) (node (lf 136905775554745) (lf 1044940129527726140) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14429642887) (lf 1008908582051905594) (lf 990889780730806308) (lf 14429642887)) (node (lf 11511308765289750364184) (lf 9150422825756193669166) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 8389369933) (lf 1044957718224109576) (lf 8389369933) (lf 8389369933)) (node (lf 2056439) (lf 120953527591004) (lf 2056439) (lf 2056439))) (node (node (lf 188431) (lf 1080983770423492698) (lf 7231952432688632627242) (lf 188431)) (node (lf 141300197728441) (lf 138551887888436) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040911047) (lf 1004411578487455764) (lf 16040911047) (lf 16040911047)) (node (lf 3309861) (lf 7453367386077380771848) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13745036271623) (lf 3539297) (lf 882782500026875916) (lf 13745036271623)) (node (lf 8633913991695749628042) (lf 8265069165716397735952) (lf 9002893916859104002108) (lf 8633913991695749628042)) (node (lf 12322920488879339945998) (lf 1080969471202000960) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846332147) (lf 1004423674591936554) (lf 16846332147) (lf 16846332147))) (node (node (lf 1224988445433233416) (lf 963859940656201752) (lf 9002857866071852417044) (lf 1224988445433233416)) (node (lf 29140480991253) (lf 9150449835259330035736) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804116164807) (lf 8265105228598277226574) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599027) (lf 990899682979577924) (lf 16980599027) (lf 16980599027))) (node (node (lf 101715631349909) (lf 1008913531800387648) (lf 1044938474622779428) (lf 101715631349909)) (node (lf 67623924949035) (lf 963865983540887598) (lf 67623924949035) (lf 67623924949035)) (node (lf 8657838173) (lf 1004396184787566604) (lf 8657838173) (lf 8657838173)) (node (lf 8658034785) (lf 6789032397843495747592) (lf 8658034785) (lf 8658034785))) (node (node (lf 1564815) (lf 684626311687372816) (lf 8560280135584721895466) (lf 1564815)) (node (lf 125357748953282) (lf 1135024762163740724) (lf 125357748953282) (lf 125357748953282)) (node (lf 16712016103) (lf 1099000914557960212) (lf 16712016103) (lf 16712016103)) (node (lf 3522863) (lf 7453151215494289850380) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1597573) (lf 3506497) (lf 6567788564747913576460) (lf 1597573)) (node (lf 352291) (lf 8264925050528321617936) (lf 8117459203021131530290) (lf 352291)) (node (lf 13490512069) (lf 963880283634581558) (lf 13490512069) (lf 13490512069)) (node (lf 1126030764498567338) (lf 115455096930340) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 2885787659) (lf 3449251) (lf 765693303332306964) (lf 2885787659)) (node (lf 11142328850567594819598) (lf 900815593186639896) (lf 909834884116725828) (lf 11142328850567594819598)) (node (lf 123159128375440) (lf 117661166649420) (lf 123159128375440) (lf 123159128375440)) (node (lf 1135043461982863588) (lf 1044940128856637490) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10134659219) (lf 1008913530592428078) (lf 1098959680724369428) (lf 10134659219)) (node (lf 65424633159703) (lf 8043744270026546003992) (lf 65424633159703) (lf 65424633159703)) (node (lf 51133398278219) (lf 9298276037806919712880) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852565098911132447113276) (lf 108864469827654) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14698373275) (lf 136352865214584) (lf 120953527566372) (lf 14698373275)) (node (lf 68723839311931) (lf 100060658843700) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925283) (lf 1004423672578670604) (lf 1925283) (lf 1925283)) (node (lf 3227907) (lf 801715503818375176) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1409392645) (lf 3260747) (lf 9002776796880513089548) (lf 1409392645)) (node (lf 15503581351) (lf 7896026197850478526480) (lf 8117414170323392626744) (lf 15503581351)) (node (lf 99739700883462732043010058) (lf 9298276005921082507318) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194347) (lf 860290894061338662) (lf 16175194347) (lf 16175194347))) (node (node (lf 1140957195) (lf 3506559) (lf 6567806583544469602324) (lf 1140957195)) (node (lf 1974465) (lf 1008889885857579032) (lf 8560280153176907939914) (lf 1974465)) (node (lf 1089988771729391762) (lf 1080983770759037018) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577781975) (lf 122607895412792) (lf 16577781975) (lf 16577781975))) (node (node (lf 1677910035) (lf 138551552344116) (lf 909820588183601188) (lf 1677910035)) (node (lf 9076653868811560468630) (lf 109962840145966) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029609626) (lf 1004410478170505224) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056879) (lf 1044950575089516626) (lf 1056879) (lf 1056879))) (node (node (lf 14832607373) (lf 1008919579315667022) (lf 882796793678037030) (lf 14832607373)) (node (lf 516143) (lf 981890277923356724) (lf 516143) (lf 516143)) (node (lf 15638241477) (lf 860285395295158292) (lf 15638241477) (lf 15638241477)) (node (lf 3490065) (lf 801715507710803976) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4765048839) (lf 3473751) (lf 9002839847275296391180) (lf 4765048839)) (node (lf 3959808043) (lf 981894679593959440) (lf 9002956965054864048184) (lf 3959808043)) (node (lf 51132458688525) (lf 109964048302144) (lf 51132458688525) (lf 51132458688525)) (node (lf 1657395039200706664) (lf 860285396771553322) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 11745239183) (lf 783709901133471768) (lf 7748461254658811691028) (lf 11745239183)) (node (lf 837769598262853778) (lf 8043618169236979400728) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 958533) (lf 1117010363385823308) (lf 958533) (lf 958533)) (node (lf 1153058410315284712) (lf 105015977803836) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 13745439023113) (lf 1135009371618508858) (lf 846777889042399268) (lf 13745439023113)) (node (lf 136902151184567) (lf 7600923345159537033262) (lf 136902151184567) (lf 136902151184567)) (node (lf 16980386013) (lf 1098953083654496264) (lf 16980386013) (lf 16980386013)) (node (lf 2023663) (lf 127556167499880) (lf 2023663) (lf 2023663))) (node (node (lf 1319067) (lf 1080987066810892384) (lf 7231970447087142141994) (lf 1319067)) (node (lf 17248559289) (lf 131948912148532) (lf 17248559289) (lf 17248559289)) (node (lf 15503777959) (lf 945837291984273428) (lf 15503777959) (lf 15503777959)) (node (lf 3309863) (lf 891787500258377736) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1188963496369373188) (lf 3309923) (lf 7748542315054057996300) (lf 1188963496369373188)) (node (lf 4093992973) (lf 8265105194513416765456) (lf 7748542341442337062972) (lf 4093992973)) (node (lf 13893197967) (lf 8265069192104676802624) (lf 13893197967) (lf 13893197967)) (node (lf 16577880243) (lf 93465736896554) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956877) (lf 1008889885857701912) (lf 8560172037099036901396) (lf 9731956877)) (node (lf 33538930286613) (lf 963880281621315608) (lf 33538930286613) (lf 33538930286613)) (node (lf 999917328870719638) (lf 9150593980134220103758) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846315739) (lf 1044942872669577284) (lf 16846315739) (lf 16846315739))) (node (node (lf 828750302635278484) (lf 1135012670153392192) (lf 945863679390810148) (lf 828750302635278484)) (node (lf 103916399648939) (lf 1135002771931103278) (lf 103916399648939) (lf 103916399648939)) (node (lf 1153045214564941984) (lf 846753702135431180) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8657838145) (lf 7453115184498247565320) (lf 8657838145) (lf 8657838145))) (node (node (lf 6509830169) (lf 900803498021683216) (lf 1098971775352274986) (lf 6509830169)) (node (lf 125357547602052) (lf 1080987063388209204) (lf 125357547602052) (lf 125357547602052)) (node (lf 136904835899593) (lf 122606955348004) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359031) (lf 666609717912698892) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 90117) (lf 3522871) (lf 828739301008506892) (lf 90117)) (node (lf 1319057) (lf 8264825971336519286800) (lf 9002839868166017318962) (lf 1319057)) (node (lf 12027736550504384708614) (lf 1135043453861691444) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16712016073) (lf 105015977410596) (lf 16712016073) (lf 16712016073))) (node (node (lf 110511187370119) (lf 3244397) (lf 8117513225325939146764) (lf 110511187370119)) (node (lf 7315169293) (lf 9150566924451595370512) (lf 9002956967253887303740) (lf 7315169293)) (node (lf 8781650092016033906830) (lf 9150548936441364922432) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528306159669) (lf 1004403883919212594) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 10805715085) (lf 1134996726496591896) (lf 8117477200926966628372) (lf 10805715085)) (node (lf 33538661720085) (lf 927825091357147160) (lf 33538661720085) (lf 33538661720085)) (node (lf 991319) (lf 8855446079352376918102) (lf 991319) (lf 991319)) (node (lf 9298289549712696230074) (lf 1098986069003329604) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3959644179) (lf 113263120769102) (lf 990900775847247908) (lf 3959644179)) (node (lf 102816351084699) (lf 8265105211006091182126) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892581) (lf 891817738975625228) (lf 1892581) (lf 1892581)) (node (lf 17249018097) (lf 666607514057605128) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1204363) (lf 3227973) (lf 8560036924712169029644) (lf 1204363)) (node (lf 3557072901) (lf 837748699420852240) (lf 8117513246216660074546) (lf 3557072901)) (node (lf 128106595147913) (lf 1008906378532192310) (lf 128106595147913) (lf 128106595147913)) (node (lf 8389533805) (lf 127556167467044) (lf 8389533805) (lf 8389533805))) (node (node (lf 9597722763) (lf 3391869) (lf 891794094777729044) (lf 9597722763)) (node (lf 16040452263) (lf 8264925054926368129048) (lf 8560280149878373056580) (lf 16040452263)) (node (lf 1728595) (lf 138551887888460) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 860290895269298232) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 102265520603188) (lf 891803990382395428) (lf 14161207443)) (node (lf 135802102669491) (lf 8265123213309972791320) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825608357357895706) (lf 860268901815189512) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304224719069) (lf 990902975072010314) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14832328845) (lf 117660831105100) (lf 6936741474914936373286) (lf 14832328845)) (node (lf 68723839311925) (lf 1135007169977434164) (lf 68723839311925) (lf 68723839311925)) (node (lf 7315726437) (lf 76973062479884) (lf 7315726437) (lf 7315726437)) (node (lf 3178761) (lf 909801896485879816) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630814725) (lf 3490125) (lf 8560090967907697573900) (lf 4630814725)) (node (lf 1515687) (lf 8043618164838932889616) (lf 7748515317645549535288) (lf 1515687)) (node (lf 120410416439435) (lf 9298023806540972556346) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943791) (lf 909832139229970470) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731940485) (lf 864780748316999696) (lf 6789203541226405904404) (lf 9731940485)) (node (lf 32439284441139) (lf 7084369463003828371480) (lf 9003002015344788996178) (lf 32439284441139)) (node (lf 958547) (lf 1117024662405972080) (lf 958547) (lf 958547)) (node (lf 8121147497) (lf 891817742196850748) (lf 8121147497) (lf 8121147497))) (node (node (lf 10268893331) (lf 1008906383028650038) (lf 1098971775351734308) (lf 10268893331)) (node (lf 35737953558553) (lf 7084369475098456277038) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725987057755) (lf 945860934235734024) (lf 68725987057755) (lf 68725987057755)) (node (lf 909407) (lf 122609640243282) (lf 909407) (lf 909407))) (node (node (lf 990895282450497676) (lf 1008923975214694486) (lf 1098969576329019430) (lf 990895282450497676)) (node (lf 1581121) (lf 13422395444) (lf 1581121) (lf 1581121)) (node (lf 7047274567) (lf 860290892853379092) (lf 7047274567) (lf 7047274567)) (node (lf 3359007) (lf 9002839845076273135624) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208351879) (lf 3318163) (lf 8560136003903971360780) (lf 11208351879)) (node (lf 129205167055019) (lf 963849490866470928) (lf 1098979471933669432) (lf 129205167055019)) (node (lf 59929625468941) (lf 1080973874617516096) (lf 59929625468941) (lf 59929625468941)) (node (lf 2105585) (lf 882798991828877354) (lf 2105585) (lf 2105585))) (node (node (lf 13892706439) (lf 864780748853870616) (lf 7231970434992514236436) (lf 13892706439)) (node (lf 33538930286643) (lf 900825488791437336) (lf 33538930286643) (lf 33538930286643)) (node (lf 7852498965) (lf 1080987063388209228) (lf 7852498965) (lf 7852498965)) (node (lf 1153058410180968632) (lf 891820491177246788) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 2214797321) (lf 927847087293972544) (lf 101162317971492) (lf 2214797321)) (node (lf 16711688377) (lf 109962840342574) (lf 16711688377) (lf 16711688377)) (node (lf 778327) (lf 105012755988492) (lf 778327) (lf 778327)) (node (lf 9445859000902036996286) (lf 134153237332076) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1269911) (lf 1135030264486920288) (lf 846770195682263082) (lf 1269911)) (node (lf 680003) (lf 1080977167783411764) (lf 680003) (lf 680003)) (node (lf 1621357445551800420) (lf 1044940126843371540) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3391789) (lf 666609713080860684) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 155655) (lf 3391803) (lf 909804095509135372) (lf 155655)) (node (lf 12953329817) (lf 783705503489703952) (lf 846774593728774194) (lf 12953329817)) (node (lf 127008023060679) (lf 864791189114060854) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315742763) (lf 122608700391460) (lf 7315742763) (lf 7315742763))) (node (node (lf 13490004101) (lf 3441009) (lf 8560280119092047478796) (lf 13490004101)) (node (lf 1351139264657915916) (lf 9298167898639304491024) (lf 1044938474891575356) (lf 1351139264657915916)) (node (lf 16175079631) (lf 8855446067257749012544) (lf 16175079631) (lf 16175079631)) (node (lf 8389599349) (lf 882803389875388466) (lf 8389599349) (lf 8389599349))) (node (node (lf 1319057) (lf 837765199141748782) (lf 8560235087493820203028) (lf 1319057)) (node (lf 93091568025198314593337380) (lf 1080947480969445400) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8120885273) (lf 9298276023513268551766) (lf 8120885273) (lf 8120885273)) (node (lf 68727329366077) (lf 945864786217418822) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1269899) (lf 119860190797914) (lf 1044946171204288548) (lf 1269899)) (node (lf 9224227824150620029098) (lf 9150593962542034059310) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876131) (lf 909804096918732812) (lf 1876131) (lf 1876131)) (node (lf 17248952513) (lf 6936642379230459625480) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1597587) (lf 3211591) (lf 6789167508031340363788) (lf 1597587)) (node (lf 56628540203047) (lf 963849490866274320) (lf 9003001997752602951730) (lf 56628540203047)) (node (lf 15638012041) (lf 8855401025763917086774) (lf 15638012041) (lf 15638012041)) (node (lf 110016824881924623630630988) (lf 14966161444) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 11476787339) (lf 3506557) (lf 1044916484390027284) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 819738698689445912) (lf 9003056050843736145988) (lf 8781505959233624260750)) (node (lf 7718199315) (lf 1135020369217814606) (lf 7718199315) (lf 7718199315)) (node (lf 7986667575) (lf 909828286174543928) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 13086851124) (lf 1044926379994693668) (lf 1220629)) (node (lf 135801968418983) (lf 8855446045267516456984) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003542139083) (lf 122604673597448) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153060609606975708) (lf 1044957722653294666) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14832378005) (lf 123158389325900) (lf 801732000385220646) (lf 14832378005)) (node (lf 139101174472891) (lf 1080966172666970164) (lf 139101174472891) (lf 139101174472891)) (node (lf 7852630117) (lf 105013292859412) (lf 7852630117) (lf 7852630117)) (node (lf 3293449) (lf 74774038741000) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000375941) (lf 3457359) (lf 7231952416195958210572) (lf 10000375941)) (node (lf 15637733513) (lf 7896071233846752313360) (lf 9002902921859335503928) (lf 15637733513)) (node (lf 1053955576127045770) (lf 1117002671233892410) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8855513644349823500462) (lf 990896932522786854) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1140973575) (lf 927831143100301328) (lf 7453286327881157722132) (lf 1140973575)) (node (lf 32439284424723) (lf 7896026202248525037592) (lf 1098999263142969436) (lf 32439284424723)) (node (lf 6241804309) (lf 981897974504865868) (lf 6241804309) (lf 6241804309)) (node (lf 8121032761) (lf 1004418178241675324) (lf 8121032761) (lf 8121032761))) (node (node (lf 12282159251) (lf 864793393975787578) (lf 891810587452260388) (lf 12282159251)) (node (lf 66524816023605) (lf 837765193303277614) (lf 66524816023605) (lf 66524816023605)) (node (lf 6510321741) (lf 1004423672310235144) (lf 6510321741) (lf 6510321741)) (node (lf 2105583) (lf 1044956066809110620) (lf 2105583) (lf 2105583))) (node (node (lf 221207) (lf 1135024766928781398) (lf 801734199408476202) (lf 221207)) (node (lf 11806492703664705601568) (lf 123158724870196) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16577798375) (lf 1004410478975811604) (lf 16577798375) (lf 16577798375)) (node (lf 3178789) (lf 8560136001704948105224) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13356032135) (lf 3473761) (lf 7748515293456293724172) (lf 13356032135)) (node (lf 1053944579064422562) (lf 1134986279256686608) (lf 8117450201319434911804) (lf 1053944579064422562)) (node (lf 12249124504285601103884) (lf 963875879145537600) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7718199347) (lf 945860936517435434) (lf 7718199347) (lf 7718199347))) (node (node (lf 9346855575561) (lf 89620398833688) (lf 8117414150532183326740) (lf 9346855575561)) (node (lf 33538661834789) (lf 8043645190834743672856) (lf 33538661834789) (lf 33538661834789)) (node (lf 7986667591) (lf 1135039055815114828) (lf 7986667591) (lf 7986667591)) (node (lf 8389615675) (lf 1004413780731969604) (lf 8389615675) (lf 8389615675))) (node (node (lf 101715094462613) (lf 981890282822516800) (lf 909830483788398628) (lf 101715094462613)) (node (lf 1531963) (lf 1117002670428586030) (lf 1531963) (lf 1531963)) (node (lf 1827031) (lf 747674510333100044) (lf 1827031) (lf 1827031)) (node (lf 8658067553) (lf 630578717038575624) (lf 8658067553) (lf 8658067553))) (node (node (lf 1237135) (lf 1135043456478969976) (lf 909820590465564714) (lf 1237135)) (node (lf 1728707) (lf 1008923970718318644) (lf 1728707) (lf 1728707)) (node (lf 136905372803303) (lf 81371108990996) (lf 136905372803303) (lf 136905372803303)) (node (lf 3440943) (lf 6789068428839538032652) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 76973061996556) (lf 1138821)) (node (lf 1335331) (lf 783705505100316688) (lf 9002893911361545863218) (lf 1335331)) (node (lf 8486430125394151096454) (lf 9150449851752004452406) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846250187) (lf 111063492804644) (lf 16846250187) (lf 16846250187))) (node (node (lf 13490135177) (lf 3539313) (lf 9003056020057410568204) (lf 13490135177)) (node (lf 11142112669538808283150) (lf 6715398552731947221016) (lf 7748542345840383574084) (lf 11142112669538808283150)) (node (lf 16174882961) (lf 9298239982621621616704) (lf 16174882961) (lf 16174882961)) (node (lf 139104933028083) (lf 945860937054306354) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3422773267) (lf 95668450983982) (lf 9003001981259928535060) (lf 3422773267)) (node (lf 31339772796967) (lf 8855364980474223640600) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120967193) (lf 9150666047623862812768) (lf 8120967193) (lf 8120967193)) (node (lf 114852675792889672658419772) (lf 1004423676470984774) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14698111123) (lf 131954818703472) (lf 115455969345572) (lf 14698111123)) (node (lf 1548349) (lf 9298276001523035996206) (lf 1548349) (lf 1548349)) (node (lf 1892515) (lf 1004418175020449804) (lf 1892515) (lf 1892515)) (node (lf 3187075) (lf 9002677715489687502856) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409359877) (lf 3162443) (lf 8117333081340843999244) (lf 1409359877)) (node (lf 10847144912192639614982) (lf 1116971880478572560) (lf 7231970454783723536440) (lf 10847144912192639614982)) (node (lf 58829174317131) (lf 9150593966940080570422) (lf 58829174317131) (lf 58829174317131)) (node (lf 7584211023) (lf 860285396503117862) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624500363) (lf 3408255) (lf 6936723450620822208532) (lf 13624500363)) (node (lf 12953444497) (lf 927825091356950552) (lf 1098987168515063878) (lf 12953444497)) (node (lf 120410953375891) (lf 1117010368754810966) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130743) (lf 1044940129259290680) (lf 16712130743) (lf 16712130743))) (node (node (lf 10268876933) (lf 136347495333923) (lf 846770192460890148) (lf 10268876933)) (node (lf 9076653869361651925158) (lf 9298239960631389061144) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003407790235) (lf 1004403881100640264) (lf 138003407790235) (lf 138003407790235)) (node (lf 1139548161054572732) (lf 1098989367538212938) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 12684796045) (lf 138549404860492) (lf 846767996659007526) (lf 12684796045)) (node (lf 532543) (lf 105558217064500) (lf 532543) (lf 532543)) (node (lf 7852564517) (lf 1004393986301149204) (lf 7852564517) (lf 7852564517)) (node (lf 3375377) (lf 6936741458422261956616) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1105927) (lf 3359063) (lf 8117396131735627300876) (lf 1105927)) (node (lf 15637880969) (lf 9298023783451228373008) (lf 9002920936257845018680) (lf 15637880969)) (node (lf 59928551710789) (lf 1135009369000869946) (lf 59928551710789) (lf 59928551710789)) (node (lf 1657386792662171752) (lf 105014501408806) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 5301985295) (lf 1008913528579162128) (lf 9002812830075578630164) (lf 5301985295)) (node (lf 92487031319405306755432466) (lf 9297978751853001097240) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 761925) (lf 981902372551442508) (lf 761925) (lf 761925)) (node (lf 141303956283625) (lf 1044938474623066172) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14429905047) (lf 1008913531397734458) (lf 1044932977064558628) (lf 14429905047)) (node (lf 11511308769138242404376) (lf 9297996778346138517550) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 139103322218715) (lf 105012488142856) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056431) (lf 122610311331932) (lf 2056431) (lf 2056431))) (node (node (lf 516111) (lf 1117012567442522202) (lf 8117396148228301717546) (lf 516111)) (node (lf 12953559201) (lf 113254932774964) (lf 12953559201) (lf 12953559201)) (node (lf 16040911015) (lf 909808494965243924) (lf 16040911015) (lf 16040911015)) (node (lf 3326245) (lf 7748515291257270468616) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13745036271621) (lf 3162467) (lf 9002893890470824935436) (lf 13745036271621)) (node (lf 4093992997) (lf 9150512881256066826256) (lf 7453376421863937851452) (lf 4093992997)) (node (lf 12322920488879339913230) (lf 1116998268757835840) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16443662547) (lf 1044940128319766570) (lf 16443662547) (lf 16443662547))) (node (node (lf 1224996691971784716) (lf 963877532842246168) (lf 7453367392674450538516) (lf 1224996691971784716)) (node (lf 64324987412517) (lf 9298023787849274884120) (lf 64324987412517) (lf 64324987412517)) (node (lf 118211661586583) (lf 8855401038958056620110) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599019) (lf 990899676537126980) (lf 16980599019) (lf 16980599019))) (node (node (lf 101715094446217) (lf 1080969474624847936) (lf 103361341259812) (lf 101715094446217)) (node (lf 94905178124558541550665770) (lf 1008901980485681198) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12987084341976450695200) (lf 860288693293219852) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658034753) (lf 6936606350433440595976) (lf 8658034753) (lf 8658034753))) (node (node (lf 8191210140627507527822) (lf 6715299469142098378768) (lf 990885383758381098) (lf 8191210140627507527822)) (node (lf 109964384813188) (lf 1008926169741606964) (lf 109964384813188) (lf 109964384813188)) (node (lf 15638257865) (lf 105014500835364) (lf 15638257865) (lf 15638257865)) (node (lf 3162419) (lf 7748299120674179547148) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 6936723446222775697420) (lf 1138823)) (node (lf 417827) (lf 8855220860888101011472) (lf 9002902918560800620594) (lf 417827)) (node (lf 128106595147973) (lf 1080973873946427446) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584194667) (lf 122609640030244) (lf 7584194667) (lf 7584194667))) (node (node (lf 5033271307) (lf 3539321) (lf 801722100888141844) (lf 5033271307)) (node (lf 11745452199) (lf 783709903146827800) (lf 9002920942854914785348) (lf 11745452199)) (node (lf 131955221397648) (lf 119860189937740) (lf 131955221397648) (lf 131955221397648)) (node (lf 138555110105330) (lf 1044957721042681906) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 10403094675) (lf 1080959579020197934) (lf 765703198936973348) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 8265105198911463276568) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 67626206978123) (lf 122610311200831) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792886373586534460) (lf 108858899685446) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10403094669) (lf 138551887888451) (lf 1098999263142838308) (lf 10403094669)) (node (lf 4094124085) (lf 963870381587218484) (lf 4094124085) (lf 4094124085)) (node (lf 1990851) (lf 1044940126306500620) (lf 1990851) (lf 1990851)) (node (lf 3293443) (lf 828737101985251336) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483134469) (lf 3293515) (lf 6789203536828359393292) (lf 2483134469)) (node (lf 12282290311) (lf 8043600150440423374864) (lf 8560136028093227171896) (lf 12282290311)) (node (lf 99740291179273090748661770) (lf 900825491073138746) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194343) (lf 882810541465698342) (lf 16175194343) (lf 16175194343))) (node (node (lf 1140957189) (lf 3539327) (lf 6789167512429386874900) (lf 1140957189)) (node (lf 1974417) (lf 1080947480969248792) (lf 990902975944425546) (lf 1974417)) (node (lf 1089990970752647314) (lf 1117012567778066522) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577781943) (lf 1098979471933562936) (lf 16577781943) (lf 16577781943))) (node (node (lf 3691192343) (lf 837769597188259894) (lf 945849385739436068) (lf 3691192343)) (node (lf 1515577) (lf 95662612316206) (lf 1515577) (lf 1515577)) (node (lf 9224371956382669815962) (lf 891787499385962504) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056863) (lf 1044950569250971730) (lf 1056863) (lf 1056863))) (node (node (lf 846764701211852940) (lf 1080977171206242382) (lf 891803992932794406) (lf 846764701211852940)) (node (lf 1581247) (lf 1008911876090232884) (lf 1581247) (lf 1581247)) (node (lf 16443547845) (lf 1004400583371014164) (lf 16443547845) (lf 16443547845)) (node (lf 3522833) (lf 9002812823478508863496) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9597689991) (lf 3277145) (lf 7231970430594467725324) (lf 9597689991)) (node (lf 3154468875) (lf 1008916277358231568) (lf 990893080339775544) (lf 3154468875)) (node (lf 59928551710733) (lf 927851487286640704) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175194345) (lf 860288695306485802) (lf 16175194345) (lf 16175194345))) (node (node (lf 13892722831) (lf 783715955561054232) (lf 8117396136133673811988) (lf 13892722831)) (node (lf 1089973376620322978) (lf 8264979098121896673304) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 565269) (lf 1135024762163740748) (lf 565269) (lf 565269)) (node (lf 9445854497302812360888) (lf 122608163848252) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1677910025) (lf 109964049014848) (lf 882806686598234148) (lf 1677910025)) (node (lf 12416639129) (lf 8043645202929371578414) (lf 12416639129) (lf 12416639129)) (node (lf 138553499295962) (lf 1099000913752653832) (lf 138553499295962) (lf 138553499295962)) (node (lf 2023647) (lf 127550597431391) (lf 2023647) (lf 2023647))) (node (node (lf 1319063) (lf 1080987068958376032) (lf 7305757423382114566186) (lf 1319063)) (node (lf 9445602264933595545760) (lf 136347495530548) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9076870068535266164902) (lf 1004418175557320724) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326247) (lf 909801898767892488) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1188963496839159814) (lf 3178857) (lf 8117477196528920117260) (lf 1188963496839159814)) (node (lf 7315365931) (lf 8855401004873196158992) (lf 8117477222917199183932) (lf 7315365931)) (node (lf 16040714439) (lf 9150512907644345892928) (lf 16040714439) (lf 16040714439)) (node (lf 16846315731) (lf 122606955888682) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956877) (lf 1008913529116033048) (lf 882786898073387028) (lf 9731956877)) (node (lf 64325524332597) (lf 1008916277895102488) (lf 64325524332597) (lf 64325524332597)) (node (lf 1108007568553951382) (lf 9298167932724164952142) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846315707) (lf 1044957722250641476) (lf 16846315707) (lf 16846315707))) (node (node (lf 828746454143238280) (lf 1135014321366990912) (lf 990899676335603748) (lf 828746454143238280)) (node (lf 103916399648923) (lf 8265069182209072152622) (lf 103916399648923) (lf 103916399648923)) (node (lf 843877) (lf 1004406080392364044) (lf 843877) (lf 843877)) (node (lf 17249050873) (lf 8117197971152999383048) (lf 17249050873) (lf 17249050873))) (node (node (lf 4362346513) (lf 684626313297985552) (lf 6936804531906789441586) (lf 4362346513)) (node (lf 1630279) (lf 1117015860944044084) (lf 1630279) (lf 1630279)) (node (lf 16712016101) (lf 105015306240036) (lf 16712016101) (lf 16712016101)) (node (lf 3408183) (lf 9002677717688710758412) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 286725) (lf 3277113) (lf 846753699786424332) (lf 286725)) (node (lf 1581217) (lf 8855121781696298680336) (lf 7231970451485188653106) (lf 1581217)) (node (lf 98531217821735768159698950) (lf 7896044233139708969014) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9150666052579048063176) (lf 122608163455012) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 13490004103) (lf 3285391) (lf 8560235083095773691916) (lf 13490004103)) (node (lf 7315365901) (lf 9298140877041540218896) (lf 8560280145480326545468) (lf 7315365901)) (node (lf 15101190345) (lf 9298122889031309770816) (lf 15101190345) (lf 15101190345)) (node (lf 8389566579) (lf 860290894866645042) (lf 8389566579) (lf 8389566579))) (node (node (lf 10805715085) (lf 1135014318682636312) (lf 909808495837659156) (lf 10805715085)) (node (lf 64325524299813) (lf 963853888912982040) (lf 64325524299813) (lf 64325524299813)) (node (lf 712729) (lf 9150593984532266614870) (lf 712729) (lf 712729)) (node (lf 2072701) (lf 1099000917779185732) (lf 2072701) (lf 2072701))) (node (node (lf 6107127827) (lf 113263121031246) (lf 108858899480612) (lf 6107127827)) (node (lf 138001260109995) (lf 8855401021365870575662) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925349) (lf 891789698409218060) (lf 1925349) (lf 1925349)) (node (lf 17249018081) (lf 6272559592575707807752) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1335435) (lf 3293509) (lf 747674511205515276) (lf 1335435)) (node (lf 6778429477) (lf 864770297587728400) (lf 8560235103986494619698) (lf 6778429477)) (node (lf 15638012101) (lf 1080963973643862070) (lf 15638012101) (lf 15638012101)) (node (lf 7584194637) (lf 127550328922148) (lf 7584194637) (lf 7584194637))) (node (node (lf 10403029131) (lf 3416479) (lf 909808493555646484) (lf 10403029131)) (node (lf 16040452239) (lf 8855220865286147522584) (lf 990899677409542212) (lf 16040452239)) (node (lf 6107619411) (lf 963883583377424462) (lf 6107619411) (lf 6107619411)) (node (lf 8121147479) (lf 1004406083345154104) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013756563) (lf 105557411659811) (lf 909818389160312868) (lf 12013756563)) (node (lf 101717107859607) (lf 8855419023669752184856) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733439179) (lf 666607518017028104) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224719037) (lf 1004423676739420234) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14832607387) (lf 119857706909772) (lf 7748398214159633039398) (lf 14832607387)) (node (lf 8389140541) (lf 864793387331960884) (lf 8389140541) (lf 8389140541)) (node (lf 7852597349) (lf 122604942622732) (lf 7852597349) (lf 7852597349)) (node (lf 3211529) (lf 945830694041714696) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9463472261) (lf 3539277) (lf 801717706734059532) (lf 9463472261)) (node (lf 1368201) (lf 8264979093723850162192) (lf 8117450199120411656248) (lf 1368201)) (node (lf 129206509461643) (lf 109963645648954) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040911055) (lf 909818390569893926) (lf 16040911055) (lf 16040911055))) (node (node (lf 79174300680324) (lf 878307490117713936) (lf 6936777493816350752788) (lf 79174300680324)) (node (lf 30240126951443) (lf 900819991233216536) (lf 9003056058540317540434) (lf 30240126951443)) (node (lf 679957) (lf 1135039060915486832) (lf 679957) (lf 679957)) (node (lf 8121131113) (lf 891816086688284732) (lf 8121131113) (lf 8121131113))) (node (node (lf 10268893319) (lf 1080963977066709046) (lf 828760191729549348) (lf 10268893319)) (node (lf 66524816023607) (lf 8264961095818015064110) (lf 66524816023607) (lf 66524816023607)) (node (lf 6241869901) (lf 945830694914506760) (lf 6241869901) (lf 6241869901)) (node (lf 115457138689183988937637950) (lf 1098993770618060882) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 990895282853150860) (lf 1008923977362178134) (lf 6789203553321033809962) (lf 990895282853150860)) (node (lf 11806208975238779568160) (lf 113263120072756) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7047274535) (lf 1004406080929234964) (lf 7047274535) (lf 7047274535)) (node (lf 3473695) (lf 7231970428395444469768) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355835527) (lf 3375457) (lf 846753703007846412) (lf 13355835527)) (node (lf 129204361715851) (lf 981863889644388368) (lf 7305793462074738245692) (lf 129204361715851)) (node (lf 12249124504285601153092) (lf 1117002671636545600) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1990771) (lf 891817740988891178) (lf 1990771) (lf 1990771))) (node (node (lf 13892968591) (lf 109962102767640) (lf 7305757411287486660628) (lf 13892968591)) (node (lf 31339638579237) (lf 864774696439644184) (lf 31339638579237) (lf 31339638579237)) (node (lf 7852302357) (lf 1117015860944044108) (lf 7852302357) (lf 7852302357)) (node (lf 2056315) (lf 891820484734795844) (lf 2056315) (lf 2056315))) (node (node (lf 3825475609) (lf 927848738507571264) (lf 1098979471933243428) (lf 3825475609)) (node (lf 136902151184537) (lf 927851486078681134) (lf 136902151184537) (lf 136902151184537)) (node (lf 778319) (lf 76972189581324) (lf 778319) (lf 778319)) (node (lf 2105473) (lf 134148204101727) (lf 2105473) (lf 2105473))) (node (node (lf 1269903) (lf 1117024659922944112) (lf 9002857878166480322602) (lf 1269903)) (node (lf 1614019) (lf 1117005965339246644) (lf 1614019) (lf 1614019)) (node (lf 1621361843598311524) (lf 1044916484390510612) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3457325) (lf 6124985642184786214924) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 155659) (lf 3522875) (lf 945832893064970252) (lf 155659)) (node (lf 15100813465) (lf 6862972500923845558288) (lf 9002857882564526833714) (lf 15100813465)) (node (lf 127008023109831) (lf 7600923349557583544374) (lf 127008023109831) (lf 127008023109831)) (node (lf 7181262891) (lf 108864469516324) (lf 7181262891) (lf 7181262891))) (node (node (lf 10268844169) (lf 3457393) (lf 990868891083964428) (lf 10268844169)) (node (lf 1351139265865924620) (lf 9150666003643397701648) (lf 9003056046445689634876) (lf 1351139265865924620)) (node (lf 15101190289) (lf 9150593972437638709312) (lf 15101190289) (lf 15101190289)) (node (lf 68727597867061) (lf 891817741525762098) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1204243) (lf 864786796906020910) (lf 945837292856688660) (lf 1204243)) (node (lf 93091568025198314593337364) (lf 1116976278525280280) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 991329) (lf 9150593986731289870426) (lf 991329) (lf 991329)) (node (lf 68727329235005) (lf 945864779774967878) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1532059) (lf 123158725419104) (lf 111057922768932) (lf 1532059)) (node (lf 9224227824150620029082) (lf 9298167915131978907694) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925351) (lf 1004413776973873164) (lf 1925351) (lf 1925351)) (node (lf 17248821441) (lf 7231790284410349322248) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 7158066364012550996100) (lf 3227975) (lf 6936741460621285212172) (lf 7158066364012550996100)) (node (lf 10846928735012479320070) (lf 981863889644191760) (lf 1044932977333436466) (lf 10846928735012479320070)) (node (lf 1044945627757707400) (lf 9150548930943806783542) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1957999) (lf 134153237332004) (lf 1957999) (lf 1957999))) (node (node (lf 13624270987) (lf 3539325) (lf 81371108507668) (lf 13624270987)) (node (lf 1581231) (lf 864774695634239512) (lf 1098986069003436100) (lf 1581231)) (node (lf 63228026183699) (lf 981902379933450326) (lf 63228026183699) (lf 63228026183699)) (node (lf 16712130803) (lf 1004418177973239864) (lf 16712130803) (lf 16712130803))) (node (node (lf 3556974613) (lf 119857706909748) (lf 91266713174052) (lf 3556974613)) (node (lf 135801968418967) (lf 9150593950447406153752) (lf 135801968418967) (lf 135801968418967)) (node (lf 121510733373595) (lf 860278797419986952) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153060609606975676) (lf 111063493083210) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12684894349) (lf 131952334995532) (lf 9002812839971183280166) (lf 12684894349)) (node (lf 16980091067) (lf 1116994970222805044) (lf 16980091067) (lf 16980091067)) (node (lf 7315693637) (lf 81370236092436) (lf 7315693637) (lf 7315693637)) (node (lf 3326217) (lf 1098953083654012936) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221601413) (lf 3490127) (lf 7305739392490930634764) (lf 13221601413)) (node (lf 1515657) (lf 8043645186436697161744) (lf 8117477220718175928376) (lf 1515657)) (node (lf 1053962173196812426) (lf 1135017069743407162) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1974385) (lf 990883183862710310) (lf 1974385) (lf 1974385))) (node (node (lf 3154255887) (lf 981874338628845584) (lf 7748434233061047418900) (lf 3154255887)) (node (lf 63225610002451) (lf 8264961083723387158552) (lf 1099005860212736104) (lf 63225610002451)) (node (lf 7852417093) (lf 1008919572671742028) (lf 7852417093) (lf 7852417093)) (node (lf 113643749955258445950943288) (lf 990896933999181884) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14429642899) (lf 878307492936286266) (lf 909824986230177828) (lf 14429642899)) (node (lf 66524279119897) (lf 8264979110216524578862) (lf 66524279119897) (lf 66524279119897)) (node (lf 8389402717) (lf 1044940126038065160) (lf 8389402717) (lf 8389402717)) (node (lf 2105567) (lf 1044957723861254236) (lf 2105567) (lf 2105567))) (node (node (lf 221199) (lf 1008926174237950042) (lf 9002812842170206535722) (lf 221199)) (node (lf 11806492703664705568800) (lf 131954818023476) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15638257863) (lf 891817739512496148) (lf 15638257863) (lf 15638257863)) (node (lf 3195173) (lf 846751503984590856) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7305658333200028598407) (lf 3490145) (lf 8117450174931155845132) (lf 7305658333200028598407)) (node (lf 1053937981793255562) (lf 7896134284241535614992) (lf 8560172059089269456956) (lf 1053937981793255562)) (node (lf 1695823) (lf 981890277923455040) (lf 1695823) (lf 1695823)) (node (lf 111830139851395719213236274) (lf 1004418177033715754) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 18143082815497) (lf 107212584878104) (lf 8560136008302017871892) (lf 18143082815497)) (node (lf 33538661834773) (lf 8265006119719660945432) (lf 33538661834773) (lf 33538661834773)) (node (lf 5839052823) (lf 1135043453861691468) (lf 5839052823) (lf 5839052823)) (node (lf 8255332411) (lf 945863680263340100) (lf 8255332411) (lf 8255332411))) (node (node (lf 101715094462601) (lf 981891934036115520) (lf 945859281344233508) (lf 101715094462601)) (node (lf 33539064487979) (lf 1135017068938100782) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827023) (lf 1004393985764278284) (lf 1827023) (lf 1827023)) (node (lf 8658067521) (lf 6272523563778688778248) (lf 8658067521) (lf 8658067521))) (node (node (lf 1564823) (lf 1135043458626453624) (lf 945849387484594218) (lf 1564823)) (node (lf 1613893) (lf 1080981565829988404) (lf 1613893) (lf 1613893)) (node (lf 16175145191) (lf 122605479493652) (lf 16175145191) (lf 16175145191)) (node (lf 3457327) (lf 6936642381429482881036) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 1098955282677268492) (lf 1204357)) (node (lf 303139) (lf 7895990169053459496976) (lf 7453376416366379712562) (lf 303139)) (node (lf 8486466154191170060422) (lf 9298023804341949300790) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16846250155) (lf 122609103093796) (lf 16846250155) (lf 16846250155))) (node (node (lf 7379382255801213173892) (lf 3424627) (lf 1098955282677858316) (lf 7379382255801213173892)) (node (lf 11142328850567594852390) (lf 6862972505321892069400) (lf 8117477227315245695044) (lf 11142328850567594852390)) (node (lf 16175079569) (lf 9298276011418640646208) (lf 16175079569) (lf 16175079569)) (node (lf 139104933028069) (lf 1004418177570586674) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5570453523) (lf 963865988708352046) (lf 1044916484659019796) (lf 5570453523)) (node (lf 30239992635415) (lf 9150512885654113337368) (lf 30239992635415) (lf 30239992635415)) (node (lf 1549304248956272664) (lf 9298240000213807661152) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 114852675792889672658288700) (lf 1044943972181205062) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12550627467) (lf 136352864600099) (lf 1098993765584617508) (lf 12550627467)) (node (lf 35738222026805) (lf 864791188308672564) (lf 35738222026805) (lf 35738222026805)) (node (lf 1990891) (lf 990896930777956364) (lf 1990891) (lf 1990891)) (node (lf 3195139) (lf 747672307484622856) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483101701) (lf 3195211) (lf 8560054939110678544396) (lf 2483101701)) (node (lf 12282355879) (lf 1134986279256490000) (lf 7305757431078695960632) (lf 12282355879)) (node (lf 50032947060747) (lf 9298167919530025418806) (lf 50032947060747) (lf 50032947060747)) (node (lf 7584210991) (lf 860288695038050342) (lf 7584210991) (lf 7584210991))) (node (node (lf 7453250302387237781643) (lf 3441023) (lf 747678909252026388) (lf 7453250302387237781643)) (node (lf 16174817455) (lf 963853888912785432) (lf 945866979670638666) (lf 16174817455)) (node (lf 1089990970954113218) (lf 1135024767264325718) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577880279) (lf 1044957721445335096) (lf 16577880279) (lf 16577880279))) (node (node (lf 83572884127876) (lf 136347495456820) (lf 882798990016725028) (lf 83572884127876)) (node (lf 9076653869361651925142) (lf 9298275989428408090648) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8191345281055680184474) (lf 1004406080123928584) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153060609204125884) (lf 990907373118521426) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 14832279693) (lf 138551552344140) (lf 9002857875967457067046) (lf 14832279693)) (node (lf 516155) (lf 927847081589604404) (lf 516155) (lf 516155)) (node (lf 6778560549) (lf 860280997248581652) (lf 6778560549) (lf 6778560549)) (node (lf 3408145) (lf 765686710691774472) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2617319431) (lf 3408215) (lf 8560117989505461846028) (lf 2617319431)) (node (lf 127555698213000) (lf 109960827076624) (lf 8117513249515194957880) (lf 127555698213000)) (node (lf 42336231399437) (lf 9150593969139103825978) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657395039200723052) (lf 1098983323579875366) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9731956875) (lf 1080953530431176720) (lf 6936804515414115024916) (lf 9731956875)) (node (lf 102816619585683) (lf 7084387477402337886232) (lf 102816619585683) (lf 102816619585683)) (node (lf 958557) (lf 1008923970718318668) (lf 958557) (lf 958557)) (node (lf 141303956283577) (lf 1044957721713770556) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 7896026202252887867526) (lf 1080966176089964602) (lf 97863783039012) (lf 7896026202252887867526)) (node (lf 12953526455) (lf 900825490267832366) (lf 12953526455) (lf 12953526455)) (node (lf 15101305051) (lf 74774039224328) (lf 15101305051) (lf 15101305051)) (node (lf 2056415) (lf 1098999263142862940) (lf 2056415) (lf 2056415))) (node (node (lf 778255) (lf 1135026963804553306) (lf 828755797172748330) (lf 778255)) (node (lf 17248559293) (lf 117653516156980) (lf 17248559293) (lf 17248559293)) (node (lf 16577781959) (lf 1004413777510744084) (lf 16577781959) (lf 16577781959)) (node (lf 3162407) (lf 8117450172732132589576) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9739988966106397196292) (lf 3195235) (lf 8560181039900245147660) (lf 9739988966106397196292)) (node (lf 2885984269) (lf 9298086833846011674640) (lf 8560181066288524214332) (lf 2885984269)) (node (lf 13893198023) (lf 1135012667535753280) (lf 13893198023) (lf 13893198023)) (node (lf 16443662515) (lf 1044957720505810986) (lf 16443662515) (lf 16443662515))) (node (node (lf 1224996691971784712) (lf 1008889885857439768) (lf 7748515297854340235284) (lf 1224996691971784712)) (node (lf 64324987412501) (lf 109961363947544) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116066455) (lf 8265123242996786741326) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980599003) (lf 1004423676336767044) (lf 16980599003) (lf 16980599003))) (node (node (lf 6789122479188201341064) (lf 1080971125838446656) (lf 1098981670956531748) (lf 6789122479188201341064)) (node (lf 94905178124558541550665754) (lf 1080959575597350958) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17248821469) (lf 1004403881369075724) (lf 17248821469) (lf 17248821469)) (node (lf 8657969249) (lf 7231754255613330292744) (lf 8657969249) (lf 8657969249))) (node (node (lf 2214797329) (lf 6862873421732043227152) (lf 9003001993354556440618) (lf 2214797329)) (node (lf 1026930679425286276) (lf 1117012562409111604) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136905372803301) (lf 122606686879780) (lf 136905372803301) (lf 136905372803301)) (node (lf 3375413) (lf 8117234002149041668108) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 7231871351402665394188) (lf 1204359)) (node (lf 1368227) (lf 9150368766067990708240) (lf 7748542335944778924082) (lf 1368227)) (node (lf 110514274869385) (lf 1117002670965456950) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315742797) (lf 120959097602084) (lf 7315742797) (lf 7315742797))) (node (node (lf 5033287691) (lf 3187075) (lf 828743699055018004) (lf 5033287691)) (node (lf 11745452175) (lf 7600842268271616311320) (lf 8117513256112264724548) (lf 11745452175)) (node (lf 131956429406352) (lf 123158724870220) (lf 131956429406352) (lf 131956429406352)) (node (lf 136355885498596) (lf 105015306715186) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 12013707411) (lf 1116988376039227438) (lf 828753594659684388) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 8855401009271242670104) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133398212635) (lf 860264503768612872) (lf 51133398212635) (lf 51133398212635)) (node (lf 139105067245789) (lf 122608834936902) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12684845205) (lf 138551888470140) (lf 127550597431332) (lf 12684845205)) (node (lf 68723570860085) (lf 1008906378532012084) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990819) (lf 1044912086343999500) (lf 1990819) (lf 1990819)) (node (lf 3318163) (lf 846751500763168776) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630618117) (lf 3342667) (lf 6936777489418304241676) (lf 4630618117)) (node (lf 15503646887) (lf 8264961079325340647440) (lf 846777892263657528) (lf 15503646887)) (node (lf 99740291233316286277107722) (lf 864793388137316410) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194319) (lf 882796792805621798) (lf 16175194319) (lf 16175194319))) (node (node (lf 5167521805) (lf 734170311808974864) (lf 6936741465019331723284) (lf 5167521805)) (node (lf 16174817425) (lf 1116976278525083672) (lf 1044946171472969802) (lf 16174817425)) (node (lf 8929206034056095482002) (lf 1080987069293920352) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577650871) (lf 1099000916973879352) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838675991) (lf 864791194952532022) (lf 990885382684229668) (lf 5838675991)) (node (lf 35737953558581) (lf 1008901980485484590) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810525) (lf 909832137216704520) (lf 1810525) (lf 1810525)) (node (lf 1007727) (lf 1044957723190165586) (lf 1007727) (lf 1007727))) (node (node (lf 990879889287708812) (lf 1080977173353726030) (lf 909818391442309158) (lf 990879889287708812)) (node (lf 1564859) (lf 1080969471201902644) (lf 1564859) (lf 1564859)) (node (lf 134155989721284) (lf 860288693830090772) (lf 134155989721284) (lf 134155989721284)) (node (lf 3522835) (lf 6936804508817045258248) (lf 3522835) (lf 3522835)))) (node (node (node (lf 10134560903) (lf 3359067) (lf 7305757406889440149516) (lf 10134560903)) (node (lf 7181033515) (lf 1117002668415320080) (lf 9003002001051137835064) (lf 7181033515)) (node (lf 59929625468997) (lf 963880284305670208) (lf 59929625468997) (lf 59929625468997)) (node (lf 1974511) (lf 1004403883382341674) (lf 1974511) (lf 1974511))) (node (node (lf 11745222795) (lf 783709902542848024) (lf 8560117993903508357140) (lf 11745222795)) (node (lf 1089971177395601554) (lf 8855274908481676066840) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 958485) (lf 1008926169741606988) (lf 958485) (lf 958485)) (node (lf 1153058410315284664) (lf 1098983325056270396) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 31337759285257) (lf 109964250579008) (lf 945857082320945188) (lf 31337759285257)) (node (lf 16711622839) (lf 8265006131814288850990) (lf 16711622839) (lf 16711622839)) (node (lf 1826911) (lf 860268902083624972) (lf 1826911) (lf 1826911)) (node (lf 2023615) (lf 127558314983528) (lf 2023615) (lf 2023615))) (node (node (lf 1319055) (lf 1117015863829921888) (lf 7453331375972059414570) (lf 1319055)) (node (lf 565315) (lf 138546787221556) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 990896931314827284) (lf 1908841) (lf 1908841)) (node (lf 3162411) (lf 990866692060708872) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1188963496839159812) (lf 3211625) (lf 8560199054298754662412) (lf 1188963496839159812)) (node (lf 7315218445) (lf 9150548910053085855760) (lf 8560199080687033729084) (lf 7315218445)) (node (lf 13893165199) (lf 9298086860234290741312) (lf 13893165199) (lf 13893165199)) (node (lf 16846315699) (lf 1098983323848310826) (lf 16846315699) (lf 16846315699))) (node (node (lf 1187983) (lf 1080971123154092056) (lf 9002893894868871446548) (lf 1187983)) (node (lf 31339638464533) (lf 1080973871933161496) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108007568553853078) (lf 8265123247394833252438) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846250203) (lf 107764958199876) (lf 16846250203) (lf 16846250203))) (node (node (lf 828750302635278472) (lf 13422395427) (lf 1044942872669356068) (lf 828750302635278472)) (node (lf 138001394393267) (lf 8855364992568851546158) (lf 138001394393267) (lf 138001394393267)) (node (lf 876647) (lf 882810539720867852) (lf 876647) (lf 876647)) (node (lf 17249050865) (lf 8559919828922833928200) (lf 17249050865) (lf 17249050865))) (node (node (lf 6509830161) (lf 7600743184681767469072) (lf 8117396152626348228658) (lf 6509830161)) (node (lf 12027736550504854511682) (lf 1135030259721961524) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15638241481) (lf 122607492284452) (lf 15638241481) (lf 15638241481)) (node (lf 3424567) (lf 747674506507878412) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 548869) (lf 3326265) (lf 882782497342259212) (lf 548869)) (node (lf 1843361) (lf 9150269686876188377104) (lf 8117414167024857743410) (lf 1843361)) (node (lf 118211393167559) (lf 8264979114614571089974) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925227) (lf 107764957872164) (lf 1925227) (lf 1925227))) (node (node (lf 10268778629) (lf 3375473) (lf 945832894810177548) (lf 10268778629)) (node (lf 1351112876378849292) (lf 8855446040869469945872) (lf 990895279363031100) (lf 1351112876378849292)) (node (lf 16174932169) (lf 8265123235300205346880) (lf 16174932169) (lf 16174932169)) (node (lf 68727329415221) (lf 846774592856358962) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1187981) (lf 95668450787374) (lf 9002920916466635718676) (lf 1187981)) (node (lf 64325524299797) (lf 981868287690899480) (lf 64325524299797) (lf 64325524299797)) (node (lf 8120967255) (lf 9298167937122211463254) (lf 8120967255) (lf 8120967255)) (node (lf 68727732084829) (lf 909835989198389318) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 6107389979) (lf 117661167542358) (lf 1098987168514752548) (lf 6107389979)) (node (lf 138001260109979) (lf 9298122879135705120814) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990885) (lf 1004411577950584844) (lf 1990885) (lf 1990885)) (node (lf 17249018049) (lf 6567707497755597504520) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1597579) (lf 3342661) (lf 9002758782482003574796) (lf 1597579)) (node (lf 10773348927598900822020) (lf 109960826880016) (lf 8560280139982768406578) (lf 10773348927598900822020)) (node (lf 13490495625) (lf 1135007169977614390) (lf 13490495625) (lf 13490495625)) (node (lf 8389501029) (lf 127558314950692) (lf 8389501029) (lf 8389501029))) (node (node (lf 11476770955) (lf 3441021) (lf 945837291111481364) (lf 11476770955)) (node (lf 96218744414351) (lf 9150368770466037219352) (lf 9003002007648207601732) (lf 96218744414351)) (node (lf 7718264915) (lf 1008919579651211342) (lf 7718264915) (lf 7718264915)) (node (lf 8121147447) (lf 882806688410271800) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161240211) (lf 105564055535668) (lf 945847186716147748) (lf 14161240211)) (node (lf 135802102669463) (lf 9150566928849641881624) (lf 135802102669463) (lf 135802102669463)) (node (lf 138003542139091) (lf 1004384089891045384) (lf 138003542139091) (lf 138003542139091)) (node (lf 141304224522429) (lf 1044946177043005514) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10805747853) (lf 119859854393420) (lf 765703203366191142) (lf 10805747853)) (node (lf 8389107765) (lf 109963645501492) (lf 8389107765) (lf 8389107765)) (node (lf 7047258181) (lf 1098983321835044876) (lf 7047258181) (lf 7047258181)) (node (lf 3227913) (lf 990866690986508296) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10000343173) (lf 3359055) (lf 9002812825677532119052) (lf 10000343173)) (node (lf 1908903) (lf 900825488254566416) (lf 882806689282687032) (lf 1908903)) (node (lf 1053962173398212802) (lf 963880283903017018) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040911023) (lf 945860936248999974) (lf 16040911023) (lf 16040911023))) (node (node (lf 1171471) (lf 109962102702096) (lf 7231925398996240449556) (lf 1171471)) (node (lf 63225610018867) (lf 819738700165857304) (lf 1098993765584830546) (lf 63225610018867)) (node (lf 6241804357) (lf 1135043458961997944) (lf 6241804357) (lf 6241804357)) (node (lf 66528306077753) (lf 1004413780195098684) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282175639) (lf 1116992774085738550) (lf 846774590507466788) (lf 12282175639)) (node (lf 66524279136281) (lf 9150404811357684154414) (lf 66524279136281) (lf 66524279136281)) (node (lf 8389369947) (lf 1004418174752014344) (lf 8389369947) (lf 8389369947)) (node (lf 2105595) (lf 1098993765584724050) (lf 2105595) (lf 2105595))) (node (node (lf 270363) (lf 1080981571400237142) (lf 6936777505910978658346) (lf 270363)) (node (lf 11806492703664705601592) (lf 117661166649396) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6912794663) (lf 882810540257738772) (lf 6912794663) (lf 6912794663)) (node (lf 3490079) (lf 7305757404690416893960) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208417415) (lf 3408225) (lf 9002857861673805905932) (lf 11208417415)) (node (lf 129205167022219) (lf 1008885487811264528) (lf 7453367414664683094076) (lf 129205167022219)) (node (lf 12249124496039062568972) (lf 1135017070146060352) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7852679251) (lf 891806191083634730) (lf 7852679251) (lf 7852679251))) (node (node (lf 7600842263877932630150) (lf 109964250251288) (lf 7453331363877431509012) (lf 7600842263877932630150)) (node (lf 31339638579221) (lf 7600923333064909127704) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761367) (lf 1135030259721961548) (lf 1761367) (lf 1761367)) (node (lf 8389615731) (lf 1004411581708681284) (lf 8389615731) (lf 8389615731))) (node (node (lf 3825410057) (lf 963875884313002048) (lf 882808885621522468) (lf 3825410057)) (node (lf 16711622809) (lf 963880283097710638) (lf 16711622809) (lf 16711622809)) (node (lf 1843423) (lf 122604942032908) (lf 1843423) (lf 1843423)) (node (lf 8658067577) (lf 134155384815724) (lf 8658067577) (lf 8658067577))) (node (node (lf 1564827) (lf 1117024662070427760) (lf 882798992701292586) (lf 1564827)) (node (lf 1630403) (lf 1135020364117164084) (lf 1630403) (lf 1630403)) (node (lf 1621361844068098150) (lf 1044957719029415956) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3359023) (lf 6272559594774731063308) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 990868890009763852) (lf 77978150488493595035746308)) (node (lf 15100813457) (lf 7084333429808762830864) (lf 7748515314347014651954) (lf 15100813457)) (node (lf 8486466157489772093634) (lf 8265006136212335362102) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040943819) (lf 108858027065380) (lf 16040943819) (lf 16040943819))) (node (node (lf 110511187435657) (lf 3482023) (lf 9003001976861882023948) (lf 110511187435657)) (node (lf 1351139265865875468) (lf 9298275985030361579536) (lf 1098981670956924988) (lf 1351139265865875468)) (node (lf 16175079625) (lf 9298167925027583557696) (lf 16175079625) (lf 16175079625)) (node (lf 8121131061) (lf 1004411580500721714) (lf 8121131061) (lf 8121131061))) (node (node (lf 3422724115) (lf 878307492130979886) (lf 9002956945263654748180) (lf 3422724115)) (node (lf 93091568025198314593222676) (lf 1134990677303197720) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 794649) (lf 9298167939321234718810) (lf 794649) (lf 794649)) (node (lf 68726792364093) (lf 1004418178912763974) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1794203) (lf 123158725681248) (lf 990907372917112868) (lf 1794203)) (node (lf 9224227824150619963546) (lf 9150666020136072118318) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990887) (lf 945860934504169484) (lf 1990887) (lf 1990887)) (node (lf 9482761497348356702400) (lf 7748299118475156291592) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1089541) (lf 3293511) (lf 7231889365801174908940) (lf 1089541)) (node (lf 10847144912193109418018) (lf 1008885487811067920) (lf 9003056040948131495986) (lf 10847144912193109418018)) (node (lf 1663051) (lf 9298122883533751631926) (lf 1663051) (lf 1663051)) (node (lf 7584211051) (lf 134148203995172) (lf 7584211051) (lf 7584211051))) (node (node (lf 11476885643) (lf 3359103) (lf 1098959680723779604) (lf 11476885643)) (node (lf 1433745) (lf 109961363750936) (lf 909835983628353606) (lf 1433745)) (node (lf 102158438020456222074355730) (lf 1008923977697722454) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130791) (lf 990893079467360312) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182836929063844724740) (lf 123156241842228) (lf 801734195516096548) (lf 10182836929063844724740)) (node (lf 135801968320663) (lf 9298167903037351002136) (lf 135801968320663) (lf 135801968320663)) (node (lf 138003407855819) (lf 860280996443275272) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445872513900345000124) (lf 111057922941002) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14832377997) (lf 136350381572172) (lf 6936804525309719674918) (lf 14832377997)) (node (lf 16980123837) (lf 1135009369000722484) (lf 16980123837) (lf 16980123837)) (node (lf 7315693605) (lf 122605478903828) (lf 7315693605) (lf 7315693605)) (node (lf 3244301) (lf 747672312182259720) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221666949) (lf 3539279) (lf 7453313345080875483148) (lf 13221666949)) (node (lf 1908921) (lf 8265006115321614434320) (lf 8560199078488010473528) (lf 1908921)) (node (lf 8634058124478159274122) (lf 963872580610654266) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856946281) (lf 1004423674323501094) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5301739535) (lf 981891930814890000) (lf 8560090972305744085012) (lf 5301739535)) (node (lf 63225878437907) (lf 8855256894083166552088) (lf 63225878437907) (lf 63225878437907)) (node (lf 5570600981) (lf 1117005965339246668) (lf 5570600981) (lf 5570600981)) (node (lf 136905775554793) (lf 1004423675799896124) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12282159239) (lf 102265520750650) (lf 945853783786012708) (lf 12282159239)) (node (lf 66524816023577) (lf 8855274920576303972398) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725987057741) (lf 1044909887320743944) (lf 68725987057741) (lf 68725987057741)) (node (lf 2105535) (lf 120959097733212) (lf 2105535) (lf 2105535))) (node (node (lf 778267) (lf 1008926176385433690) (lf 6936804527508742930474) (lf 778267)) (node (lf 12953559225) (lf 136352864600116) (lf 12953559225) (lf 12953559225)) (node (lf 15638257831) (lf 891794096455729172) (lf 15638257831) (lf 15638257831)) (node (lf 3260709) (lf 9002857859474782650376) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1122313) (lf 3514795) (lf 8560172032700990390284) (lf 1122313)) (node (lf 1053944578863022218) (lf 8043708236831480463376) (lf 882808888305942588) (lf 1053944578863022218)) (node (lf 12322848423038629232654) (lf 1008911876090331200) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16577896691) (lf 990896932791222314) (lf 16577896691) (lf 16577896691))) (node (node (lf 10035172900632860393480) (lf 963853888912646168) (lf 846758101054357524) (lf 10035172900632860393480)) (node (lf 64325524299827) (lf 8855301930079440338968) (lf 64325524299827) (lf 64325524299827)) (node (lf 103367511432038389123694614) (lf 8043744299713359953998) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8255135803) (lf 1004418178778546244) (lf 8255135803) (lf 8255135803))) (node (node (lf 88520954912905) (lf 1008911880586788928) (lf 990895278289027108) (lf 88520954912905)) (node (lf 32439015923739) (lf 927837185985052718) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843297) (lf 860280996711710732) (lf 1843297) (lf 1843297)) (node (lf 8658034801) (lf 6567671468958578475016) (lf 8658034801) (lf 8658034801))) (node (node (lf 1826967) (lf 6420151563962208682000) (lf 9002956957358282653738) (lf 1826967)) (node (lf 11953940561512599404548) (lf 1117010363385823284) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 136904835915977) (lf 1098983322371915796) (lf 136904835915977) (lf 136904835915977)) (node (lf 3506479) (lf 7231790286609372577804) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1335429) (lf 3473729) (lf 6272640659568023879692) (lf 1335429)) (node (lf 319523) (lf 8043564121643404345360) (lf 7748524321546269409330) (lf 319523)) (node (lf 8486466157489704943750) (lf 109963377213494) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15772246187) (lf 115461539381284) (lf 15772246187) (lf 15772246187))) (node (node (lf 1138699) (lf 3252619) (lf 747678904554389524) (lf 1138699)) (node (lf 11142328850567594852366) (lf 7084333434206809341976) (lf 8560199085085080240196) (lf 11142328850567594852366)) (node (lf 131956429406408) (lf 113263120072780) (lf 131956429406408) (lf 131956429406408)) (node (lf 1135043461982863588) (lf 1004423675128807474) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 82814444134824463330082835) (lf 1008901984982138926) (lf 9003056024455457079316) (lf 82814444134824463330082835)) (node (lf 65424633258023) (lf 9298086838244058185752) (lf 65424633258023) (lf 65424633258023)) (node (lf 1794139) (lf 9298276029010826690656) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672121417788) (lf 1044957722384859206) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698111115) (lf 136352864600131) (lf 1044956066809085988) (lf 14698111115)) (node (lf 4362575931) (lf 109963377033268) (lf 4362575931) (lf 4362575931)) (node (lf 1925315) (lf 990868890211549196) (lf 1925315) (lf 1925315)) (node (lf 3219847) (lf 765686706262540296) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630585349) (lf 3244363) (lf 765688909715030028) (lf 4630585349)) (node (lf 11745419399) (lf 7084369458605781860368) (lf 7453331383668640809016) (lf 11745419399)) (node (lf 99740291233317385855918146) (lf 9150666024534118629430) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7449731119) (lf 1004403883113906214) (lf 7449731119) (lf 7449731119))) (node (node (lf 1155085) (lf 3473791) (lf 9002758786880050085908) (lf 1155085)) (node (lf 1581201) (lf 981868287690702872) (lf 9002956974950468698186) (lf 1581201)) (node (lf 981902380672499858) (lf 1008926176720978010) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577880247) (lf 105015709368376) (lf 16577880247) (lf 16577880247))) (node (node (lf 1237015) (lf 138549404860468) (lf 891806189405683748) (lf 1237015)) (node (lf 9076653869361651826838) (lf 864786790262145070) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029675162) (lf 882780300131205128) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056891) (lf 1004423677276291154) (lf 1056891) (lf 1056891))) (node (node (lf 14832607381) (lf 1008919577168183374) (lf 7453367402570055188518) (lf 14832607381)) (node (lf 516151) (lf 963875879145439284) (lf 516151) (lf 516151)) (node (lf 16443580645) (lf 1004396185324437524) (lf 16443580645) (lf 16443580645)) (node (lf 3457297) (lf 8117369107938839773192) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4764803079) (lf 3424599) (lf 828739304498331660) (lf 4764803079)) (node (lf 1400875) (lf 963880281084444688) (lf 945857084065988664) (lf 1400875)) (node (lf 59929625469003) (lf 9298167921729048674362) (lf 59929625469003) (lf 59929625469003)) (node (lf 1657395039200723048) (lf 1099000915765919782) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9731956871) (lf 1134996725959720976) (lf 7231952420594004721684) (lf 9731956871)) (node (lf 133603213631667) (lf 837753098675372056) (lf 133603213631667) (lf 133603213631667)) (node (lf 761877) (lf 1080981565829988428) (lf 761877) (lf 761877)) (node (lf 136905641238713) (lf 103361341284412) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1253401) (lf 1116994973108994106) (lf 1098976173398310948) (lf 1253401)) (node (lf 106115288719513) (lf 864786791067549742) (lf 106115288719513) (lf 106115288719513)) (node (lf 16980353243) (lf 122604674187272) (lf 16980353243) (lf 16980353243)) (node (lf 2056383) (lf 1099000919389798492) (lf 2056383) (lf 2056383))) (node (node (lf 86441664369572614215221262) (lf 1135026965952036954) (lf 9002839863767970807850) (lf 86441664369572614215221262)) (node (lf 12953526433) (lf 123151745384500) (lf 12953526433) (lf 12953526433)) (node (lf 16577781927) (lf 945860935041040404) (lf 16577781927) (lf 16577781927)) (node (lf 3211559) (lf 882780301003620360) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1188959098322862084) (lf 3228003) (lf 891789699281633292) (lf 1188959098322862084)) (node (lf 7315218469) (lf 8043744265628499492880) (lf 891816087560699964) (lf 7315218469)) (node (lf 16040714443) (lf 7896134310629814681664) (lf 16040714443) (lf 16040714443)) (node (lf 16577880275) (lf 105014769844266) (lf 16577880275) (lf 16577880275))) (node (node (lf 1224996691971768328) (lf 1008895936929988632) (lf 8117450179329202356244) (lf 1224996691971768328)) (node (lf 33538930286629) (lf 927851484602286104) (lf 33538930286629) (lf 33538930286629)) (node (lf 1108007568553951430) (lf 9298140911126400680014) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980598971) (lf 1044942878508122180) (lf 16980598971) (lf 16980598971))) (node (node (lf 720660063086346376) (lf 1116998271643877440) (lf 909834881834975268) (lf 720660063086346376)) (node (lf 94905178124558541550600218) (lf 1116988373153185838) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101304993) (lf 860290892316508172) (lf 15101304993) (lf 15101304993)) (node (lf 8657969217) (lf 7305541231908302716936) (lf 8657969217) (lf 8657969217))) (node (node (lf 4362346521) (lf 7084234350616960499728) (lf 1044928579286925354) (lf 4362346521)) (node (lf 1026930679425286276) (lf 1135026961187029044) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175145189) (lf 105014769303588) (lf 16175145189) (lf 16175145189)) (node (lf 3424565) (lf 8559955859918876213260) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335431) (lf 3178821) (lf 7453232280287582666764) (lf 1335431)) (node (lf 1400995) (lf 9297942718657935556624) (lf 8560199075189475590194) (lf 1400995)) (node (lf 15638012103) (lf 1135017069474971702) (lf 15638012103) (lf 15638012103)) (node (lf 7584194661) (lf 120952655151140) (lf 7584194661) (lf 7584194661))) (node (node (lf 5033385995) (lf 3219847) (lf 846758097832935444) (lf 5033385995)) (node (lf 16040452267) (lf 7895990173451506008088) (lf 945863681135755332) (lf 16040452267)) (node (lf 1080987069697294480) (lf 131954818023500) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 138554908754148) (lf 122607492759602) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 14161191059) (lf 1135002774548742190) (lf 846767993437601828) (lf 14161191059)) (node (lf 93696104730988573316399126) (lf 9150548914451132366872) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584825608357357961290) (lf 630578720997998600) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 139105067245757) (lf 1099000917913403462) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14832328853) (lf 113260637044812) (lf 1099005860212703268) (lf 14832328853)) (node (lf 8389107771) (lf 1080963973643681844) (lf 8389107771) (lf 8389107771)) (node (lf 8929278100447367282850) (lf 1044957718492545036) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326211) (lf 882780298319003656) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483200005) (lf 3391821) (lf 7231925394598193938444) (lf 2483200005)) (node (lf 15503515783) (lf 9150404794865009737744) (lf 9002857885863061717048) (lf 15503515783)) (node (lf 99740291233317385788735498) (lf 7600923351756606799930) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194287) (lf 1004410480183771174) (lf 16175194287) (lf 16175194287))) (node (node (lf 9887797105876965343236) (lf 89619861766160) (lf 765693307761541140) (lf 9887797105876965343236)) (node (lf 131954281660560) (lf 1134990677303001112) (lf 9003056054142271029322) (lf 131954281660560)) (node (lf 761939) (lf 1117015866312949856) (lf 761939) (lf 761939)) (node (lf 9150697582724241866934) (lf 882810542942093372) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3691175955) (lf 100066497495094) (lf 1044928579017981988) (lf 3691175955)) (node (lf 31339772813337) (lf 1116988373152989230) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510321755) (lf 909801897895477256) (lf 6510321755) (lf 6510321755)) (node (lf 1007711) (lf 115461539594322) (lf 1007711) (lf 1007711))) (node (node (lf 990895282853200020) (lf 1135020366734786638) (lf 8117513239619590307878) (lf 990895282853200020)) (node (lf 1564855) (lf 1116998268757737524) (lf 1564855) (lf 1564855)) (node (lf 1892455) (lf 828743701672427540) (lf 1892455) (lf 1892455)) (node (lf 3277077) (lf 7231952413996934955016) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208302727) (lf 3391835) (lf 7453331359479384997900) (lf 11208302727)) (node (lf 90068884532267569981440010) (lf 1135017066924834832) (lf 1044936275868319800) (lf 90068884532267569981440010)) (node (lf 51132458639373) (lf 981894682815184960) (lf 51132458639373) (lf 51132458639373)) (node (lf 17248952553) (lf 860290894329774122) (lf 17248952553) (lf 17248952553))) (node (node (lf 13892706443) (lf 89620398637080) (lf 828743702544842772) (lf 13892706443)) (node (lf 1089973376418857106) (lf 9150422813661565763608) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 7852499013) (lf 1117012562409111628) (lf 7852499013) (lf 7852499013)) (node (lf 1121531563521933496) (lf 1098981670956818492) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1677893641) (lf 105564055633984) (lf 990893079265738788) (lf 1677893641)) (node (lf 136901614297241) (lf 9150449847353957941294) (lf 136901614297241) (lf 136901614297241)) (node (lf 794719) (lf 666609717040283660) (lf 794719) (lf 794719)) (node (lf 1958111) (lf 1099005860212703327) (lf 1958111) (lf 1958111))) (node (node (lf 1564833) (lf 1117015865977405536) (lf 8117414162626811232298) (lf 1564833)) (node (lf 581699) (lf 963883575726948404) (lf 581699) (lf 581699)) (node (lf 66528037642341) (lf 990873288258060308) (lf 66528037642341) (lf 66528037642341)) (node (lf 3244331) (lf 1044909887589253128) (lf 3244331) (lf 3244331)))) (node (node (node (lf 84122371432583) (lf 3309929) (lf 909804097791148044) (lf 84122371432583)) (node (lf 4093943821) (lf 8265123208911926280208) (lf 909830486070214716) (lf 4093943821)) (node (lf 16040714383) (lf 8043744292016778559552) (lf 16040714383) (lf 16040714383)) (node (lf 16309182643) (lf 1098971775352168490) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731940489) (lf 1116982327987077144) (lf 9002902902068126203924) (lf 9731940489)) (node (lf 64325255864357) (lf 1117002668952191000) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798001593970114710) (lf 8855419057754612645974) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250171) (lf 107759388057668) (lf 16846250171) (lf 16846250171))) (node (node (lf 828750302635262088) (lf 13423108172) (lf 107759387836452) (lf 828750302635262088)) (node (lf 103916399583387) (lf 9150512897748741242926) (lf 103916399583387) (lf 103916399583387)) (node (lf 942183) (lf 882782499154460684) (lf 942183) (lf 942183)) (node (lf 17249050849) (lf 630578721870413832) (lf 17249050849) (lf 17249050849))) (node (node (lf 6510092321) (lf 7895891089861657165840) (lf 8560118010396182773810) (lf 6510092321)) (node (lf 12027664488512300269574) (lf 1117024657037197364) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136905372803273) (lf 105015708942372) (lf 136905372803273) (lf 136905372803273)) (node (lf 3473719) (lf 765688905285795852) (lf 3473719) (lf 3473719)))))))
set_option maxRecDepth 524288 in
private def p38041 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x78c0df53d9823e12ea9ebc5690ad612d29eac5d70ba61d8a9e9c20102e94f461f5811f09714f3e37b838ca6ab1df49aa53cd8f020f6a9e5c3eb09714f262e18057278f17949e2c079278721fc3d5c8630f554cce13d82852286029c80a47e7a6661f9a9e0c0cd05310e3e1de838ea77f0ef437b838ea77b06340e053bb8c2e02cc13753b98b4e17929dbc6470c86167a9dac42d08f6105a9d9c50b0a1232fa9d8c16702be3faa834d069276241b4229908ca76341a49d8845120e14ec622b9068a0f711dc2275069a0fe41ec22e9068972b3ec40af90ba95572b0c55593b1172a0d3c5d053b186860d1c5df4aab95862af4555834515594ebe3a887470dc14eb63b48714a757052427d53a9877a19c433a8390a54b116422a92a4a74f07640f18176904b218c41247c183b2078c0be465f90c61f0232dc65f0cb61d8a9d2c7290d354e8e22e845f1efd1c0e2c6858f0e054e861dd878d04220f6a9cfc7810e614e7631a83b9019a0a5a9cdc7690dd218842a487170caa4e6645188a511110f2e3b583b303fe0e941e553978c6a188c32a53958eda0f229c9c55f0eea15ca9c8c7dd0f954e3e9b7877b0ec54e361f3856d0ad6105a9c5c16702be435a3f9c89d0fe54e26311862519cd05fe0bf85b30b5e4ab20bfd17f0b5646020bdc17b03b605fa9c3c12909790c6e1db831aa70b1e94410535f87664d7a9c1c03707dd4e060548448a6ff063c0c58448a6fb20449bdc8b10fcd4de61059377829205f29bac7750abe18cc23993738cae4dc69998846a6df1bcc378859ea6db183c325536b8152112a9b4c6130896111c01286f90b3d4d9e37a85570e614d96054844ca6c7157c0ff935f0ae64d8640c886d90de21b29afc1ff07994d76025879700594d6e0a3820b06ae05f29acc6ef030e0dd29abc3bd0dfe4d5631c8762a6a715a41de87010ec50fd602783f4838b19fc09482dc8387070c0ec81c4a6a316a4113534f8b8e0164201534d841205f29a5c077113f1f343d2c89f0f494d2608380c4a68f08543e5887b044e1a3c2f246e38dee1d8a36fc6e30e921b7a9a2c77d0e554d0e997881ea683011407f80c4a67f08040bc533d8336069c0f94883912e220a99dc6bd02a60cd2419c833113a207a995c16f02d207ca1fcc59b0b0e0fe2993c67d0e020b7a98ec6bd02a613ea989c8a3114a1ed2986c7cf0f7f22143df51398d9e1b4c3b150a5809a0fd2415c3e90c2e02cc2254829814e0a6c1364797823604640f94007800e1e5c41483e5005e0fe401a80330b7642b48d081b509aa4662414c037006a45fa3eac4f50d7d00162e280050bca1e7699587d48f2f00d401890128f27170c3ce9322800f033c074930d264e4c7489c85a3006a00cc01780c50152429498990a30b864c8c414882b0f261e5c43d88350bc61894003531387ca4c4a89cd327263a00d401780c5036a06cc05380a9005e4c441f98419267644e299cc56d0c92120a89cd1392672001a99dc8350f2e20ac991918309aa461a99cd13908ae45bc99bc27b227944e689c827b22d54cd688d827b223d0fce1f283f2a64f00d4019802f263a4c9c98a90aaa64f4c7401a802f07ca03140d980a70e6a16e41fc4735a2e209ec89f47338e661d1c39a52f384424bca98ec037006a00cc850802f018a06cc05387dba2ce09ec89a4007800e000c98e47a18f421f6a987c7d9105f218c417530d819e00dc01a8031005e401c1f2930d261e4052986d30d0b4600d40188037264e401a999c8b1110d4cc644e8832a65f1e4c4144005800a00042e28230a65b20a4995c89d10f5210644788408fbb22743ee479d905e17943ce887ea6534c7c41a5327805e4c9c3c986c526514c9e01a8031006e401c1f2802f10524c8c993532990f60f942f285c3264f0fcc20c9008a64b05240f948078f42201a991c00700024c862e1840090fb1e5c43e531f8f2e20aa98ec6090875214641b889710a14c6e1f283f6a6330f941fc531388320fca986c037006a00c4017930d200e4c4c80853178ed2195a3ebc89f0fad4c562dc931387ca10941fa531187ca4c3e2dd83f890771e7441d530da00e16e4808530b913a1f523efc8970fbd4c262e285e4a60f03dc982c86b0f6f223c3db5303829a05440165301829e052c01652ff828a050c01652fd8dea063c29b52fb819a03d297cc629017a11a20e9c1d3039a1bac1bb87171827202445888a095a30ecc1e546a1823a0b7234dc6a10b0e1a6a561cad118260d341a08ac298272b44609833f15e12b461a5833d06922b4297bc21d054e09a258fc50f0a1a140458f52f5897e134c92152f3823a19d416e52f183b6078c0e052ef961a33942848cd8a5db08040a3817ca5d7062c0c7844ca5d34ba4928846124814ba622d8455248d4b9e2309266a5bf1d3c3a6819f035607ca96ec1dd03ca070296dd2dd25be4b6a972d03d200a0bcc83352dfa5be45d4172920ca5c71b2c0b38b0ca5bb4b7417d82e305ee455a4d3c3eb07ca4a0c8339271251e11844d384a513454b863a78747031a0e3296fc2e905fe451a96dd2db25bb4b74177830522894b768b282eb24054b6e8ac91fb05e648fa96cc06300ce07ca680cd010a1a140c67e4d019a1a140468052d7809a0fe296ac4c109a64422969d2d125a600c401a8fe2a5a74b447c1803b1ed14b460198039007e3daa967c1ff0791) (ReplayFast.packedGroup 6 0xe4c1d48bad282e0ab459f53978eea4e5ca085461809a0fcaa2fc0cd04b203cc9ce945da6f61ecaa2dc6ef0862148aa2cd301066d515e0698472a8ab1c0429d541f8c66507aa29c0cd28a32b44a1380f2a89f506432a544d833214e2a25c1870dde0ddaa24c1870a45511e16a8330a88b07740f58176a887051c19b54418ed6153c314943fa72e15caa1ec18f0a7150ee3198470a873176420a54378dd2148aa1acad11026205c442888d0caa1cf42a88716a867203c45554318c662f92a14c76928525042a0bc6eb116a18d412c888726f62024a0b829683a71bac38b81d3114250be9bd8296a85b066438085388cb3143c55e42b384b20aca329c6590e72194a159c2b3167d50a6433886b110a2234a14542b8eee2b42a14c7170e7a1952a13c7b910315096568828f0fca205aa11c77915a150863bc8ad126c34d842b9541f819e11c2a0ec88d0cad506e37a8538a833206c4495417839a0ddaa0ac57327f321b44485347a68e03d29fbc8470f654fb631b8298a7cb1ba429053e3a7321c5a9e0c1eb02f94e5e38b888510cd4e560678be4a70720943e25369831e2fd2983c1fd017a4c1c2b9536380b601740f953558f361f1243bc1d710ed4d460798655268f1eec4495333819e03d2990c1290cfe0b7a967c21d27c94a962d89346a0f70fa49f148bb87d241ea45cd3fd27d922de1409332916b1da49cb48b387664d8a458c56927f122be2b093f6914b116c95248a38de64d5244ec3b9278122661d99394912f0f749c1488f87be4c82437c21526a1218e1f493689053087c41443cd87660f3214bc3b9052d097e10c825e887f0f8421f486183f64bea2b9c55f0ae50ff61ef83fc88070f7c201431d876e0c72119c217046508be10b822e8463085c118422d842e08b214cc3b905310a4e1dc829288770f8421d431f876e0c7a1b9c3b506e50a561dc8294844f085411342d384360b4a168c21b05a120761d992ce87930ecc1e443c787660f1a1e2c3b307890fbe1ee83ee87ff0f7c1ff440187be1002202c3df080912be1f184ae8a47158429144718aca11c228fc5610a3d1ef640e87bc822f207408b481b903a206a406c81d1019200e40e88028fe320743f847bb903a1eea0ebc86f03ad210e4378842909b21bc426480f90de21823dcc86f0f71003e407800e8fa7203c3e947b1901e1ec23d6c80f0f591e6e431879a911b223c446484b911e212a3f6c88f0fd91f9644787e48cdb226433647f791321fda42bc89910ad221645288a290bf229442f483f914a20fa405c8a510151f8e45287e290e722c4439479f91621e7a42ec8b110b9214e4588852908f22c44234809916220223fcc8b10ff1216e442885a900b22144024837912e20da3d7c8970f5d1f1e44e87c68f2322743c84745916e1d1244ac8bb0e8921e6459874490ef22e43a24875916a1d12439c8af0e8919b644a866c8b0321dc2c047c990ea16023e3c8730b011f1643c858083af1f1c0eb47c38f8a075a3dec7c903ad1e7e3e181d6822f1ef408b400f8f3e003a3cdc79b001d1e663cc800e8f2b1e5400747918f22003aa09c04f26310dd61da837486ef0ed41bb45218ac21482277c56309dd11be2b2846e88e71594239443987c210e221ec3e1087910de1f08436a5ab136c96a5407843e501a9fac3bd27e90fde1f283f6a79b0eec9e653db8ace4f6a96bc3e525ad4eae2b593aaa7c3087c9f053cf877a4f3a9ecc3eb27b150460fe9392a6bf1de49af537f87d24dfa9c0c3e927014e1e33f9386a6cb0fa49b2532784424c9a9acc3b526b14dae1f4936aa69f0f7c9a743f9809a0fe21fac3e507e942961f290a4a5fb155c97e42ab87820aaa241c56d090509a610f826884db087c136426b843e09aa1f8c3e507e1113e1f4844e88930fa4224444787d2111a350c2210d410cce1df8332866f0efc19b4339877e0ce225ac3eb09690e461de839087170ef41c54389877a0e22120c21d048109be10f826ea5ef02ac97b42d984420b6216ec22105b912f61f584bc896f0fac25b441587ce105227fc56b09fd13f62b584fc89f715ac27d4331877e0cc219ac3bf06690b8611082e085b7088416d42df84420b7a138c21f04e1105e1f3841688270f9c209440f87ce103a208c3e70821112e1f4844a889b0fa422644bb87d612ea27bc56b09ed13e62b584f887b70eec1ed45798ace15e229dc5690a7514de2b485368a6b15a429a45398ad214e2975c3e925d550061f39400a7ff0d7c9ff53d787d64f5a9ddc21f27754c762b5931c838b08840e2533b877e4cea98ac04d2629503e0279310a81b16dc34c47fd91321ff2a05c06303e550260c681baa80f0a74055826ca80b175c2e786daa807017c035842ca80301ac2ec841681c3038406e802ca7ff0efc359814706694ff626184dd09b243d225cc3eb09714f9e0a493e6a7f7134494e53f9832e03540f953f7830e1bbc2528520a7eb1bdc1c553f38a1a140c64043f780920fda9f8c5110a1a140c58d46398c7618e42cf53ef877e051c198508188a6118484053eda1fa131495053eba2264a9c26792c2a7d31d243a8872a897319fc25c53e78ad61ae420584fc897304a425c53e58efa4d549ea859ea7c710b423a8416a7c30fa430b859ea7bf159c106877f0af10e361de838ca7bb07640f18174a7b708342bc47e1901e1f829e9d3d30402)) (q (ReplayFast.packedGroup 6 0x2ec2a97c109012954b61de83bf05b60714a5686751c8e36c42688e549ca7394c1418d68aa5310a4a94552ba63654a40278174aa5316e41fb55278ce64f62a92c6350ca9548e1d18898aa430ed43758872987730ec5d88399174d30ee1ce83a31875547e3bb945183f65142a8ec1ff03fa2922a40c67d2901546e3758716aa3308340a485792a2f1d2427e548381a6520aa8ac14902ed544e01a85b305fe544603c889f044d543e0cc87010a6d54363c286dcaa17035406b802caa131e14a805507a84e0f32a82c6bb0671540e3b585430ae554061038578a9ff07f451954fd8d56050418e4d0b8a26142468554fb8c6619529aec0a7043e4d72a7cc34702761a9c18e5389a71234543148ce2a9ef53dc92f86c9259953de36286cb24c54ece57d93b3195d53d62868afea9e7188c38d54f182a613faa77c6e9287d53b6a768cb30a262be2a76c5070a122bfa95dc18903754a5683488a5252a118495d41278a264bba091c127024607caa75c625166553a60e093bd29cf062c13754e5884e2fea9d6c6e90a8e4eb2a71c1f707461db41a483c8a9c31db4374854928d1537e1de818d03e553760c6838ea99f0964a6754db846a0aaaa4dc141293553661cb94d784b2512aa6ac1a90f2d534ea5692daa9a3013c09a54cf8586471aa66c37729962b42a11c1ff04b20e5c377818728460ddca65c80b102550c6a1883eea9934df414b547b875a51eaa63c1ff284551263779448a98b06349e754c38cea1a72a60c1e5280e0e3aa5fc6ef291552564399494a60b4c1407949358eea07f449a5497a92e03caa5ad4b503260b62a5ec055046552d60e294b505b552ee30a826ea9731ba438b54b78e820c6aa5ac67d0a6d52ce0238094a963052c1985347819a4d1c45a484b909621aaa57c2c326b152960a094a4a95b047416c54ab82a613f2a54c14909f9529e2a69428a94b158c1da86ab0586528e18d88031129528606780cd16fd074e12c81d2a87f1daca1f549f87d60fa429a548b84b24e74a458376a93b09649ce549b8d560c6aa4cc1970a71522e40587e8a853188ca14545f80aa17149aa544d90fa1f22185c7f70615060e0c18374a86317949b4c87d1041300e3ab873097ff011c9b1802c97f701241f94bf58baa10525f7c14702f12f960c7855503812f6e2c285950d392f3e13682690c2e51325dfd3f708e12eb612b838e967f16dc34e485f90be219a55ec357274128ce06780f2926b18cc067935092671884a37432d90da15ca159c32d0566124c5e742b3865a24d45fd832d056607fc15b8bbe85672f6c5ff8bfb0eea0cb41018107056615cc435888d0c4a24cc32a47bb8312062c01642b3856614f42a093688cb3189432a432d94661964196866309162f6c5f287bb03f62fba3ddc0cf05661eec05e80f30f66211c15c8bbf291a300c398945f0dee1ce45d68397288121160c781c08f77033c05e948b01e61eec422432d8cb228cc1598abd0cb22ffc1968769180615643bb8bbf040e2fd2397c67327a10cb65198659293652745198bff17b602f4312946f167e50c41e08659040e159c1599351293218b460182ad0efe2efca208397175a06349e786f7037e07cc3978763065a4bcaa4eca330cb2156460194992937033c5f28485179d52665198bff17b602f4312946f167e52341568bbea92f1edc3e1484990be2122a4ac8870ca92fd61568bf4957b07ec0fa8bbf157a524e1b093a097eb0afc5d0c78d0af119665198bfb0cb2198c5ed80bd17ea2e840fe82b3019a03cc3d987b726f621ac2b987390ed60a5c601825704b22eb4a3dc18d277d2fd6159854f0a82300c9b38bf497df0ae45df465997f61274250865901ca19245ed8bff0a96189451980bd2822219c41f8469085e120c203850117dd213e2dd869c8cb32ffc51982b3167e0afc102949318064f341b086588fe318d4066884f108e1eec3f8888728f5524e3ba81fd29221534a0854918c6a0334432886b26f61edc446947ba73a51ec079548f8e921d44398548d8eda0e94a20548b8a7a15542ac8bf5180610c497c5489908e11c2a18c0c701ca50c49a854878d6a1d8aa42c431290718dc23854818cf21d8aa3fc637052d51f610293bca8f709f432a54798bca51de43e87cca8eb185413854738dfe0e3a9b4d369038151c637a85530e6151be066863526a14fde9fb80f2a8db0334079546b8ed615ca165c25727390ace15982bb05954c962b59324a86b1db4a3442cba86a0b2aa34cad128cf1c5ca32c8851025518e4078520a8bf11c4217843117ea1bd4a1e544183f602f4a2854358566123c5e742cb94660b2c5fd5395826604c40164ba185622cfa165c39303fa0b2c5df877905662f6c5e780bd090e4e54a2842cb85720ace1658a33056624d62488bce926718d41578b3e85972f6c5ff8393126a24cca1a83af075a2efc5d6877703f6189405e942b28be514440c88111026205c59f80c7039a032c06480cf0f7220243f1888d17ca03dc146828f0caa194c324800704ae21bc39e82ab0f960dd411a879105962e82a1acbdb17fe0e4c60187690c4251045df81fb286951065ff946318050ace1c98bfb05660ebc5df81ff2842152c5ed42b398062fec5ff839317b6153c1598bbf272f07fca1042b38c42153c3ba839307522eb43759441272e1c5c0e38a33114220241598376a8c7) (q (ReplayFast.packedGroup 6 0x193e00e82408133026477b8e231eb209146a680430c9e3c9c2298897104e1f4c121822705ca3aca138c0a704e1193e6f182771ce5026604c864f11d209146a948e991d2350c1228d3c9a87378c1228d4291d310bc3ab83bd0ec20efc1e088e90b1a1864120801b04d134be3e8882507dd23a61de83c104ee09ac1228d2e8c9f02641228d288133555404c8ee31c1a3c64021864f1e0e114c1f788270fa621bc17882eb0506373476181b31b05193eaaa8de304ee399204cc64f1c0e38a404c88e91c25026601b85c300ae114c1f7881f104e208499787ad013123a601b85c300ae0f7c10d8de31bee182c474887f0f8a1794332866b1c2e35bc1f7881f104e4cbc3d684030a1601e26b7c3bf078211742308e1d1ac6149405484bb089a00742c6824091d300dc2e18057105e1eac201850500f1193e2e18057006a193c77e88e910de0bc41758dc71d7e0a0c5dfc1b31af9193e5df864f112d2efe01a85c300ae0f041dd882710421eb443e80770bc603a432682be8c9f00d46dc8de908c2114c327886f05e20bac13b8db51cbe06cc6b7464f8b86015c3e587d10f9a4cbc3d5887d111e01e403b85e303ea033c3278bbe9bd300d42e180571cee37a43e887cd0f5621f403c85110bc937a6437827505e20bac6d08de903663b626dccdb91bc63cb422a8d691b41378e1de83c11b7b185c05982709b7311842298db9014e02cc6c44db9877a0f0413448e98f961f443e6932f0f56026643e840300f2142c2f2405f8cbe55541de83bf078202642c185a10b0a161c2dc85bb0482014c00d801d00be09c46dc88e91c5a3d8c13b8e7c91d30ef41df82e1078209c44748dfb1cb209dc74e48e9877a0efc17081ed0e9e1d7410d866909fa1b649e58de311d2130c78548e98d8a0ef41e082710b8623a42f28df71b7a21ea6f1c4c31e71375e01a82f310dd36f62e183df265e1f1c447860d0c1611b42258f2c9b73354c6948d4384ee34ba691d44d0bc93086a3b85e291d3170c2f288810fa60efc1dd8035279221bc0ab816705e63a0204cc65f01321d74aaa81ed09fa0efc1e093190022005402780490482348c2c793cb098a350a093d56719aa049c58240998132197c610941307e21094aaa8db911d238cc6de815f1bae38cc2628f0a9baf38cc1de83bf09d23ce46968f449b7b375c2748dcc91d323a46dcc035006636aa474d55507e210940378db91d1a13a427388e91bc636ac2d48e9902ce090c6de4e998a064f22474c05707be0ef41df83c10776057c5728ad715362b1c47480790f4a1f34ab58e99021e1e5412c809704d239caab5d55b2ad638b470b8673279655b600a9318aad70efc1dd85a910de4f241a582c30d823a061b48e809d1b37347068e8d02be0bc455855698f96089aab3c4e725de141c2858b08aacb16342254c218cbe01bc6dc83bd077e0f04610931900220054120858f05c136e60f681df189f504c0bb4c21877e02643ae865f2aaa07b427e8c21077a313c582815f2632013c6dc82c317a9026604c865ea8f316a4a3c886eaac716ccab0c2f3044d3d1602b80790f464cbc2e1955b080613a47a2489f913e01e2aafc50b0a2629e2aaeca7d140e1424544555b8b4a1b149e455598aca034c0eb4e9393e60d144fb4e6b84d239626c7c26b1cb10266aaa81ed077a0efc3ae83c1263200440098015005e013c024804d048216342c785bf04e213f49e580991aba13146c740998eba07b427e955b2ab20f7c73580991d2609d46944e6ba7961314735555b9cca09d470655599b5609d46da4e9380ae0ef41df82e11d2637dc6fd82192aaf043c3c8815f0f4601e2749c057077a0efc17082152aae4cbc3c884030222043c27393cb1d25555e3d180bd00ed55561df83c12aa717640358240aaa317fc36c554f8b1a006c120554d82ce01e2a96c5b92825395623a882a87fb170c1fe4e538a4a4d92728c0610829392e050860d0879391e2dd8e43884e0fda720c5bb25ad2d0e5a18347152d38ee21283f09c7319cc34b4e358b720fc2719c3bd077e04a433f82e09be732441a38c109b63198415f4d69877a0f04aa44d2d8cea0b6a32fcdf32a5a38cc32f82eb1c720bc46d881b31ca5197e71a824f1ca216a432f8e3b008621bc3e8882507de136c26084d309b236c47238e4b1caa19cc9ec85251c8611540da8d688cbf38d4696865f1ca216a471a83bf077600d443787d10f9a1eac43e8e410d820da40ab954c9c8317942e18e40aa9b01e402b8e4188323902aa5c3bd07760ec2aa4c0a704d154ee36083689a5b0934696465f9c6a0eec1df865f06d20fc4a95c74f0eba16ec36c465f9ca238d40ab8367056654ac696803510de1f4432f953b1caa16ec34e931b0ce6013c7238db12a870444097553b9ca20d9c36282b2aa67170c02b8402aa570fdc2dd86c51ca938d671a95332a7638ecaa182b32a56394412a86c701263954aa3c5bb07ed54ae0f681df2a565516049817caa8754d4301952b8b7207b40ef952aaa83170c9dc553f87820eec15f553baa7654caa9ec5cd082954ee71a874f0eba54ec72a86dd0d920acaa9dce352a760acc3658e510b6e1a7433984c11c8d54ee0f681df02fa1d3c3ae953784a21b82a99ce35077e0eec55595370c0654caa9cc11f026954de1df83bb1c6a2aaca9ac74f0eba1b82a99c3bf077654c65cb8aaf0686) (ReplayFast.packedGroup 6 0x1d40f781e102ee13a4ad58f1699ff566462781ef0ad607842b484b727ae00542c3931b084e05da3d7c7af0b76313c03a81ef03c213a478b95ab02ee013c67f55ab8ad615b4ad555ad898e3cf2ad5c061083a1042ad4d40f0379569e2b4856d2b4b02cc30b844e9e57047474dc67505bd33fe20c931a989f33fc03a856b0ad2313c58384a51e7a4f5c25c95990ce63a6c6f38f6105ea2ac2627c5670ad2156c7ae87550e9a313c77d95a31e56116c6cf81b91c821cb2ad1c5690ada112422380132b43161498c4c4f989e114c79554c988e61ce42b94e75a8ca1c4a713c379076133fe7138f4d1cea379c67f82f11d364dd42658f3ca6eb15ac2b493869ceb389c73a81b31b3e0a0c7ae4e7583c207a476a8cff1cea07040258e2705d63a6c75ac11d026939d60f081e9037d33fe7a685670ad22ae429f8ab699e719d434f4c7781a651fa03ac5670ad615a403a8f4d18ee33f42a28cd498ef3d342b585690a9614fc669407580ea31dc73a4c7f8eaa1d340db940f0e5931de63b8efb011e3ad42b581b5036e367c76a8f5d08c22f5417b8e2698ef07bc0f094e502f9023e63b8de680eb01d415d808e953f034c31b94c8811f159c2b585690ada023c6788cfd19aa10c479584470892313c2c2801326323bea047ca9f0ada159c24c81ef0ad607840478cc919e631fc0bb4cf3ab323cf426184c126ea3d82047ca9f011e33cc67f874d0ad61d6c286959919b23cf436c84c126eb503c77d4cff83de07840bb4cf3953e15b42b380930931023e2b685670932023c63fc4271df6313c79584531eb9023e0f781e102ee023c7a6854118fd023e0478efb189e3cac22a81b51b3d313e2b4856d2702367c2308f5c811f15a42b68c4f282610c42c284471e5501d62b3856d093a2a7c2b3856d00ea125c04781ef03c205dc6278efb2b32336e2608f3c98ff15ac2b485670a9633f2627c56b0ad2159c3a6875b281e1b646804075953e07bc2b3856b03c215a42b6807519e233542188f2b189e125a03aca9f03de159c0f0856d092e023c03a817698ef13942678f610f5f565c79e407580ea14fc0da8f4c80eb2a7c2b3856d092e023c6a88cf30eea03a419d856b1b3e01d4664854111660d8463b40758eea15ac0f081e90c66195c448889310da206c03a85732a0614f42a08cdb18fe0ebc0e040758eea18cc32b8891109a00c40e4937508e2015c218809b00ea02fc3d3c7af0f4d33ce0f785670ad607842b4856d19e6335c67f84311e56125c24e8c4fa702111c0478d9f0b0a3d742308c4f1df52c6e58d83ccab3f1dd4a0893f90cad50763bb83c698ff15ac2b4935f0a7e31fa73ac56d0ad62c442b48b19160a567c2188d9f1eba3cac13e882b1ce92c6ea0e8816953f389c2b58567163615b4588833b153e2c7431987750cae224444987b910364d7c57483cf056e3b544ff827f29fd2a7e15c82bb05622ba44ff8a9f0ef207fc1e680cf103220443dc937b28da09d4a3f559f8ada15ac588856916324e0458284311e55567626095991b25566e2858beaab3315ac2b49594ab2f19cc9eb5595823e12da9c3c3eb270d564e18482269b0f361ca008d6cab230184208558f8efe1564a80558d8e0206641c754698eda1ba4a34543980d650e2ac5c7830dc11b8e3be86e2ab130d6c19b555fa6d2178a72cc5a71cb15576aaf955cab0f0dac137558580b208c2ac1c2751f695606ac082f305ea3e0aac0cf8706123e62abfc5cd082555f62ca826eaaeb185c2265573809a013c2dd84c52ae5371e6e382d2aae755d4ab9557b831e156aabcc55b2aef063c29d5575aaea130c88c55758506130c857557389863feaab8c5c500aa08c2ab7c37905bd10ee04d8609087555ae2e1955580ae100289bc27d226d553e2e294bcaa77170c2f2551384ee40e2a78c7d70f2951de1418fac8877116c21d544d9f520a0c7be4f4588c20fba79cc6bd29e13c9e2c2858308ea104c00d844a9e3300ec01a8f749e1739846bb81b709a63652778c6731b8714949ec425382ee094c0bc4db58b6a010c1134d5d9b6a35746e14dc78fe61f2a6e1cd7d1b8e135c0dc8ef09abb36d46e184db1ab937762298da08f3f1e7c4084dc389a6136c6ee4db59b6a3afc26d8dc29b6b36ac6da8e61850236826dacdab1b6a09cc6b48e609c3b057c03c4db584e6136c6b48db49137206c44d4dab9c0e387426d8daa9c3b358c70384d31c393c1e3b983cc9adf16146b74e1d836a387277bc01500464d22771c41f0c093b0e00d80c49d67008c00a80c49bbb06e46ee4e9d877a0efca564e8d868a0d3c5494e818452095273ec6610c0939ce02a80789cd7005400e952e9ccb041ca9f4e5f80ee4f0c2f14e598d961792719c5c30bc538b6994843a9c2719cc9e54d2f82ce544a32fcd2f044d017e32f824700bd3836604834718c937ee41787c49bef00dc41388210f5a21f403c8347277137a61de83bf0782378e135954f04d102663d58d8e80bf017c04c8dcd9b9a16a42d38e069b9b3bdc2da8e228133017c04c865e9b7354943f3889c91d3010c47482269b1f015c03c4d83807e0574a884d6f8b2a1a626a6c1572a75350e008801d026923a63e6887d2a81026604c88e89a7b015c0ae807891d30ef41e088e91bf63a7469e858d04ee363a69ec3bd077e0f04120801b04ee39aa474c3bd077e0f0416d82d90b1e)))) (q (q (ReplayFast.packedGroup 6 0xee4aac548581a65212a2dc18728b558060fd946ca84307f4a1055fd8b6a57f2af1c14f2bc556260a395889e33010c78c4be5840e2f92affc20d26ed20763bc881ca5fb15a497e55fd80860fbaafdc221043e57e61d895f7831a0e42afac5a7112d57ce292844ca9571af4a5555f18b92172c3b1484b8d4e0c6a239c573109611caaf7c18f0a6d57b60348410abd7078c0ed81bcabd3174420955e78ec21d642b5815109fa579603281f2abc708ec19b446f819e11baaf0c50f1601577e09a81bcabbb1714118527ba4f60bcc17890fea4f74324184921a9e173c2c9178309219d3c2e17982f1222d35f67858d7ca4cf520416f48f38ada036c0f948f191e223cc2cf4d059a0a1174229927a9a0b49ac22b9266963f2c7c5968b1f0a0a3412aedc2c30619576630b80b30aae1132aebc6410b3d57560669305282122ce3bc88b2aba7188c3b48654aba3033c3198472974308445d055cf816214b422655cd814e09baae5c74b0ea61caaae4c77b0db1571e2a09410ab8308141ed55a9898a137426d95c11e0956761a28343165955b625b85872ad910ce99787c7086655aa754c30905ea37f26b6cea91ada07840f4808f2b513aa67208d6d8bba3aa42f080bf1ada56742ee8ea90bc256646b685dd0bc206d426084d31e6d57166598501197d570e1ab81789adb3aa46b655c1ab2e3bba6b6cd870bba178470595991dde13a42d48d871ada0fec2b3856b0bba091469c842d006a32bc287850d27913d7633a86989c930bf41134e3f853609a26b6ce491c7e3d746b695c109a6393aae0c5dd036a3aa42f04c4f9c82313a724cf5d1ada013498c85870b764f5c72b84c31c913d762ee80bf1d533aa47ae84db09ba3c127aec4c51d52565c26d8eee9d53361cae0858727ae16ec7548c4f29ca3d72ae0ce431b0e15ac2b492d71eba55b425b4f5d9eba13146a34f5d82564b4c7ae9593898a386a7aec0572b5e16a40af8d8f27921e8c997850308053aa67548f5709a23cda754c4e309963d2269ec0331a790af62b5856d0579361eac985dd017e361c2f0856b0ada566475495c128023d7477384c7036a3c4a7aec5dd017e361c2f095991d5215b42b595c12802503c7ae84c9189e3c4aae0c5dd0bc2566475495c109863d72ae0c5dd0bc2566475480bf1b0e390471f84c7036a393aac9c4dd098a5702610cc21044d561e01f959284371fcc10d87c705a6181cac355c19eba565c75455bf9046220c31555af8b861714ae08f5d2b2e56fc75484c12b5d57062e185c50bba130c26e8f0f1d5156fe2e185c50bba565c75484c5017e39046c34f0fab321782754c56b0ada3924a008f0e9c6f15ac2b68ea9280238da6c3c56b0ada361aadec2312b774c2c3d155b5823a566e0258134aa2301542f2879d04613c5e053826c9d133c5c17282f71d113c5e75282eb1d053b6e3d688309bdb00d402a95109ac3159c2b5860b8c16566c55c460b8a0e144c55a45e19bda02fc6b095bd1b5e08543058edb1be256d403a8f170b520f843e4887d017e358408380751b5e16a478b85670ada1274362864d0bc13b6e30580751b5e16a410a8f17017e358476d85850b76372c1ee80432b76375422983ef103e209c98587c70fa609dc6db82811b8a20a46d98227014e09bc136829106f236ec163822eab7715a42b680a9089d182e304860b1baa569c6db4edb9db636bc05f8d6100ea56ec96b8dcaab7756ecadeccdb1ba956ee10a85a91e2e0f8c021845307de207c3e38665104221f49dc95b98d821a72adbc107093956d62b585690cce19a46ed93871b7535c66b895a71b1956ce16e8390a5df3cc428c8f429db7565c6ed40bfa5de3b6c05f95a71bf309f46fc5369a6d24ee2977ce2b1db702fcad38de69cf70afc12182aa9bcf0a0c13a8e7a817f379c05f92ef036e3b6c13f8e2aab631b1c17f82b2a5df0a1414180bf1bce3d360db8e049dab06dc77047b18212126215ecdf52802384205fcde71baa0af46e5803d00ea169c22a83ef1046220c41387b10136159c2b4856d0ab61c146f680bf0c123d3431542bd8a7a023c15e845b1bd90af60f781e1057a109c0bb92ee811f159c2b48ed5011d4bbe03a874d0ace15ac3ad8df10db21b1497742bd8ace15b424b8499193a37b415e8c59050a4e5a256c791095a1f1a6f3c0b703c207a46f381bc9e2f15ac2b685c50b8636cca008dd09bcf379c78b9599097e13547a455af8ad615b42e285c31c7e500477347a78f4e02faad6d5991ddd3d8628e851b10ed3d762b5856d1cae500478f4f179bce3c5a7a6c0e90c9a127278bd5991e6e130c7ab4de79bce503c78b8e211e7b0a0c7a94f1789a63c041418e0a9df70a6c1204de79bc2565c25f8dda9aa3047416f4cdb8ad215b49c047a78f4e01da047ce4103c207a4a0781ba80eb023c66d8efb00ea503c6f34075811e336c77d85bb1aa201d276ac7290ab5336e047959719b5367e02c85c708013546721815f1aa133fe083849898ff12643d7c2bb092d023e7b0808f09ba379a3ccc799106e10ea047cf612b32130c79e407580ea3bec0478f4d2b5a023c7a680751df656642708de6811f01d477d87af1b3e06d404747af9eba01d477d82851daa06dc04740758ace15a43d7855b18fe01d2627c7550e9a159c2b4855b03721cb23d7ccff1e7a1ebc7b084c91e9901d667f8f3d189e) (q (ReplayFast.packedGroup 6 0x46ee02b805523755c1e33f9706ae7f00fc7c6573d8b5e089ab9dc5ad02fd3ec67d882771f3547468e8827722b55ce657a97378a223282b9ac80929b15c86b908c72981b0d1c606572fae5e3392b99c6252e2d5cc60fb834f2e45591eb2397218a225c82b97c51116115cb6831828322e15cae83291e304ea45ca3b0c7610ebe5ca609184b6add7096463b4cb3add614442828cb2ae4f1d642e896a32dcd56760ff81f715f54ba6ace92e9069e2b32b2ec7610ebe5972b92d109099a43dab62c5b52c8153d6a7a96c515f55c8e3bb83ccae43143457653f9a7f2194ab8fc25905295c7610e8254ae371714a3c5719a83250aab8bc7770ca95c562898af4ae270f9c1f2842ca5d3567461952998ba24ba294ac54f0ae541a60f181eb016a4bfa406c60f08ee111a1bac3b50d4e0d041618895100620340e5c84b03960dd2452d069252a2294231845f25315c4602c8232ae1f1884a8d52378aaa50f2919d233247a114c91b570d819e03345bd570b8fda1ffab84d5811e1658ec85151fba1aa47ec1789158ad8f2214388540b8ec21d7cb63940b04815c06b808ae2ae0f04a425d5705ae0a5c1c528834d13ed5c1e1a4834b140d5c161598a25069e27c2202c05908093a4e0228094947f28fc749834f068e28da51fca51140e0d0c51f56c58a225b12b81c5130a162e0aaaec1572ab95c061a68bb0ad171d4c3ac968aadff164c2cc864aadfb1dcc1e456fb8d3a1caa684cd092dfa5bec59556fd8a26142c68156fb8a0e2c72b7cc5d1082d5bde22a90faadeb1884a7756f3a15a0bd48aa56f18cea0b72b77c2f321a159de567834515dd37ceb3b8df2addb16bc6c156c780ce5b1ab75caf90a062bfab74d4ab27655936b268bbcadcf174420756e5841e15e2b6cc5832db153b61a78ca8a76753b49d9569dad425a72b71c34f06962abab70c34b18395b7e3b9877719855b7662e850318c94ed69da85d108595b6e2838b66ad4f1d843a9875f0e9657c4b5396d98b0a192ab6bc76d1a2d5b562d6957ead8f1d843a9875f0e965b1ab69c60f08955b4605280a303e55b3e008801301cd0dee092837b05b15b36308826cad970b0ca4d56c9815e07cab63d3d504815b162878cbead87087c110896b2c8a252ab60c01b08255afe308826aad7b188c3128bdcad77213440c56b9803e104ab5bc08d028e0d6c9a656b58b1e165432556b386920aca967c7610ea61d7c3ac8639259e087c11096b0aa43548440856078716581c1c656b18672078c1c856af880e13dab56c21d04420ccab55c6111e2d5a9e2e48604abaf1914aeb4f3982a65a9c79c5617a4fe585c93756a9a21a130487d5609a9525824aff56a78cfe0ce2b52c149011a0d9c9a656a389f613dc0a88412ad430fac1f384f6ad3f180c37054fd845253f2b4ed30309f95a6e339869cad330d9cac55697831e06f2b4ac0e703e55a4e1d6872caceb13f4b3a84f6ad2302ac136568f998e1a3c5e8568d99da1a3c5ee4849a8b62124a42568b8a76078c27f56898d220acab43c6eb06e55a162a886910e350c2e1858814acd31d9c3459668ad07155ca1e568186f209aab3fc023003a039ab3ec153067149ee3a587590db13c2e785927b2cfa467ab1dc0572a663b6c03b5581ab0258eab3ec2f50612454ab3dd62f2b0959e62888cc2ac6b58d465e5677869e0d0c61b5675829a12eaaefc0230316577ab39c43108d14d8609d884a8f2b1e943ca481d8ef24d8440e527b9e1642aa851d27b214559c644c9465297159be2e19478acdb015cb138e32acd71e5c0aa56698aa21c6a974c4070c951c3e97490572096114c827470b8e1e1c2c92e44058b8e1012b33c153066d599600e8094acc700d401d8f7eacc30eb439855858b8e5612b2fd2bd212211549545637824a58dab2ec12309753ee67c882f11f71596e7e6815f21dd371e3348dc6ab0356047c982f11f7559661799044acaf00041f74d099a262cc42848d08acab2bd462c834f1941594eb29965513e20d044f95655868e0d345105653947e0acc19f8a06aca3593c1598b9f068e2aeab27d64f069a0d04567564f986e0cfc598564d95de0d34648518785ea4262851d18721460bd48a5518da2fe404c22a918cac97188c63a56498c4618946515639ac722cc42878d12ac8f2bc42878c8cac8b06641c85623ac4646348bf845123314e169c2807cac8706e4a80564180aa55fab1fc5c52ae258f63ce85e2ac7756047d656398a221434595563786f60b7ab1ac513198553d628794f4ab7b56f403b56338d4e04ec43b563188a6225ab17c7d9105e4d3ab16c45b08e158ae0198f9eac530dfc1375627a78601dab12c235066d562611a9588ac47588c8bd845722ed588e229845d231155fe01b96228847108c030957eac4701dcb10d385112d587e0c6838cac3b0db4916561b904a57d282fd05f08a6416ab0cd61922ee116c803561988c2114c805561788aa4192b0ac0a701894b0695692c108aa4252b09c3212c23048416e560f806e0154ab895bb00ed583610181baac1711dc9b5560980c2104aaafd55f07dd581e057826c85530aa413554318b4e50c245dc60f1175581601e8f44a9df150ca774db98c6a36e2474c5a711d1360e17e8d82a9e71da4a795417873e505aa29c1fb28a52c7e9f88b1eabab07f4aea4e49807e3922371c3bd0dc5580e2e28e58aab3) (ReplayFast.packedGroup 6 0x43c3fc53758cd2199c3fcce9726ea3cda3fac76d0c465ec4a2741cb8d1a1bac3b382c30682072c45087150fea135caed41cb8ff220240e55805831e081c2aa81beb007151c45755b5a98a06349de95b5037d4f3e1d593ceb0031ac427b41978b9a103a0c9c19703255f4e02297d2afff02b422557fd82925fee1008176aff35fb438957f7a6765c1c98e56fd8e2a5194b7e57f5afc2167c2208538afe719c433995eeafe30664380838cafdf0d9410583daafdb22b440d8ad0afd716ec1f857e989ba37920c9c1930059183626a860cafcf136426a84c31de6149477657e5a6f60b2aa33d467079113fe0f584feafc71bd429d545583325152bf0c6f90dfa167a001c5650ac2000a69dc3fd1a755f7e26e8d248c1b13746ef40a18aca1584050860d087d5f7675382431c795f6e3c197d98d621b62bebc0a92fab012c062443981520312001c82d265e20dc40f843900060fbabe9c0a900595f460099318886f15942b08609086d0ff62b2856307f93aee1278e491d755f3e02b83fea69b1b2c2f4407f80fe4d3221ec60908795f360188076a97b4cbc43d86251c6537de2e28055103e37dc98594bcaf07034cbc1481d83fe2072be5c6930d2a575abe4c3bf0d661d8aabac0b32ae95f1603597c48bd717d42f5859eaf8f005c01280c4a5b34b6412057c3af860c2417990c6a083403c1799040af8b176420954bb870252eabe1d0a105ea4522be0d48105b55a3e609968e9273304c4f6868f12715a2688890fb08a24412609c68b2d1119ee33d86770ec50dde6098376af7f19c43378762af7b1b5c9d257bb8dd2151c38857b983f65ede1d28ad086e7532c1b957b583f60e5c56853ed81a64fb2bd9c6af0d5a167abd8c73d0e25541e0fd9506af5f051c10686b327fe0d7c0bc8f2b2a19510e1af9442af5b17fcac55507aa0e03d2bd5c6b32b1117e6162831a8bdf17bc2fc57a98dea1bc43a895c90d2a59d4205936e8887110c24145f98bf24dbabd3c77b0e555e967f182f52001461e8c3912eaf471a4cae454a589e601a420a407d8d6213f203dc33d2949000603e800100f55e862c185872d4659d425d801d08255e7e2ea8762af3b034cbc3579babe21812b7dc5850b2a5bea626cc3b18995e669d381bca5fb4bf437a872f0e555e5e3c28578af2b04cc09883c101c207cc0c59394adf71bccb7d5793843a0aaabc8d3bb05555dee121977aaf1f07ecbae578d80ca1042bc5c35b25d95e260fd8ad0989b319c1ca8c4caf0f18d432a87e705315e1612c902caf0718dca4185f705315e062a384a525855de6a8380f2ad73051c0ba530d807e089c986812ea3bb19cc25a4a838b1e1812540c5932d71290e5218bb1074a2f42521c3a1074e319a51dc6332eb9285e319944e919f033ca8f48758dd629923ffc04f07e517b6309844683ab1bd40ea8a830bda293446688cf0e8e1d448ee83630db61c7cae041d58dea17b452682b90dea28b437a85ed149a075437a977f14025de41d793a083ab1bd42f68a4d15021dbcbbf8a170c6a1bdc37283551402290c1da8a3b0d4e0b0c9b087ff0ffa1fb443a81d504b20a5abbfc36104165df61d793ccaef709140ba57798a2629faa66c243067147762fd85f126dd29662fa85eb26dd17b637a8a170dee1bcc13585ed0dea1b9437b8a4314ca29645404a65872e09643bb863514ca0a5c0e481cd299929963f4937b101620441bb81c72855296639086f50dee290c1cb82590dca299452c8a6f18ee40b43f4937b0fc6202c40891dd06e60ddc8f981c708b60f1414382e51459477622b84590519296637a848714b140b663b94830bef21343f745ed8de61bdc13586f5142e290c1cb82590786233446791e3057e17b481691dc8bdb17b42fb936ea05b40b453251dda3c21bd43a891df0e3a57248f286c5150540b622b846323ba4d948164d6d9ada01d2a27c777289e0f1abbbc1cd08e1483e088810f241d5dd6abd960caee711dc41557718eea1dac64956058b5a5812ba6c5b52e994d861a393609e731af479c54578c6e515a154c61105515a0e01a886eaccf1bd4b41560b8d7a599aae2c60f2c1553161d694c49ec315847b044ad87c612b29dad713276944d689a95c4abd311ecaf4572bae5633a2bb7c28322615cae671851316155c9ebb0972aa26b1434b93502fa05e0a0c13e9134a05f40bc13b9006aedb271c25289d0aec35db4bb0574ba33a5d2c848576d850a09ec1408ffeaec35d84802827720595d8614197608b93172432553fd880e52aa45cc8b927fa136c260910e8cbf16d4021865eaecf5d9cbb1576b802e4c62bb4c501163950563ba94150ca95d6ebad9722aecf44c413e9002aecb09fc81b5763a2c6415c13a91d4aec309f414291329edb3db413e82831f2d5d7e2e8847b0c955d76a15975ba8325c5abacc4c509ae4b0a884c4dd09aa130c8845757a31e42a4268919aaeab13048ca57538b62467a891c05500ae448aba8c15f2ab55d3e2d492ccae9b16b42d3919cae8316a42d785b525515c9e2818caeae2b32bc2828afaabcf5c546504529881e57a4b9397410a52579a7b6cf6d04ee3daa564c34515915d2e13a91f6ab073dfcac18faaa69700d49a58226890312049b65749a2fe479c139926eae8f4bfc0be5385912e00dc9c25745ae864ab4261929eae87130426c92c6ae8357a4b93801d0975))) (q (ReplayFast.packedGroup 6 0x50ec218896d30c31554a4f585f8ed2563c4bd585db0a21272b89c6032e25616e1f383eb30b3052427c5857841a5e5ac2ac6b12d4161463249850b0a751544b6585187ce0fa40728482b09f078c0ed81beb09b4cdc8efd28723be09dc8b75337b09a4cdc8cc584d84e60a048f9549f831e527ac25d4ff28ba31dac24c107004e006406258478f12540299cc0e526716116158826cb08717fcbed5841a8c21ffc0de4bef86be2fbac1fc6212829586610094dea31b58648c6569784025a5a1b9c6eb06e560f6877917306124a3ac1dd83b060a5f5ac1dd83b215e0bbc84d583b85da0c1c8ab58399796144c557435786ae4fbac1bd32b037960d61cc951a9e5b118422a8f2caf8717543588e509c875f0c721447383f2034c31b8472ad2b5b44b4a58338ce61a7ac18c77b0dc1608e094931cb03b6074c118343067e2ef2c17c50f1a0560b60a6952eb05719cc25d5829815602b430c574d8eb21d2c3705741ae825d348bf85a322f9609e34986950b3d3cde3c38f36b04b2bcc1ce8ad4b0472aec19e8aeeb0430804bca8178b03f607c87184d921e1607e26d84dd24e160765cf8acf06923042c0dd0fd09aa43dac0cc4db09b24462c0bc26d04d2605630a838cb02717543588416a1f343e426e92aab02342ac1769152b01f1434637580b8b4e1714aaf567d82a6105aab9d321267555961f9957307e155360a4952f8d6213eaa64c0cf299152f635e967ca6d34da4afa4e439c8646029b6c5252e0d489e0b38d8ea44b0154aa6522388ee4db22ecc5d904864cec12052218036004ca97521fa78617927dbcfb708c2452a90cc4752f89485e059861704d9485633d84baa29f02b423c8448a29b3b6c6c7514b85064522865c58f0b0e1812864c52b0bd93ede7db87ff21913ede22d92191f6e43268a6828321353ede213842521920fec22d8463281e013c865922b1f6e489c2619223023e4c642c39214a197503c21294130b42161c6e1921f084e43248a784c31f7652f404f50c9a29a116c86484190506452a864d0cb1e4e1ffc86450cb8ffe432a793cf2708ea4c6c00880132aca104a8a6c45b08c6485c00a802326321614910828322a257cc8a65221898a453a90fc28322a548762dd869ea4330a0c8a652158b464f2c2739215300e486290ac5a32429485e90b980b08b6118c26e84c5229e4f2c2739225300e453491085af2fd6109420c921f242b487490a5225a4564544bf585af084a10649139219a4324876a5e9532a29f0a0c8a7409981321f4290bd80b08b6118c2ca858726320fc400984dd098a106490e8425089a485c91385252449487690e86732441485e2ca844b089a11b490b86730a4a48aa90bc5a3242e52f4ab5580ba9ca602ac06c7290d3d602e1418f98b01319ccc03c52509755fbe179830506124312bebd7d705e20c0c90657d7a1e20bac8695545841a051c1ad9544a8871acca2157b1a84e03c2bc9c3432eb55d4e3c397eeae1f16142ca869ead93024c04889f09c7716e471d56a99c8206ea5d7cbaf072e2f02b46c5950975521e2b59486acd7153ca1f55dba9020b82ac8c1530d7a08d419c556989ea105a0e4d4c5071a1bec34f40f79be62cc2078c0f1039203da3dec3b702761ef2a78c4d709ba466a42fc1df03da05da291c57310be148a9fcc7692e1d4dd62c1858f0d3d4dc61d39428a05f4fe4a0841cb873a072a7abd37129090cb63ba832c9ea7063cb338557037e5f5c0e04f3d84d202acb644f3786b23c9635986e09e27437c26792469dfb304cb464ef592c2257c01648ed91da23ac0164ecf9d9e5acc5864ecf86960d3c5584ebf95ca302c19f8bb29d6317c42fd859e9afb35f46b14e97acd607ca738d01304e640da727c2852005314e1d2839718a5390ebe1921305e243f2710c5a72ea5381e26084d92111378631286291a31366610f97929a9718043c1835d0dc1346e3dd81ba977f024c0bd4b11a05e479c8bf827520e11fe6a7882308abb15743fc8d5c8abb15743fc8bbf1d7d1fe670382831df9157670382811df9106e3cb8047026a067c99542d3ad52136c262929e843707dc0fd8a0282b302a49a0409d813a3882088c5670ada56da04fc4e92a650276169841b1e4a2c446a587f91dea16d402183dd0436085468d855d016e3d4c140963108a63b3c40f88270f5a366403c96d503ea06cc6f0811102b21e4404f809d292d366602a8d6d048e393a20dd5a708352c462b68b111e2615ac21095909623106c10d8b111ada016403a95af0ff23bd42da8d992bfa197c40f8821261621f411985e5068209347584d99ab4e3c9422a8d991c7f029c9a04b118856159c2b68f3d1b320404330849e8ff30b4c10d95971e6e16ec0f7856b03c215a466d804d1e4a4c6c721940f0832352c6f081771e26057c3fc84e9163210c458247f99a96565c79b812b03de15ac0f0856d02be13a40bb8b108437086c20dc7f91ce1086e10d82d39e7a366210dcf572f620c2408895db2b4e3c941f093750b66029cc0398091d2e55a43f9821b05a616fc20d836b1c7e393aab4c309007e16ccab45809814e0c2401f95a71e4a0f849ba85b3042a0de413782690c0e163414d8e4f08361f1cab4441b8ad615b4ad785c700ea3c4c20d840eb00f3d5cbd884e51de95ec6aed8de11ea60a0c0d98d98abb73b3c1408f528ff309dc7a941118222) (q (ReplayFast.packedGroup 6 0xd94ba989db12160b0c11082b91236278c48f915493c7246c4f182fd123e27b252cc275208d247e311919b123d27b6110821f21a2472c13a81b32089278e110821f13c647124f3c9db1216088410f891d06c2241c1618341238a45144f1c2772401277e11090c305e642724edc221043e16224d3c199134d275e2c5859d0d3d274e32182aa8e6f1cdc26084c521ad1cde86c84db24851c6e3b995068e331c6c39b871893a3006452c865a939f0ea4ac6457f875e4e7a168c2330afe0b424e5c38d0712272630a8f16938f06342c4838f0cfa1d1c16e83552b8127160ff89c18c66268a2bec57d2b7d26f62e285a90bc926e635785da936b2f2c4598bb08bd7006437d86ff0bd526c626c84c3253926ae26a84d3097e4a824d3c221043e1c041c849a38eee2c6a4cec1fd28dd26662a588b293271e0caa8498f9f623f024c5c6351eae5c5a4aec63512b9261e7b6958292eb1e1c3c182be92e31e14b4f495d84520a624a9c6b3066d24e61d495c09233082c3c083ab07b5241601b895c92030eac15f48fd817a53fa47dd2c121024a6c22d907286ef071c1bb48f19a0a49fc9378451250d1e563ca80788cb307dcb91459ba65a54ea2cbc0cf1231164684c90b905e643022c4c3a91309147e8e482f323e90fae1e790f087cf0f3cb9343e5909a203c2189777286d009eb63886680330064013985b30aa240200cc3e707d6009c27c81db00325a843a4857930b6615447d851113bd00ae96a90f7098a4a72013c02b004e196400c95090a02147c4c7402b804e00ac2808019293e166c2c483eb0d3a140c4ef89d327be27b449c97808057009c00c859b0b120f941f58905138a261c9ef848f13961a5c01540278032166c2c485970b2223f401388f1138a54244a94495897e43d2013c0270032542424a432d865a224200cd8490031254e28889c8925708040dd81e302f124062878900920b14344e448fd8ade166c2c485970b22125428788f091cf036c241402186ce2efa00cc0190041234e3bb865687d318d49cd40278a0649ca010c8d330aa008401389b08043234c01083e707d613e40f183e92d421d4429d985b30aa24aa010c8e711a6616cc2a859b0b120f941f5958f004223f448286210d2e5d12010d8550b3616241f283eb0a221a5c4f6802113cd239e46983e707d613e40f183e92d421d4429d985b30aa239c495c55b301a23ec480c50d1201239e247985511ce14444cc48e7b0b6239a469c8d3138a24ac24789869257563c4e589a307ca0fac84389c6923310c4a1d48d38b3616242cb85910a1e143447889c90cb3261c28fc0932e2500ae4e389a300431884ba2401980325884010802b0a0226aa24ac5010a0a23ea015d621003200841f483eb0056125428085050a06156c4ef89e311f65154ba989530732196224ac50307d2588400c80212cce0f941f585010a0a263c4ef89cf11f61294ba986590a3e276c24a843113721224469891908b6114c835491983f60fa4b3389cf086226e4c288919019a18d43bb80bd26a112561f283e907d6125228fc3e507d20fac24389b908621256949907908c24ad2010d58f07ca0fa41f5802130c2275c4da899d094a12144e08431252641e4230905c8043140c2828495004226c4ba986590a3e61844ba892b0746269a28fc691125512562cd8589092a1a5cc25929118264ada24ac5050a7a0f941f483eb30c226f44c586e91326125424584a511ce25c483c851f25265d4c42e846109b21964450876d0e21264e4de83e507d6421c4c949bdb0c20f941f5848f090a49944de89d1210f18844ba9744937b0f941f58431137a1294310908708aa4a7a932c3e507d20fac82e86212eda41e42309292a0bb0f9c1f483eb256a13a4957402b8056417422a9264a56f0f941f483eb256e1154950529187ca0f9c26084c309d24a42c25c3e507d6381e703906b098641ca939c505120149961f283e707d649a4830c4e924c941761f383eb20ba13a4830402b87ce0fa41f5927309d249e200cd62107ce0facc2d84f903b6078c0158019026a06ea013d85b0a2200860158021004e0064476580db0aa1444287958f13bd5fbe8b291d704ea4162bf1c6e90eda1c52b88c6c90e1d58861f283eb2c4258c60db88b8ac43166c2c4980c9bef07a43b14d4b8d660cca4c2c18d071112be2b18561095d25ee007883d087d25d62cd85890d3d25c64c28499086261844c5496d8f7258024b4cdf72be925963598d4a92c316b4b18495dac4201e24a6c7510e8e1b72487c5c72e2123163a8872c909302f40784659918a00ac0108027003225742448ef50cb225b44b0897b12ea078cbf1897107ce0fac28089688cb35f8c4b2897112c225ec32c890f0a8210c4424894d28f6095c81657e3afde231632c82bf0042006401580271dea2314c32497587d20facbf148c592ea25c446281fd0cb2243c1f483eb017a51b4c2587b304b2211c4a6948530a561760fe80f292c361743148960b0cb2594243895cb0c707f4982d3050ae5074e1cf81d2b0bf18d4a0a585d8e0a166c2c483e507d61a7cba257ef8922257232cc2af0cb15f5ebf797d6aefb07f4a0a519b840a5df232cc2ad0cb145468cd915105d2457a820d041211d25d6247895c8cb30ac432c496989f225a232cd85d12c261444b289750c662314c2f986311221962c31c0cf109a) (ReplayFast.packedGroup 6 0x64bd452b780325eca95ac0192f294abe00c9458a54b0064be5529f80325d1a834c01920d14a7600c95d6a537006496752918032542a93fc019272949ce00c935ca4cb00649db4bff80322ffa31cc0190c71490e00c938ea3eb00649b751c980324c028dbc01925fd446e00c9302805b0064016459f8032167a86cd4650e31421e2a486330c421da437483e511561c42840c60b056541febd29014a0f300a400b8134a0d7116c23091b69293088410e894912794176348854d0e29405e13e912c9f6f09dc14190169f633ff413e911a9edb469c13a90249eaf087cbb34f53807a403a793c5ff1c431ac4ac54df783ce37da499c769126526c626a89b091a71db4c1a45f98c6a234a2ecc393307501ae03585d8827f04fc2fc4d99abf6073a682c5d52ad12c6e2da8e20947716a4724407f828a01fa10dc1ff043527b635697a293d71de4bb849e7814e52ea4abc4191e4d038600c8291027a0382294c5d10a5124b602192a492471374bac49218ba6502a34cc6012d31073e10f81cf0d31242e0c394be91c31894bae48dfa4223edc81f41cf91be04f40e78259020e087cbb0890a8ab312ec89d41cf8ab2237c110821f039e4fd44a78625020e242c13982792025156646f8221043e073c9fa88e1056e1562470c2bb11bf23841cb88df11c20e6c49348e18442087c0e793f511be248c4a548df8572088410f81cf27ea04f449f919b11be23044aa80cd0c6a0d8c1b0895711c21dbc0fa894f120f02f4312935091bf0e6c0e7893f040a3d4c8cd813d077222fc498892d019a18d42b081870dde0d8c1b083550566237c483892092470e84491499d8eea26724f2c77f28e127564bb85891279256617590b092934fbc47149458c6a5d7249fc13d12770a4415f490b843e5d948a041cf839e087c34cd727020e5f1a1bbc6eb0eda60d41bb9434839f1a640e78221043e0e944c2890a8d3304f40e7821f12f224ec4ac839704b224fc4a48589226608848e3859d0b161a6449b82f323c924fe09e81cf043e25e449d8959072e096411089e7238d24ee110821f1309240e37286e90dd65b0a3f5c81126f620641dc80cd03f6227418c81d68b13088410e835d1a950e2e8d1911f04ee46ca0e7c2b7027a088410f89030fd6073c15c89450b1224ec311839f04b2478a0e7c1cf05721fac49f838b126124fe0e7859d0442162c96d89db0d310e2e09e8221043e57043a3838b1007505c49141cf8fd604f41dc836106c6275431a876913ca22fc15988df019a1a9c0fa893f13d6248c37589ed039e1d1444a87ed10064e741b7936093db04f431a80cd03ea27aca45892293d704f41dc8221043e269c1c5838913da24b249fc221043e24fa4f2c221043e279449fc589127d27963f583630b16167434c89d50442087c2c489e50d1a188c94749e5827a088410f94cf12ad27564ea82b912612756110821f057227940e5858912a91fae48188d7129227541b087eb057227a24eac9e30b3a08842c5869925b624da481c221043a0d5419983310e92076c1ed47eb920607d44f189eb027a03344ea87eb12b127563b7813d0c6a0ee4110821f134e0e2c1c489d513db1b940c085612c651fae48189e313d604f412c939d0fd61ff49b089e7858624da4f1c36313b71e1cae04845840a21124d7d7c71221268620b842c86af082c9e6413d86ae0abc09e495f817a257a49fc93f12460e7c49b493f874e0e6c4ac48ed829201f243bd0ad05ce45521b8c5dd04a904f61ab88ed027a0ac424e431586e20c5418b8876923b15342b9491b8eda5ee248bc6332eb524562a693969227088410f95f69223087c4c3490d83f65c8a485c979073e252a2acc973072e255209ec357027a0ac42ac490992121664012844b0b3a00a42c58017263212ec34f96311149242691b8555119f1d1ca8048bd83f628ea2acc2af0b3223b4012844b2f8e563c47688bd055a156245ec8ed043e189415688bd017a41fc81b901304e624244df88cf12f1242605e88ed0ed2242c4848962921752340fd80c72eba18b46cc49098c66033c21888cf26a225ac0fa92370aaa242447148bd9196230c46b8633074a4e6cbae88cd03ee48dc2aa88bd12131d1c9ed455991aa26ec4b989e9019e523209ec357055e0d5c09e82b111da126a09ec35711da267c2c58017027a15542ac89a513664c6415889ad0c661da410f97c70c46574c588888909b22214bdd413d827a123c4d648ed81ca19246cc413d919200942cc844b133e159431980cf121604f44848d98827b088410e94bd134200a400f8025043e005c0f281eb06721a8c3a487510d664f6c91b8391135e23b44d2894f0ede04f40fa83b50dde061c43b490b933e18cc2b282071192088410e821f127e242415581e50af2563ca848ba10eca1d1c4d989af12be0e4435381fb068a0f34a90894e92131d2ca80490783ea1dbcb19435786ae242415f8907122e1244488490786ae2434489890712152426489890706ae243448489171217152c9cb4909891e2442483c357121a0e8448348db8c0609521abc91b0f0e0d8cae0891512120d5c46d890b067e241a485c2b906c6245448489db1216088448382c313c6451248dc91d06ae144446d491586aa0d5c46d8221043a52f448a8d4b0a1624721abc221043a246c1ab89089237246c483491f8ed2188c389491b93ce))))) (q (q (q (ReplayFast.packedGroup 6 0x2304a6c88cd03aa155c39545e9a0064164179903a81eb17a418c81cf044224fc1e7891d2406459449d82f10b1203d248ec5e9044224742c489df05ea0c248a2493b843e5fba48ec5e90ab315647ab49098612430a14cc2991351232e3b486212a49231e443937b29391fae4a3833d12ed1f5e35886dc8bd35f1c110821f0bd20bfc17490010d4744bc13e91548bd30c642f486a304ea1e6e13e91a08d470c64110904706320b9c17290af0b1240522f4c221043e4734172914285930b24aa782c5058e4d52164c7d90fae1e6c16487c88b3321f4aa78311112916260d981ce8ab30c642ac81cf044209d41798309207606cc4ef45598442087c8e2913105e6475a18cc59d0b161a7418c82b9003e073c1c9813d0b12122c24388c70ab225bc4a189a903f60cf405e83c5284e51b22acc95b027a073c1c9877928a602f44bf451da6f21ac4a9b43198b3a162c34f81cf027a0a441d782be853304f431a81cf07262784310978f121225ba09bc3cf057d03d611081cf215e434c17283cf21c100a636b8b3e803f073c1c9813d003e18d42cc87eb019a03d4014978f2a3e531c408937b04fa4e7207ac1fd0eea1fc2014c01f123a1fac465941f2ba203d428b85990fd607f400f87750abe04f42ce8029043e52442b9851b0a3a146414c8137050609f42ac413787f604f431a83b9044208746dc8655292a224435184eb2ab204dc18c833909fa250214cc1fd027a03343ba855f0c6a0ee4a7f94970f6613b49bd887305320c642f440f58fd6007c48e88cb283e166409e80cd0eea18d407a87ef11224e7414c95250cae17142d1893b1c9620d443e850d0bc924ee22b845b2ba9232e46581ce81eb04f40e780f5119726fc1d7896281eb07f406687b901e603d43ba886d0ae6507cae8809b08b2140406686351196221c9bd939d0532392c994934e919718d4a928657087a4ca4a9947eb923a073c46b87eb075e230a3f5c91d1196166409e801f039e0e4ca63881126f631dc3f582591181247600f8599039e0e4c49d8915123a230a49dc59903fa007c09e86230c6a1534a0a4901827a18d40e78393126e249c49486212f1d1666480893b003e1664484c1cf027a27841d495208b3324ec00f8025039e16641d4844b2f8e242409e89b3282e253a49dc1cf075e240609e8901003d24760e7813d07525502480c64d127522562f28d4d00f11fae32681cf027a0a4448088d6803f007c15c8954803f007c0e78393027a1fac46588d11186531c9cb8819109a520c21788950a9a235a44ac1cf027a0eb4b3388c1284623323f5c1cf027a1fac48e889513c226dc1d6895104b240b463b842f0fd2599c40594d91399225609e80cd039e0e4c3bc88952882267a44ac13d039e0e4c3bc9453298e20643dc8861006220449bd884d272e18dca41945718ee4fb422c88950a3625ca44ac1cf0726531c40d87790abe04f41dc889509d64d3c41688370a7e392a48ec1cf072604f44b18979075a252c12c902d18ee10bc3f496671016535c4b547eb8fd624744c48967127924760e78393027a25bc4db876d28a65e2440c88110f7221349bd886128ae4fb4018821d0442250ca5e89c3121e16243ec89dd0f56244e2858d8e8fd7073c1c9813d077224744b789b70eda159431b94532f1220644088813109a4dec442948318ee260c4a88913134e1b944e6827d10e652e428e87ea9307096409e491d839e0e4c48a891c92e7520ca2b8c7727da392c41e88350f5a4c7c6c78509269d24760fe81cf072604f44b1891d1296269c4b5950329de2194435937b0f6e31dc13e94fe923b1dac0fe891d027a21949bd96ea92cf088410e94bd0b12259c283897692ab007c09e89bb13b2073c1c9898313d21dac4d689730752255449886eb04b231dc3f4888520b926b64ec89bb130627a44c4c1cf072624524c1c1cf072604f41d783ad12e62554a638259153d007e00f81cf072600942cc821f08965f1c4c183af13ae26241f38ef5057226b277ac5dd231a23ec38786df2b6126262c5976a93075f1c2cc8025089604f4148858b002e0afc247931b12fe073c1c988a50aaa231c4ad898928e2260a00fc13d0522162c0128599043e005c22597c7206e0afcac7848f0cc24c6cba58b11003e114c230907c803f073c1c9813d0052007c01280171dea267c46489b312361db4408945326f609f463b5037af8e073c1d483af0572235409e821f135a25544f48629017a096481b5541a82e2302a90d41712a1542e8db8176a99f16dc34f54bf978e14045e5549f80d25792a45c54f272552263dd81bca8e3033c0fd80bd288210c4079873929121ecaa2cc44d0c261cc2a1bc20127ba06ea470c63311c1471e8e3914704ee482aa05d17505ea451a071c0e300594fd610081e303764f7e06080c3236d4f6e3b68629074a59c29e6c5b70ce61b5c34e53b789ee52ac35a82dc913f010c44f8db49bf7077402d9376880337ec200539f80da00b21f2c5490c660f929cac7690c4252e29c7c54f307d4dbe02795388bd358bc48745e7806e54cc02b8831265e1eb443d80790a2255022bdc5e90af6179a70ec0331c394d762e8979ea61f4c3cac25351848e0aaa00cc01930414c0e00c98269d630064758530180325f4a97fc0192fe94b3e00c97e0832700640c94d1b8032346a3ddc0190f7517be00c85eea583) (ReplayFast.packedGroup 6 0x3af44af8ea5060a38024afc2bd1286257c75e4963804609ba4afc07b013a380418481b71b81250e15e894b1d0607bc3ad867512be35b4114833725e60b6c4a18e0106f2397413b8eb892bf0af44a58e8312be16dc33a807b013a1a7c394894292bf0af44adc07b013a06d475c8e01050635d24a5c2bd12960bb41758e01049e252603d809d0bc202fc4a4494b92960bc409582c10926565cac9494b85820af403d809d129625446e085e12f7a124a4aac41f032d254603d81b70139252e4a5894f9b8a01ec04e80bf036a35ea4a5c2bd049e3a924a3c9f3067a27da15ec2bd1296254215ec33b0eb607bc15e8337129e091c6b642bd929e35b42db807b013a565c19d81ef0ad607842b68947128605e439489552802092c15e8ddb1b5e374469382e509d2059c4ad8dba857b253c6b6894712aa092c03d809d0676250c39481e103de05e42db95970ad60bf41738e1b057a37f449d84e912b73d743018af892ab36cc17e8df4929f0cec03d809d129e250c4a8872912aa0bf417285e11b7616dc67949558676253c4a1807b013a25443948daf05ce37f433a874d0eb61a6ca6786e092a3254471883011b5d254617e82ff1be1253e19d875b03de08a419b8947129701ec04e894b1c620bec7a6494b80f6027417f82f71da925260da8d66928f0cec03d809d25e606dc7448dfd05c638124a1c943128e370417b8dc4928f0bf41818ea4928738046d782f91c0925062b5856d0b9a105a49fc33f181d065e2b5856d032d24f66e882f11d1d235e274934e8ad315a42b58493270e235c6ed493b82be0584699493782be4f22494c0bf1b251e7e54583af149d1d5601f94788aff1b7458f45198766033c48d81fb0f3d10ce2a68a8480f724a42b3843317ae15a42b5857f270e159c219892919ba01ec2b6893b27024bbc49b8277050224f428c8ec70eaa39a249ec5690ad64e1c7658e6d0eab0de405382b104d115fe29e87550e9a24f4395857e927b15a42b591dd0ace15a4219892919ba24f449dc93b127e569c6f38df91c5524fe9778283126d24f62b38569086624a466e856d27024bbc49b8281127a14647658e9503660bc46ed493d9d8e3a440d982f11ba924ee6d28d671b2609dc28c8d70926f385428c8e1a92633b3c6398ae5069a2eca497cc6d0a8631d203dc07b0aff10cc2b38569022307a44808cdc80f70444219857f00f624a6219856b0ad214fc2808cd291ff14042878b0480f7159c6718c6f00f6159c584856b0a0a335203dc7770ace15b466686330ad233742b58cd50eb656645eb84a507423b2c1d68c510dde01ec5328c232b122dca2bfc567086623fc2b48cdd0afe24062a38ce691ff10cc2b481e90aff14f43aa857e83d3153429f8ce0822314f40f481e1022206f246bcf490612386a249c4931be236bc1798dba89273aa475082f11c6110ce46b84330ace15b4adb88fe8867159c2b4856d0c9a124c22384330cc201d447f8f31020e24042d184990832109c7848d4100ae01d4ad785e310f621fc99787ab013e38747878f20924f015402b8d86886710cc2b685690926111c2b38cff11fd10ce22b84511e02106478e84271aae198432680751c5656bc2d484330bc6199443d932f013e4f5c7a1443387c208542d485e3086621ea48ec0111d85240e2d285a91c611d7e5b4854f16d9124e3af875511ae186447f849312023cc42288f009203117422b8eea892701342c290a50926585247fc8ff1b4a116479848ff88c6115c6c648d78ad215b49c095a311ae3c042318d8091af117422f8da491ab153c45948d1819e51fa466c54127252326b7983092ddd230e7fc83092025230684a827523f122fe28687ef8a1e2a9a3f5d4c3023a4bcca2181348633166ca9941d5a76e053427c41998b6e1b5c7ae40f583321c04ac6838d242e0714a2a401f81ea22fc0ea80f5003e073c49b8319075e249a18cc3190eee1de4498848b125d0c6609e80cd039e0e4ca2089288593096406687ef10320a5c39c97b485331b941c841d5803e0b24243848503aa1c1407a813d063218d414c81fd271e24a2164c01f03aa0b2424582b912fe073c1c987eb12de240c401c62903fa59aa3f5c1cf072604f43b694530426235a164c2c9063303d449842c98e0a03d409e8803039e0ea448041d5839e0e4c09e88c903aa235431a939b119a269caa041d59192007c0e78393091623442a793970572230a07ac0f50632088410e81d506760ae416488c10fd625241a588ff27de251a3f5c31106821faa460c33b0ab3180436f42c9869a0cfc1a489d48427153c9cb41d581ea23040ea801f0632162c10f80172f8e1564126824f135e121c98d974116220f7401b891d027a088412d825d1276084c13b965884270884109821d1ffa400480880550b8a0b2249dd01504ee42522acc3190ab2416248ec221043e40a481c82f31ffd23063c588c083ab03d415c81d501ea0c6400f81cf072604f424588d703fa247449d872b075a1bd44af83c5017a20444a79735134924ee0e783b1134e073c1c9895f017a4e5c4d985431349247624588d7039e0e4c29e881d12bd235e05e89a883ab03d415c81d511831d1c3be8d9883ab230c07a801f03aa07fc46041d59186007c07a8319039e0e4c1e28819102221b440481d511ae0ec44d388cd2a06230624588d083ab04f414881cf075a)) (q (ReplayFast.packedGroup 6 0x2e6e5db8ab506862e6a6a0c6b12d4534e604782b29a6b02c405687b09a67543cad248c391864252698c79705b934866908d3120ee09d48f44d3184ee0a0c8184d2ba59e14e2693c3bd0bd60922690d009226e461267fd13d201e09f48cc4bf58dba1ab416e4a8589ea2fd20b7c16902de2a140cd860a99c30efc0a381f299b718d4b8f4cd381be035424f4c4f84061d6a5ffd7d72816427a582d4b928664f9254fc37926412a1600f893b24fd2a0e3bf85530af127a65fd87ff02ed278612480292bd1277e106814902f1277607082aa93b30a6c90b49d588ea50024e8c06700c607ca4e6c5a52611270e0118134937f066c0f9414d89f64eac0a6813493773b741798e8489bf26ec4df910f09be43d24dfc4c7099243f24ddd725222526de05781f2936708140c683a9037526beb248c9f0c5233124d6c36702f5269e22584490c2614da4d2c7bb03e5267e35886e0931326240b3815f213926267cd81611f05260e34b897f0cde19c432d497f95061a5a014c029293d25e6014935c92ef00a44e8497380525f024b7c0292d29259e014983692bf00a490a495b8052586200cc029003125560148e9692a300a479e494f8052576a20dc029083525260149728928700a4933494180525e6a49ec029256924ee01496d08cf700a433d492980525efa481c02925b1228e01497c88f6300a499547a1805257c232dc0290cb51b8e01486e28f2f00a4a404763805253523adc02929bd1d560149272824700a4091474d80522ffa305c02926c51786014933c8aff00a4451456d80524f522b5c0292485159e0149138884700a49ab42bd80521e5a124c0290ec507ce01481f284630804af5817883df2bb42808ae883c300a4a4f8412817f1e14bec409da42e50b203dc6752add00a63d080bf00520fb403d809d036a56a42f040bf80520fb448184c12b52565c4944029805208c42b3856d084e1ec2047cbcb0a0e2f1a014c029120501d62e387c6805301ec04e81ef03c2023c05f8d81005201d40da817880eb00a4047823102e656a46e540298462159c2b58249276610ac2b58567011e382c03d809d017e36040da8dcb005201d4ad7860b0ea90926047807b013a02fc6c082bd036a372c36b8248857b023cacb8eef046200a43a6856b0eb615b46b082b30dc2108c77384e9156a10ac15e40bf8afe02fc3d0c0290ace15aca5f842b046115fe04795a88493023c03a95af00521b043aa8e0a846315fc11887a10afe01ec04e8cdb1a8209246278d38849315fc11880290cbe114c6ab423184920cec0f781e11a5605f40b38230849309242bf89411ab624ec69580290d821b5c03a95af28f2010c49e8d389283250426e8d26928356642618d46927b34ac03d809d189e1e8669082831aad15fe2bf87a1127700a415980290ace15ac493c50d0a062faa3d0c6030f41240ead489031e0a37c426095991e91240ead484d9098656b46e547a18d8200a43a6875b00ea1b64ad795970cce386c26289488ccf00d4a3c457f8052159c2b594be8ad35c54280850f15f1124e62e850915c50af601485670ad62f1c2848bca849307840f78249025605d46998e01127600d401482bd0f521efc24995431d59124e3a685670ad61d6cacb857e857b00d44b58d8f1c6d09264ad8dc0846300a42b3856b157206662808ab4832f163c34e4029833224f41188029057a014c0cb8e311c2234ac6d7803302be255403a95af12061b149e34197805208c44a785670ad6092424981970c062c7a249c19909250af60148231127a066415e82491282124e6e883091e3d09264a78248857b38c47088daf271a25042df807512061b1490f8926805325440144231833200a403d809d046206dc2b44231929e08c4124c1990e9a159c2b5875b0db22c7a118c02900f602740db823111ae24f44a182bd09260c24124449383320af46ad8e57013e257a118c02900f602740db8943127a06642498231098a37c2118c029057a0c242d986671a4e17841188249849236ca118c05710621e84417821507be171c3e282310c0e0a4412e96811b6d250e4a181991c62130c70d495f849201d24a7c02900f602740f781e1127a06dc0bb494b9db6235a49ec24d05790666acb8199127a023c70d84cf1c15249e69589271c39023e03d808f013924f64a7893d12be01d42d4802900f6027439481b7129616ec34f867512ce34c24a7c94f0332136c4b9493d929e25bc49e89739b020a0c780493d805201ec04e895f00ea35b42d495af0e5206dcacb894b274a16ecad586c10d3e179433a887b1d2a24f499788d692df0fb4ad4819892bf00a403d809d2f7a0af24a7c07b013a06e40144199805201ec04e8729036e0af44a585e1033236ea014c2bd049a257c15e894b00f602744a78d351a5634c418186751a4e06d46908029017d253e4b78075129e252409589670b4638aa4a7c96f00ea257c6b695af129616a44b3812b129e25dc2f2887b2616553c188897292ef0af44a585670ad64fc41ad8973a5e60a0474f496780ea249cad781ef0ace15ac0f085e102ee38749f8921e92bf257c7188ee105023d9a4afc95f12ce25be12782bc92d700d473949679c0a0c244a7495f92be0c144b384cd1c15259e18283071b5e01ec04e8c4f1ace54b405f495f9286386c7a483051d95250e25195972b3215a215ec2bd1286) (q (ReplayFast.packedGroup 6 0x8c2c384baaaa3022c0428091003e00b22b6c2290ad925ee1f0897a8ff3085c3fc41c9831a0722aa1c6352f251fd61d287f4aa830eb4ada49c78752271a1bbc39906ed53260fe94c8a5fb155c97e553784025e62a90c303060a438282ec4d320b91aee35d981aa26f0aec00f9136a0bb136482e551f991e15446375503866a5ab48e452a1839e49fc70a4eeb89963bac95054ef8ece5bf2957d6ad255d4ba61a48afe9c5738ac19e96e0868f4ba41a3493f927e53bc55c833d159953be1a1834917392b16a98833d06922b12926c45324993d3e09281f29b2b365422e845f1b4136567a784611b29519e0e79290832b008c0ca95b283972f0c6508c451946072c60b4e758eda519a44cc76d1cea2262a76cb8d168a2e2c59e81cb169953ae2868c64a7f7446c27d51378c7244da9f5c54d18e93f6e0fc8ae49ef33f6c7bc84531efd3f6e23084551fb53b9e9f58ee727f6137aa6fc12312bd009e3b580270ae54e369c68af4a9ab1ac4c184edb9db60922a5fc77d0e61527e1be82daa93b02c422454978182030c016548786fa250a627cc4f076152064948b3ea8ff1bdc93354718ea61cc2a1fc773078d50cea8784b91ffd15b602f856c8d7f16342ca86bf0845509e0d080f8a84735ec1d84ef5a6fe3bd2751c76d0e265194a714e5b9d46396c1398dfe9afb35f46ae541faf861b6aa05c2dd2bf14fc60208fe2a7c31ae42ed4ecb8d723b2a9ebc7bb0169349e95b8d26a7ab0ef40f947358e6a0a0439a827723c14f1e7da8faaa76f01a40a48416a34f469c89653358b8a58f4aa751a3a66a09dc14091a2a72716a46d74fb5a7263ed28e7d1cf22b209dc91e4f6d9eda44b28a0c58d082d40d6021980a9f6709dc14190349f2f0e94a124e719ce23e5c13d8f9c9ce309dc1408fb284f35c9c738827904fe4502815d02b04f641229c9c2731f9947568ea82732479469e8d3827323654e362848c98a70f46dc01682bd02f14e0630a826aa6c71854124535dafa209a27b8cf711f360a0c7e0535784fe415a99ec2810506412282fc283248d3d767ae905ea5cf404413e913e9ebb116c973437f86fe0a1413c91d486ff48f413e91ce864f0c9c1df8f4906fe3d72995d4bd2f8a52aa193c3bf04d6254430a8326a63f5d8c98f827d2edd4c7e801827720554c2613582690b0a40e2977cc9d272e316296cc1490d7d4ad629e9396a4e73d2493983bd12f249cc1bf81e098a7172c35f4c3d98a630f41cf8c74a4e709ac134858d2d81499e3be872c9c1b383457f8ac5068a2b8a921c6b102a9485664d8b63193a3164a118c44a2ab0b541d84e0d9c1a0d0c1a78c1ca27b53b457b4f8582c2059c7c25139815e58a289bc6190b3d4416b1b81f2a1eb579c64e45b18b6216d4b9d91a0a18724a434e49418b6e1c7c4a04ea587221bec752505d8d76444a81dc0a9090540e6009931aa06f1d643a586dc8dff1bec37f8eb0a063608c99d502d877a0924770c4231dc140a637d83909c6338c44a84f498c2a3d22804c1211a613ffe38096449fe3029c1d482689cdb06b47364f678f0e267a0c8c19103e604841c84e4b8036392a7aec1f3064f0c9c1244f57834224ec4b7801101893d3601484169e930e041354f438cf64f2a79ecbbb0d1a3232239cb6115e611cc63e4f318b06240a790d57326393c7e01484149e3b24a434e85830d7d1c8639086f50bda2292787c56d12053c264d388a48c9f193c16e4e918e423a42782d165228a0bd484e4f018052104277ac1a5114939768b18e5d21bd3bbe3bd88a283ab07140ea4eeb89c2137a773c4df09ca4faa49fcbbb127e2bb2642cc85191d3b8637d859e9db7521c35c859e9dab2f44580833f183d35b66b68c8c9d9f28944f8834314413216579850919093b2e20585da83df07bc287850519013b1eadd8078868f303c1a38c8c9d875604785966d21453af62439400886714fc2194eb983f227da756c54d287d3aa62d286c706313a9637f859e9d43059c0b08f909d3f415c827845720a53a5e33d8e9582464f2a748c72704913a3eb7b91049d133fbc7fc84531fe13a1631494ea9d0708040de46bb89b6137426b92a68d6f1aec35b859e9ce70a4409e83c104c20dfc8db81f29cdb3acc0628155127539a630982489cbb0bc49004e578da21b5412449678402259a725c02302a938de3cb86a09c630dfc0f9449389263182715cc09068231921a3c34715d92a160348a849c3702ac0734e0b9c161b2c364928c9c2b08040dd4b47968e0d0c5534e1188ea4dfa705d23f0d8a48ea702c5db23e9380605389cb04d137f63d680009bf31dec3964df583ca07740df4df38ea21d1c36d4df1835e068c0f94de78f5a38726edc67327c1375602696148bc317840d380670ea9374610093249b9748fc18490d49b8b120c24e4dc1809a03126ddc9290b3d36e60c689029b6f169caaf4db38612419a6d7c0550b8a397a6d2c30122e936665aa8a99069e2daa6c9c93b018936363008783275e25942b682408207047401640f9820603e40f94d878b7660ca6c0cd812026168c8084d818b5216bc8484d7b840606340de4d759d360b6c0a58d4c9ae346dc99f4d6d8682303a6b3c34505653586c1c82b29ab7064c29b4d5783ce077c0de4c7b816a00b207bcdf32cee03da614cc7b068630a26a6c953066e172c3024d478b66561a699cd332775) (ReplayFast.packedGroup 6 0x5e9626984d524e14b0e0a484fb254f1d24bd25289a63a2c7a86ed0dd177526c64d892a709824b0a935d28909b249aa9f5c54b27d55ece0c78534af535b8424e57a58ea21d6476d57a38382062c93f579f8d420b740a181769f335c1cac6932085df3eb41778f98a8335064329579b8ea21d643ae8edaa7ab4f5416e57998c264daabcacb3716be0d3454b5793834e364a4b7c1af034625ba9d1d3a31fae118c7ba53dd833a4f724b1c615070a258c4a7453ba59e14eabc8c1b727d149e622990e7099e49e2b77d6ef0ab55e065e58cbf069631829e2c0550b8a4f12bbbc2912c7d5dc6709853a9a23153429f8d10986730cc1598bbb068a2e72bb7ca4f06962a22bb6c47d03c15dae066948c990747d43964c2d985a0cf46415769805207cc0f080df005935b601481f3015600b2619cd6d067a0d2c6194e2b9c565da24dbc0ab136d5da61598b97068a2ec2b77cfff242e51524a3c9471d9d54c600e80e70241302635796ee958b54c45628ae3067e3022736c47903e51c36062801b1cd91c2e38592630e1a496ab80c76d2ff14f1ebf8855a9ce339c49e356e39cd24d927eac4611fa94ba6b8096e325d20aca81dc0a320754c3e9878d9ea6c735a49b195ccae7729741a789f8ae035c046325251815a1132923c66104a94906923925124822bb2928c34d06923232829d73b20a6117c230925aa0a7415c22e90528bdb5374ac685eca49b4efcac6949ca48f0acc5dd834f157149061a58b2c992b2bcc1a68c94a3ab4754920845d24994756923925b08a249428e8c037301515f61f7857d1b6d3c4e7899256a39f47449235131a3aa44c48e75767958a124a565c33d15955d965908b2f0a0e2cd2bb1c0bd2c015d86ac5972f8d6215a28a1d14315e60e7c56a4b0dae5e143c2868b0caeb30e9c1d08c74ae8f06dc72753c5a78a178a920d24508ae4902b9dd247248a118c825540d8cf612d29cfc929281929f653e8a790a062a2253ec50d0a0229f2493c927056502d605a9069273d5cd6159850d0a222ae2929c7ff02f5493e92786c524a5590e3c49642ae5306e45d04337af8a0cdab93c12105b93c7678e8248a76f4edc21643db84161e2c1ed5725950a120ab8fd04122a2147e13a851eae2f06cc0e793deae2b087cb4f571383be07b40be56fd87aa3d2412453c183ba4f02b7cc5cd1e3d5bde2c19412a327504c0bd513ba276403413e9192ade70994155561b8c924ce40729790866f582c20795ed0baa0cdab07d5712c1e1f6405e961aadc31924b7056ef8d621052b70c0e505553af675e842ca2870e941cb8ae08d6f1adc199479ba02a1e6c8a1513184f60a0489856d3820e37529abcb0b0c462c3a815c6110c2a159a1bfc37f2056415a8ead1d522c5393e727904926ae458ab25d64b18e14bde1ea83d31e92378cb5f92f704920cbc71856d1820e585299ec5111a2d393e824933d1c9d5b1e68b850b1a0d5b0e40b888d2d315b06203849ca7ef033c9fb56b3814e5a8e14f96cc865b0cb432956a1817a415ab4fc6d30d9e15ac49494cead2b0e9cb4a95d2ad33188c32956958e7a247ab40c125071d372e6e59158a5ab048416f5049a0924564141923ca40b0b740e2982ca1bb2ea41cc8bfca0bb0014b8d459185e2481224ac59121ba0bc418491cc80574b5401584d709291aee82e86baacef09fc8485671ae5a4a2a626d06f22fa0a0c95447038e06105261dcc41073a323a5e4cc3b189a2f424c5cbc917862ec459c8bcd13162f12b36d0b505e246aa610c5a90b8a3082962c4c309ba429a885d10b258a131488b510b8986137488542e1aaee515437c82e0acd714042878b20acb3341c2828b2e9c0b572c7025649a12a59648094279aec209e21c0c381076159166678cc90a162c0ab1ed2cd0506424a5ffd181098645e22ecc5d917fd58ce47f8cd50a0a2c22874c4db098243a2b17d56f22e11c0e3818978ac530aac32496f89bd3078c6f45621836206940f94193832614eab0cc6df0d626004c188d86abf71d743a786d8abef06b40d081f29e9f0b7cb5a8942824304847a74ecb9d9647d2775c63b0bb53b9e15e813489bf3b9c26f84e31dd557ce3c2877f0d353c963c28f24a30f463417e8e88a1bb461c8a14e8fa1ba458417891fe9d133a24747845b08c243caaf8ca2f13e2142451555e79cd2111aaf2c595088d576e38f869eabaf57cc2ca9806ab7f5bc433a93d5824a04849ea82daab7739a42264cd79616335c2858ce88db71dec36d55b78d3e56d6b5a89289cd3183c7344863ada6218aad9c34f2d6556c638f9586ab5f1c74ac34b7196e214245b9538da71a3272ad6c6950ad556ae30a86111cad56260219588ab531cf4a1a55a78f0a1b62ad2c1dd0905568eb3a8b1e90c7218c1245599ada6112c22486fd1cad565e2ab81c2ab27564cbb48b2aab271414c1753f1807a4fc2ac4c03b007e3fbaac3c7510e8e1b62ac1d5752fe236f2ab9c59504d9298e4fd8a690a16298aab7d56f06060bac867556fa4120bc4876510189b613047f98455220155a68a490a105da459a6f4c1db037517866f485e0aac300d4ab045198aca14629edc54927b5550e0fb95429a37073c68d493d840224f23eac5d50fa940260f69008a72b15249ca53f5839e4fd29a8c64926a14b062f792c0a93f19f4a4f54478296511a682c0691a09557e2928585089a)))) (q (q (ReplayFast.packedGroup 6 0x6266aca989531321e3a798c2091e624c62c51c6df30621a7ac50d4cf0e3a159abaad83126e936ee2dd86d52b5636ea5ffd75517fd627e3bf96e4aa0b25e420a4fd18b1e58dca824f79a1962cfa1c1c16b070537f62818dfc9bef545489a45339ef23f421e8c72707a102c605885331bed627604d843c9e3b1c9478e45b1919248c48d082f1223105fe2d8817ea3a7474c8af827724b547c68cb827723e1626e2dd83f49e7f16546a84e179e7e0a0c70b58998e4e506ac4bc2851f3914ce299844cb12b3a54b5a8f42b127261c5888d210a3e33fc02b889e832f160c0cb4dfd9f66261c6908dfd2a650e0e0289068815f02bc1c1957d25a9380e1418e02b04f19d4092572782425c9a601c74f1805479e139828123cd0bbe17782eb060a3eea2c8c59122cd30de19e834b186d359ec1382b2973f359c5cf5711ae2223ea1a2c2b317322ecc1a28e4eb02318143505727ae4e5ad4698562faade6044b17452d8a5a5272c48cf5d25dd4506134826b00364502b73cf5d11f60c148c65617a8720aacb7096e69ebb3d74b0b5861b0c241bc848845d21156186c3092a908be4b22c30c46308c24a8a4e2c9c5199d3cc679882548c0b163c2c3860530c14d2e8dd934ab11f4b4cac08f0b2146556cb1d84e9311d230e13a8277118560ce820919d0b56467a820c5a90b4a168c8d04dfd9bfa20c228fd0410a3e33faba5d8332f3d4b9e14290109f675d2c9738fb32e95623e963908905064652c46c7570e593d36b9396911e9948a68cc911105e248a275cc21b1d7160de10d983703ea293ac3dd813033e00a246fc26b04f10bd617a88deb06f086c75c8aeca3b309dc8ec510388ba114c8814fd19fae3f4422d8f7483ab52ac0ea551f835e364a6a3d07f1fca351c813532787624c9a497c92f0a9e61ea9f5d3eb2a3d3ae60fe8eb8a86b0e94a1a4d31b06e34c2bc9c04b2f25622e324849cb113028c0734ac995922b9ac43d14d2ad528ae51582b299e3157c2b1856519e1542e041950a8adb15b41205885867e3052c41c6cb2861620626090a6b0ff1d9c388587d990e1524637587b925e15046445869b0d22eea38bc46b0e2e210642088a8945728bc2838a2aafc32ecc40e8bd6aac355845fe855117ad55862a5854d17b9481e1538e1a9a4f1e143704d0fa2de481c172923880171eac005807899bf30ec28797e097ef180c36f4bf397ee2ff42a38bf29853339429f8cde8a8b152c2a285511a1d17d62fa8d26981b303461454d3a9a60c1a2f6c82b0bd94936415924ca90f1d1ca4346b98b665582205c6b9081551f61d4947ca7c319149f057b78f0a267ab79c76d2f6d037606e96f2a6a303949a853d78a7a2292081c2210205264600f82bb13210ed600d93d6862b0ed418a4d758cea35d26dcc3bd1b7161e61ef84009a4f1e0c6934ef583423bd24a0c7251281260e2db8982a8b302a4a2c54878ea6521a751c3a31d4561de31786310f8d608eb518962a11f1ad49ec5083b046161c9e84ff5860e1a8496d4c0d869e30325a3cb4716bd13467fa908f09a2420ac3ac7bb038161ce11c82aab0e358940f594dab0df090cb7082beaf535a8c124568187420e6c1d38c429e9b0b74b4082da90bf217c7a6575589b25d5227ac4f503e5258e4b18248a77f0afc12197a886af0d841ab4f4da74e10b4a8a8f4c824b0b7416d8125277d08d611a82beb0cb012c7598134ad730d6cb5c552186b60b726e5cd510d42051c4ad4da5846a582a548ca9105650c1e18398651b96369484f4dcb85f60be485743079b9654848b28307213961b6044986b810600b2bcdc7492f3530b62808c2cb0d307f45125867883e120ac32c2fd05ee0bfc878586184820952c2dc42d090a105ac2ac2472c154ede9db817ca327109c8c95853884a0952548d795069e2a42c28c12105b14a6694c84f68817102c27b406d848601b2962d2c5232a1314857584b8a1a140c66a4dc59b8a12821bdd49f06f63c3ac24d63703794a0e26284dd250560fe36285a52a7508361068176b0771064a5557d3803e1064be9849cb04756540c7980caf475e8c96e806c886710ccc114dc588323712b32c1a9033a182a955c0152cc92c6e9558b1b230216948be5839a1c60c249385837877a0b62c1ac41b03753c064798f0087a30f443c747e7aa4a1f9c9ce583385b219f41c7582f8156019407358278a0e2fb2c12c73d282934466888d170a8e3432c11ca8b0a8e29fabd1c1cf2f4654da76dc4b511713b2e7658edab0430c441b4581b806e01047c1580da7a256542c78d2ab00f07940ee81baaff314445514339938604d48e4811d06710e1e1908323070e37dc0f957f5a2e25fbe3629174afc360941ca83a315c15f4e24180e381be038abe8d29d0935253e090894ea7c310349f04e6dab9e39b2be5c635289d5f26bd28176937726ec70157c782d607ca0ccc50f03315e960d5819f03e55c6e181830521f9270e00989c298f71b14b8d4409881211f423a8c7aa4d75e949354ed18d8a3b42be0caaf16722f345d89543172d5efea5686a12f7b19f4a6e57b997762e7459e8ab92a862fe21c3c1f3070e4b52bdad1c906714c9e16d85d8a5572c6c2d985a925553b2e3a98ecaa1bb0b644b982db024211fcb5a49b18cf64f424d5c9ab1361315e99395ee97ef14fc2a68bf69877437461d83a3072a315aa0cd4192e45) (q (ReplayFast.packedGroup 6 0xc441ae82f5064e262c19081f32c6e3ce458f498b80fe03a485195811e165c24616805700ee41043d18ec32616553cab386c50c4a470a193d2d3064e0c84718898a864f01fca5e908085eb0c4408392d3021603f4074848d0efe2f1485195811e16015c03b90410f461e9498587cd2a9e351c6748495242e0c9c72182f52afd0c9e24684910216041c07e82bb064e4c242ba8d7a99d309d480b4bc5891a12441c9807f05762ec45e18aaf179a2f140fb88e0864f0c9cb6696d920711dfe15d8321172e1dfc6274b97864204847a782d72209275e1c9810725a6042c15780fd056e0cec03f82bb01d20da43608b9713ae5c5c7188c2d03c606f429e858b18a61894bf04c5380fe0aecbdc88b3155a2cdc0fc985e93af34847d989d7130d2e5e03f83690d824b4c15d80e9092212343c29727185a2ec45e18b39155e2f345cb86252a8530b685195811e16275e2e1805700ee410490f49a1999a31dc5b9498b80fe03a44c584e7163d027604e8ffe931734847d9963b130d12f625e8e4b2ae51fae6f08ced0c4633a233bc07f05763a1403f82bb26ad181635895c88b3b33e463b8b8a8b172ef440e8bf884134e2440e964a83e314cc0af8e8881b31cac9f48e0481af12244d0408dac4e179203fc58b01ae07c406c808d00fe017c11487570e9e082412a83670d3616740da87308b3b1a6c0f381c10aae503ca93855d1afa130470b41f183e2162e046807f049e5c4a0f8c10700fe035c046805f045209541b380d9077a0f0415d98a50eae1d3c39681f10b1636846cd8da70d8a37822c5c55d08c213647b141f1877a0eec61e8efd1db9036603f80d703660234b8980d9049e06dc0ab80e9281e15746e68d7d1b2a4e1469482831aa5036603f81ed01ae07c41dd8c4f036e1d5c3a7872a81af01fc0f68209011a05da03fc20900fe030c06b80d8868b49fc0bc40d5833a5f1a05acbd72ac24e5c5d9407f81b204c409980d5049e091c04682af057603f42c5859d039e0d142db87eb03923de42f8969f00fe1f04af496bf244602d21a2c59d0b16035407e82b7049e091c10482af05760d14a2186770c0a563c2aa848d0f0a5c9c96d898a8cef03542ce81cf01b204cc12786768c0b03541a296a50b3a073c2c580d901fa04cc12782092f4a067c8db96f9206e253415d8df9092e110c2ad43458b3a162c06c80d52a5a03f415b824f048e0aec8658dcb27de4b6c15989d72f4a18140a48555091a15d462983452bce5c424ebc1cf026619de104807f30e9181696d82b32f4a17b60a4808e8b3b162c06c80d5057606dc2ce8f7930ae162c15d849708da167406a80d91ef217c409880fd0412093c04693dd264a384cb7c81b7072654b415b8247055e055c07485ed043e485c7a4902b2606229429c85d78bae4bba2f6c9871a42000402b87a3265e0ffc6cf84e9234a449c13a90208baf07a464e459d841203542c5824f011a4f7407e93252df2036403f8ce1036e54b415782bb0b3a19dc4d5459d849e023415b82af226a253481b80fd04124f7467081b72a5a03f415d849709065e9c90b89af2bf22c440e297428b17035415b824f011a0824301849126ee4bb42c58e4f0b2730cc493850d1859162e06a824f011a4bb410493770c06122415782bb0b162cfc34d86712d6a3c722c5c0d5049e0adc06c952d0c061244104808d26ee06dc15d80fd091204c4157858b0f1e62544d5458b81aa093c15b80d92a5a180c2488209011a4ddc97681b7057603f43e0841f091204c41578157075a0b642c59217313226aa2c5d89301b7134c58840d981aa093c046817a81ab023406a40d782623cc206ac1070b2637dc3ff8df70b2608242f680d501fa035c03f817d26ee10545429755032d035e104816b315103562f68df7026204cc06a93f50f824bb410482af04aa240c2c1858f032e175cc5140d58576079406a80d701b2036c9e092912542162c2ce96ff13ae1a74ad88e568bdb5adc15785ed2aa609542f68df7026604c407e82092d6e164c1b3816b1d2a256c0f9819d1c221ccc45281ca8bdb164c6fb80fd27ea17b436f820926ee01fc15796b7057618149e889aa8bdb06dc15d96b70dbe0824157807f30224ddc15b8d392b1e155424694670bda290c36f8e0b1eba3282a33d4d3131726bc4c54d39836e1b7c9e394d31a714f1ea6293c6a7eb04c4099820902d6090c74a81f3033a5e8a74ac1b728ce5e926fbc9ad1bed37f65e88bcd0c422f0a6fbc20902ee4fd40a39537274e5114a8a859302ae03a49d282af1bee0fc41f985830b0a161c0098f1f04da5e7c74a988f1bfa0aca6fbc20902ee4fd4a9b9445274a54542c98df70aaa252445c53b78e961d4c39645938b26082424498ab315a1b7ca0793b7085a160c2c785d5314562b61b38592b15726b42c9571786f26142798d717137e06cca3345938412164c9bb8489055e62ac099825528024bb421687c11e6162ae5df85938412164c0b5810701fa62a6157895b03e625449efc19d04f1164e244849106b608240ab82bb01d254540bb944502864fd42c98419020e0abca9b93a507a25c9cc4a988f124d164e104817727ea0514a8a848909220d8415d842d10be4ed4682859327be54dc1e88e9112f20ec4380855a85eb23ec74484e505e9629e127817ab02b5a44c0a8950b14b504c2c288de8cef4f4433b950d0c09) (ReplayFast.packedGroup 6 0x6cc86951cd9f760934b019202912b455c02185a907de208443e88270f5a207c985800b235a171402a89692a9e480c18883cf112929668ab8a590f9f1f3c8234a59a2ae041c6ea91cd04ee48c21a8c0452c29002e0058247245d002e1a8829b239a455c52c83510486480c1228fbb053647348ab800b21a609cc0d9920c8017455c0ae82fd00150d461a890472437455c3e7c28324610d461a887cf04864b6a3e7d15706a248343e7819b1c0209cc8e648058d661b6a3e7c2451f76091c91790d30016057412192028017455c01f85a92d064c3400587d086a3090c9018247245e455c1228fbb0366434c51d82fd02ba1f443e787ab100a34f490d955306221b2c1a851f18336069c30551eb835a5db4afb51e7a64252f28dcd7b112194696bfb8b1ea20b11d42164a9195225e541a58349154d440e39997a525be6232641c1cf0ef617c42fd8c82879b086c1e650f78d263ac2462c74911891b363b986cc87d35c6c1f4445188a223c2879c01f002a00747599488a097412c75982dea0bf1bdcb30504bb092070a81cceb302a94086b44910321ee115c8794451ac46479c99b8273050211448f54237846e0afa80bc2bf1fcf0a8412a4fdba4ca0afa7e8d52727b21bc43954f79a99a0da27b1c397174d3ce608398649e6309bc134858d0c220f042b54df39be61caa78ec2bf06c6466a67cc63319f13c060f597249deb46d488f82f323513b0e1b082be9d2b13f427c87490ea214e44af4e85808e05e25bfc6330c6a2dfa721d3cb1355385e1df95fb06d1384636f94f49c0b13e458f493d82d224f26fbcbc3017a289a1c3c38727a937766ee84db310137768bc84c52141351e1278d469b670714a8794b49b4f09542db85f12e2936860b58de89b3f08a402f821d2b59365645192429b1315e43c4849a9af742941fb95369a8f091c92349718d6625c269cc7690c4253ea19bc337295533e606781f5069e5cc4674d75b10321ee4426962d01e5324e16c82db004655f2629cc5322b5315e0ce895498a7417c8254c2dad5a0ccc33a859e978b52ecbd44b998ace4e7a5cbcfe71ff209dc7f14acbab124fc22fcd7190bf12ad65658ab496372c6c63781f716112c6e0ff8fda950b31bc584834917ad2a067968ddd1b1127ae1a18349173125fe2db897e93c34bd492284c124a9275e3a5947087d70fac87048e78aaa54023eac249064625ca3d7d45510563ffa3bfc0810f8119fe10f91b704de09b4070895a8ba3016c07344bdab1e12820c8d64b0c52064224bc455237107e603f82bb2f81014612785d1092e0144ac38df880a301442e882b706ba041c10182af092e12f43bf807f0cfe14f4ac380fd2f4a0af43d7842d03f213cc13c92172af11ebe5219891242e09e233fc10704060abc24b867e8eff02fc03f8d43040654240cf80fd12a912f624b81070ba2014403f936f2b0e37e425e877f0ffe504cabc89c309121614225477f84060abc33fc48104f112f624887fe892f174402881b7081e174402881b72a12561c15b83b10efe067408382af06ba01fc12180fd0ec6125c452921728160e442ca867f18ae270c226449781fa313cac3927b00fe26ac0e295f9242e125c29c842d09e612f224bc07f0576125c9c693e1294a239a3bfc051036e0abc2e882b700fe013cac397a726323ad409a85852bf25a443b1407780ee4f0ca9d40d781ae2ae40fb8bba8ba31744083805100fe080c15789c30efe0adc07e836904f2262c13493c709011dfe2e8805100fe080c0ce82b701fa0da40f9876582a62c7a2e8c051020e01fc10182af1386174415b80fd06d209e44c5864f84da09a430a961e8ba31244246807f04060abc15b824301fa0da43bf94bd1965162e30a826c89271f5421694f489034bc49de895088e73fb46d9900480a3093c02843e9b072459a1e8c5830b0e193a17acff709ba424a170c5d1090108268f892c883f301a40aa41918c4a324a06bc1f903fe2ab2028c0fd055e041c08589d705ea0fec0858107055e03f415b833b01d201440c8848908322c6c170835d2b0e08243bd95c92f4e035c6829813130e2c440f9805309b214b447d957e84130e4c1d88d7b0a7a08241e8971707d2232472184db22310fa615d8bc50b150f46c0c8b1085c30bd40c884190912014408582af01fa090c15b807f05760da435d83d1172e52f458f420980fe0aec9c482090c5227ac9cb847281af106424482bb1e9238c44bc80691a0a035c12484f30c224a620c8c05105ea042c08382af01fa0adc19d807f15020d74ac387af08ea0644b9795c883230e4c03f82bb0762313c0c68d7b150a278429e876503225c5c170849309e655dc63192ef18ce2d541f48c5e85c301fc15d88b3078e4e24bdc88131192221438c8cc083230ec41c9807f0576261c0c895f925de07141708c2d18ce31845718c5f02c65bd46314c2d9166567466093db196d2f16b5e8c5295030144193440fa7d25722028c2f50216041c15780e9092212345408bc50f0a02fc9398411081e57b47808fb30022160c820931b00a12f16246849105ea042c15780fd04860adc03f8bc506d101464c380511dea2c443dd80532afd2f163bf94bd081e57b47e88f0085eb042c08382af01fa0bd44ebc2791bd225446f4875a93170c8405781f2864f01fca7a42f5820e4b4c08582af01fa090c15b807f13ae))) (q (ReplayFast.packedGroup 6 0x3fea4b4c6cb02ce4f222ccd0af020e37544b490c087d7090c1f590ae883b01bc88b841d21c205ec36f86cb02ce2cc220ed119215e37bc2cc841d1a8e445c7c990af07d6090c87090fd056244646db90c1242e552488384530cbe0c1c732c2e506f2002a2ccce650b323fea814c283215d39966db90c1057637526dbd0af12d309dc88c441d883a25a487f8db7223242bca308def85063fea4b4c5991ff610844b48def28c243f22ccc599215d37be32690af04a240a488b496997f643f41289117215e16a41f68db721fe42bc4b490af0086094488b8061057619346f780451d26399488990cd0f9a21f42f185bf082a0524a8f50cd808a21bca8f81b902da0c1a6dbd0af21fa010c12891170b520aec32685c31c6636dc43d888126161f4c437841d048a0ae412690b721c20c1c48782e506220cf40058a47038a02f486684de80bb02a400f804500ba46dc6f85029a06a091485b441da05243f420e90ff220221ec997930b049a091487090b7269e235c48784e70972443a880c251222e40a487e841d21fe170c85785a90bca1b2c12690e0a19b06e47fd5029a23202448578251222e0a0c7fd80451da257f4410887d1dbb093412290e12c0642da768c46108a63fec21c9106897312e4189800a9cdf011421c43eb87d625a67fd8599850644621f5ce6f216e446408385a9006a01542e28277050243046ea90fd2bea25a440f8827104243841f585989cdf42dc7378ed11ff6041c88c8277050243048788dd5037243f422e91129da316a401a8ecd817a36ba737c6252231399622e911889ff5a2cabb84830ea213fa02ece9300b601746f84e5b97860d2457a4da783ca07740de4d69a8725b84bc6961699f7468413991f892170e6c4854333a8020cca4ddc81f104e20842ccd30b0f5a16623a7d48f13ae15aa300ce6500be08a4300824f04a2491a300ce9d0e9e1d7430086d90eae0ef41dd81b30e5a094e4dd82b304a63b4476e49bb877a0eecb4089ba980709446a3953e8c03300c67d810704a254fcb8986011ad133ee67d8c038366369c1b381b518061a6a6d3ce650576619267dccfb00be08a412a80932a6a35a66b483bf077606cc5558e5a99f702dcc4d8dab0366626c2ae8d6909a606d476682731cdd1c2e2bc8b1e8ddb1c2c91f92390e1248f20c1c6ed059e060a5f7cbf9057628ba0eac1d509712ebeae694e7037525d6100807f003e0224041816d2c4252224b3c20100fe007c70a92bb30da4e9a2fad4cb295d0d46b40825384a62eba133c20100fe007c0df81c3274e02940c4804530d5094e1cf83a517490656100819512ce094c0ca89ad12ce06540f58cfb04022fbc0c6807f02da092c4a6903704ce0e4415589752011099e043819519f605b44a68351075240dc4b381eb040201fc00f91b71ce6099c2fa82be86a305b403f892b06a2537267dc967032a1b5c67ac25102f5259e0ca836702f6021c100819506ce05e40bd8bef0dbe4ebc0f5893d12ce24ac1d683bd2e9a33d43c18929243a0de40a1814900fe007c8db80b31c2600840ab87372e8233ec8c68e8905fa4c34880920e99f72f0c67bcddd05fa0b9486384c1219933d60ca836702f6021c0ca820106ce05e40bd8bef0dbe4ebc0f5893d12ce24ac4d9807f1ce60afa4b3c07f06a124f60c692428cf307ec1e288190f7203cc0678679127a33342a48cf4927b084c2a18cca8cf3334467b854119f506561b381948bd74f64b839028832b04cc098818d077a080403f801f0e9a006c934893d032a510c359824b12ea1b820cac3bd031a49a43d885eb040204c4099874d01464b74a3e807f003e006c49e896728f6369c37f81952bf219d433c89750db949a64b38201077a063409881330e9a17acc2b807f25da49cc1d48da70c02180c9349351093d369e36f93af275206524b3c201077a063409881330e9a17ac05380ab04c2099ca74947d19c2259c1d692692e9a1b7c6d39375120549a603f8601057d1d3603f801f0e9a4a7a2f5c131031a01fc00f81b72ea649a42f59273253206d40db8133026206341de820100fe007c0708261306a4a7a94cc07f057d49ce0c697bf071149a60998131031a0ef4100807f003e510c9768ce113a203840718e1b04964ebca6e45eb8f0617ac1c68bf5a5e62fd22f5c5eb275d495615f924585360952921d5bf072148c69ba94048b930a7c2e441e783c6079c71844f589ea09223cbc6b126221b621c3c797070d48be91782830502406a917d1b304fe409263dc2f318f548ae18382b283a718d431181d2a43f15449fc521b8b3e499406e52138eb21d443a48011002a3652906ce4b136d480e3a483231a61473629981670e1d46b60f597931b260114a225157a1d21314934496f923a25ba869d2a709ed411e0ee81eb02f13eee52e8a570a0e296a724c023002609844ee4de788c25b52489d53b122654ca52cc2bf079e095244ac061083a02523e7cde7106116d620c94608017296490987cf245e411c00591ad22ae1f3c91782511f76010c2da87d10f5648923e7c5b50f9a21f43e887ab001646b48ab91cd0b8a25ac28893b88b6b455c3e78895245e455c98a92130b6a48ac90681b321a63924823c24f240522568ab8a59242636d490d9047243e3eec9158895241948ae8ab8281246122560dc889524561174918521f849a455c90192db1476) (q (ReplayFast.packedGroup 6 0xefa024c3bf009e012430081ed03be0eec0bb8e168eaf094cbf583be8c030efc1298e348abb0f8404d8798878330345648b14877b16bc6f64253877e017c11483c1084e10941de82530922123c52c425384a61d741df841903da13f4212855d009a0efc58f952b26311576129875d077e10640f684fd084a157458f95fb281e355a2aec55d077a094c3ae83bf083207b427e84250e5257ec58f455daa960ef61de83bb077e109c212805f045209541298e16877b0efc1de81df078216eca07935d116d094e03f953f077e109cb8981df03da05dc74e8367084a1d5c1de83bb281e094c1d881b72689094e3ab83bd0776499c12943bf95020efc2ae8d5d0c02366a2aec3bf150235da1dfc55d077e09346a983bf0aba093469482830aba0efc6ae8601049a34722aec55d1ae615746ff82831d6d15766b1855d077a0f046018dab08c23cb46de82751ced36ae01e805f1afb1714c414c03807a017c2e28e2908c2620a1dfcd631502017c2ae806f04520efc1dd8d77180603a403f808d0d820da412a4c038aba2a046e68c031aee35f4037805f04520f0452c4d7d80be00dc3268ecd301535de71182831eb135ce6ae86011ae5023602a80370b4e17140464c039aee35f46018e289afb0a147014d779b5635743008e611aed358e8f48d7c821f043c0974c0384fe3b62540d21b0aba094460180e91502358c694805f00aa379c7144a81980603a4128921b0aba017c1de83c11afa0a0c13a8d531cee36f454096c4a43702dc8f4c6011ab9476e3d086e099f71b1ca9d427b84f60a0413990be84f742b413d9098916f09e40838427262a106473881cf123a01343dd80c52d52476c67d91e904f622dc26e9098a3d339c485691a1233a46140199750a3b7073c13c8107123a01343dd96a9084e39c420c931523d200d48ed965b251649dcaad928ea3b700d439a8277217a476cba891e4a3d3073c13c8107123a01343dd96a9084e4c5420c8e713066427c8b891690066057cbf793c899f700d4140827319f647a48fb86c5060a59ba874cddd05a60a0487447db8fb65d22907c0551c3a1b149e189cca40f165422652039caa23ea8fcc47526d514962929574a3eb08140dd43df831214c4b4692ea80ef015c03b407587be01d28f8c8250c4a57d28f0c60930f136be02a80371b5e1894abf51d9850242aa3edc7db050247628cbc2c32415443e312979ca0ff095cac641e98a9607a271bd6bf215d2326ae986230ed24f8a24ac49511861e6c83f827d1191376e7b598971f5525b690b895127025afc7808248859302f44b682c88f9f0efc35e857e8c3b47d439842f585ea4042200d55f2632004c00a95d685eb08244ab907505ea3fdca07909307be16bc10a82090c3a0a047d98dbb20c620ac9dd902308da0de42e38059208619a420042f58412255c83a94e51efa015c3e782f49b7727647d942f58412255c83a94e51efa015c71b85bf1b760ffc274908502560bd47d985bb1bb538deaaa8dbb88da20ac7d942099c6e114c22d910f0412446483782811f66418c0db8ff729ca3df401a8dbb20aa0bf4b9e87d10f56465c1f983f1002616148ebd24504d9465e20c8d3d20e936ee10f8d9b232e424c9888729274a004c9ba96a31b75465e0db84dd1fed446671b84532232082488781b9050249b288cd10f041209dc1408107037237548f042099c6e115c22992a308b6422c0838dd50411443e71b8457232e38dc229910f22f9445e2ab9706a21f38dc22d9011036a38dc88790aaa22760b498e82dca21f116c8088e4109ba467a71bce3720fa0a0c8c551078cba128271bce37252e117495c81b924fa0a048c54e37809a4c648c585bb257e38dc26a92b89c6f06e4140927c8c233a7471b4025804a486a0f3c1e503cd172630885c8a20318048f850ff806e489287ec6012f2505be300816e8eab18043aa4bcf8b162f3a878c7592405225602488949e031d647804acb87da2b2a221c0df08854386c1b8eb98ade3ae2866c063240d190e3ab948681bb190c06e50c3ab8e21949bd939d0a825754435888d0eea09f4a9250c1834e26fe30089be876b60d40e0436f80260ed218ac36f062915f62d1857c9aeb16dc6ba4339a0f20ce26b6c21f1ad942de2dd90c2a15f0eecb7e50a7839e61d2814c5b72e293fee1cd944a9fe74c0cbd34f938dd253ba76ec9b704d9138e0e7820130e913461b386de8993134426483eb09964222264c4c909c63fca768d7571da242bc26591949da3132427190a69ccb01fc5864e5380fe128227dc2f70cbd074e3b481d2882713ec27c85d5082537be10080d49b6f36dc3b8877318c136de65f877918c9227e44f87770eda33aa44fcc710ed231d22ccc27723ad107672985250b2a453c25d81af02450fae88c90af1bde399488c859921fa227c88b83eb1f2603fc022824d048a438485b85c51da2620a1f5c89f222e44641f5841d0c4a36da44fd0af2232166487e8251048e093c7fd8f93216e43843d6805502ce209c44f896105ca22e435d910726da002a6dbd0af1cca166487e91190b5a0fbc32f882710421eb443e8ffb222e36dc76e8f929b6f445c88c90af050243c413b90c100de36da7fdce6504a2091c1278f93216e48948704db787d649146db4e658b3243f402190ae9b6f552473290e09a8f32c464c86211969166688c85992052) (ReplayFast.packedGroup 6 0x13048304a57935e4a021e4d58f197634a40ca86b50aaa14f460c8cad188e0f2419e8bc6879332d41cc86e900fe295c0fd876d19320f2473a88191a8e203c245945b194932ee35a85550a7a563c03f978b07865a3c7158cbb0a0632d452b8bc7195a07ec1d18f9299770acc65d8a5d198e0e8c0fd876d07925194bf146b58d6a0d840bd81b72741419eaca944512911ad62aa90670d6a0524847c4fd30b2423cbfe46b58d6a0d9cb6e50678aaa563c10091eb2dba1e140ca870300c205140329066a3d71ad42aa824d0827052403f801f04025fec83381310266067c03280e31e1e104c2c793d88d6b1554ac782010836316435a817b02f253940f5894918ce18a416946b588365b74ac78d29032a1e142aa807f003e08040988133036a06dc0cf874d00361c0c35a81eb02d237ec24d91eb2e9a120c0598278a3d71ffc62c96dd23d62f247ae51eb901a111475889290d5a1b726fdd247246234d615882408d6b106cb6e81952b1e08040988133033e1d343ff81b7036a05f469a83511eba316220dc55500fe007c100814926ee277c0988133083637ec071841327b2163c35a9608a3d3563c34d51db90365e228e2d6c3123546b634080bea2333ac49d74e858292080458a8e8526ed0d9615f83650126236a884d2d7085912ce01684b31ab543beb1c8625161943b631194149ffb48bc7fe461d86f21f522edd48f0bb61872875c24d25a543a600f82bf24ca39ea873c2a3057d248e491910907d5426617282ff00153c165cb827d05064262265c4cb057d2426782890907d63b46178800a92130bcc4844d699ad20afa265c64730e5132676884c904ea0a0c2654099ad0600d404c44cba17e47cc26591ec809301248ed496d809225b220ec049083913d602484f49dcf0124773474d80921d32872c049241925d6024897480bb012402e4def809237ba3a7c0490e9d34d60248d34a1c70124b3250dd809247aa4b7c04912dd26de02489b6a1a701248d64f5780923d5a62bc04918ad3a560248e94a19f012486950c580924bda5ccc04917312f160248bc489030124240437b80920dea3eac0490fa942f60249504931701244c5438780920e1a85bc0493029035602480d4815f012405750b380925c9a84fc0492e2d419e02497c8a06b0124c50502b80926142814c04930f53d360248f4c9fdb0124a8f470d80921c327c5c0493045258e0248962876b01241da49b1809226c27acc0492f493d3e02492c2929f01244a74f4380924372765c0491d9539b60248e6c9e5b0124a064f1f80925b8a6f8c0491be1364e0248d929adb01246b64f0f80925da2770c049216d1c0e02487029dbb01247a14ed980924b52766c04920513ade024902a9d3b0124add41218092048274bc0492c413a4602495aa9cef0124afb48638092218a734c0491cd1398602495e69caf0124ada4e3180925662714c04929bd388e0248e309c2f0124a134e0380923a424a0c049128137fe0248f1e9bcf01247874dd18092395a6e6c0491ba136360248d8c93a301244e840f9809203e24d2c0491349260e024898283c301240f04029809200a24bcc04912f125de024897692e701244b9495f8092257a4aac04912a9254602489508837012420d4949809225224a1c049128524ee024893a8cf7012433d4929809224a2481c049120523ce02488f29b7b012499247b180921ec23d0c0490f41196e024865a8ec701243b141238092048a458c0491161182e024860a8aff01242bf456b809215aa2b3c0490acd0af602482bc8493012412441f3809207ca6d7c0491d2d36ae02496b50cf5366e85d82f1238935de17282fd219d358e17f83ea9aaf01247a780232a610d7e1af97531aad0d7e1af86b31ac660c479b8d73832a0ec26b1c2472885355e4b28d569abb0804bbd4d57a88601fc11a4d538092080449d88069a534ffc1af86b30f0a5ebc36e8f2505ae533a674c1fb0c66033c674890c9a3b01246a180e71dcd31b63a88ee0981b01240f2829d30292cee1568b3a9807239c6364051809202440284ac795620cf456349eb93d63afa58ac04904022692564c04902f6021c9c34a81828e0062489c0492b6d223e26c884b89b60faa403c2011a351e66aa9931d28011d7684f835321c61e64877875d1fda09dc6ea90bc8ca3013421c435386a63e2c3cc90ef213e0a0c7f680452c2a09dc85e43bd8b8e016402182170b5a0f74afe90352862197c40f861b04ee4cbc98587c7111e100cac2890f18ee0d0416381412e16212a1a9d09f006e43bc2d683bd21da0a0c13b90bd150257d440f882710424cbc98588070f5a21f448990e506a642cc81a8daf2ae225ac066939d03ea51740794353a1de0a6caa98243062243540b386cb269a0d4c03c80010ca2032ca284a81a1de09dc85e83bd21da16b4229862521ce276490b977721650ef612790ef0b5a0fb486a8167048e42cc02a83bd120a0b9426990e908a64314875936d21cd22de02494808f33041c7f6875da1de0a0c84f4757809201421c2c38527011806300875722ea0a0c947475784fe0a148d04601a02a4254140906685f3012476e42e385ee0b8c17c909a877f377417b873682eb02040ba43bb9c761c3a129c65d2ebd07b688c919c80bf18fcc45404980be08a4300804904aa0efc1298bfa83bf026c304945e80931d5c024825307e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x161c46293d9275612dc6a884c901c2237a264c8c50032572488189271b424b6a25bc13302625314a3d8dcb015619fa25ad56d096901760498447274e38541d68201288a5fec0a3902b01aa1ca4bfe894925a612dc00c81570832008402e8926896f54a4c5340d5896e132425b80d50ffe54da06ac4b701aa013ca9b40d5896e111c98c9311083217ac2c38733075a0b7c9f495c929520ebc25d95cb0b0a006403f978b124e035424e82b104d6147c26a84bf23de422413e92c681ab54dc2f58019040201fc00f80e301aa120c12a95751b764c7c28f86cb1866152c61445eb840201fc09890f2896f024c5fd4447888e024c00c855b096e13262dc94132a6d12de00c855b0402132425b81310266504c2c185850cfe53a40c580ab1bde338412a92451205132600c855b2a6e132422380190ab60804a09940f0b0a161c92892eb1b9637340f9816b17ee09546dd931f124e1b2c688971e899300642ad8201099206540c6947d277a06f4a09940f0bd6161c09880190ab65e2ca0586a10ea24eac68089270a3e14fc2a28900899300642ad820100fe007c26481bd038204cc1d89069079e05f2264d3df096f00642ad9536888f00642ad820100fe1ffc1f897eb308243cc2c28587031a12eca7384c8883737d41ef436f92923cb423f849b0c7e1d84b3f84b6841b004400d950a82872434b5d95d080db23ec22d846109864a4a02dc1fb2ef1006603f80192b1e080402d813303960dbc87e814317ca106c5d09857277a429c96e81c1090a0d4404187c1293a083420c806c8837050c03f805b06de04cc0988019091e3d64070841b157a0afa20dc0190126016c099813106de3d64070807f033e43f40a1820104f242dc17c85952f3d050e02d81b717420064247807f026604c4100836f033a050c0f9436f80b604cc0988019091e563c100807f003e07ac0a38149236e106c0db81b30af22e843a382bf07621214739836f281650ccaf2441b80b605ac9d081cb003205a45fb814703d604cc247958f00fe0afc20d93190b0e16e46e58ff5248a0acc4c283511c15106e03f82010032123c0a3805b02d64e8415f81cb17ee007c09991b7028a07acac7841b2f7e26141a88447036a49aa223c05b02d64e84ac78201003201fc24781cb03d6051400f8133236e2fdc15f827908371d54059826106a208367ae8efd0c01072e02d8133026201fc00c848f2b1e007ca07869b2be65c3c9ba9509032a121447381b5036e111ca9397532a9a072c0a2816920d23294c2d829f1d99072e7ac814381c20afa02dc05b0032050c1e78bbe82f338540c589668287524c02dc05b0032123cac7820101265ff40bd820d06ce55141278143090a239c83381cb1bd2106c2ec817888370514bcf900907f24ed20e5c2010286540400c848f01265ff44739067090a05ec127836700b6563c0dc81cb02f2106c26e84c31e0a443220dc3eb098a1e6c46191ee83970064247809302f601fc0a1950103724b4c10097fd11ce419c242824f2a8a0d9ca22820d057e016cac7815707020a7c84f82491a0a01740bcc17905650176ac08f0b2146556c02e41438032024c1068143028a05ec12797fd00b6072cc2d85750793163c72141cb8032123c03f809302f651143a58e7b041a072c6ea8de883970064247807f012605eca22874b1cf60afcac78201076239cc02685752a6d05e688585030d8a2f7c5f68bd517d2421c5f8405d87d6002c26282f12329016e00c958f00421a6a00cc1cb049a072c100805d03d605e403f801f00b61c0c0db81b500320d1470d827880bb072c3818a57188e0f2403f8bc9008a58540dc93a112b6017405b841b040215544a482d31bba563c03f8c19050249e43ed4c47979201fc24d81cb0e06295c4ad820102f2078c70a958f0572311c1d84ca580fe007c223826b20d1311e0e5870314ae256c100817903c6385420d855512920f240ca93a51171306664b8c5919462954067876d074a51425e4c70314ae072c100895b0916155420d89490792563c4d782d2978f33dc39b4a5780fe007c008801b028a3d646b84703839602040e5820100fe362438183450af21d2cc238ba1003e3a144ad81790462050c0229301005a120c0538d6892b701fc00f813302d22c521a2c20100fe007c0f5805b01be0d12381c24d03950f7e03f801f010e020458a43c997f6072e10083c907be072c3ff97fd274e35ec2c18dfe8397080403f83c91b120f7c23a98471742563c0e585dd0e06229448e953d029243f4bfe47039946316452a91c5193d072e1ef81cb2bfe50e412a41cbaf160f24ac7820100fe36241ef847d08ea15e43a3985717421c0c52b9537114a05ac4ad81ca94af563c100807f1b263accb0a81e3029205acc27940b0b1e37fa381c3c930ae611cac781330d361c0a209d1bb00f10f7e1e483df2a6e08042bc874b00fe3624a2284832ff610e402698472b1e050c9d3817b2a321d1cc2b84130a6e384c381d68f135e0fac26d92ac882715e43a58d890906611c5d0957526ca16142ca90e887bf0f24a8c820100fe36242bc874b30ae563c3ff869b135604cc03f801f0262038c24182012b2a0f7c22191b703e50f262aa83c90292104c84746b586ce1a6a1e4ccbb06ce0f2465d958f1a5206543c282010aaa419c35a83c302f605f40db87ff028a37ec5e4870314ae) (ReplayFast.packedGroup 6 0x110400b824b09ee115622a84611e5d13de2b08c9b0aaa158464d844108c7233c91b4441899e118c27b844089f300646a144f7abe65402220c4630b5615942af84411999110e2698eae888311d423c847708c616ac295801707da133c2af84f72a4e14bc2988443088226a43068b0d0d62159cb4e804709f118362af89a90a56133ca5487b12f3616dc27cd105193913de23a84630b5614ac2b0855f09ee600427c98590ea2078c29b8d0d0a222c8a295c5630abe3352231c4cf1de21cfc23b84750c1a12143a1824b002e11842ba84cf09822fa4786852b0aa6118c5cc8f3a8e87133c77887428c1b133c77880170496158c2af882519aa118430648258e7e11d42678ef1002e092cc0098590e861184586473f899e3bc4412873f105660049d28278904b1cfc864852d104a15dc2ba8555229e203427a4825802e092c2b2855f199a11843a1c60d002d1cfe2b285610ac633bc2aa8cf08c1b13047a045ab802e092c230845f1ea111960ca869a88c7092c00b803d104910362aa818f040e06f200bc0170c1a092a00bc5ab099e15942b085630abe16ec00b853d08ca1cfc2318cb7194e32bc4c697f3031e4bfc94e81bd081a5692231c53d2bd6133c20c84628e7f57ac2b285610ac6081c0de818f14ae106424295012a2e33ba232c53d099e119410381bd26fe1214bf54465899e16ec1f889570a7a57ac26784638b76118c27c807d2d35118e29e81c30726092c3a185610ac6157c67e8cd519e2063c2318487091206f46818a79040a5e3c64040178b56133c2dd8ca52fd64c4420c8013002e32b455e842f196a33dc232873b890a155422444658b56133c340873f0e76158c2af8cbb1a0e0e4c38a884108c933de86798011add11962b1855f19aa33c423284870c42340a65dc24b0ac6157c6f4977509f229e405e8cd4996b133c39495d904f12af626785610ac6157c55e87292cce563c6f484f919f92af626785650ac2158c65a86971ade19c486795792aee2af265ac5650ac2158cc008cb5157a156a65ac4cf031e4dd429d4cad899e4c4400a982b0aae361a652c24b1c3e0a0c7a84bc989ae3d4255ec48519dd295ebf584ce8b5716ac12548358832626a344d40f1dc916ae2d5860d94ae3bfa2d5d40f099d092e26785ab1abe092ca078d7e880b1c1434d424b849636142d58d5f099e15942af84d30982365c6c8872f0ce6549c2798dc31b16368c7ac85550c19092e2d58d5f099e092c416883709a613046cb8d910ce6370c6c584371b45092e20288fb07fa35ac1258d1e8c1b114c23e8ccc8497092c6ce44af8cd6045425745ab899e136c6bf97eb1c8e38ec20c8d1f25a236746c283fd02be4532267c4cf106a18342d584dd1abd16ae55e88350c1a16ac68f84270ffd16ae41a860d157a54b46ce84cf1b4616ac3ff84190d8a3614a9d932d11f5183655e84cf0aca013498a8bc929ca0fcc98c84190b421834bef97e909861b1426e8deb1bb236b46e7841d042a00d4b3785c300ae374c34491e097932f2426184ce97932af4a72931517924cbc3ff8419194a34ec6a74ca5957a2f2499787ff08324c5426788fb1e2a0ff426a8c47836a3c425f6c4190ffd2f265e48f411c320a040d98ec8979321ec3e58abd29ca4c5402684cf0ffe4c6420c85a10b0e4f44c1d8bed194a2f247ad8c471e35329655e804d263216843ff8419262a133c7128e0f188f1b14a9d4bed89aa06d46a44bc9850206cc76986a11bae3a1a55ec4cf17da2af45e44c299dd2182421f4bd58152029c5ea4bed97da2af477f81b91d820a047044bfb9a4a37ac6e988fb08a6000a5f6c835099e35fc5f684e51abd2fb641a8d65106a368c14081b71af12fa62b08c9a953f2a7c7454835906a133c5f68be909b218343ff8ef297d32fa441a84cf09b22fec3ff81b7050a3b025fdc4dd17e30a0c6d644058aca158c2024bed89aa133a5f4cabd1dfe20d426784dd0ffe37aa5efc2511aa920d655e84cf106a3bfc20c84251e363d6c1fe85a50d8a166a41acabd099e15942b18835139a295c21284271e2a353c02b83ff105a20dc21d8f292fd2130c26a94131e76557c7a54a57850638224e6c419083e3be241acabd099e15942b1855f0d8a295c20c84211a6e137426184d51b923bb47798bdf1dd210ec41c883510b621f428a89cd02ce5f725efc4752fce57946e14a57899e295c1418e0e94af1b142d5859b07f9209652b882497ab398c0508ee8979313547794abd89b2133a52bd34307f927a63c287d6899f133c7b249678e0248da480c0191d25133e2678e2e904b16b47a244cf92ce27a478184cf0f964cc421b8f330fa22094afe845d1eaa10740da88b891f715942b197ce886f114c21b44cf899e3d7c08385af11f6012c75d83ea899f27a478189012d0609dc1408e7f1dbe06cc1f582f1099e002c54f8f4693d30a0c6d4804d020e23ea480cd591202259e1418da89203011408088fb84ee585473f42d186260b9416848c39d66239c4af4761890a3162373c2c70dce528a381d6331e4e2c322f5c26b1c6e25442c68595028e4b62264d28b2c3a47da25bd6bd17b218a46004447a2b611848b140d5a5061d7202ec05d07e216141f98013088e03543ff8bfb089a12dc00c820100fe31fc8838e031e0227a225bc201274e06ea02ec0d5088e017409881332826503ca9681b70b0a)) (q (ReplayFast.packedGroup 6 0x5c8c40a88190fee1ee407995f107420e2c1878055044656f22e7c3670da2073c34a85cf0386175e4e18f3104f1173e0e786930d2a1c746e892652d7e09e220dd3d3309e106a001c0030dcd0c5600183148b9b000ca4a45ab80061ef21bac00306e9162600187c283af000c0eb456580061d122b1c00310f1158600188728abf1c9438f82488a6337a439495ea8a5f08044db867e8a57159c45b4515ac46408418188f089ff1c7412444fd8206540a267d5eb040205dc0de81e507bd132602a85c5137512ce37b9692895f5e444624463828e2c5222ad25d22be0bcc8fe444386a223c42eb4441849619c434f441d930a0d448ef84330cf224bcc3e8c8484970aec220986505761a5400f86930c721e0c12586d10ad6110437193631ba21bd478f871f2b5e0aec00f8639083a16fc1ae8243024a26e405286c108861f6c738845126d21cd4b1784c9174d110e15d801f091e4b04228963288830d9c125443782d605c44df424ba75e092a20ec24507fe26e2125c6950d261e0c15d801f0c72092435788a3049644dc15d8e6f123a34d4923424b8d5e087615d80a7123a4d0477d92468397063cbb84151923a3a4cbe181cb207631fa050c15512dd01961c385d8802f16dc494859e8013068486e400380ca136c0018017099e00247208ee48013028400b80091a6e040400f83ff008a0194095824d04a238247538ef914761f2c9988bd51ae100260508065099e00cc0a88ef91c12087436b8ea705fa3bfc004973c843b133c33083fc82a3028470480a100ca13147768009043a3bfa004c0a100ca057c01981510aca15843e587d126621eac4b580791c7a002490c8ee9087e182477f41518142019400b85650ac210844e68d37098a00cc0af8eed02a2161477f8e09043a1f2c3e893310f5601e48fc80091851087613b96831cc60c0c1788a9f1d81054605084211a6e054410e8ee91caa398c77f82771c1105462678065098a3bb4339815f0ac6157c0a88838843b3bfc2678065098a3bb4339815f0aca15842b1855f0c1210fc0048e1d0f52054642d95b90a29028600b8151099d01960018017099e01940508dc91b9e05462dd80a588324292050c017034e0194050801702a201fc00f80a5033600a493f40a5802e133c05180a519c236f4979872f1c822f5477684af1d1505460508017009606d4a9c81511dda12fc7794151906a133a050c0030d12133a032c0a1043a005c267867327a2092c032815103b643f2032c017099e19cc9e8824b003e047c0258003014600b403284d3188d054600b815103c643020a8c017099e19cc9e8800303e6054427987551c1e06cc73382731d89092e08f804b0b12066c0d39497252205440f9421d802e041c050841d1a4a37ac125853d043a25844198436883b005c0018dcf07fe01842108045003e158c2af87bb003232bc63f847d1b99028605084c11bb10ffe21080611d250ff62db85cd1dc501a6034801d0096066c0d38f0e82df05bc88094b2820b01fc0b740a1802e13041ff40038ac6110400180a107fa04146a285e71e750416082841d0886000c1fe80a11bca169c27f44438496028220ec017009654e4267867327a20fec00b88ed29521d243a881b3036a1cc434d43fd8006005c1fe81051bca02840da84d31e950ffe26981b51e690ff605083fd265e21ec2e18e59049a04140508017088606d46df410589b602860018455002e3be41fe882d106e2f5405093411a6d028622a8105002d000e1ff8003083a02845ef441d820e005a050c4551dfe23ec4168837002e3acc20e8f2f014239e4b0a804b08c5107600b84cf087260240258bc91bd50ffe00184411e81000e1288002843b005c6e9841d1bbd000e22a8017000634dc082c05711f620c43d681051de606d41ff410588aa005c47d882d106e2f5400b84d7020e5f546e440038882000c08284d30a5d041600185ad0882005c47d932f103e225c22e852b0b56173c10e84cf0b6e005c339859f09b613f42678673043a005c7918ddf0152184c02593d12a4e5f542598531020a27422d5c8fb10621eb400b84cf0c1a1cfc20e85aa8e7f23ec41887ad099e39149e690ff1d551836220852b002d16ae72693cd21fe110a297c0171a8a352420e8d3e8a573cd426d81b51bb113fe00b84fd883a06d45fd43ff9c3a3722001c5650ac616b4229843700064cc41ff881f2cad115626785bb25ae005a220c4c1002e133c25f84c50882503c0da8ef28883005c2678e411b91092e26d8454802f005c26d824b08822fc46f544f78cc60922231c4db1bd511562698dde8883005c125844108aa133c27f867327a213dc23184410aca157c666852b0b56506c0f1852f0ce64f443ac847b09f914be0f285650abe333429784828b57133c27f86730a56118c2af8565199a4f4427b8441287a1d4c30685ab0905183626784ff0ce64f4423185650abe14bc666452b88c6157c2b28ccd099e13fc33993d10a5616ac26784ff0ce64f4423185650abe333427b852b036e339c29e84411eb213cc0a9933909064bcc5b9863d2fe2338c0e98c508b5707ac23e807d0d3514ae27b84412ccd13fe220846309ee157c2b28ccd0a5613fc297c407193913de2b0855f08c611042978cdc895f21442574463888215942b084f7090a14bc66584630aca15842aa8cca8a5f005c22a824a89ef) (q (ReplayFast.packedGroup 6 0x3dac1408f728b9309249678e9c8b7f115c805457d806a5cfa29bc2bb003e0ec463695f88a5753741a844ff9d2606840d6860a89c70bf46b144cb865e07ca258d2cf0a6e12c497f41218256250c011826502410c864c595be824b0adc083812485b7468c8d3412580fe049415782db06d20c845ed810b05f10b6e0cb8278824b065c33a86d10ef60d7416e812500463e2a16ac42d12f2138a0cbc4cb0cea58dc16a8049167e065c16d822109c70244216810b01fa1224014967d03e50b6e1d68d2c85ab132c33a85bb05aa0b6c16e42d58cea1a74359835d05aa628a265c0490e521c9411096e5064d11162be8f6c8647495c26290de861f3ecc4c38d211b1e1e8c3d6932f1102027c71985a922750b6e00a931085ab180c59f4221847e19d41d682df05b6008c392871f075e563c11083230faa2f1432e93be844308fc1d6867505be008c16d801526423cac024958f044235c49444265853a09a211fd58f009208fc990867505b64a2433a823f05be06247958eb31c2908fe11f85850cea51ec37b818d061e111413282d4888b081415683551e990b5616a8049077f563c58f42d5877e0124187836905aa19d425d958f2cce49341e8d3fd29e90c361d0830c877f0c3c024931d06d10c3e0c686f728f608fc2db85850092563c33a822123360994a60830f077e09141e88261088a584416e81c51556005458f93fb291e37c47274445a88e5544a7a43d1a8f6563c78b826d2b2e008c8d282dc877f466c9228255057e0f443be832b076b1974124430f823a04d44e1804723ad0996100940719c256fa11fc049298504f603f977f057d0126349869501ba1ca409e823f047201241b38265054e3c741019223046e191471842a78576007c31c426581ba0eb411f812b0e3e1a4c34a82650c7644da132d66701ba1a54349823f04720124121824d0dae0eb4095813d0e521b0478e80e90406099407e8fb31622261cb2e808d09a613048df42658d2a1a4c11f823901ba3c741019667027a0ebc02480fd2cba503c298952f06ce0cec31683932b1e07bcac9944f0c4a58ca024c0dd0d2a1a4c11f8239075a1d6409e87290e3e0ebc3bd958f3146012432d86032446599cbf588a5242908fe09e80dd0e521c7c6e886950abe1dec295826504621ac445183ad2b1e08fc1538e47114a58ca153c2552e3a4adc1878618847f04f406e87290e3e374434a855f0ef614ac1328231075a228c35883af2b1e08fa132c77b11460eb41d7958f03520674153807f026204cc3a6801f256e60a43d882551bce09941588619088a1272153c0110d620ed411fd3bb263e08fc15343b58d6241e44aa92b703d6186414e89508023004400d801d0e9a350a1c5c02930250a9e49f8501173508fe0f7893f0692140455a413d81ba1a4c34a823f0472157c357813d048a00949a0413d81ba1dec38f86950d2608fc11c852b1ba20abc2af8291027a4adc0d9817b248a3f9c30c8e77242610e211fc0dd034206b438f877b047e14ac6e888a30496379c78e80ff04a908fe06e83af0d261a54083801f0c720afa11cc291027a499211bc0132bbd04ae14f96be81bb1dec06e905f28f6531437b812b014e06bc9a096a30a56374412488a304aa1abcadf82a71b7104ae3bd936701ba5314b83869322260654a3d86f7039e1a54ac7812b25e63ad46a194131dde4a6c02392a50b924ed463f412b81ba1a4c0c686f7039e1a54ac7960d025637449528639093904ae06e818d2c1a47d43bd9367298a5c1c349911320be14f40ca86f7039e1a54ac783b530621accb7880152622393c49f81ef272e0efc0cc40dd839e1a4c34a812b2336037411b81c30e3a08fc11c838b076b1b3c32d8fdb20690e2ec1882550d6609e4187d2451bc508e609580dd046e14c411c958f04a253542b4812b2b1e1dec9b3919b01ba08dc298823904a2535412289531a5a477404593111c9e24fc5e38198847f04ac3bd80dd046e14c40e1823926ce073c101960d257660ac298952f03161c7434a958f055e09a411f8759256e186429684890ad108fe34986950ef6628c1248603254a31fa11cd80707be50da11bc0dd0256073c34986950ef608dc11c807f026608fc38e824924ca18e478e423f839e1d3c27180810be208fc12a4239846e03740e786950bad08de79580dd02561dec9b381cf0d2a1d443ac86b1256e1abc367948f0d66504c0cf81ab046e350c4aa81eb181a453c30c42378356067c03f813102661d3400d9829076a095412082b1248a186483d84450935037609581cf0ef603740da948f0e621bcc349869521ee628a06ec0dd048a037409581072336073c34a82470496405c15f823521ce08dc11c874f1b3e37c4358817b20710376187812b2336073c06e81070d261a543bd82550d9e25dc15f90f724ca1bcc734861881bb0c3c09586930d2a03740e7930301fe466c9a080a321ee092c26540dd81fe163437993411cde037489b8f1c861f04acaa495cd0536029c75b934104a904ae1b185cf02560c3c74895cc861f1b5c1258107061d0d4e3ed84db04f60d4a187c6d1039e1a4c34a877b057e43a493284ff1be904ae36b85cf049602dc1b18243049a0d9c368833b0ef64d9c0e786950d02563c0958d431386549c0da959b0336012c0d38f310e9e60b408c89a50b7e03e406390e1057e0a44738959303de) (ReplayFast.packedGroup 6 0x209698f81b322610106021981a807f010401f962a900f4ca421e47d1a846070a3e1c7730eda34623decf05172e42b413a90be8f430c2427180988f3301644a58e1c8f2f08249644765a0824cd23a7c2d92f7a0b723a2c24906fa250a032c065060d1d0e181830507d51cfe3d0897908591cc604987c08e3f0afc12389d289e3500427887988e3b0ce41b44535b01a14d2373cb35154e505c56f46d79f6e3db235ec95b100d1916362820929ed0266269809909ae497204cc645084a109c20c92611f864594269815f2496015c70e80990f462424997809f03aa4962322c64529ca3f0a322ce3b00de498c269815f02f61b7c57a8aff2aca49642009461249e116c82c44d3a1be1af47f584d3213a06e432244d389a63fac35ed09d0506437a269d0db0d7a134c86b46bda1be041c0269615217609dc84e46899c5a55aa33fc0a90cb701349a4464585024352320c379121118ee89c81f28c2b0de4ae680a70b2a09940d68ed88b37166c04f460d8d220faa2eac6d10abe1a4c34a9264807b00f401b80431ed50cce99d84170baa0cca2c6c0bd28a513f660a833f15e50e661cc82128297052c19d80490dbe08de11b8603029508de0a580490ef60cec8cd86dd0d662b120a5c33b2336563c0a590e1046e0e4c92089312e0a02f427e82b1152251b43db8817298e591a27ec33b2336563c0a5858d057e369458f423f884e614a11bc6150676466cac7814b126249042c6854b0e66275ca47823f17b6578c19a823703b613f211bd62530e2076c0f592f10eaa613a0a5c58d0676466cac78203248224c42a582af02962f6c11b860d09fb5504135984c846f0cecac7858d032e4cec58f414b8676466cac789310b1a18ec306958f02961af458f414b875a080cac796ad2bc6052c11b8641033a13f40278765066a23cc9908f088c83080cac781bd031e469231dc7330c2b0cec2c6958f0c1b155c8d245e78e3a1c8c124414b9c2e052ca4b458d8676466c5554539968e3a345a144f58ef601243eb44c5849a1d5a221d37d123511067fe912d050a447a21cc6ff275d10de03f80930c060d943e093af1bcd107620e83a508471cf4bae441d8c4650d21c5d5d3074e4e64a794381b09633642808ce48497092c26284db1fa5092e7c684c11f1d087e10581472b8508762af83811ba103161fd93388143031424680a08397041c13c40c5849e0adc0838c7f08ee11ec71a8251091a190403f80c5043a3ac481b81cb0ce62294c009632843b5ba487a8e0d0e1d072e3208753206e3ac495286732af1031610f8911263e059c47240a1855e0aec12796a718fe0aecac796d92d6a1a7c81b400983960aec05080c506ce0d8c33080090f06007cb21865d048626e410e824b0da20ec481693530b7605442168568843b028415d81b91d6603141b189650cc21e0c36c95870d5a4fa4a058dd50845072e12680c482a360043399674818b02844b286610576562c36f93af0d5a1abc12582b91d660874a0540a18562198415d80a1123a363412a82bb0cc20284ba693af12ca562c357821d29ba3acc36f824b0d620ae49a08e6f02a2072c049848f084e156c31d98650715028612680a1091e03141b3833b05722594158866100121e0c15d801f016e10b40268797086e585448e8eb308721eec698815512de1104ac387330a721072220cdd10b76110221bc2b524f5028632e80c518fe0d9c3c182bb2b1e540446180a0818b259415880090f060aec31e903b018a3acc026804b1a62193c1a942b5885a16ec88440a18012600415d986528c23acc48e8437056a0d6405044379486455c3ae44238f061b64bed86ad1c8510560319888870f1dcc02d40698cc601a415d891d090e47e4054937f0c1a1634682841709e2269c158896e80d30ac420c82bb0cc6197448e8069090e002421b80e7070e39dc6828bc508850e1e00484210832121c2478069082a197433184370576247407385e7070e06bc0d184f513920d4a1c3d7fd05763acc1c3864f2a923c5c87884228c27517446845e78576247420b858d308a0d4a21bc0a7083219740348009086e1754221c35303721aec2af869a886f0ae420a84190576247403484870842002420b97fd06d2029c05181531cee0d4a20ac069091e121c20c842100120aec923817b2802105400980a3014e02a4158879909e63fb473b8386882b121c20c8421248e500420f940300d205ec24780090576197433182b10f32039c27884f31cee37c4306824913920e1a1c5d1d511e240840b09142870f11445864069890e108415d804b00d2491c0629401034e24ec27982b10f3101a602582bb018a00ae05184371385002601584870012012c0d3819b07165eb403481eb02d63b9a034c2bb21f900ae330878305760024015860d00d2012c36c958b049606d40d3819b036654248838c7f08fa58541c381f3130a05ac15c95392f66110a015c01f0d5e00aa034c01f08324c5485288350b061b64015c0690bcd00263308009090e184cc09899304964dd420b85b50c2a0aec1588353037206b40158f568013184c30a85b50f06179c36c824b26ea10541a981b9001200ae279802a8c2b029c30a84873026264c125970f3089185605387832bd2179c1248615308918ee8988a8503d26132309c2bb1239183673491f88bcf1d4435890bc8baf551c36f45cf9efe)))) (q (q (ReplayFast.packedGroup 6 0x960988133003201fc00f8025012602044ad80e3093100969768025003208049bb9134804b1f0400c820126ee164c0088255004a004403f82bf248a2092012c011056226ec75e40118cc22b2c04986032f16093c12380112efe04c409982010f821d3403f8db126ee4f0400c801f14fa164c0129131014e393a012c5930bba06dc0d980250166420cc2989e0804b0aac98f862d0e9630cc1a0959f25fa14fc680401195960804049824f26ee05f43e0813102661d34123978b0bfa17cc30186610bba006403f801f0d3600446d8802505f6249c96d83b104c23a9217dc78f295a402433e82610c5a0e3c0db81b31b6629f498f8c330682567c619850d1a21004656586030d360804049824f26ee05f409881330f821d34123978b00320ab400889c705f60b64054892729a606dc1c9869b124e11541f3909909aa1e6a17dc69b0266006403f801f20d206cca69892680231a6c10093770f82004409881330e9a00640538ad7036e249c727860105fe1364c2982fa95af0804a3e85eb214d2b2e33080191ca52b1e28b989c92af0e4ca6e9680928325044bf48cf919e5cb2402c95717b505d61ae8804828b05140ba4ab58b4a33ea03ac21700e926a603f8ab492f30a6c86240b19cd202c22bec01312f109961d689a8815702ac13243ff808615f2080c10107fd079e2dd969a83b307640f340af83ca02ba31ec2bb0c790e2619f88fe870753740c6867d071105b60b68382957b36541244ab583ba434a558c77b1be502be0ec80ae8c8319041834a9f9a620cac3a24a9b85d20c0484d4a5787d6002c173890887cf0f9c98f45e9879e0d162f49099068a405251dc62113f715444f5d5a92eb91bce14f826f0de609224e9c76b252923fe47f8b0f13a62b941d289eb13a62b944e69397161127ae47f8b0f139a153458449d3939a2c2447f8b0f0a9a273458488ff161e23ac58582b713f64dc455849cd95ea273457282ad09222a6c4fd88ff161e23ac5858af5090a2c0c31989cd15ca574c4448885110e4dec311878d0ed2505c9ce8ad704ae273c49c8b0706c63bf4bdd49cd95ea23ac58588ff161e188c1d289cd13f622f42428b02939b124457a49bfa8d2071c58248ff95ea563c586958f00922c243bd86032fb223fa4d4d4c505760884a3f498f9aa2412a475c2b90e0723ac19d8af5131e1c0a475c98f161a263c5848ae526be206443688ff15ea2b944c78b090ef2198415d89fb03f623ac31c89a90ae518e635898430f064b044f686950c7209224d4c54d161d263e2478af49073057c269473190721cc44c78b0c8e630ac44d48093177e1cc492389bba826160c100978b1205263e4c7848f13535394929498f9072123cb9c48399c7620e469386ad0dbe012490e48399c76263c36f940f084e05ec20c88392c65269e2878ae482bb261c98f815d0f79263e71a97eb0dbd263687888728b9f173c6ed828304fe3f324bcc023014e27724bbc0cd2c0251444b0c7b30e7250ba4aed5b3166a0d2c55f495589b6134a41bc4d3060648f2416c30105fe42b23e1c0450366440401645f9819a07ec3bb97890bf220442ee937b12ba09521b8c22906e11e4eb2695b315760d2c59845c983f607d457743418b9230445de83411921172661b8b9e89f32b44a1587c288f33afc4f58ac684eb423413a91f288575b04b19434585d240020c9c4770b91046ec0c90fb09ba4ab204ac02f012a00f49888095068a046c80a80351f01046e1a2842b006a046c261900c823710ac01a8345007202540c9811b007a00bc08f927b0ffe11e420084d5201d11e624384892fa510ae04a803903260d14360803d17da3dac2d98f7d08da1e4c7bb4345807211b404a8193007a00c401d8fad1f520d1420c8fa11f564c8c416883708763e8c2618fa508023eb426a8fa6868b025401c87ff0079064ea96803c8237025401e8039090a1ffa01ec03d1e323e7c0189006812b046c2428109049a00e401784f9012a0d144aa411b849a2584084811b255610ac9d78bf7084e00e408c811f003a008c00f802f12ae01240c98479089a3d646ad4193805e064cabc8977114a044208dc24d0072258408d83450f610bee8c082fb22cd25de4bb906d007645ea4bbc0431ea525be0248bf692c3042401c802f003e038c09a816982d20f7a4abc0492e1d25564ad80949297160c2c786af314500e6565803925a654a44a590eb159600e42eb92d292972b2c01c842725a500e6ac4900700724282420c0130036270c68d4455908211524a1d7fd226924be0d9801f008a13fc1268d70922f263c48b8f89020e375426d8fbe922f3f0414081b31f791b7612493af1d9a1b7231fc6b3255d12ee6d584ba824759fc091463d8c7e18f4b3f45ad8b5a553c99a91f10fb124463d1881f2f9a02f41f748fb8eda5fb4bf1402d839e029c0cd81a7020600b4700829d057923ce70586df245523b63ae91fb05fa0b9c8a348e5ace2234646796772339233e14092e691871d748ec911487b74e841ed8e52916f05ec0e7892b008a35c23f6c675032e1a7a0efc0310b46077a2c4c5890fda0a5a451c1472c21225e105821f208e56fa43cc07f1d8521ce1e795f882e305ac0b882f885bf008c72482de900b180c402485b97c2245c5fc4851870202f453e4841867642648a84839ac3210b241ac069085920ce0ce81a903e5) (q (ReplayFast.packedGroup 6 0x180c35186db05f615a236dc6a3049e276c49f46cd907217a235fc1070e1d1af607298668d47093c0088cf48d1f1a9c34742398d2608e42b5468f8d9a226c783467d9c7233da33cc4852c8909ee13d875c8c7b18cc9b9943a807f00fc8504611a91e15fa2fec6350ede195a2f9ca832ce917a67cd89171ee116fe72189ab023e1aea2ccc83322050f961f2889129f5164e067890682f300440bc458b8a9e4c1a2c1c76b0a9e4c12262c69b098914fe30183631ecd14d60088bbe8a5f00449b7451f8b8a50c227bc011125512f625e84958092198424a9587268912560248661092a06c4ad78df8892b1974ac782b1057231fc29e80490ef612cc004866112da572436f9587095e0cec3ea8495136913d61b384f489a34b0402497a681130044a9b40838106022435e44cf80225ff225dc4a1220e13da25cc59924c5126600889ac8903247448044458bd24b92214c42912e510f6008817a886f00644e6442985b218f4815441780225fea205c6f90dfa446207fc79b0506544a048cc05158214246034043a9ca0244956804301fe05bc425404384a2425404892cd0086042412694f70dbe02f452e4043a55a4684021817f07de208443e82452386580c205409181224682205c24d24c50246049809104a24b32048c091255a093493185dd084253dc95984db11d20fac84c808b1d69024612692630122225421494f725664b341ed953b10f64cbc985824523864d3c46b890f09ce12e496343db8b5e5d3a1e4ccc3069e318a17ac2f521210d0608e801129a10c3e36f82b285f7093cc2a42e98d625aba13ac3d3057d08c64848a5705fe2a6a091c1230975074e5028a0913ea074c4f741bf802208040df420da74208140c78845005606fa0cec011004105a60b48019002200846304169803205a20bec011046105a60b48c8c82db41049e24169803231bc00c807f149e02f45dd80110d8205b40be819d072605a464787290aae1a3c447805d20e506760088e151bd2601c1ef93a682fb05b400c81a3135237349f9416d803201fc52780bd17760044100816b072605a464783ad02da31043128c8b0efa05c40d089a91b9a33846408c33181e5b2c63088010ff61ee440580f1295e01bc643817b2cce1bd412784870ca21cfc42f41718022133a0b6c16b0022133c1d68c4107260044100807f149e2eec0d089a91b9a33846408c33181e5b2c40087fb0f721f8c078828d00de095c12c817b16ba0ac49df416b8022613c6fa83df2ff505a605e862900fe007c00c820100223cf45dd81690e3222ac45487b910861f9407892f908d60a34037842f07da095cb5c84db288a05dc0bd83eb2b7e05b40dc922882d31c1400c93ea82674e8c099402b820e00acbea40058b8a0014a18413dab220da2099cf7b1faa3f72098c4570879041603f801f04190386110869a815b42641a2879b05d21a8a012ccff04ea09dc14190328023004401280ad036a09e2012c131026600940b580ad1eb2038410089b70b160412056c011004a0d840b58367026204cc100807f21fa4ef409e82b1015a1a6c1a882790c0214bc9dd8efd0b0a504c7ae413d8022080403f802502d643f42408278820b0044012816b02e60d6c0988133040214bc4a88595031a5e7c1c640ad802200940b58367026204cc39989d7027a090c5ed852f13b900460128def00fe007c0ce8201020a00a493f80ad026604c40b58d6d0486038c0d981b706c205cc1ad8367002200640ab8c7f083200f4ba088a5093a1934331865d0c2205a42de869b0e0a3ecc4c38b11278a11120b4c8a500fe007c0b4895f02e214dc20b96fb1d9505c62058380820b009403f801f026204cc6f780e302e6004400c8105015a31fc21695a10895041603f8131026600946f780e1033a06cc0db816b02e60d6c1b380110032055c08283ad283604f405594ad0c9a1df40b8842d0cba3f4474a8ee1124e0e044288987061e147cb2480350b7d05c632e8e952269041601281b7026204cc6f780e106ce01fc00f80e3033a06cc1b0835b003204120b4c07f003e14d49f38d2a820b1a6c1c9816b067601fc43c83b10cc61974a168d311d2a1afc0b8892714fa147c428867927d5009601282ad004a0044100810507b6024cbc5825502fa554c2c191930859041601282b9002204c40998019040206743a68169020a5e2c12a96f702f905a60988133040206743a68025057200640b48105812604120b4c025036e5dfc0b4869b002204c4100978b26ee09541e4817c82d300941af9753033a1e1c15682b9002204c409980190402252c21b874d0932041666987b0804b04c40128011020a1344100804900fe5eac0ca8133076203840b493771c261f04922825506a24ebca5682fb00320ac42508341085a10262dd91928683007ca008419081227540da95771a1e23c4088410584020044012894b032a134479593ff02fa0d04b8783b104d6095408282788933067448182548683012425786da85f70d0401281950022006403f84d100920bec5fe8bc1146a0d44a10434186821c1401281950022006403f84d10d020bec1a884990dd64e5c5d244998ed61c54455886d093261a42b94499915a206c0ff8ad086831c1401281950022006403f8a2f17762ea461d876d0dd6134434082fb0e2a476c45642fb803255820bec9030efe0902059c20102f9) (ReplayFast.packedGroup 6 0xf0407b83470a72034c3ba97870452614a298c1f100fe2c7a294c6330c6a2e02028c05103e201fc15d90ee80a30d2c1638e3b00a21b7a293d7651a165b1a248d66b2cb112365b889a118ee142466444718c4633421a5c10b01fa041ca07834b0a6207cc0c78189058e01fc024841903e260ac70243c98eba057c2e743718d6205421a5cd87020e0adca0785bb058e12240f8834b0ab65dd43f687af07610d2e083940f038657ac07e82b7189d0b1e16381092fd61d5a163ce3b03e201fcbf58e1083e30adc24882af03e22d8c2468c970c6e0b1c15d958f135d0b1e15d8c9f18b201fc47f81f71cb65d6a0f8c1f1020e12341e4820f055e01fc24885291532123457b80d3058e0aec15b8ae32dbe2bf40f88109069610bcbc183710c790d2e248807f058e14a457f82b715c60d2c1e482af020e1234084918d0a6611c46f685268a530f240f8810702124734084848d020e07c4415843887930b1c0f882af020e124415b848d02120aec71d825504525f142938529079218943ff8ea08a530aec07485290c4a59e2294d25f1f82492482b91630b5200c4b1d850b00ed149e03f82bb15c62bdc57e8a992dbe443a238c17f046e5d02163c2c703e2124415b807f158a112e79286b3002e5432163c1f1020e123410781f11c761a5c36f420f8e1e07e6415931e83e31244293807f1966123415b8491055e04243ab8527058e041c29497eb0aea0cec107807f06ba1b44225847103f217cc0f881b7100a270c13682788be701fc15d8ae315ee2bf41d08a1688e301fc15d84710c4a2bf2238c2bb0a0a563c6a3444b80fe3984734844b1c9622c2163c33b00fe0aec47f8c9912fa26045b18c9718b2327c0fb86590a1618d4069975b102a206465089a30b461ff4426835d08e2515c60b8bc30c12170ca4d82c71a4514a61079797313e1a6c3ab45278a4e12440848757056e123403f83692656049434d452782121d5c157820f0922123415d87850da25e5c29382492db2395c29485f31225149e3ab82bb0f0a083cbcb86d1049e56bc36b85272f42244a36bc75726ea350200dd0c90a5a1124406914f03e6006c0118abc8da70824b2f406d9c0e01b4ba246cf84fe0a0c16981b70d9b49bc26092808d475d14703828317fd1a7e7b686d71f611a5e24897ea8d1f0ea4939467d9666143c68a46738022052a32bc0111d69183608e8379035202ac4c582d88bf307dc4f545cb8cc220d22dbc88f214213748c0456b97762fbc4a28b3c8ad321dc8b14447850639741fec2fd05ca434211cc12d0c19078e4a4892281430a7c4b140178b6e005c33081e30142073c1fe869d17b619cc867423784721a8c00b8491163e093c2db80170cc2041c05081cf07fa1a8c33e82371c9d0c8e2239002847308e400b86610b6e39f42e590cb01420ff4351898319662794b3a4239802e1a8ca7a40a1802e19844a0824f002e091c0f1960b01421a8c55583230ad2122411c80a10cc2005c35185dd0ad623fcb90972b0a2627122b5c24f0d460c8c2b48107084a08e400b83930142414c29e93972c8d0c8e2b48107049e16dc00b8661048e078cb0584250472028435186810bba0d1c2fc90530ad61ca471c9389064517e61a38b1b2e4233943478c228ad31a8c00b8239161a08e435180a1002e15a4b23456b849e06dc0d990528ad3198411c80170d4658e411c86a3014243841c985dd2856205c44686250ca5078e0f18239802e47a2050c2ad047215a43c680a08ad3078c15b86610472007c00b83fd0b6e19f22b3c6970b2a19c433a96068473093c8cd41e3802e1a8c58f41c982ce173a050c661002e16dc34b897f090a395a00bc6610472028400b82510c06093c2db81c90ace3a840f186f917424e84bf587290fda1a7c3398bc7096d072605086030942180c1279509093606dc0e489db057d159e12786cc8473028412785f10da61b3c36e829f057e24e409540a18be2028400b8251049e08e40e581b30873261c0b3931e8143180c36786d3049e028436e4239802e17c41288603049e041c0508ecd02b9005e3518603002e08e415b82af0ad2012421c8af311c62a5ca0b8ad50dfe02842b34439809210e4af0456995de01245998439874a4e5c17dc54f11fd08e600b856f03c7180c25041c98be21b3c369824f26a2192436e40178c06005c0e481e3056e12820f1c6030d46005c0e48b2b11ee0e4c2f882510d9e093c2db85dd15da078c15780a11546159c372843914ca2b6a0f1cb2b15da1ddc47b8a030bf25e24551881704722234b4c8b2e839316dca8487ed036e180c71a8049049e533c33982d3178e37f200bc2fb002e16540f180e90be2180c36785b72e1e073cbe8856a802f078c36d81cf049e4e842b485f1048e1b3c36986a30b6e1a042ee90f71d6230b400b86750c5a1bf432b8af3262e222444287150392450a38ad3a1275a239c57546578eee0cf432b8ad311260e8c8ed46fd957e471455641e38ad2093c9d081cf0be2091c30186cf0da61a8c2db81e3185a005c050894683c715a412793a1048e180c3518eb703c6072c4a341e39d6e093c2db8d4d1a96078ca398d748df30afc9a8849a8db715a412793a10be2091c30186a30d9e093c2db981d1a9a352c61681e31aea3adca394569849e17c436786d30ad10bee2f886cf0da6093c17d8569a262393cb5986dc85f7))) (q (ReplayFast.packedGroup 6 0x2d8c98f886104ae184a19bc7c300560952192c15f27890bee6e8869a80ff327c65e807f032a12f4624839919890bb60288a4685c70ee42c442bd80a208cc04382be84670a4411992e900325e02119c2bd04650b56008933e857b15bc715833b1b4a44d2119c50d16d5021e15e808704660ac4b6d8b6a8467021c16a82b116d1021e17182d51b6e38ac1198147057a19344c8833b05da07ec17d806f0102021c97d87b7102e2b441c980111aa635c217dc33b04664bb471542ed98ca31742838c6085c70b5415e82bb1f750b5600c8233857a0b5415e93b305765cec0fd96551c560ac46cc83110676122c89e8637019a198415d864d017a51b43d9937b108e227414b9457045201642e3823304ae4c2c43d8255090236047198fb285ab3194571850b18b90af615e82d5091653d216ace2b06760cda15ec33b1c56582c0a980111ab90abe1d282128513316c9fb9484847b270c68e423780225a5a101c58f047a1a820f8c0cd019e2d920e7d889300d072e8aa94b082130ac4aa9406b80d65002083c8ed05c6134c18182ed228903f63d084d281f71b4436a85bb0bce24a4b8793750b3d036e2d983da81af0d9c06d860301ad036e06b84090dbd035e06b86df313616ec1fb817a81af16e41fa817b2a52175a060c2c3067a0e541b99522811b223c87c4077b04a009a028c0db03e201fc06b8b0d00fe036c06b88ff0a1e02343bd807f01b6035c47f8077018201440f882bb17ae338c32c83a11022202407d853d2b965e9c82f86e50dea080c6288a6519ba041c07e8b73295e3fec6118257039e4c7c15584df064a166207dc0db018201fc06b88ff057607c46718659102220245eb83a1011a1dec03b84b3020e03f462880fb2f4e1bd466e8ffb04ae009207dc55719ba04b428294af19aa308c0a9828881af01dc04680510212041c3ab80fa80ef0234024853100ee072c15d81f101ae344a07dd053263e576435f40d783e20aec03f8511165501de06d8077091203040f881cb01ae189450b97cb055e2dea06bc1cb01b601dc24480c1056e07c403f82bb0c4a0e8406b80fa8397036c06088b30a7214f403b8489011a0adc028810900fe080c9bf8107046e070482987210e4a0b541b440db811a01fc0a540c1811a041c10181cb03e20adc028807f18de0304aa088a505f64eec06d40c1811a072c0f882b7057a03f403f820301810af615d82b703e2322c6378625020e01fc5dd8aed025a014474490fb1ff2117c88895d90f79072e03f850f11fe01fc15b808d00a207c415e854b0406041c07e82fb018306dc0e580c12c8d0beeaa088a52776009215ec50f00fe0adc15d8aef0c4a023402881f12c8e012408d42898b323a5c3ae41cf8092572c3bd8e28818301243bd84b302560af42cc89c31a8612bc55e86f328e9023604682b703e201fc06081cf150a0adc03f89a6839f030404681cf06922f740e783a501820d2404682b703e202d20e7c08d00fe23fa060c07f03e2023415b8b1b11fe030415d850f193a31bc671938909125d743198ccc8183030404682b72eb1042e0c683508183023415b81f12ac2030207dc85b17750306bf08bb3074a2f72046c08d03e201fc06080e997fa030e2878abe8183023415d84b7055e0adc0f8807f01ae0aec07480c117762ef459b854f0c6a43b2060c3a5042615aa046c08d00a203040618629074e48f408386bf20a64c7c0db85251e25030e060808d056e014406181070d7e4c7c415848918cd030e0f8807f057619f41d080c1011a0adc0288625283a48f440981070fc6414c82b931f036e095c7138447051103060f8807f057603040618349074219dc5978b33272e0abc17d40c380fe0adc0f881cf191d030615b81f1057603041a480fb19160f04060834905760adc0f880fb19161da41d38629018503ee28780c1856e07c403f82bb01822bbc07d8635055e2a5a07dcaed0a9e1a441c540c1874e18a40f8807f05761db41098b2b0182030eae98889110a5a12060c07f0c6a0abc551408d898a1b0402881f1021201fc15d80e901824e24083810b01f612c43ab8237055e090c04692171d2222949eb80c304d609b417c842d21ca13ccb77408d8d3e2c447d9808d130d12c61ae84c484a709845e240fb821603f4084835d2b7e1d5a061c2b703e201fc15d8afb18c2330465e8a430bf1030634b82bb056e0644262805103e201fc9f581ef0d62030408388a5211a1f4483c9199004a09fcbb9957513b220ac72a9287049e08740c789b90b7a12c2060c07f056e1a5c0e781f103de131406080c301f60ec20e7c50f15e503ee15b81f100fe07bc9f582bb032203ec2878aee81f707c42ad87010406014408480e901fa3a5c0a98757127a1a0411b970f1ba20abc12192172e8218b41298533231a0e2c9a540c3818207c4abd8203021201fc42081cb01fa07cc0a987572b7e0abc32740c181f606e406180c11be2073c88d46978676266231ed767263d17ceb8c86528a73014408393d6865b1894196453183e239921e0c635055e2d721a5c62318490bee03f81ff128a0bec55443478a1e32f2193d5831eb90b1e8728bc481ef505c56d407783e20c9a028c10901d238ec1638419069601443ab94f701ee497c7e0924924c6169403b803522c503de1638e3b0696014408487570dbe12240f8807f05760adc15785313076) (q (ReplayFast.packedGroup 6 0x1abc35980090ada5d0400e806700c63b74c238577120614b402982bb1eb21cdc6ee824b1b061b3c7448c18856f0ac415b849516d90ade15d82b114220ae45aa81fb12360e9440c87b916c602f41098a3316d2122c5b2412580fe0e9415d82b1024a054c1098a5b2ed62da20a9c3a5078632742a692ee824b01fc0a982b10f06049433081f72de620449bd88191322122c15b8c1716c6325c1a1813b18ee5564b758257030231140fb96f3102a1fdc3828bc30a0a04b43488c99061a1ac405f82c111ce5e849ba8ea4856f01fc15d82b12de6204c44288190f720e943b686292d0a0d1a0a9c07f03ee5bcc40c87b9074a0aecb9b815314ba02f41098a33197e122c6544153874a07dcb7988132e6e18a44429668824b07dc0ab807f024a054c37596f310224dec1d282b70c520e6215bd0f509160ac464b96eb16c5054e03f8157024a1c1415d82b70c523114650850b031a32640a98bc321ea122c10382b103e61a6cb67823d04710ade0fb8125074a0adc1cccc132e010d1e6fb8a272c022ce215bc125074a0f0c15b807f03ee049418886612de6204c44283a50e0a0d1c383869b259a010c8e187651fc10d1e382968f0e310ade03f80870576101415b8707048648f492d81b90732458c82b84d3061237da15bc24324c504964b2807f868e2bf415b807f0f0a04945e6812d084a318c1a4850509a632c44e197b70d6254244738c9f1d3a06d41dd4425868e2bf45e6812d056e01fc09293a1084a134c0db9508884b049415b807f179a0d1c57e833f0896306a1cac0172f6d0d1e00c807f997a0d1c65e82b7024a01fc1ca850119610e563c3851c80ff0adc03f8c62856f330c15b80190a1a32f21a3c50f15f904960928cbd0a1a0d1c661836715f904961ca8785024a0cec1e78c630032563c57e8cc503ee239c64f93db19710e5600c82b7acf22bf2092c125003232f415b97530a1a330a15bc125003232f419d8c631332327a092cbcd15fa049415b8c63084a331411c802b07291096ac78346872b07dc34883a308490ade57e83632cf1049657e812518c60adc1ca847986c61a6a1cad58f097a58d2092cbcd025a04943ae802b08f104961ca83a318923314a628125044111e60fb8681084b0d1c5f2958f197233142a388fa88370cec0a5867327a50f6ea6283ad04421cca1e0c05109410d2e00b8254866f0a0413f907086430d2c61343138f0a507a107c0110835048e8b981232fd6048c3ff8e3b0625048ea728f9d084a066c2d18337200a00c420c916912d245641e0887f041e048c8b6420f8486066ca728f9d223e60fc3cc9175281e1d72091d4e51f3a10940cd8337200a10648b483c10fb211e4190864d0062168c1078051080245ac22d809b0c121a24236849d0aea15dc1ed81232a66145c4034479852209f4ab891330536447a1edc19b0a0a3a621e0c20f29ca109420c9169066e40140cd8f9d105e20eca99809f09ce45b4200916b096a116c5634321884a066c20c91690b4621fc719420fa2de0c84a098337041e401219bc4250336168c20c9169066e45bc19092d6866f3904bfa819b29ca3e740da875d006624da190c5bb09aa45d2189d175033653947ce875d11e6483c121911e85a350b45e793812931066e0cd80b72ce1083e05b81c28337418c0cd923b041e00ac3ae420f841e49b472084dd2519083e107822d89b61d72107c19b005648ea0cdc14f0eba066c26d926c834f07ec2f9419b8336053c19d97eb11e5066e94594e51f96106493a8057029e1d74b769170829f239419d814f0e6a4a2a0ccc24d023d05860af875c829f45c43e18fcb006a00b494581a70336014c4e891b122e216bc91d80f9044e053c3e5920926161fcc189822d05a20a441b59548829f233c053804b0206069c0cd89d1066d03e646780a722e20584025802b24760b9417f9209251a040c05792f3029e03e48608221280e018c31f8d6e82c3233c8b8875d2c5e0bf418480af24764a3433a81612c2603e20b0c2fd24760c249468dd524da058419081db1be2138494241618cea501c2c28e910d3900b6025802c823f047c0498080823f0ae408f83db03f219840b08783090e267c0048427041e58ca0b0c11f07b6121c0b081f9057601bc47f972105620664289877914d25284a83419999ca0f04533416183f2591c0b08199056505861ed81f9057643843268f0710321ee40b0819987b6109c24382bb0742083c73791d5037248ca0b0c06f10925b242898bee823f07e415d814b057243841588245023e24c4b828aab24822a4405e960b019a160c293411f8cc2198c15c82b107b6022c213848703f2267c0048965127e11e408f8023026a0dcc41591870331047e04582bb003e02143dd95510ba204340b0811f02323d647844161ae820dcc4158e89231a461c0b0930c88bf454c223d043050648b2204cff705064452105c20b0bd50fde1bc812087eb065c34d43c1ae1a1c6a040c3c107b602041fa904703f20aec00f8e8522690fd600883db83f253d433081f92ec10f0633094e505720f0400882bb0782002425e8195076224aa1e0c1f900120ae44b28e210c7a07e400482b105722594710938d242e5d9c3874399836a5d1a0fcd4e503f2123c15c808712ca006456243739622136c3de41f9891e122c15c82bb00de0ac424082bb03f21c3c52a8c9718b2) (ReplayFast.packedGroup 6 0x297a2b5c05113f115a60288a5a8ab3014453c454780a228e229cc05114f914c60288a7a8a5b0144543452780a22982292c05114cd14760288a688a2f014451844f580a228f2270c05114ed137e0288a5c89af014450a44d580a227ba262c051143912ee0288a288973014450144b180a227fa250c05113e5127e0288a06893b0144547449b80a228da24ac051151912260288a1a88a301444fb444980a2292a212c051149d106e0288a508823014424d440580a212721fec05115150eee0288a5287330144535439580a228b21b7c05114fd0d1e0288a00861b0144526401f80a2007a163d0d928390aee25c9164856f0ea49708938852b005c3704289872a27a2143c28320a109c672e83fd0ad1092e20889df093d07c6023865683c7073ca7286cc839f011c008953882a7173c0f1801502a6066c7ce85a900a2078c326803b00d23f1c2e181cf0bc622043e98db503e23f120e7cf9d039e3f3c18482ff0eba00ac7de41cf839e1a6a0f1c24b036a078c3ae424b9f9209c420d824a84e33f247e681cf02a6066c3f586cb04973ef401584d70eb907c66ea8e70839f078c3ae802b039d078e0288e711baa136c7e241cf801239c44ed8153035f014492a415382a638ec7e24153802e3f3c1f684d91f8901fe00a807e824b0f749c1960481ff20a412a40a5a4c60bcc90040658f3603fc460403b80ca00ec3be81b9014a0664330800926ce563c41a8e410b6a0fe446295a280cb00ec0da82bb123a1df415881b9014a121c0e781990cc20024ac781af2ffa20d472093b700ca249a052c19900760024ac781b512860266ac794f4807700eca5f86f50c224d9437b87330efa275c15d801f0cc20ac41388099049a090c01581250b7602942ed41258cc219343ed8e7105b6613422891d109c2230a04cc03b0c2252fc37b82b104e2047c20d913080770aec3308009007606cc759811f024a1cc4026865102f6052c988877d27d2572c04c87450c8a08c415941258076198408f958f024a05462438014824b20d463f403b8076036600a824d0b9500ee72082bb268a4fa437886f50366090c0d681a100763704051984100d2021eb3a81e280770aec330801f0efa16f406c8069002b0ac400a81530c9a021c00c824b0076049457f403b810e122c0a983c300760e4c00c815103e21dcc14394410e050a1e12581530c9a0492125c24b010d054600a82bb14ba14444fc4087802a054c1e180870576054452e8a5b0a2622cc4fc8fbb0a7a0044100814902e25ff449d934082a300540a88b6b0a1a2da20a8c2bb002a054c1e1808700760e4c18688190f7221840379601017a43d4008894281a3407c8928283237900ee0a983c30076290c13283a11ec500ee01d801502a60f0c04386610c9a066c0689131049a00ac1218e710eba0b6c01982b701df16a42d1917281a30aec00a81530786021c18688130fc619840cd803b016e095c4e48f1701a20a3414385a301de0b1c0a840ef84ae0aec00a81530786021c186881126f620643dc8661033602dc32681fb052a0334077828905250a5678b89c9016e00540a983c3010e0a540f8848b16d22d8c45982c70ebd0a560a9801516d61dcc1e1808700b5034601d8257057600540a983c3010e0c34408937b0cc2066c05b864d0102456412a8fbd0b5200d411480d114222dac59c877300b65aac90b89c90576031c0f885e10916120c08384bb0656554a068c293052a033406885c11cbd0c36a1f83c503f6297201dc03b04f10a2601a82b6807700540a983c3010e0a241359381058e290c01d9048858f2f6c933403b851209ac330921704ae054c1e18015148635bc0cd9041007619840cd864d058d0a2690b801502a60f0c04386610c9a0994521819b20920a24163c123231a0934121803d22ce602c88f42898cc2054c1e18a430336095c2d4803b851200ec14186610336054c1e180150c9a09341218fcd23660ade9e2933502ae6082144c661033616a40a9864d049a090c7b9901b006a4e4c4bb963e84970ac4245801502a60f0c04382bb2b1e297c6638ca303e21dcc05e805a83c307f40fa824b18c1054e15d82b9148e054c0f081f50497006457141e18572054c0f08c5f0f12239a0f0c2b902a631641588b5509160aec52380bd0511054e00a82b900cd054652a862914bd019ea758c60802b0aec15c82b7002a019c5238c6118b203340fe80bd0b06319c287850115c613d462e4067802a0adc15c849502a20cec1b3806682a30ae424a8a4305760ae400a8661092a002415b81510a7a05f4bb04151a5de4e5c52d976b1981019e15d90e11486019c5238c6118ce3164066806d817a160a033c2bb078a01b440c87b900cd01b63bc82bb00da23542c68a5e80db054c651406794b65d8c64e40399b66027200ac495002a1a641b38066802b198432682b90012290c245824b0d82081c00a8be503362104224857b1eba2204bf583f10ffe048c3e980390ab241042c39409044e0d749934015840e198415c848b0f060ec40c688e72a12006c0db80150d6202fc0a8937503c1005615c8965158a0aec004824b0f060dbc00a97eb1d121c3c26d86d1058e2c4200ac9650f06198436c958700da1ab41f883f30b0a004c00a98452815092e15c864d1946316409288ea80cf07e492385592fd61984bdb848b05720ac43c187510eb2))))) (q (q (q (ReplayFast.packedGroup 6 0xae406c80f90972052401c868101f2109438a80d907fa18441d382b106ba03d41b786e906ae5c020a4c0d901f212e401c861107fa0e9c1ab923c81b30ae42128611074203e438a83c51022202440c880f102a1ff413285eb01b2052429e855706de5364a579359115e171c27a82c12b22156206cc4b90c22088402480d90b12142c2ac933b09ea0b0c9b0414984ca17ac15c84250c220e8407c8715078a204440493450dea0b9c1b740f98c2203e401d82b9084a0e8413285eb029208dc1b782a70b1250fc408880905cf536418b42a7809212f49f48992829309942f580110572109401d85570a4a0dbc02e8149287e162402484bd0bfe18e44f68eda829314f440c8811101e2024a2d9449115e53642da842f0ab2171c0728f5d02923a5a07cc0f9054e0ae46b98011049a5ff429c42a78022047c0bd40f9854e18441fe83a701f216243c1835f2ea613d4212876d078e20543fe83670fae047c2ac94fd248d03e6153861107fa0e9c326868d251e48fc31391750c02088c13b802b23ca1d741278243049a03e48da832502a50a9e15386b5002e047c1738d6f01ff44c407f8e4e8643048c8b342a7857211941d840dd81ba0ae43d040dd86be13d419e82b9084900e630880dd069200e4190842481bb03741e7815707fa184421294e3102a1ff434d835d09ea0a9c1608675240a526c2ac40dd807214b430883fd01ba1094a71811f10224dec92382290ad2121c2da93ed062f0ac42e340dd864200e6326869b0a5a00e41fe852d0c4618441d38681084a0ec40ca84b90e2a108c7514039855a00e206cc61101b21e0415c83cf0a5a088406e94c526ce16242f5836f0ede0e6c37782ad06aa171c27a863506e9036606c8197062e0a9e34083690da21b541ac86930d2a17542af82a7057d0d6638a84250c220e8425c8349078a204c44283fd076206341ab88990e321b94374853d07220dbc12982d1a42e0b421abc6290a490c5e1ae829589721624121850b297a156206cc04901b2162414a851109710a5611094c50bd6184402487a1040200445d791310c2210941d091c705860d6c27a40398072184414a831706ae12e4096835907360bec2f543598eba270c402814b233609b401583e6862f00e41d782958c9a0afa01cc64d0d3600e414a8359057d0a5632682bf0d3600e4359829480730ff43118611074e193427a82bf007217ac6968317232d00e634d864d00720afc3c3893880730ff43118611074e171c340833b08f2109443a82c70bd614f401c8432862f0dcc156831686e70f0c36743178b8e096427a83b707261a0437582b90a5a1da448f8635114222142b1937b1012336c18b968686430ae429642e7833a15a214ac787052905b61a883b10eb904ae33895da804b19344c38fb302da1a7a011c2b9075208141d78393096e0094156812b004606f43a681d91d360f9c3de82e705fa44bc13e90008257006404983c0804700947238205034a182c15683af004500960088047281e06dc1d48f2b21c60ebc25b8393079e091409581eb01560cc41f38025162211741c483208257081477386d880470ea410283d506e609a4135895102563d240118abd1add01062ad80d926c900fe02083ff007d0bee11094c484970bac863413795462c8c4858ada80bf017c0dc80fb2b1e021c1e7802b080a1c6cb6995cd0d7603660248bda80bf06e401580d90d7606e402f95090d35017e0438137079e101402f871b13ce0bea06cc087026e090c1e781b9009a196cb68857d0e361d2ca808404810f03640d081b9035a610477b824b0c861d4432d80a303725b4c331803b0486093c1e7802b035a01a477583b10a6e1c0437d85bb010d092eb69865d0cc600ec77b898d04910146028824a81f701441ed401f803e03ea11ec0510479038602880e08f5f01444a344d1803e1342240c051090112f602884bc8817007c20541d380a2074a13ac05104e904de02881368f430144bb7442b80a210aa31cc01f0c711e7e028892e8327007c0c9479b80a259fa38fc0510e3d1e3e0288db082df01440b745d5803e175227fc05109fd1056028841484430144110436580a20d92231c01f08c51e26028982e8eff007c540477d80a2355a3b9c01f1591017e028805e8ecb007c7f9423580a208d23afc05129651d5e0288a588e9b0144879474580a2405a39fc01f2f691cde0288f1c8e6b01444c743cd80a20f32399c0511cf51c6e028986e8e2b0144870470f80a23ae2386c05114551c1e028870c8e070144c3446b7803e1ada37fc051219910ce02884328dfb01446e240e3803e038a37cc01f1e9d1bce00f8eca8de3014448e453b803e14ea36ec05114c51b6e0288ece8db3007ca4446d7803e2692367c0510f3d086e028821a8bdf007c2f746cd803e4ada35fc0512ab91abe02897048d3b014451f469980a2594a34bc0512a391a2600f91c881cf014407342bf80a20afa33ec051140919de0288a0c8cb30144511465180a228d2322c051144918f60288a268c270144510461180a228ba2fcc05113e117ae0288a448bcf014452045e380a227d22cfc01f0b3d17860288a0a8bb7014450f45d780a2284a2e8c051141d171e0288a188b83014453a45bd80a229b22dcc05114e516d60288a708b67014453745af80a227f22ccc051149116360288a088b130144544457580a2) (ReplayFast.packedGroup 6 0xe0c92387310cc20ac4331865d0826115413e901120de13ec32f819b05ca0bf47d984091e920cac82144558cba198c33092a9233a13ec32f819b05ca0bf47d984091e9248b4195c11d01f20cac698427d85620e0c92387310cc20054243864d050609f489f88e51e9203e427882b48827458492f828320a90e0e00a87310b950ad6216807e83db193403f8661023e10b433f820903da4ac492f8fdf00ae34bc15a92cc84e7198402f819b085a5b4c33f838303da082413991f68707017c15c865b03165b4c004803b091e30f41c1838f2b1a1d44b3a83808147198422a96d30cb63bdc378803b00be013433f818b014600ac15c819b0562104c10084632e96272c1a844138486104a22ac66120ea015c70e8ff7281e424c29784c32109104e13d815f006623fc1048412844f38cc43d8881265e1f4ca99934f044e3e5220fc6c50fe90cce23a89d5263a107ca01936d0665027e12a9245057e0054243809f085a19743318e4f09e23d24124409f84aa17a492282bf002a27648018035042a10643269057209e18241f085e920aa168c82685c31c6621ec43f932f0f8e1eaca99809f0cca363c273905127a24ec221bc48f002910461f984370bd107e60fc8410886f314c71f91ce83f307e463f44358612134a1f9d4e50bd10ede22d989c8737106483b438b84120bd43cb845925790a3e00a84108323573c73697ff03e5061e02486de80bb0fcc0c38c5900ba123c15f4187830e31ac62c805d0736302c35583b70f0a0ac4638828f18d218cc1c58c75113e06442e686e918050e2eac7805c851f121402e418780ba10dc147818716ae017462c848518d218dc2478c712b1e31d4a8486030a7a0e2a0c3c05d030e1e141f9cc7300ba144421b4187830e017421b82b12b1e31d41038c7118d218cc62c85790a7a0a3c301838b817e1a041c58020851f144463941878ec20176637805d301e31cc0ce8c5880bb143c47f402180422ab402e850f177501760c3846d051e01742aa950900422ab41b9c5110565061e5da8373176212140108aad17621b040c38bc10c060fca0c3cbb30c8a02f41478bbd0c4a1c0c5dd870529160e442a7938f030e219c0399429065a18c43f1947907260d4483f828a85af167c16b86b686e72ed45d882b3090a14345dd402180320082147c28f176a121c5d8428f8c8a0a3c22a8bc0851f0a3c2368c7f177610d41b98aac88ab033c5d9828f1776191421a8aad03ea01b221ac021051f123c5d8418797662ef41478bb91782152437486210ed2191405e8435174a0d440c39065250e1c5c58281b507da128c169443580ba2ecc5dc8bbd1782115459b8645017a0a3c2a486e90c42249421a825708ba07f44668583282a0e44817807710ca219c0e680cb019218bc31880070b4a21743f1883f0a4212b4145892d08d511765dd8485176110d621a898488ab191405e90c3126605a40fa8aac886b5b8411a874f08573bdc13c428f97722f042a486210ed219141c994b9273622ac454862f0c6a1ee442187e5111a194c1d880bd25f20a3c146836b01e210d401a886f2722097a02ecbb30c8a2ef45dc8bb50b2e211c443805d1a722f0202ec64517722ef45d98bb50b2e211c43295c72b1e2eea010cbb10042017413380930853004402f817a80bb00845dd81b900ba108e153850d05650176010853d016e2ec40088bbb0e0619145e0946b10ce21ac41f87b729fe2ed42438bbd03222ecc235807707da1a0408d402197762ec43818179010614f402e8bc128d6219c44280210a7a0e4c38c8629176500860bc808300ba2f040088021182501760088645046e1ca45d980bd00ba223c83984dd1fdd020e008817d1b4e020c04442378aae08da1b9c5130a120acc1b98bb687e7108c02486df07b60a9cae493e9078215dc24583f107e60afc38d85852426039431d43c1802a0f02211c0490dbe0f6c15384870832090c15f83ff875a586a1f3c0bd2c650f6e024927b2b924fa4302877b095e155c79688b887a301243bd872b0bde2ac2153c049118a320cae44173a08e0a9a041c17301050ed67c28b9487370d744b843918ed6162a1c4c197304d0dd626884bc86e717fc31c436f802222da088c5450221099e008826683c307ec0f0435f8c921af2106c55504190d660088e1486af010c7f04325875e1e049b3431788560f0201bc0371221077e10b81de843b1b4410e40038d52000a173c11d17e9064e0c988628587198438f42a7828a1dca0b9c17312e90a562148f4282930f4458f40ff9b5e1e6c76e40f98cc60ed206cd3510f1d0306a1b814a815f328405e84de813b171c1b794d70bd5021e36d87af06920cfc24d40398ad203e425c803901b2027404398430a0a1562043c3fd0a4a18a430883a70b121a3494783cf0762021c1b4806506f20a5204ec03901b20ff430880c101fe4c7c04e80af076206dc32040af8f160f4c1fb81b70461027607f931f0c2203641fe80390182047c05781a90292115415c83b1248e0a6c04e84328293389c3c583f6815f08c40578e2707a606f207fc61101b20ff401c80c10366134c11881b90c2a474c15d87090612458a060c6ed060e06d4727403981b203e425c80390182005c08f82b12262393c07f9549029235ba060c0d901f20ae415884250e2a171c34d80d907fa18440a4835d0bd613d412c80c08293)) (q (ReplayFast.packedGroup 6 0x8a4923833b00710376069800100b2054433185c10b6a006429385af0c5207dca7088e70b65030600080c1000201643b696f3078e10dc10d80dd0c21034e0008059074a030621b83fc800301640a882b100022194438937b10360f2ca63935f07260cec0cc9247045203042e093ed0bb5030601d80c0800303b402c81ff0ef215cc29e856f02a231fc00085270b5e274c041803b0b8100062b7815118fe0664076805905620034326811f0a0e15ec43f87ab000204a406983cb021e531a094c4d5033a1312069c81126f62064426864d001a0164283857b10f64cc40ff87790ae60ecc31b80d328ae520c9f68c7709da13ac7b0822904ae096c098924702123eaa08fc56f02a231fc0cc80ed00b207fc3bc85730a7a0ecc158865d0cc60034330864d025218dc08f8831265e1eb443d80010af61b0c365935f0bd220644088243109a4dec2b09457290631dc372851b1c6610bc12b943d0c32168421986f309c1047e15880ed033204a402c800d023e02cc365935e8253135426784d6823f0664076805903fe1de42b9853d05620034326857b023e21fc05987ab0796531c000810f821e0e4c2e740ed80b207fc3bc85730a7a0544158800d0c9a144c284857b10f64cbc0cc80ed023e02cc1e594c726be043c1c981c8823f175c26284d713a60dd42ed40ed8a4e16e42de89d306ea1702059c819102221349bd9457269e4fb202cc15105720164059805902a20ae40768c7d05622d642cc80cd00ba02f463c985d0f664dec1328c3f04b20a5c39c854b30c503b615c8151056201645ac8599019a017405e80ed18f21a5c2c140ed8572054402c80b3891e316a02cc2b905620164059843716b902ce15882b900b21744067805d017a04e43db886b0f66211c0a8856f03fa160c63f8b61007602cca64846f0a7a10bc22b839b114902ce33082b10572174405e81fd019e160c5b0803b1b0200343268e3310f621fc98587ab2b0a047c90b80b301a210c4b338b5a816700ec15882b9001a090c0598e4f054e1b2c5af40b384860914158921700760ae42e880bd02a2198c0ec8f4901f203b40ed81b101663a7c1e88a90823f1a7c1228243130e4c7c69e86730f79016609c87b3108e4dec15c805d02a218dc06996eb052e4fb4a4294572906095c217843718fe0164212811f0e1e024c0974059845210dc15c805d0cc202f409481fd0b06016401d8c431912066412a805f2b19016602c800d0b8a19843268d811c6621ec9978501080504a602c800d0b8a197433182b90cc219346208c87285a5634a2a8fff037204a46c08e3310f64cbc20184e71db904e615c805d0c9a04e40eb80bd146607d403f848f02d22bb20c2c637030a515a0ebc2b9086e10920c2c5f7052d04e615c805d02a215bc63f88fd023e1c540cc819d099e106c2838448823f0ae408f8093025e21944e983bb007604e43b8841b06ce25ba09cc5730a7a05c2097c2b10572174406986370cba198c9bd88472dd60a5c9f694852906179c12b8229061a10bca2a8fff248e19ec0949520823f0ae42878450821f00ec004849c82170cdc80340c1867619cc06041099f6a017c4c340ed8dfe2744265856c814740641788fe481370e4c1b4810b06a214ac103838d2982262a040c5670c0101ee7c0947706ad015e673852508862682018c24d01010036018800d002a015c034842704e500c6006866100ae093441a8014801b015c1268015090e0ccc415800d00f6198432682b905625d0401e88e5065631341f7882710461f4c44180312122404483e865f0c1218ac3828e2708be558c17890931fee06dc845943d098e549c8424031802a0fbc4118883103e4cc41ee82b900ba015c1218487066620ac330864d006246747d4912b2316085cb208055013618241db843b120a1e44315818502721462018c01507de209c3d6881f07ba0ae402e83b30cc2015c46888e50486121c199882b0676085414192bd23823f7c04d96c500aa25ac076879101d60f1409c86630cba20640eb861d0226117a006c0570cc20ccc472824d05623d2401890111efa028c00680972d466114134836b075a0de422f8109212637446b741098d720bcc6e340a380ae198412680311efa090c8118055202200d410a9091002a121c199882b20fa18241f08d81056223947a484190cc6197483a80a30c3a1e8c22f930b00ea1e44166890e806301ec330805705720174158833311ca3d241268243002a121c415825711a20cec0848283289a462c895803107c2026c10b8055021e03b41e2848f0cc61974408861d26f6117c4d09557103a42ac25f852f2321043e01887a68213198400a8487066620ac95e809b0cc2015c1268fdf0486470402a8015090e0ccc41592bd07c2467401a8215056223947a4848f0cc6197430e845f2aae4454a0781b7259a1cac96482d105e62fca03dc015090e015c330833310560824369838b0562239419581b70cba445403d8dd1274901ee33084dd2599015e326807f021209f433081ed090e0e0c02b820910560cca02bc27d0cc20bd408f925f1fbe4ac4018805702ce489c3d4919d0f7e34bc966940f222a0bf4097810f1f662394086807b24590e0e20c8109821207b613e806903d9042613e86610da6618408f8108866719847d94109a48e19842168333021109f608f827c865723947a48fb284fb) (q (ReplayFast.packedGroup 6 0x15d403f8c6707a232ac6748ca287a30e64660827d040e0f442ba807f18ce243440c87b901ca328c16880bd20ae03c4378815f09a61d5489843d18aea01fc633890d10321ee465182d1017a415c07881b310710f2e2888cc6878f0a4413e40b98172032402d43998ade0f021a7c01919da017447f839901a207dc1a7848519a2050c4e083fb0bba10b20d7c40d00be6012000c001035d0146000805083a700040e94275800209d218bc001062d0f1600084f8877700042e443b780021e4a1cdc0010fd50e2e0008878870f000425b436580020d921c2c0010ef908d60008234870700043ab437d80021d121bac0010e6d0cce00087328663000438d432b800242ca18cc0011acd0c3600086fc85c3000417042f58002335a177c0011cad0b6e0008d4c85a300044d742cd80026072164c0011bc10afe000963885730004ac942b580023422158c0012c9d0a5e000965085270004325427d80020afa139c0010cf909ae0008baa84cb000456e425b80022a92113c00117c5086e0008b12841300045be41ed80022cc20f4c0011861076e0008b2a83af00045c241c9800230aa0d8c0010a610666000852c830b000428b417180022aea0b4c00117f105460008b1c82730004567413180022e3a097c001092904a60008488823f00045a7410f8002300207cc001171103b60008b2481d7000457740dd80022dd206bc00117b1034e0008b3281a3000467540c18002345205dc001172102ce0008d1880831c8c394936701661ca4020957504f102ce0248bdb0e52154caba936504f1027e0008477101a154c202409d80021012034c6890661002e175800a80b3138c41691a080af0124207403ba0d6125c8de403981ae4e92019d01f204a114c80e403185de054a012c955082100568f3931c801b0a74afc4009a87a0442000c43700d2005402c800103f60544158800d0c9a0274037803b0012090c01882790d3e34841c983c510321ee401286c106ce15ec43d932f26164d3cab884e707ce5802012c6610562054402c800100ae01a404e806f00760024121803103f609e41c983c510321ee401981570022020c96993a5004900ce0fd803901e602f458640318562054402c800100d20274037803b0012090c32680150cc20ad4006805f00560b6c13d815f00664f14720904080134c7c89880b7001206e4214803923a600c42b8805a8077193400a8661013a01bc15a8069000201640a882b10cba198c006833b0d96059c39880bd007634846c089690632166c01a92d309ce26c4806403b80760024a50948d087a2cd204ec069002a000402c815105620034330864d013a0cec3658199056a39c44c38731072602dc01d800929425144a4687791a2d027603481991ce2261c02f85e880d3066402b80692da6172a034c2b1242e095c02c800103f6054415c800d0cc219340348d81013a0e4c4bb80b3013e0f14121881910261ee43f180f301e20a34067970d2c7e2dbc459845701a102ce158809d04ae01640008069072625dc32680150cc20ad40a8800d06761b2c9238731045202cc067970d2942084c0c38b80813b19840348d810c9a005415a8257000201640a882b1001a173c04e833b269a1b2c0b392470e6221fc11487ab0166032c00380788167095c0fd80f3291a1ecc3db937b10d60a4c05987790a9615ca059c59d030e2e3204ec6611b02000402c800d0c9a393c1218ffd2c7e0334b00896100b501a632680150cc20ad412b805700b200040fd81510562003405e80bb0e620cec121806901d602740bc88ff02be02cc1d0827f050a42b48c2940f2082141411340b382b619341e4812301de0f14a07922f102a2044300963f266a1ff49bd8c7b296e0a5a04ec25700b200040fd81510562003432683931e920f1407c881126f62684459853d02e223fc289848d0a1215ec358887b199e2ddc99780b280d307ec2e78393078a20643dc933310c22dba02bc15118fd00c605b803b00120e1cb6b805a802b0054018809d000201640a882b1001a123c0348419007a030490b878901a6491c0768d0500ae229474b80dc80af0cec12b8057116614f416881e881db00c415881510182034c923833b242e095c0348419007a123c04e800100b21974331800d01f23d249c0935301ba015c0f488b281bb193405e918d1eba3ff41d08c2081a713c4035838501f103060348031083200f40a882b104f2261c58884d900ca030419d924709e2554ca00806b01f240c41be8e9a818309e41c986612e82016400081fb001a193498f83c504862064069869f0f7202f4b00963e80631084018409d813a106400a409d802a0ac40a8809d018213c4923833b007600f41fd800100b2123c069825701da22cc29e948f04ca0372076d70d16e6061466640dd856205448a0826b0f9e1e2427892471a0a0ae420b8e9706ea0da2069c00d0c9a2c44c05869e818300ec158865d0afe1b8c13582791622157c26c8064813b00ec0a882b10cba193403f8419013a03e42bf86e30e42237a04ec64d0cc20ac40a8800100fe1064247805909e23414923833b04ca105c05e83db0072016c1c3877918aa0b245c54039819e0334a50970d0a262a72000c00100b20544158803904ca563c2f585b50b8e0e5cbc296eb085e1fa4b33880b013900e621b80dd0332034c060881126f6000415885c727da) (ReplayFast.packedGroup 6 0x1b6047819d2d7a023c03b853d016a01b40df818f17e501b605a806d01d102d604782a72e6a023c03b853d04ce023c05a819d854e05ae159850d028902d6036807280ef01dc036808f016a0acc1538bdc816b051405a941110e2206c0fe8775292240bc03b86cb26be2cec01040b580da023c05a814480ef05140368077011e02d6211865080830104b3340778eea07f4a08977d205e02f4983886910ca219c43894910e821cf431986310c5e618c404885d0fc620fc0e681d10192032c003846908d60f842d38169022e148421f897b107a20ec03b87c5059e060c05a866c822f0f8408b843f12f620ec25587c482d3085410c828a822f12a42539354816b0f8405a87d300ee5a0c145821906da003c26684e5022d02d641e843f099a148203bc7e10fa6097cb41828a80db05143ba862302d207f405a816b282250a4bbe902f00ee219ca48839f0c6218bc2d287e3107e2cec05e839100da4be406483e1033a0a2c3458666833b086412f87df0d0a16020b5c7052ac102d60a2870500420e9410980b482d3188c0a284bb0a9e05a401081ff083905a604781690bf205acba9870d033a068c0bc863c833b0d644d48dcc82d3143c0a2408f82d206140a2808f079e466c0878393075209ac375880301ad05a604783cf033a05a48cd865082d306740a2877502d2023c1e7919b055a2d0431a80cd120e2f720cec1450726529c0b481450726188c04783a90cb21bac7564169811e0f3c0a281fd030a466c061c3a90ca2073c15685e0811f05140108393018609349cb808f0566030c127853d00ae5582047c53d0d82023cb9a80838852020a047c6c1011e133c6b040c381860accb9a82d50a6a17b2061c29302d20e4c0a28021272e153406141699ae6067425e414585320cec143830f157205a45fe8673028a30cc149c96f0979051610081450efe09f20b4c29906760a1c1878ab90c2200840fd81690eee1c148e283a50c465bccbae89eb10261cf429e88850e261b1c1598d73041d0a1e143829305562ff414c833b02d2184445a9417110e2ea49bd95c1031a4e743a38bac85270a4c1d48ba8852705a4155829317f90aae14c833b23350a665e5829902d2184412183150596008413e81fb121a5d6c40986330fc62f84b70825705560a341d2839717fa2ea402080fb298a4ce4110911708325d12155c2ab0c210b2e18a829902d218441e7836106c60ab455c82b3167a07d43b7952528de221c05b937b059609e218ac1690c4a2f5a14cc0250796004455c830f055a004455c8bcb06fe008414c853f0a0a2faa14cc16905661dbc3088b3d019a18d41dc8011157207d41f3822907b6142c2fe8beb1116221c449960b0ffa4dec5ce939d0d4e4d842d58257062a1584160818105322ea21f3c16905661dbc1bf80210c222cf4066978702d2188c8cd8bfc87b717740128e8086ff00441bf43d19a861d7a1e5c4d30bd205ec0af8ab886ff0f0c55c830f979600840ab81690c2209f4148830f173a24fc48688150ffa0dfc159908129f2142c1e5967b02850f2e148816917c2101c9878bd70c4a49221bfc61102d2243440988850c062fdc0c386810fea2ff2187c27d17960c3c11a8da500de055c46d9080861f00840b4861103ea055c1519241061e1edc40b942b07260a9c48d8bfc861f184407882ab817a2f5a151c0250bd10a4ea0b8287855a2cf20f2c3a90856271a0e7d4170cb107060fd811b803217e207fc78d06c60ab41088ba12742112c07f811b275e09540d28de682370d8c22582892b1e38ec00b950d0d5a07049e881c504620e1c08d41c197420d8c00b93a11c7658c207fcba12b1e0d8c3c682510dbe1b84337921d08964e8414480ff090a0704b788e13036e0b4c5e383868383006473540ff9742563c1b186df0f1a1b84337921d2e9a084422593a1055a0a2407f81b705a60e1c5e395bf0f3634c20dec2a30525062eab880551d8d0626137827881b31a6c60992ca811b109c2db802501b2109c365808c81b30094271830e804b01bc012841109820fb40e7925713c245740e781b5050d02c659e8aa3067e2d1204fd31f05fa1ef2020d58f07b6010404f867f02b2027406c9104813f010413e83db0162027c0f281890316063caa888bb06660aac9ee81c0813f010413e83db037a1d643a58753013e11dc30786470e561d94110823702960dfc4e1931f089e04f497e437fabd63de498f423780223a0a0dec0b100820f6ca3d958f06fe024c0ce84cf046e004410096b9037a1ca404e8727229e249c198894f04610dfe020827d07b6563c0e096e1013907060a581bb84864c7a058c04107b6563c1e5809d06620dfa020c0b100820702058c3af064a1e0410288c5276e0f440588e9d03760d644e141c1875e523c4eb83250f020814a2c80b103810f6eaec80fb27750f461d78781064a231478f43cb867613dc0a5431d8a264cf218dc58d058b188c139407380e62c041cc8019198101ce039833b02ae0e646608bd11daa0d342258cc680e70f440398c1f06ba0f2a039c3db04fa0a442ba807f18ce243440b888d10261f8c40a87fd0eee0f440fa899b0276328c1688ce92e6602f4a0c80b919561d04318805b23720cc418e831b019601cc12b95710ff20a2c98582c50f965a0a1edc3d106c60f2a1e8c399198215d41e893a12e52328c16896a087a3)))) (q (q (ReplayFast.packedGroup 6 0x61da062c08f00da450c06380c50c4a01b48a1808f0082031c360802107621a348f4928e818f009c5798b2f03f60362036c0410ede189401380c7019e563c06b8ae100da231ca9240d7819e563c06380410ede189401382ad03ca2aa412b87e6819f031c0478b2f0f02033ca6282210965033e063808f165e0c9401382ad026e0082063c0410c4a023c06380b5019e0ab455140cf804e505c45a8adb110e5f944e740b58d82155438280b4818f010431280cf01ae152437480c70d1661fc454888d11960ab454e40cf819e035e01382ad1542505c45a8ad9110e4dec9ce825703c9033e04782ad019e046c9cd8635090a2a62067caa30c6a046c9cd40c78ed218941f24041811e009c067839301ea03dc06b80c715da2cbc3bb9789029612f41d6804910220a64020817515b6202459194af1599031e04780f701ae009c06780f50726189405e958f15e607ec3bb9441284a5e24bae85f3018e07442d488151032204c3a0862d10ae1ee43f180f1051a001c9e4825706660a2409f8b211652129427740f7804e023c06780f50726043c013808f019e03d413e82910c4a02f407b811700be0934127824320263dfcb3190910316409208bc7690726189401380bd051204fc08b8aeb15d215249ca84a511562c143dc81cd038e03ca09fc78511cd03de04780cf01ea0e4c062c625018903d615683af07521b9c07f8b2f01ee2a8a067c08f01ea0ab44f180d7019e046e1d38020819f1c1455386e7165a18d4067939b164d03d63128027017a023c01080f5023604fa087c10f15e104fe1d38769004e23d447c871515da5d748e28f970e7a18c431782251a461a1cb80411b804e02f43128021074e41943b48f39300a1d7408b8aeb0aa21ba426d8716822f009c087c1fb147503d60108027011e035c1538b2f15e607ec1d080d991c22c5c242807281af2cd4ac78b2c818b1c544fd8aec811f009c05e80270c4a26740478a99004e18944ce808f04fa03145548375154e466c1aa8a930d4e00840a588dd11b21dd40208aa10a82571c983986310d2032406580070ffa04fc3ca40c5804e153c9b88020811f15bc04e8625011e0e642039339085e009c062854b28210316433883f0a9611a2047c08f018a2c8457c88ef0c4a009c49a81fd0eea010458c85412b8e0cb498398632efa219443381cd0192032c003873d0c6218bc42e883f0a46148423585a7022d031615782ad15d1023e312802703fa0e64047885510b2214c41f87b7111a219407886532822571ca45806f0bba14f40629105085e0fb4233408f804e152c04740c58ade0d7c28380c52cce1242062cb2900ae2c9a047c625126a07f43ba9411065a4c1cc31977d10ce074406480cb000e1d04318862f0fc620fc0b4846b08d2169c08b842f018a13ba013c0d7055a036406b87870ad6009c020858d011e12e41b189390a9a074a06bc56b004e01042c68021074e023c06b8450804f03642b58273011e12e43ba8021068e009c2c6814b00920a9c3bd84b307260ebc2f1845102ea0f342fa84a0804f0b141a380210d22023c25c85430dd203642b582730eea1c4401388ab1152071c407888d27ca128c07a84b105d2043a07ac08f0a0212e206cc08f01ea12e2047c56b011e03fcac7869b0042163424f868d04e623fc3108551259615541a3908701b1033e1d4820c811f23fcac7858d08a20e94067808f0bc5033eac7858d0dd609f422882730c4a033c2a8921f06ee232445682570c5a18cc40d85af283a039419894db05121a7207ac50d093d033e382831b019e1144139811b0b5e18cc07a944e823712142b540f58676046c34084b101ea2fdc2b5411b896203d43c2808f0bc61bac06782730ed21c4c455880f3006239c1a3410fa9f616ba07ac08f0bc61bac0678451076609cc3b4849f0d161a9438988a10ac218cc2b580d9890a16ba047c08f0aa223fa047c451019e035c139862301b2023c144833b049e46b4163408f88a2033c13e80d701b21e1410384b1011e0d1c2aa942d2866543c30b9407053e36ba047c2730c46129404740d984e6188c0678451093e1a2c35782c681af245425c40cf874a1142047c2730ed226fc228406d855a2aa2010c06d0032033c047802101fe0accac780d7090a0e1c07a8abf0d1623fc5598551210e03642aa8ab681eb01b4047802101fe0dca06bc06d0032023c01080ff0566144455740cf80da023c01080ff056600642888170816b154406c408f816a01b4242806d0032563c0478abf01ea2f9a047c10f011e07ec067822714762f4a067c10f011e033c31188bc819f035c087876d011e033ca20410f80da563c08783a517cd043e03680192b1e0e9455f80f597ba01b4ac7810f011e33e467482b306760d0c2258ba281d30f0c13e40b5811e01fc036958f03f60f0c5e88bc3148628ea047c4bb030a01b4ac78651011e03fc01080b503ee030e1d28a3a816b046c036408f80da023cac786510aa212ea047c2b3011e02d40c2806d2b1e030a05ac2ad016a0ee42f040b580da4e840c2958f0ca21da415683550bc2184c31a88b5039e1a9c44680f50aca1ba41ca408f830a01b4ac786510042188c1d289eb03ee070203bd3af002e2532036c1450a1e01b40b880770042023c0a280e9016a01fa074c2a7032a0d9c1a892b5041d02d604984cf063101de0b5808f13c5) (q (ReplayFast.packedGroup 6 0xe941e288bd102632a43f18331015f095c057828c800f01bc1e0958f05a20d8c13e82910042290c00383b10196089406780b5005602e417980c8819f0d8c01082252b1e0bc402f80c881970f041b1958f05a20004896919d00d616841f89740819300040638e2708be01ac8d540b9849a09f400080b9018e0a7c10e92cd00d6470a063c0011f6601ac34f40b986ae261c36a86d104a502d60008f91222a01ac85a40ad85a2458c2f885fb0002290c56291731a960b6c1d88e2703d60b0c16b40ab804206cc713931f05fe0192052d099014902a602a8d2e808b01142be9348811f0bf43ae405980b2458c21a926280d709f414885c52a21001e00082a70336054c1689173236626f43ce95708003090c003806b048a0002040d58f01fe1a6a035c29b04fa4e841d4897880c7042c82d4007800e018c040829b04fa25e41bc806b2aa609d423e847b1c460cbc8574081800e0f042108001800206ec19d84390159018e0008279000e000414d824304fa554c1228e4f0b9e4d6c05c4007800202742368243048e091403180a9000e4ce4121827d0002466c4d982b7075224e408e89e30e96120ca0380e30b0a35bc027802101025b9c77e4063930e348498f8fb300c655ac04780648153001c15480ab0905020e13b8d9b00b709dc17282fd2171000602d80b50152005c0009403018e09f41218235048a0a8414d842d037239dc0d980831dee01040aa8989076a13cc13b82d2818f000402d80b50152005c12282ad085a554c79b83f500020914016805b079e2efc0148979008226241da802104ee09c2000c0a9002e091412180c7053600040149548818f02a400b805b048a090c06393af030e03241be80792bf1032606382430152005c79b80c8818f016c1228243018e00b4014817b01923c84b9493b2819300a40168021015234b4138919b05a1031e05a805b048a090c11a843d03662aac26984db239d016e121805a818b041c010405b80b6091421e824504fa0a6c73891310173059c02040b59c8202a61218245015201b4016827d053644c4738816700220102054c245048602a413e829b036605ec0208989076a09dc750926309ba134a054c2ad0152105423f8243005a3bdc05a40a9848600b405483d307aa00a415681a103e60ca4490894e815308c40104079846a06b4adf4063802e261c7d985c32ad620c499787ad10f634f43de940f2e8200f401085e5069a363a003c0070c1e174c23b81bc800f01e41228243000e005c054837d0542018c8cd83d501721d442b686b30d3502e605c80a903ba001c03c8245002e090c1be83d512520ea439a82a100c6466c0f5833526ea0902054c0b900f209141218007002e276406280a9269219fc0d98e77035a031c11a80c90e8e5e6433f9501220a0f02064c93d01921c941d840c9802e24a412481732a02484c24940c780f2031473b86f1055a0f540638751065e15b2063c07907aa090c8cd80a9000e3a74124840b0d35031605c8245048627640be8439008102e603c8245048627640dc81b702ba02b621e804080f3276413c80a9269219fc0258352800f01e44ec80b9048a261c12381bb067608d40328fb3000e008405682ff0d4207142ca85872276031469086df15561be44ea40c589d23aa205cc9d9048e3ecc00381bb0676019413c83d5048a0ab44c38021015a047454f82030c1e06f4170846d1a4255ac047d32d1569001e123824513b23ecc0dd833b130e057436f817b000e4b8a03cc0a91dee4d24ae2808f00f2012c02f80b5046a008411882dd1b66481a05ac3d500422a7c118407981524d240258078811f02a49a4804b037201e6121806c80b7466c01689db00f100b601580210366276c8cd802d023a1a6c96d402d8022566a014c3a9031a00a41aa82ad07b2272c77b8d312d56271a014c18d12721d1c1c780a706de0ab478b8595242e1d249d089e3040a016c0da802d287a00a4ad1405b855a063449c8747071e3c5c4f1805b1ade01b203cc69b00db0c1c010405b8f020eac37b82fb0e59010647f8007800e01040ed805b01a6152c0ed814b116603ac1d782a70a1a07b202dc027000e01040ed81fd017a0abc2c180eb019a0ab412d4041800e01040f6958f01a618a401380bd016a03b42a486e90d1661fc455884300fe1214b39821a8083001cac780d30c52009c05e80ff04fa0eec07596f3074a538440a8819102603b43fe87b90fc62214519828d0436095c32480e52dc20ccca6d8229051204e40a881410d560c7c1608fff04ca15444694007811e009c05e8625008201b4062805b000e2b8c013808f017a1894020806d018a016c0038af301721dbc03c95d31112221444888430aa21a2cbdd846915d610bc4b34079804e023c05e8625008201b4062805b000e02e4319848515cd001e1b5827d05221dbc360802700f2205c44686550ca618bc003407992362574486400783f6206440987b90fc603c407980070192032c03c87a30f4a1f743e6825f051a0a2c1d0886e8173189438a8aed165e0e944fd405b8ede009cac7814b01f623d447c871515da02e48dc853d0aae2434bad805b000e2c8c40c873d039a032c3ca84a928c5031603680410ede189401380bd011e0314ac7814b11ea23e438a8aed15b602e48dc890d2eb6506402d8397000e20442ef80cb00f21e5440487a30306) (ReplayFast.packedGroup 6 0xd5c8da927105920012023c06f05460084011808f05ee0b940f181f10159008e028842700a2024c02d804700460084028806f0546091403082ad008602ec1a6833f03e242640b280690d320a5c9a3919b187101a6040960b163d01860108ac30cae270c034405b80a2024c03782a30042138c0118061055a02147f883f500b609c2042c06f0546008403083d507a60bf4172809f07ee034a030c24500de0a8c01084e3002e008c17e82e5076e088c1fa82710076431c85886251af9008e028809300a2180c36f806103665d340c38077004201bc15182e5048a0214006878701fe14fc1e98f37055a0b9c62b8043017607ac19f83a900462544048825923950036042804704fa0ec47249551020600343b1406180a2024c02886032e9a061c010806f05460bfc17b824501160184041853f1e6e1c1a041c0b7004209f40dc857d2a1218fc38a8087059a03c43da87b70f72221440b889128565a5427e406180a2180c0c3802100de0a8c17e82e5013e034c71383790f0e0f4c0904051804201bc12680f702de041c07b816f048a0934010806f04a2020c04780c500da134c20888370cea0c0c0cd91af02b248cc1de923502020184028847d11460f7a041c0f702de093401084ff0f3e029c08580ef112e020c138410b8042042627184d306120aea052c3450506029207bc0f700220f4207bc24d004203dc0478e4e81ef042407b8021021603bc44b827100ce027c105891905a1042e07b80212442042407782ad013e0f4c1ea83f704da09a40ec93cf1add042601084e300b2134c184828320b1041e1f9954709c5023e17b808e807735dc7474033807600ca07ec4910c420ae207cc0f90eb903ee07d83030b2103ee125875c81f30bc48d44065930e01947d986c5018d03a6186842c80c7000430085cf1ffa018c1278d8111ca039e362806a80c7000412a8e3b09b2018a061ce7102be09ea05ec2ad008502ee02083610a6902c603284d91621010e02180bd0185010e02180c304fa03fcac780b10176176c5c9876f03ea12145bc8b810a52164a058c1570086030c13e80b1004208443c680ff2b1e1a6c11c89c31a860ea449c848506aa039c347832b0c9d010e00185110186563c0398003018609f4010868d01fe563c34d850300fe2a645b386230716010c9bc40dd82be0a8a061c27d01ba09f44f180e90a1a030a074c0f901d22d7405889e3000e030c00897f881f303a45ae80dd875202c2061c0fb171502c605880c32b1e0dd4bbf88bf1545030e05880c301ba03e41b080110a6a087c00186c10a1a53b207cc02704b62a8c55481fd0c461bac1cf8eac81bb02c405ec019008102c607c80b1017a03742888b9281f302f4ac780b101ba14445c540dd8d8203fc1b18b8d00922fdc00140bd82ae22fc360800306c6180c0c3853f016214245c340b18a1e030c1cf80bd01ba1bac0ab80f90d820d8c00186030a7e2fdc79b8b830d022d1448f88a70ffa008405896ca81f31c1405e80f917165c0c79094ec81f30d54a7640dd81f203ec36080030a7e14240eb40bd8186041c05e848500fd02f607f81310ece04a40fa80fd0412037405e85510c5228cc989951a820f030c07e86eb0a2203fc0018ba10a7a12145bf88c881fb0e7401040c381862d442868b4d0032144454a40c38d82030c54a800106ca000a061c0c30a1e2d32061c0ff2b1e2d4c33b8b4903f6047c0618b4a81f7143413e87ef06c214d400140d581aa1d0c96240f78d82000a07ac3a3069d03ce7c597be81df019c13e40ed89c603f2075c0270a1206c2072c0650f7a0c0498f40e386aa582a06ccf9f05063f5a06bc18b2369034e868909b05063fa2054d63d233d019e15680a900ce0e9406b40678152290c00186c12b1e019a054c0a901a6036403f807301c6529c63040e381a6006457185110005034e06980d7815201ca069c0d300fe000c360823301ad036606980030d8208cc03f82ed073215a4ac7807301af0e94a1f8817111a204c442841f0ca5034e05482d0819f00042e792d3031648bc22040cb84a6098c36640c9a422452c81f40b9866e018c142917e816b00041a540afa41602b6141903c815709f4306813c8153563c1e040538642416c141926e800f00a44d9400380fe0f04ac780730006001c07f878d1272312c156941716d5001e00183c1000e014c054827d00025b84128958f0902393c5f282bd2aea0a2499c8e5126ea0c4a054c007000607e2029c28f07820e4c029800704a209f400180010c920394b708d272f86120c09f957480a709f41e0958f05a201fc00084df18ca07841e288bd102632a43f180af2dc1001e00183c12b1e01cc03f80070bba014c05484df238a3192054c0172b1e0b440108d7300b202b405580a480a7001c00b80030782563c168800100a645cc91e8153236602a494740538782563c521400780020954001c3c12b1e01cc1688001049e000c1268fdf1f5e3eac2d485c5137a21ec985800704fa0a4482e95dd2b0a08bc1d380531fb20c440a9801907620da43c28c0904a60422003c24d079e046c0a94003800e02d41e783c1132e265419d807f2b1e01cc3b482d10002046c156835506c2066c8d98ed722e600845b58c1d15fe03bc2e289bd0c6a04ec43e80030f92181c12e91e30d3609b44e1983c816b137c1e0958f00e60b4403f8c6503c2))) (q (ReplayFast.packedGroup 6 0x460a018c419013a428c236988680470014011812303360c8488f97f5007a147a014c005045a0c82011c005064245cc2309004803b090cb14400f81fa58ca005d245008500160058021003a00a400292db002e003a002c021001600a40188005036602d40114031803a08c400b803a8053002c00285dd00c1008e00e80a4801f066c17b82eb23fd002e0108005049e090c0058031055a0f3c007815300460bac0158046801f008400e8033001e58bc0cd802b11a1003eba080350086008400e8215005200ac029922f04f20f7402a8257008e0bac19391d1120a55fcafe863502c6056c066882705c606040899817012e003a023c01d008e09fc1409044808f00740574029804200740238055009200a4aa4804a8093008400e80fb000a09e490b80491eba0f244824049803a0c0c0244033a81e3904019404b84f60c0c17891c68067008400e80052fd6012c05d40318486093c01080310066018c02d802b0045016e010801d00b600acb17405bae8200ac01a802100b6011a031c05f006700c4121824f000a00cc2e78021003a018c0cd82eb088d018e0028f192e82016c91740338062002c121824f006606dc031800502660cec13e80ef130e10b414f83fb043a0044055806880c7093c121800b006200cc0db839306760074002806330c209f40778fb3085a0a7c1fd821d002204f402e812705ea1b740d381432b1e12142384063849e090c018800b006606dc0028f192e820cec13e80ef085a0fec02d869f053e087400880ab0e5e018c452806980ba049c17a86dd028619e2031d1051a6500ce010801d000a00ccba08021003a01a4031845f05e21022034c01d01460a0cb36406384fa0a440028f190316144403540318016090c1278031281e008400e956f0046011c2d4803500b709f403582910a22062a018c05f0016093c018940f00420074002956f004609f414880cf00970f240af804985d6034a023c01d008e0c0c4ac4047803a03e2018c00b281e008400e8005006200ce01982831ed20bc47b74033803a00147dc4031801616ec1278021003a00c413e822500661b0402486d5018e032c1d8403384fa04f48f48b1e8063002c00293a7007208da011c01d000a054c18182eb1f0d002e010801d0016008c1e785d900561114005801d0c020a0c0234023804600ac010801d00be5f5a011c24f0046036c121800501de10b4032803124063954369803301ce14ca018c0051e32036c0108031015201ec02583ef0992470c141902680974ab414190728063001478c801d05e6032422f86c50a3e46ac14190188047090c127802300be00ac02540238042002c12780db04860074002802311ca00c477a80e70c01002e00e83050015008e00e824f0486008c008805b009e06a413e80632b0e57e414e8ee680c70ec401181a9036e013c00e813d06d21c2c3a4874b1c921cfa02dc04f036e090c127805727d21c72011c021003a008c1f582f301a5007602d806300420ab401680292a920074047913100c6016c01482ad07ae0f641aa8294803b016c156801d1c760014000838280b7016c00e808500d1016e00e806900c638ec02f805a80d30074031804d00d201e432b806c80f301a400e8063009a38ec121865700970084002874302a6066c3ae804b006a0c248da83c7031501a600e8063009a0084034865701d901a602f806380f200740348063055a008400e8e3b000a0f4c1e783d507060dec076823b0652013c0db81030dae51f406f838480c7018c03cc67500f20072042c5bb012101e690e8049109d018e031801d00d30d04010874308e60a0cc1e406380c6090c034835b06ba007471d80db000a01941bc8e27002a0efa034c005003a38ec06d806506f2324a031c021003a0d04076404b82c2054a00ec02100c6005c00e824f010a01b4025865680c701e4148801d055a01a4121808700c619d49799611013e0da436a86d101420d4a04fc005082d018e0108223000a018c015874302a61d740cd830902be035a031c00500a623942e7922f2c1e018a043c01d00d2090c188835d01c2008404f802b010d027e002874307d2054c3ae819b307a16b418491b48123530c1538cf280f301e404f802b0122071497986a2813f01e4010801d013e19d4048961104fa0f5c1b18bdb0d360be41c4409f8e86607a048c07906aa09f203cc01d000a09f4ae089e3040a466c3a38079005a02441a58f2b25e635bc19494c10eb502460428020810f180426c80538172014a042c60105fe393a03cc06d000a02d200ec01d00f24bcc0e281b7135501e600e8079049e5d04002802b079e0d7430680e100c901e600e8657002601e41bc8f3f04dd01e6034801d0366005c0584069800a0186000825480a3180c001401d80a2065c34d806100a20f3c1278675000a0d74b78949f240a00746e893b501dd018600280b500a1016e002834b06fa01e2028c05100be0144010861502110146028824f00b601441e7817f000a090c0328e2706f2324cac7978b002a05d458f405b80a20f3c0774051911e00140bd805127160102028c00501b23dd2023c2f3241501160f380491b0d008e1848ed0800b0934010805100de0a8c011808f05ee539417f824504a25d040a78047005a19cc13e8291000a1a6c010806f0546008c0478047005a09f412882452e9a0112002cbf71c16) (q (ReplayFast.packedGroup 6 0x6dc5d040118016000c000800f002e00240168513017a0014008801909e9003e0018029004100060058003000a0004010800f01fe4e845d097290a3a121411f802b010206dc41580e4801f000c002800f004a005c05a8bf70a1e1622007c003003a00140108027067e003c0058021000a009c19f80030a12004434c853f0a8d004600580050002582c00d86be801f002c0028589003613d2002c00b00020084001800f0022563c07f93a1003e5ca411f839b0026034401480048027002c008958f00061214007801f0c4a334407f839b0ede187c30d8001047e4e84b948021017a005c0fa834d0fe20a8c00a80130046314ca2b80710d0601d401b4011801e000c008802f0062144c00b40318016466c060402f801600bc008800f0006008400b833f004a02d48cd8bf70165006e0068f368023002c00d800f0006005c0ab919b0d82004200dc00b0006008405e80bb005e0cfc004802d0033002c01280010036005400982550c36187c10b822b1c76393c98f802318a60f4c1ea83f7024a19a400c402f8016000c05d800f005e466c0008d171872582c685402f8016000c05d800f001a14fc79b8187185e142461a400f8016000c00080210e0a003c07f801f07361a340098029869a005a009c0250696004a00fc00b27422e840108081036e0162007c003003a003c0018001003e095400682be803f002c020800100420944012833f003e0ad407182b0803f002c29f8f37039214240f4400f801602f40018623002e07d400d8167268d000e1e0958f00e6002c5d0853d27420e4c001800f006100760ab80178176002a008c31d0a1a2cba007c07f116a188c444801b110a1b24a79400d8d820142005c007001614d4077400b800e00840058e3b002e03bc301801f076e0044311801c8017008400580ef001a000412a8025076e003c00ec14b12ba3252005c021078e1b7c0c3974d00ee03bc006802900160b34019800f8c460e9c007400b804a0074005895680530f1c11a8d4b12a60d2c33a802f01161a2200fc02909b2004a008c01f09b20042019c03306926212019caf3067a2b4a003c24f000d00c60338042800b0014191402f85be010a015c005231900a6002915a80470014801401f800a45fa00ec00522b1006e0029162803300148a24015800a4472009c00522c9004600291a0801f00148b9400d800e0e4c008806f004a024c122808b002a061c36f80772e9a1a040068083002600840078040802b004404582450126001c0128aab002a052c0e58134802b00440498007004a2aac122827d011a052c1d881cb2aa2392413087590ea60fd4b584013884e00460038060801f0014096834900ba42b47f184612141002606e84d2800f001c00483cf001e0d841538098801f00840038009079e01cc00282d1074e45ca004c0ef000f093400483cf001e00ac15680072a92030c05d400f80120f3c0bc83d71082003c1b180e1100a1a6ca628188801f00241e7817900420f5c42083d9001e004408e90f106aa03ca008c009079e0f5c0bc8841055a193c13c400f93664aec2ec835505b1002600a8243001200ac010833b00be006421680110d820a9c00986812e1e47e400d809d080e0074160800e803b0014b1795690052337c9e38034803700ac0d780051bba3bdcc154013800a00ac2db401186d20044009401980be00840268e412da217647cc80d4802b002401580210402133c0829445085209f424c8015085a007400c8bdb0d360becae64019800a16da00ac177028e39041fc979f0bb1003e00282b903de12443bb83cd07460c2a004c005001210b40078015013a44148c68316802b001400a86c10486003c004842d2b1e081c3c284852a12239c00d80191a8640a4ad393752a4e616c0a6931d005e4bcc8c6803b0982464428f912680330084002918d007a04b447f4015800a090c007800900420da4009958f00221a6c4e18015036e1cec011918d01ea017200ac3692e82563c34d80111a86081c00c94bd002a4ef41bc80648033616c2c785be8027052404e4011800a563c34d85b6801f00140048019099e02748828499231a0e02004c4190022090c01c8031013a11b404a8009009e14bca0789c3282604d4ac38585021a046400781ab036e06441539578801f001402b95ef022211347d391292332403c8c49123042e1572004c0310022090c01c8009300201f402281eb2bd649ec20080e8801300840048013054e55ec0074013813a069400783ff06e9003e04e855b001e4dd4022801f0b7611dc29d400f800a4b140ea800f0b6100260e18057007e4c449ba80450b761b543688013006604ac0c98008807f0014a78963301fa42b2018c0050022090c01c958f2a1212142aa803f0062013c75a940f036e067cac38123071a0d4201fc371017d00c6010958f040e54243c28031243a007c33882ef053e0a941ae893d008204b40b6403986d260ec58f800506d260ecac78207090a1a6c018804f1d6a0ce411e94131dce1d442c2829d013621cc0914031800a103425a92c480230084008817901124b4c01c8419000a004400c8157258a075478580312b0100f6002974125a63e0c84b90ad21563f8c85084c92c0900ee0028f9f22fa45fc890900722f245248bb83e30cd604540ef4035800a00fc28a851f09b6425a019c0051f4e44a4854918f0f32) (ReplayFast.packedGroup 1 0xe00140018001001204bc28880168013002c0008003000a03fc3c3800d133e007407581988003002c0018001001e005c00480112742)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38041 : (runProg 6 (evenMask 217) (s38041,get4 s38041 0) p38041).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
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
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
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
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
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
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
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
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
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
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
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
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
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
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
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
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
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
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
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
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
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
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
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
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h42 h44 h78 h82 h84 h86 h88 h90 h102 h104 h106 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38041 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3578,(R Z6904 u82 82),(R u1 Z3 1)⟩,⟨(R u79 (R u78 Z785 78) 79),Z4746,(R Z7576 u118 118),(R u79 (R u78 Z785 78) 79)⟩,⟨(R Z1788 u36 36),(R Z5585 u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u84 Z2691 84),(R Z6188 u82 82),(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨(R u84 Z175 84),Z3800,Z7015,(R u84 Z175 84)⟩,⟨(R u22 Z1094 22),Z4895,(R Z7721 u118 118),(R u22 Z1094 22)⟩,⟨Z2015,Z5739,Z2015,Z2015⟩,⟨Z2965,Z6402,Z2965,Z2965⟩⟩,⟨⟨(R u104 Z392 104),Z4116,Z7146,(R u104 Z392 104)⟩,⟨Z1304,(R Z5020 u36 36),Z1304,Z1304⟩,⟨(R u44 (R u42 Z2243 42) 44),Z5855,(R u44 (R u42 Z2243 42) 44),(R u44 (R u42 Z2243 42) 44)⟩,⟨(R u127 Z3166 127),(R Z6564 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z618,(R (R Z4555 u36 36) u102 102),(R Z7256 u82 82),Z618⟩,⟨Z1482,Z5487,Z1482,Z1482⟩,⟨(R u49 Z2524 49),Z6064,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3294 127),Z6730,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3633,Z6926,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4813 u90 90),Z7611,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z1851 104),(R Z5619 u102 102),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2767,(R Z6220 u82 82),Z2767,Z2767⟩⟩,⟨⟨(R u1 Z213 1),Z3873,(R Z7043 u82 82),(R u1 Z213 1)⟩,⟨(R u88 Z1161 88),Z4961,Z7758,(R u88 Z1161 88)⟩,⟨(R u104 (R Z2082 u102 102) 104),(R (R Z5759 u36 36) u102 102),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R (R Z3017 u90 90) u106 106),Z6448,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4370 u90 90),(R Z7178 u82 82),(R u65 Z446 65)⟩,⟨Z1370,Z5046,Z1370,Z1370⟩,⟨Z2318,Z5956,Z2318,Z2318⟩,⟨Z3213,Z6608,Z3213,Z3213⟩⟩,⟨⟨(R u78 Z705 78),(R Z4598 u102 102),(R (R Z7292 u82 82) u118 118),(R u78 Z705 78)⟩,⟨(R u22 Z1511 22),(R Z5519 u90 90),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2541,(R Z6094 u118 118),Z2541,Z2541⟩,⟨Z3328,(R Z6755 u82 82),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3675,Z6967,(R u1 Z44 1)⟩,⟨Z969,Z4838,Z7644,Z969⟩,⟨Z1911,Z5659,Z1911,Z1911⟩,⟨(R u127 Z2846 127),Z6258,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u78 Z275 78),Z4002,Z7081,(R u78 Z275 78)⟩,⟨Z1235,Z4979,(R Z7817 u118 118),Z1235⟩,⟨(R u44 (R u42 Z2138 42) 44),(R Z5785 u36 36),(R u44 (R u42 Z2138 42) 44),(R u44 (R u42 Z2138 42) 44)⟩,⟨Z3071,Z6495,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z531 15),Z4446,(R (R Z7200 u82 82) u118 118),(R u15 Z531 15)⟩,⟨Z1398,(R Z5430 u90 90),Z1398,Z1398⟩,⟨Z2350,Z6000,Z2350,Z2350⟩,⟨(R u63 Z3241 63),(R Z6667 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u78 Z721 78),Z4648,(R Z7395 u118 118),(R u78 Z721 78)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5541 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2595 49),Z6124,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3418,(R Z6827 u118 118),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3739,Z6986,(R u65 Z118 65)⟩,⟨Z1063,(R Z4868 u102 102),Z7686,Z1063⟩,⟨Z1943,(R Z5713 u36 36),Z1943,Z1943⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6310,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u79 Z343 79),Z4074,Z7117,(R u79 Z343 79)⟩,⟨Z1287,Z5001,Z1287,Z1287⟩,⟨(R u42 Z2154 42),(R Z5810 u102 102),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R Z3122 u108 108),Z6532,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4520 u102 102),(R Z7235 u82 82),(R u44 Z581 44)⟩,⟨(R u84 Z1437 84),Z5463,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6032,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3261 127),Z6708,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4718,Z7441,(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5562 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2668 u36 36),Z6156,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3525,(R Z6883 u118 118),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3589,(R Z6908 u82 82),(R u1 Z8 1)⟩,⟨(R u79 Z789 79),Z4750,Z7585,(R u79 Z789 79)⟩,⟨Z1798,(R Z5598 u36 36),Z1798,Z1798⟩,⟨(R u49 Z2706 49),(R Z6195 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z182,Z3827,Z7026,Z182⟩,⟨(R (R u22 Z1098 22) u24 24),Z4899,Z7729,(R (R u22 Z1098 22) u24 24)⟩,⟨(R u104 Z2063 104),Z5746,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u42 Z2975 42),Z6408,(R u42 Z2975 42),(R u42 Z2975 42)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4318,Z7159,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1308,(R Z5025 u102 102),Z1308,Z1308⟩,⟨(R u44 Z2249 44),Z5860,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3194,Z6572,Z3194,Z3194⟩⟩,⟨⟨(R u79 (R u78 Z645 78) 79),(R Z4570 u36 36),(R Z7268 u82 82),(R u79 (R u78 Z645 78) 79)⟩,⟨Z1494,Z5503,Z1494,Z1494⟩,⟨(R u113 Z2528 113),Z6070,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3298 127),Z6736,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,Z6933,(R u65 Z31 65)⟩,⟨Z917,(R (R Z4817 u90 90) u102 102),(R Z7628 u118 118),Z917⟩,⟨Z1860,Z5630,Z1860,Z1860⟩,⟨(R u22 Z2773 22),(R (R Z6226 u82 82) u118 118),(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R u65 Z227 65),Z3877,(R Z7049 u82 82),(R u65 Z227 65)⟩,⟨Z1168,Z4965,(R Z7766 u118 118),Z1168⟩,⟨(R u42 Z2090 42),(R Z5766 u36 36),(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R u63 Z3031 63),Z6460,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4386 u90 90) u102 102),(R Z7184 u82 82),(R u65 Z452 65)⟩,⟨Z1381,Z5050,Z1381,Z1381⟩,⟨Z2328,(R Z5962 u82 82),Z2328,Z2328⟩,⟨Z3222,Z6619,Z3222,Z3222⟩⟩,⟨⟨(R u78 Z709 78),(R Z4606 u102 102),Z7321,(R u78 Z709 78)⟩,⟨(R u78 Z1529 78),(R Z5528 u90 90),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R u49 Z2545 49),Z6099,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3355,(R Z6761 u82 82),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3682,Z6971,(R u65 Z65 65)⟩,⟨(R u84 Z1005 84),Z4851,(R Z7658 u118 118),(R u84 Z1005 84)⟩,⟨(R Z1919 u102 102),(R Z5669 u36 36),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2852 127),Z6272,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4014 u102 102),Z7098,(R u15 Z302 15)⟩,⟨Z1245,Z4983,(R Z7849 u118 118),Z1245⟩,⟨(R u42 Z2142 42),(R Z5790 u102 102),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u44 Z3087 44),Z6511,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z545 79),Z4466,(R Z7217 u82 82),(R u79 Z545 79)⟩,⟨Z1406,Z5443,Z1406,Z1406⟩,⟨Z2356,Z6015,Z2356,Z2356⟩,⟨(R u127 Z3249 127),Z6672,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4688,Z7419,(R u15 Z728 15)⟩,⟨Z1629,(R (R Z5546 u36 36) u90 90),Z1629,Z1629⟩,⟨(R u113 Z2621 113),Z6131,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3467,Z6835,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3760,Z6993,(R u65 Z129 65)⟩,⟨(R Z1070 u86 86),(R Z4874 u102 102),Z7691,(R Z1070 u86 86)⟩,⟨(R Z1948 u40 40),(R Z5717 u102 102),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u49 Z2921 49),Z6320,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z353,(R Z4085 u102 102),Z7122,Z353⟩,⟨Z1292,Z5006,Z1292,Z1292⟩,⟨(R u44 Z2191 44),(R Z5814 u102 102),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3127 63),Z6539,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z593,Z4532,(R Z7239 u82 82),Z593⟩,⟨(R Z1443 u90 90),(R Z5469 u36 36),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6038,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3266 63),Z6713,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4726,(R Z7459 u118 118),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5572 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6162 u118 118),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3538,Z6888,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,(R Z6914 u82 82),(R u65 Z19 65)⟩,⟨(R u79 Z794 79),(R Z4803 u36 36),(R Z7595 u118 118),(R u79 Z794 79)⟩,⟨Z1813,Z5605,Z1813,Z1813⟩,⟨(R u113 Z2739 113),(R Z6200 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3831,(R Z7034 u118 118),(R u84 Z186 84)⟩,⟨Z1129,(R Z4952 u90 90),Z7740,Z1129⟩,⟨(R u104 Z2074 104),Z5750,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u42 Z2984 42),Z6420,(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4330 u36 36),(R Z7168 u118 118),(R u1 Z415 1)⟩,⟨Z1341,Z5030,Z1341,Z1341⟩,⟨(R u44 (R u42 Z2258 42) 44),Z5868,(R u44 (R u42 Z2258 42) 44),(R u44 (R u42 Z2258 42) 44)⟩,⟨Z3198,Z6587,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z656 79),(R Z4578 u36 36),(R Z7280 u82 82),(R u79 Z656 79)⟩,⟨Z1499,Z5507,Z1499,Z1499⟩,⟨(R u113 Z2532 113),Z6079,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3317,(R Z6746 u118 118),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3651,Z6937,(R u1 Z36 1)⟩,⟨(R Z940 u20 20),(R Z4823 u90 90),(R Z7632 u118 118),(R Z940 u20 20)⟩,⟨Z1873,Z5647,Z1873,Z1873⟩,⟨(R u63 Z2811 63),(R Z6232 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3881,Z7055,(R u65 Z238 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z4970 u90 90) u102 102),(R Z7794 u118 118),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2121,(R Z5776 u36 36),Z2121,Z2121⟩,⟨(R u127 Z3050 127),Z6480,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4410 u90 90),(R Z7190 u82 82),(R u78 Z486 78)⟩,⟨Z1388,Z5054,Z1388,Z1388⟩,⟨Z2339,Z5980,Z2339,Z2339⟩,⟨(R Z3227 u118 118),(R Z6624 u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u78 Z713 78),(R Z4616 u102 102),Z7350,(R u78 Z713 78)⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R Z5532 u36 36) u90 90),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2549 49),Z6106,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3380,Z6781,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3701,Z6976,(R Z87 u82 82)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4857,(R Z7665 u118 118),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1929,(R Z5676 u102 102),Z1929,Z1929⟩,⟨Z2870,Z6282,Z2870,Z2870⟩⟩,⟨⟨(R u15 Z317 15),Z4034,(R Z7105 u118 118),(R u15 Z317 15)⟩,⟨Z1257,Z4989,Z1257,Z1257⟩,⟨(R u42 Z2146 42),(R Z5795 u102 102),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z3101,Z6522,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z556 79),Z4498,(R Z7223 u82 82),(R u79 Z556 79)⟩,⟨(R Z1418 u20 20),Z5452,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u42 Z2365 42),Z6020,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R u127 Z3253 127),(R Z6695 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4700,Z7424,(R u15 Z735 15)⟩,⟨Z1645,(R (R Z5550 u36 36) u90 90),Z1645,Z1645⟩,⟨(R u113 Z2632 113),Z6136,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3495,Z6840,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z146,Z3764,(R Z6999 u118 118),Z146⟩,⟨Z1075,Z4879,Z7696,Z1075⟩,⟨(R Z2001 u40 40),(R Z5722 u102 102),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2943 113),Z6336,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4098,Z7127,(R (R Z376 u24 24) u40 40)⟩,⟨Z1296,Z5010,Z1296,Z1296⟩,⟨Z2229,Z5824,Z2229,Z2229⟩,⟨(R u127 Z3151 127),Z6554,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z603,Z4540,(R Z7245 u82 82),Z603⟩,⟨Z1465,(R Z5475 u102 102),Z1465,Z1465⟩,⟨(R u44 Z2466 44),Z6044,(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨(R u63 Z3270 63),Z6719,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4737 u90 90),Z7483,(R u79 Z754 79)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5576 u90 90),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u84 Z2682 84),Z6168,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3543,Z6893,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3618,Z6919,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4809,Z7601,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z1845 104),(R Z5611 u36 36),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2750 u118 118),(R Z6211 u82 82),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u1 Z200 1),Z3861,(R Z7038 u82 82),(R u1 Z200 1)⟩,⟨(R Z1154 u24 24),(R Z4956 u36 36),(R Z7746 u118 118),(R Z1154 u24 24)⟩,⟨(R u104 (R Z2078 u102 102) 104),(R (R Z5755 u36 36) u102 102),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R Z3013 u90 90),Z6438,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z434 65),Z4356,(R Z7172 u118 118),(R u65 Z434 65)⟩,⟨Z1361,Z5042,Z1361,Z1361⟩,⟨Z2300,Z5872,Z2300,Z2300⟩,⟨Z3202,(R Z6594 u118 118),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z660 79),(R Z4584 u36 36),(R (R Z7288 u82 82) u118 118),(R u79 Z660 79)⟩,⟨Z1504,(R (R Z5512 u90 90) u102 102),Z1504,Z1504⟩,⟨(R u113 Z2536 113),Z6088,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3321,(R Z6751 u82 82),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3666,Z6945,(R u1 Z40 1)⟩,⟨(R u84 Z950 84),Z4832,Z7639,(R u84 Z950 84)⟩,⟨Z1893,Z5652,Z1893,Z1893⟩,⟨(R u127 Z2834 127),Z6250,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u22 Z250 22),Z3885,Z7069,(R u22 Z250 22)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z4975 u90 90),Z7812,(R u88 (R u84 Z1226 84) 88)⟩,⟨(R Z2133 u106 106),(R Z5780 u36 36),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3061 127),(R Z6488 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4420 u90 90),(R Z7194 u82 82),(R u15 Z513 15)⟩,⟨Z1393,(R (R Z5421 u36 36) u90 90),Z1393,Z1393⟩,⟨Z2345,Z5992,Z2345,Z2345⟩,⟨(R u63 Z3234 63),Z6662,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u78 Z717 78),Z4636,(R Z7360 u118 118),(R u78 Z717 78)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5537 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2570 113),Z6118,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3397,(R Z6816 u118 118),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3721,Z6981,(R u1 Z104 1)⟩,⟨(R u22 Z1025 22),(R Z4863 u36 36),Z7677,(R u22 Z1025 22)⟩,⟨Z1933,(R (R Z5708 u36 36) u102 102),Z1933,Z1933⟩,⟨(R (R Z2885 u24 24) u40 40),Z6298,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z334 79),Z4061,Z7112,(R u79 Z334 79)⟩,⟨(R Z1282 u90 90),Z4997,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u44 (R u42 Z2150 42) 44),(R Z5805 u102 102),(R u44 (R u42 Z2150 42) 44),(R u44 (R u42 Z2150 42) 44)⟩,⟨(R Z3118 u108 108),(R Z6526 u118 118),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z567,Z4510,(R Z7227 u82 82),Z567⟩,⟨Z1427,Z5456,Z1427,Z1427⟩,⟨(R u78 Z2390 78),Z6027,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u127 Z3257 127),(R Z6702 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4710,Z7434,(R u79 Z742 79)⟩,⟨(R u88 Z1650 88),(R (R Z5556 u90 90) u102 102),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2636 113),Z6147,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3505,(R Z6854 u118 118),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3773,Z7010,(R (R Z165 u20 20) u36 36)⟩,⟨(R u22 Z1084 22),Z4890,Z7706,(R u22 Z1084 22)⟩,⟨(R u104 Z2007 104),Z5728,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2953 113),(R Z6343 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u88 Z382 88),Z4107,Z7134,(R u88 Z382 88)⟩,⟨Z1300,(R Z5015 u36 36),Z1300,Z1300⟩,⟨(R Z2237 u108 108),Z5833,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3162 127),Z6559,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z614 u108 108),Z4550,(R Z7251 u82 82),(R Z614 u108 108)⟩,⟨Z1478,(R Z5480 u102 102),Z1478,Z1478⟩,⟨(R Z2503 u108 108),Z6059,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3274 63),Z6723,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4741 u36 36),(R Z7488 u118 118),(R u15 Z765 15)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5581 u90 90),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2687,(R Z6176 u82 82),Z2687,Z2687⟩,⟨Z3572,(R Z6899 u118 118),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3579,(R Z6905 u82 82),(R u1 Z4 1)⟩,⟨(R u79 (R u78 Z786 78) 79),Z4747,Z7577,(R u79 (R u78 Z786 78) 79)⟩,⟨(R Z1789 u36 36),(R Z5586 u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u84 Z2693 84),(R Z6190 u82 82),(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨Z176,Z3813,Z7023,Z176⟩,⟨(R u22 Z1095 22),Z4896,Z7722,(R u22 Z1095 22)⟩,⟨Z2029,Z5741,Z2029,Z2029⟩,⟨Z2969,Z6404,Z2969,Z2969⟩⟩,⟨⟨(R u88 Z393 88),Z4118,Z7148,(R u88 Z393 88)⟩,⟨Z1305,(R Z5021 u102 102),Z1305,Z1305⟩,⟨(R u44 (R u42 Z2245 42) 44),Z5857,(R u44 (R u42 Z2245 42) 44),(R u44 (R u42 Z2245 42) 44)⟩,⟨Z3175,Z6567,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z630 15),(R Z4558 u36 36),(R Z7261 u82 82),(R u15 Z630 15)⟩,⟨Z1490,Z5495,Z1490,Z1490⟩,⟨(R u113 Z2525 113),Z6066,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3295 127),(R Z6731 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3635,Z6929,(R u65 Z28 65)⟩,⟨(R u22 Z881 22),(R Z4814 u90 90),Z7619,(R u22 Z881 22)⟩,⟨Z1854,(R Z5621 u102 102),Z1854,Z1854⟩,⟨(R u22 Z2768 22),(R Z6222 u82 82),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u65 Z221 65),Z3874,(R Z7044 u82 82),(R u65 Z221 65)⟩,⟨(R u88 Z1162 88),Z4962,Z7763,(R u88 Z1162 88)⟩,⟨Z2083,(R (R Z5760 u36 36) u102 102),Z2083,Z2083⟩,⟨Z3018,Z6450,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z447 65),(R Z4374 u90 90),(R Z7179 u82 82),(R u65 Z447 65)⟩,⟨Z1371,Z5047,Z1371,Z1371⟩,⟨Z2319,Z5958,Z2319,Z2319⟩,⟨Z3215,Z6615,Z3215,Z3215⟩⟩,⟨⟨(R u78 Z706 78),(R Z4600 u102 102),Z7296,(R u78 Z706 78)⟩,⟨Z1513,(R Z5520 u90 90),Z1513,Z1513⟩,⟨(R u49 Z2542 49),(R Z6095 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3351,(R Z6756 u82 82),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3677,Z6968,(R u1 Z45 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z4844,Z7646,(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1912,Z5662,Z1912,Z1912⟩,⟨(R u127 Z2847 127),Z6262,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u78 Z284 78),Z4006,Z7095,(R u78 Z284 78)⟩,⟨Z1236,Z4980,Z7839,Z1236⟩,⟨(R u44 (R u42 Z2139 42) 44),(R Z5786 u36 36),(R u44 (R u42 Z2139 42) 44),(R u44 (R u42 Z2139 42) 44)⟩,⟨(R u44 Z3079 44),Z6498,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u79 Z539 79),Z4454,(R Z7201 u82 82),(R u79 Z539 79)⟩,⟨Z1400,Z5432,Z1400,Z1400⟩,⟨Z2351,Z6006,Z2351,Z2351⟩,⟨(R u63 Z3244 63),(R Z6668 u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u78 Z722 78),Z4678,(R Z7397 u118 118),(R u78 Z722 78)⟩,⟨Z1606,(R (R (R Z5542 u36 36) u90 90) u102 102),Z1606,Z1606⟩,⟨(R u49 Z2597 49),Z6126,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3460,Z6828,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,Z6989,(R u65 Z126 65)⟩,⟨Z1064,(R Z4870 u102 102),(R Z7687 u118 118),Z1064⟩,⟨Z1944,(R Z5714 u36 36),Z1944,Z1944⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6311,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u79 Z344 79),Z4078,Z7118,(R u79 Z344 79)⟩,⟨Z1289,(R Z5002 u36 36),Z1289,Z1289⟩,⟨(R u42 Z2155 42),(R Z5811 u102 102),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R Z3123 u108 108),Z6534,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u44 Z583 44),Z4522,(R (R Z7236 u82 82) u118 118),(R u44 Z583 44)⟩,⟨(R u84 Z1438 84),(R (R Z5464 u36 36) u102 102),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6034 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3263 127),(R Z6710 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4720,(R Z7442 u118 118),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5563 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6158,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3528,(R Z6884 u82 82),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3591,(R Z6909 u82 82),(R u1 Z9 1)⟩,⟨(R u79 Z790 79),(R Z4799 u90 90),(R Z7586 u118 118),(R u79 Z790 79)⟩,⟨Z1799,(R Z5599 u102 102),Z1799,Z1799⟩,⟨(R u49 Z2707 49),(R Z6196 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3828,Z7031,(R u84 Z183 84)⟩,⟨(R (R u22 Z1099 22) u24 24),Z4900,(R Z7730 u118 118),(R (R u22 Z1099 22) u24 24)⟩,⟨(R u104 Z2064 104),Z5747,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u42 Z2977 42),Z6411,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4322,Z7160,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1310,(R Z5026 u102 102),Z1310,Z1310⟩,⟨(R u44 Z2252 44),Z5862,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3195,Z6578,Z3195,Z3195⟩⟩,⟨⟨(R u79 (R u78 Z646 78) 79),(R Z4572 u36 36),(R Z7269 u82 82),(R u79 (R u78 Z646 78) 79)⟩,⟨Z1495,Z5504,Z1495,Z1495⟩,⟨(R u113 Z2529 113),Z6071,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3299 127),Z6737,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,Z6934,(R u65 Z32 65)⟩,⟨Z935,(R Z4820 u90 90),Z7629,Z935⟩,⟨(R u104 Z1863 104),Z5640,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2774,(R (R Z6228 u82 82) u118 118),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z232 65),Z3878,(R Z7050 u82 82),(R u65 Z232 65)⟩,⟨Z1181,(R Z4966 u90 90),Z7767,Z1181⟩,⟨(R u42 Z2093 42),(R Z5767 u36 36),(R u42 Z2093 42),(R u42 Z2093 42)⟩,⟨(R u63 Z3037 63),Z6463,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z459,(R (R Z4388 u90 90) u102 102),(R Z7185 u82 82),Z459⟩,⟨Z1382,Z5051,Z1382,Z1382⟩,⟨Z2329,(R Z5964 u82 82),Z2329,Z2329⟩,⟨(R Z3224 u118 118),Z6620,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u78 Z710 78),(R Z4608 u102 102),(R Z7330 u118 118),(R u78 Z710 78)⟩,⟨Z1530,(R Z5529 u90 90),Z1530,Z1530⟩,⟨(R u49 Z2546 49),(R Z6102 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3357,(R (R Z6762 u82 82) u118 118),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3684,Z6972,(R u65 Z66 65)⟩,⟨(R u84 Z1006 84),Z4853,Z7659,(R u84 Z1006 84)⟩,⟨(R Z1920 u102 102),(R Z5670 u36 36),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2855,Z6278,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z305 15),Z4018,Z7099,(R u15 Z305 15)⟩,⟨Z1247,Z4985,(R Z7851 u118 118),Z1247⟩,⟨(R u42 Z2143 42),(R Z5791 u102 102),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u44 Z3091 44),Z6512,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z550 79),Z4470,(R Z7218 u82 82),(R u79 Z550 79)⟩,⟨Z1407,(R Z5445 u102 102),Z1407,Z1407⟩,⟨(R u42 Z2359 42),Z6016,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R u127 Z3250 127),Z6691,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4692,(R Z7421 u118 118),(R u15 Z731 15)⟩,⟨(R Z1630 u24 24),(R (R Z5547 u36 36) u90 90),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2622 113),Z6132,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3488,Z6836,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3761,Z6995,(R u65 Z130 65)⟩,⟨(R Z1071 u86 86),(R Z4875 u102 102),Z7693,(R Z1071 u86 86)⟩,⟨(R Z1950 u40 40),(R Z5719 u102 102),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u49 Z2932 49),Z6326,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z354,(R Z4086 u102 102),Z7124,Z354⟩,⟨Z1293,Z5007,Z1293,Z1293⟩,⟨(R u44 Z2197 44),(R Z5815 u102 102),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u63 Z3128 63),Z6540,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z594,Z4534,(R Z7240 u82 82),Z594⟩,⟨Z1447,(R Z5471 u36 36),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6039,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3267 63),(R Z6714 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4730,(R Z7466 u118 118),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5573 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2678,(R Z6163 u118 118),Z2678,Z2678⟩,⟨Z3539,Z6889,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,(R (R Z6915 u82 82) u118 118),(R u65 Z20 65)⟩,⟨Z811,(R Z4804 u102 102),Z7596,Z811⟩,⟨Z1814,Z5606,Z1814,Z1814⟩,⟨(R u113 Z2743 113),(R Z6202 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3832,Z7035,(R u84 Z187 84)⟩,⟨(R Z1150 u24 24),Z4953,Z7742,(R Z1150 u24 24)⟩,⟨(R u104 Z2075 104),Z5751,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z2992,Z6426,Z2992,Z2992⟩⟩,⟨⟨(R u1 Z423 1),(R Z4334 u102 102),Z7169,(R u1 Z423 1)⟩,⟨Z1343,Z5033,Z1343,Z1343⟩,⟨(R u44 Z2261 44),Z5869,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3199,Z6588,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z657 79),(R Z4580 u36 36),(R (R Z7281 u82 82) u118 118),(R u79 Z657 79)⟩,⟨Z1500,Z5508,Z1500,Z1500⟩,⟨(R u113 Z2533 113),Z6080,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3318,Z6747,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3661,Z6942,(R u1 Z37 1)⟩,⟨(R Z941 u20 20),(R Z4824 u90 90),Z7633,(R Z941 u20 20)⟩,⟨Z1874,Z5648,Z1874,Z1874⟩,⟨(R u63 Z2814 63),Z6242,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3882,Z7057,(R u65 Z239 65)⟩,⟨(R u88 Z1216 88),(R Z4971 u90 90),(R Z7796 u118 118),(R u88 Z1216 88)⟩,⟨Z2122,(R Z5777 u36 36),Z2122,Z2122⟩,⟨(R u127 Z3051 127),Z6482,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u78 Z496 78),(R Z4413 u90 90),(R Z7191 u82 82),(R u78 Z496 78)⟩,⟨Z1389,Z5055,Z1389,Z1389⟩,⟨Z2341,Z5984,Z2341,Z2341⟩,⟨(R Z3228 u118 118),Z6627,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u78 Z714 78),(R Z4618 u102 102),(R Z7351 u118 118),(R u78 Z714 78)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5533 u90 90) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2550 49),Z6108,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3392,Z6782,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z88,Z3716,Z6978,Z88⟩,⟨(R u84 Z1016 84),Z4858,Z7666,(R u84 Z1016 84)⟩,⟨Z1930,(R Z5679 u102 102),Z1930,Z1930⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6286 u118 118),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z320 15),Z4036,Z7106,(R u15 Z320 15)⟩,⟨Z1260,Z4990,Z1260,Z1260⟩,⟨(R u44 (R u42 Z2147 42) 44),(R Z5802 u102 102),(R u44 (R u42 Z2147 42) 44),(R u44 (R u42 Z2147 42) 44)⟩,⟨Z3108,Z6523,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z557 79),Z4500,(R Z7224 u82 82),(R u79 Z557 79)⟩,⟨(R Z1419 u20 20),Z5453,(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨Z2377,(R Z6022 u118 118),Z2377,Z2377⟩,⟨(R u127 Z3254 127),(R Z6696 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z738 15),Z4704,Z7430,(R u15 Z738 15)⟩,⟨(R u88 Z1646 88),(R (R Z5551 u90 90) u102 102),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2633 113),Z6139,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3496,Z6842,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z152,Z3765,Z7000,Z152⟩,⟨(R u22 Z1081 22),Z4881,Z7697,(R u22 Z1081 22)⟩,⟨(R Z2002 u40 40),(R Z5723 u102 102),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2946 113),Z6338,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4100,Z7129,(R (R Z377 u24 24) u40 40)⟩,⟨Z1297,Z5011,Z1297,Z1297⟩,⟨Z2230,Z5825,Z2230,Z2230⟩,⟨(R u127 Z3152 127),Z6555,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z605,Z4542,(R (R Z7246 u82 82) u118 118),Z605⟩,⟨Z1469,(R Z5477 u102 102),Z1469,Z1469⟩,⟨(R Z2478 u40 40),Z6054,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3271 63),Z6720,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4738,(R Z7484 u118 118),(R u79 Z757 79)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5577 u90 90),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u84 Z2683 84),(R Z6170 u82 82),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3553,Z6895,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,Z6921,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4810,Z7604,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1847,(R Z5614 u36 36),Z1847,Z1847⟩,⟨(R u22 Z2757 22),(R Z6212 u82 82),(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R u1 Z201 1),Z3864,(R Z7040 u82 82),(R u1 Z201 1)⟩,⟨(R u88 Z1156 88),(R Z4957 u102 102),Z7747,(R u88 Z1156 88)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R (R Z5756 u36 36) u102 102),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R (R Z3014 u90 90) u106 106),Z6440,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z437 65),Z4358,(R Z7173 u82 82),(R u65 Z437 65)⟩,⟨Z1364,Z5043,Z1364,Z1364⟩,⟨Z2303,Z5938,Z2303,Z2303⟩,⟨Z3203,(R Z6595 u118 118),Z3203,Z3203⟩⟩,⟨⟨(R u78 Z702 78),(R Z4587 u36 36),(R Z7289 u82 82),(R u78 Z702 78)⟩,⟨(R u22 Z1505 22),(R Z5515 u90 90),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u113 Z2537 113),Z6090,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3325,(R Z6752 u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3668,Z6959,(R u1 Z41 1)⟩,⟨(R u84 Z951 84),Z4833,Z7640,(R u84 Z951 84)⟩,⟨Z1894,(R Z5653 u36 36),Z1894,Z1894⟩,⟨(R u127 Z2837 127),Z6254,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u22 Z259 22),Z3886,Z7070,(R u22 Z259 22)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z4976 u90 90),(R Z7813 u118 118),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R Z2134 u106 106),(R Z5781 u36 36),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3062 127),Z6491,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4422,(R Z7196 u82 82),(R u15 Z518 15)⟩,⟨Z1394,(R (R Z5422 u90 90) u102 102),Z1394,Z1394⟩,⟨Z2347,Z5995,Z2347,Z2347⟩,⟨(R u63 Z3235 63),Z6663,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u78 Z718 78),Z4638,(R Z7368 u118 118),(R u78 Z718 78)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5538 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2575 113),Z6120,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3399,Z6817,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3729,Z6982,(R u65 Z115 65)⟩,⟨(R u22 Z1026 22),(R Z4864 u36 36),(R Z7683 u118 118),(R u22 Z1026 22)⟩,⟨Z1934,(R Z5709 u36 36),Z1934,Z1934⟩,⟨(R u88 Z2892 88),Z6302,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u79 Z335 79),Z4062,Z7114,(R u79 Z335 79)⟩,⟨(R Z1283 u90 90),Z4998,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u44 (R u42 Z2151 42) 44),(R Z5806 u102 102),(R u44 (R u42 Z2151 42) 44),(R u44 (R u42 Z2151 42) 44)⟩,⟨Z3119,(R Z6528 u118 118),Z3119,Z3119⟩⟩,⟨⟨(R u44 Z574 44),(R Z4514 u36 36),(R Z7228 u82 82),(R u44 Z574 44)⟩,⟨(R u84 Z1428 84),Z5459,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2395 u102 102) u106 106),Z6028,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3258 127),(R Z6703 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4712,Z7435,(R u79 Z743 79)⟩,⟨Z1655,(R (R Z5557 u90 90) u102 102),Z1655,Z1655⟩,⟨Z2645,Z6148,Z2645,Z2645⟩,⟨Z3506,(R Z6861 u118 118),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3793,Z7012,(R (R Z166 u20 20) u36 36)⟩,⟨(R u22 Z1085 22),Z4891,Z7708,(R u22 Z1085 22)⟩,⟨(R u104 Z2009 104),Z5730,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2955 113),(R Z6344 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u104 Z383 104),Z4108,(R Z7135 u118 118),(R u104 Z383 104)⟩,⟨Z1301,(R Z5017 u36 36),Z1301,Z1301⟩,⟨(R Z2238 u108 108),Z5834,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3163 127),Z6560,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z615 u108 108),Z4552,(R Z7253 u82 82),(R Z615 u108 108)⟩,⟨Z1479,Z5484,Z1479,Z1479⟩,⟨(R u49 Z2509 49),Z6060,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3291 127),Z6727,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4742 u102 102),Z7567,(R u15 Z766 15)⟩,⟨Z1765,(R Z5582 u90 90),Z1765,Z1765⟩,⟨(R u84 Z2688 84),(R Z6182 u82 82),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3574,Z6900,Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3585,(R Z6906 u82 82),(R u1 Z6 1)⟩,⟨(R u79 (R u78 Z787 78) 79),Z4748,Z7578,(R u79 (R u78 Z787 78) 79)⟩,⟨Z1791,Z5592,Z1791,Z1791⟩,⟨Z2694,(R Z6192 u82 82),Z2694,Z2694⟩⟩,⟨⟨(R u84 Z177 84),Z3823,Z7024,(R u84 Z177 84)⟩,⟨(R u22 Z1096 22),Z4897,Z7727,(R u22 Z1096 22)⟩,⟨(R u104 Z2061 104),Z5742,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u42 Z2971 42),Z6406,(R u42 Z2971 42),(R u42 Z2971 42)⟩⟩,⟨⟨(R u104 Z394 104),Z4120,(R Z7150 u118 118),(R u104 Z394 104)⟩,⟨Z1306,(R Z5023 u102 102),Z1306,Z1306⟩,⟨(R u44 (R u42 Z2246 42) 44),Z5858,(R u44 (R u42 Z2246 42) 44),(R u44 (R u42 Z2246 42) 44)⟩,⟨Z3177,Z6568,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z631 15),(R Z4560 u36 36),(R (R Z7263 u82 82) u118 118),(R u15 Z631 15)⟩,⟨Z1491,Z5496,Z1491,Z1491⟩,⟨(R u113 Z2526 113),Z6067,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3296 127),Z6733,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3639,(R Z6930 u118 118),(R u65 Z29 65)⟩,⟨(R u22 Z882 22),(R Z4815 u90 90),Z7620,(R u22 Z882 22)⟩,⟨(R u104 Z1856 104),(R Z5622 u102 102),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u22 Z2769 22),(R Z6223 u82 82),(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u65 Z225 65),Z3875,(R Z7045 u82 82),(R u65 Z225 65)⟩,⟨(R u88 Z1165 88),Z4963,(R Z7764 u118 118),(R u88 Z1165 88)⟩,⟨(R u42 Z2084 42),(R Z5762 u36 36),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u63 Z3024 63),Z6452,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4377 u90 90),(R Z7180 u82 82),(R u65 Z449 65)⟩,⟨Z1375,Z5048,Z1375,Z1375⟩,⟨Z2326,Z5959,Z2326,Z2326⟩,⟨Z3216,Z6616,Z3216,Z3216⟩⟩,⟨⟨(R u78 Z707 78),(R Z4602 u102 102),Z7301,(R u78 Z707 78)⟩,⟨(R u22 Z1515 22),(R Z5521 u90 90),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u49 Z2543 49),(R Z6096 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3352,(R Z6758 u82 82),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3679,(R Z6969 u118 118),(R u65 Z62 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4845,Z7648,(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1913,(R (R Z5663 u36 36) u102 102),Z1913,Z1913⟩,⟨(R u127 Z2849 127),Z6263,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4008,Z7096,(R (R Z296 u86 86) u102 102)⟩,⟨Z1238,(R Z4981 u36 36),Z7841,Z1238⟩,⟨(R u44 (R u42 Z2140 42) 44),(R Z5787 u36 36),(R u44 (R u42 Z2140 42) 44),(R u44 (R u42 Z2140 42) 44)⟩,⟨(R u44 Z3085 44),Z6499,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u79 Z543 79),Z4458,(R Z7215 u82 82),(R u79 Z543 79)⟩,⟨Z1401,Z5439,Z1401,Z1401⟩,⟨(R u42 Z2353 42),Z6007,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R u63 Z3247 63),Z6670,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u78 Z723 78),Z4680,Z7411,(R u78 Z723 78)⟩,⟨(R Z1627 u24 24),(R (R Z5543 u36 36) u90 90),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2598 49),Z6128,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3464,Z6829,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3758,(R Z6990 u118 118),(R u65 Z127 65)⟩,⟨Z1065,(R Z4871 u102 102),Z7688,Z1065⟩,⟨(R Z1945 u40 40),(R Z5715 u36 36),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2912,Z6314,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z346 79),(R Z4082 u36 36),Z7119,(R u79 Z346 79)⟩,⟨Z1290,(R Z5003 u102 102),Z1290,Z1290⟩,⟨(R u42 Z2156 42),(R Z5812 u102 102),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z3124,Z6535,Z3124,Z3124⟩⟩,⟨⟨(R u44 Z584 44),Z4524,(R Z7237 u82 82),(R u44 Z584 44)⟩,⟨Z1439,(R Z5465 u36 36),Z1439,Z1439⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6035 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3264,(R Z6711 u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z748 79),Z4722,Z7443,(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5564 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6159,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3531,Z6885,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3596,(R Z6911 u82 82),(R u1 Z12 1)⟩,⟨(R u79 Z791 79),Z4801,Z7587,(R u79 Z791 79)⟩,⟨Z1808,Z5600,Z1808,Z1808⟩,⟨(R u49 Z2719 49),(R Z6198 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u84 Z184 84),Z3829,(R Z7032 u118 118),(R u84 Z184 84)⟩,⟨(R (R u22 Z1100 22) u24 24),Z4901,Z7731,(R (R u22 Z1100 22) u24 24)⟩,⟨(R u104 Z2065 104),Z5748,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2978,Z6414,Z2978,Z2978⟩⟩,⟨⟨Z406,Z4326,(R Z7161 u118 118),Z406⟩,⟨Z1311,(R Z5027 u102 102),Z1311,Z1311⟩,⟨(R u44 (R u42 Z2254 42) 44),Z5864,(R u44 (R u42 Z2254 42) 44),(R u44 (R u42 Z2254 42) 44)⟩,⟨Z3196,Z6579,Z3196,Z3196⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),(R Z4574 u36 36),(R (R Z7270 u82 82) u118 118),(R u79 (R u78 Z647 78) 79)⟩,⟨Z1496,Z5505,Z1496,Z1496⟩,⟨(R u113 Z2530 113),Z6072,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3300 127),Z6738,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3645,Z6935,(R u65 Z34 65)⟩,⟨(R Z938 u20 20),(R Z4821 u90 90),(R Z7630 u118 118),(R Z938 u20 20)⟩,⟨(R Z1868 u108 108),Z5641,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2806,(R Z6230 u82 82),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z233 65),Z3879,(R (R Z7051 u82 82) u118 118),(R u65 Z233 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z4968 u90 90),(R Z7768 u118 118),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2102,(R Z5774 u36 36),Z2102,Z2102⟩,⟨(R u127 Z3045 127),Z6472,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u42 Z475 42),(R Z4402 u90 90),(R (R Z7186 u82 82) u118 118),(R u42 Z475 42)⟩,⟨Z1383,Z5052,Z1383,Z1383⟩,⟨Z2330,Z5966,Z2330,Z2330⟩,⟨(R Z3225 u118 118),(R Z6622 u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u78 Z711 78),(R Z4610 u102 102),Z7331,(R u78 Z711 78)⟩,⟨(R u78 Z1536 78),(R Z5530 u90 90),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u49 Z2547 49),(R Z6103 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3359,(R Z6763 u82 82),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3686,Z6973,(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z4854,Z7663,(R u88 (R u84 Z1013 84) 88)⟩,⟨(R Z1922 u102 102),(R Z5671 u36 36),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2859,Z6279,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z308 15),Z4030,Z7101,(R u15 Z308 15)⟩,⟨Z1251,Z4987,(R Z7852 u118 118),Z1251⟩,⟨(R u42 Z2144 42),(R Z5792 u102 102),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z3093,Z6518,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z551 79),Z4472,(R Z7219 u82 82),(R u79 Z551 79)⟩,⟨Z1410,Z5450,Z1410,Z1410⟩,⟨(R u42 Z2360 42),Z6018,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u127 Z3251 127),Z6692,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4694,Z7422,(R u15 Z732 15)⟩,⟨(R Z1631 u24 24),(R (R Z5548 u36 36) u90 90),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2623 113),Z6134,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3489,(R Z6837 u118 118),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z139,Z3762,Z6997,Z139⟩,⟨(R Z1072 u86 86),Z4877,Z7694,(R Z1072 u86 86)⟩,⟨Z1977,(R Z5720 u102 102),Z1977,Z1977⟩,⟨Z2935,Z6328,Z2935,Z2935⟩⟩,⟨⟨Z364,(R Z4088 u102 102),Z7125,Z364⟩,⟨Z1294,Z5008,Z1294,Z1294⟩,⟨(R u44 Z2198 44),(R Z5816 u102 102),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u63 Z3137 63),Z6547,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z599,Z4536,(R Z7242 u82 82),Z599⟩,⟨Z1452,(R Z5472 u36 36),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6040,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3268 63),Z6716,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4732,(R Z7477 u118 118),(R u79 Z752 79)⟩,⟨Z1712,(R Z5574 u90 90),Z1712,Z1712⟩,⟨(R u84 Z2680 84),(R Z6164 u118 118),(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3540,Z6890,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,(R Z6916 u82 82),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4807,Z7597,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1815,Z5607,Z1815,Z1815⟩,⟨(R u113 Z2744 113),(R Z6204 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z189,Z3837,(R Z7036 u118 118),Z189⟩,⟨(R Z1151 u24 24),Z4954,Z7744,(R Z1151 u24 24)⟩,⟨(R u104 Z2076 104),Z5752,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3002,Z6428,Z3002,Z3002⟩⟩,⟨⟨(R u1 Z426 1),Z4346,(R Z7170 u118 118),(R u1 Z426 1)⟩,⟨Z1355,Z5034,Z1355,Z1355⟩,⟨(R u44 (R Z2267 u36 36) 44),Z5870,(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨Z3200,Z6591,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z658 79),(R Z4581 u36 36),(R Z7282 u82 82),(R u79 Z658 79)⟩,⟨Z1501,(R Z5510 u90 90),Z1501,Z1501⟩,⟨(R u113 Z2534 113),Z6086,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3319,(R Z6748 u82 82),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3663,Z6943,(R u1 Z38 1)⟩,⟨(R u84 Z948 84),(R Z4825 u90 90),Z7634,(R u84 Z948 84)⟩,⟨Z1880,Z5649,Z1880,Z1880⟩,⟨(R u63 Z2815 63),Z6246,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z244,Z3883,(R Z7066 u118 118),Z244⟩,⟨(R u88 Z1217 88),(R Z4973 u90 90),(R Z7806 u118 118),(R u88 Z1217 88)⟩,⟨(R Z2130 u106 106),(R Z5778 u36 36),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3056 127),Z6484,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4415 u90 90),(R Z7192 u82 82),(R (R Z509 u90 90) u106 106)⟩,⟨Z1390,Z5056,Z1390,Z1390⟩,⟨Z2343,Z5988,Z2343,Z2343⟩,⟨(R Z3229 u118 118),Z6659,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u78 Z715 78),(R Z4620 u102 102),Z7352,(R u78 Z715 78)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5534 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2551 49),Z6110,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3393,(R Z6791 u118 118),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3718,Z6979,(R u1 Z91 1)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R (R Z4859 u36 36) u102 102),Z7674,(R u84 (R Z1020 u82 82) 84)⟩,⟨Z1931,Z5703,Z1931,Z1931⟩,⟨(R (R Z2883 u24 24) u40 40),Z6290,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z328 79),Z4038,Z7107,(R u79 Z328 79)⟩,⟨Z1273,Z4991,Z1273,Z1273⟩,⟨(R u44 (R u42 Z2148 42) 44),(R Z5803 u102 102),(R u44 (R u42 Z2148 42) 44),(R u44 (R u42 Z2148 42) 44)⟩,⟨Z3110,Z6524,Z3110,Z3110⟩⟩,⟨⟨Z562,Z4502,(R (R Z7225 u82 82) u118 118),Z562⟩,⟨(R u84 Z1425 84),(R Z5454 u36 36),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u78 Z2378 78),(R Z6023 u118 118),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u127 Z3255 127),Z6699,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4706,(R Z7432 u118 118),(R u15 Z739 15)⟩,⟨(R u88 Z1647 88),(R (R Z5553 u90 90) u102 102),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2634 113),Z6140,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3498,Z6844,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3767,Z7006,(R Z163 u36 36)⟩,⟨(R u22 Z1082 22),Z4882,Z7702,(R u22 Z1082 22)⟩,⟨(R u104 Z2004 104),(R Z5724 u102 102),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2947 113),Z6340,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4105,Z7131,(R (R Z378 u24 24) u40 40)⟩,⟨Z1298,(R (R Z5012 u36 36) u102 102),Z1298,Z1298⟩,⟨Z2235,Z5828,Z2235,Z2235⟩,⟨(R u127 Z3153 127),Z6556,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z612,Z4544,(R Z7247 u82 82),Z612⟩,⟨Z1470,(R Z5478 u102 102),Z1470,Z1470⟩,⟨(R u104 Z2494 104),Z6056,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3272 63),Z6721,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z763 15),Z4739,Z7485,(R u15 Z763 15)⟩,⟨(R Z1761 u102 102),(R Z5579 u90 90),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2684,(R Z6172 u82 82),Z2684,Z2684⟩,⟨Z3563,Z6897,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,Z6922,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4811,Z7606,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1848,(R Z5615 u36 36),Z1848,Z1848⟩,⟨(R u22 Z2763 22),(R Z6218 u82 82),(R u22 Z2763 22),(R u22 Z2763 22)⟩⟩,⟨⟨(R u1 Z207 1),Z3866,(R Z7041 u82 82),(R u1 Z207 1)⟩,⟨(R u88 Z1158 88),Z4958,Z7755,(R u88 Z1158 88)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R Z5757 u36 36) u102 102),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6442 u118 118),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z440 65),Z4362,(R Z7176 u82 82),(R u65 Z440 65)⟩,⟨Z1366,Z5044,Z1366,Z1366⟩,⟨Z2304,Z5954,Z2304,Z2304⟩,⟨Z3209,(R Z6596 u118 118),Z3209,Z3209⟩⟩,⟨⟨(R u78 Z703 78),(R Z4588 u36 36),(R (R Z7290 u82 82) u118 118),(R u78 Z703 78)⟩,⟨Z1507,(R Z5517 u90 90),Z1507,Z1507⟩,⟨(R u113 Z2538 113),Z6091,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3326,(R Z6753 u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3670,Z6960,(R u1 Z42 1)⟩,⟨(R u84 Z952 84),Z4834,(R Z7641 u118 118),(R u84 Z952 84)⟩,⟨Z1896,(R Z5654 u102 102),Z1896,Z1896⟩,⟨(R u127 Z2840 127),Z6255,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u22 Z263 22),Z3974,Z7071,(R u22 Z263 22)⟩,⟨(R u88 Z1228 88),(R Z4977 u90 90),(R Z7815 u118 118),(R u88 Z1228 88)⟩,⟨Z2135,(R Z5783 u36 36),Z2135,Z2135⟩,⟨(R u127 Z3063 127),Z6492,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4426,(R Z7198 u82 82),(R u15 Z519 15)⟩,⟨Z1395,(R Z5427 u90 90),Z1395,Z1395⟩,⟨Z2348,Z5998,Z2348,Z2348⟩,⟨(R u63 Z3238 63),Z6664,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u78 Z719 78),Z4640,(R Z7375 u118 118),(R u78 Z719 78)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5539 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6122,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3410,Z6818,Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3733,Z6983,(R u65 Z116 65)⟩,⟨(R u22 Z1027 22),(R Z4866 u36 36),Z7684,(R u22 Z1027 22)⟩,⟨Z1941,(R Z5711 u36 36),Z1941,Z1941⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6304,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u79 Z340 79),Z4063,Z7115,(R u79 Z340 79)⟩,⟨(R Z1285 u90 90),Z4999,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u44 (R u42 Z2152 42) 44),(R Z5807 u102 102),(R u44 (R u42 Z2152 42) 44),(R u44 (R u42 Z2152 42) 44)⟩,⟨(R Z3120 u108 108),Z6530,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z579,(R Z4516 u36 36),(R Z7232 u82 82),Z579⟩,⟨(R u84 Z1429 84),Z5460,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2401,Z6030,Z2401,Z2401⟩,⟨(R u127 Z3259 127),(R Z6704 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4714,Z7436,(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5558 u90 90) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2647,Z6154,Z2647,Z2647⟩,⟨Z3517,(R Z6879 u118 118),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3794,Z7013,(R (R Z167 u20 20) u36 36)⟩,⟨(R u22 Z1086 22),Z4892,Z7709,(R u22 Z1086 22)⟩,⟨(R u104 Z2010 104),Z5731,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2956 113),Z6346,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4112,Z7136,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1302,(R Z5018 u36 36),Z1302,Z1302⟩,⟨(R Z2240 u108 108),Z5853,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3164 127),(R Z6562 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4553 u36 36) u102 102),(R Z7254 u82 82),(R Z616 u108 108)⟩,⟨Z1480,Z5485,Z1480,Z1480⟩,⟨(R u49 Z2514 49),Z6062,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3292 127),Z6728,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4743,Z7574,(R u15 Z767 15)⟩,⟨(R Z1786 u36 36),(R Z5583 u90 90),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u84 Z2689 84),(R Z6184 u82 82),(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3575,(R Z6901 u82 82),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3587,(R Z6907 u82 82),(R u1 Z7 1)⟩,⟨(R u79 (R u78 Z788 78) 79),Z4749,Z7584,(R u79 (R u78 Z788 78) 79)⟩,⟨Z1796,Z5594,Z1796,Z1796⟩,⟨Z2700,(R Z6194 u82 82),Z2700,Z2700⟩⟩,⟨⟨(R u84 Z181 84),Z3826,(R Z7025 u118 118),(R u84 Z181 84)⟩,⟨(R (R u22 Z1097 22) u24 24),Z4898,(R Z7728 u118 118),(R (R u22 Z1097 22) u24 24)⟩,⟨(R u104 Z2062 104),Z5743,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z2972,Z6407,Z2972,Z2972⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4314 u90 90),Z7151,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1307,(R Z5024 u102 102),Z1307,Z1307⟩,⟨(R u44 Z2248 44),Z5859,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3183,Z6570,Z3183,Z3183⟩⟩,⟨⟨(R u15 Z634 15),(R Z4568 u36 36),(R Z7264 u82 82),(R u15 Z634 15)⟩,⟨Z1492,Z5498,Z1492,Z1492⟩,⟨(R u113 Z2527 113),Z6068,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3297 127),Z6735,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3641,Z6931,(R u65 Z30 65)⟩,⟨(R Z888 u20 20),(R (R Z4816 u36 36) u90 90),Z7627,(R Z888 u20 20)⟩,⟨(R u104 Z1857 104),(R Z5624 u102 102),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u22 Z2771 22),(R Z6224 u82 82),(R u22 Z2771 22),(R u22 Z2771 22)⟩⟩,⟨⟨(R u65 Z226 65),Z3876,(R Z7047 u82 82),(R u65 Z226 65)⟩,⟨Z1167,Z4964,Z7765,Z1167⟩,⟨(R u42 Z2089 42),(R Z5764 u36 36),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u63 Z3025 63),Z6455,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4378 u90 90),(R Z7182 u82 82),(R u65 Z450 65)⟩,⟨Z1377,Z5049,Z1377,Z1377⟩,⟨Z2327,Z5960,Z2327,Z2327⟩,⟨Z3219,Z6618,Z3219,Z3219⟩⟩,⟨⟨(R u78 Z708 78),(R Z4604 u102 102),(R Z7305 u118 118),(R u78 Z708 78)⟩,⟨(R u22 Z1518 22),(R (R Z5522 u36 36) u90 90),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u49 Z2544 49),Z6098,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3353,(R Z6760 u82 82),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3680,Z6970,(R u65 Z63 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4849 u36 36),(R Z7650 u118 118),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z1918 u102 102),(R Z5666 u36 36),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2850 127),Z6270,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z300,(R Z4010 u36 36),Z7097,Z300⟩,⟨Z1239,(R Z4982 u102 102),(R Z7842 u118 118),Z1239⟩,⟨(R u42 Z2141 42),(R Z5788 u36 36),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z3086,Z6504,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z544 79),Z4462,(R Z7216 u82 82),(R u79 Z544 79)⟩,⟨Z1404,Z5441,Z1404,Z1404⟩,⟨(R u42 Z2354 42),Z6008,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3248 127),Z6671,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4684,Z7412,(R u15 Z726 15)⟩,⟨(R Z1628 u24 24),(R (R Z5545 u36 36) u90 90),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2610 49),Z6130,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3465,Z6830,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3759,Z6991,(R u65 Z128 65)⟩,⟨Z1069,(R Z4872 u102 102),Z7689,Z1069⟩,⟨(R Z1947 u40 40),(R Z5716 u36 36),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u49 Z2920 49),Z6315,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z349,(R Z4084 u36 36),Z7120,Z349⟩,⟨Z1291,Z5004,Z1291,Z1291⟩,⟨Z2189,(R Z5813 u102 102),Z2189,Z2189⟩,⟨(R u63 Z3125 63),Z6536,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u44 Z585 44),Z4530,(R Z7238 u82 82),(R u44 Z585 44)⟩,⟨(R u84 Z1440 84),(R Z5467 u36 36),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6036 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3265 63),(R Z6712 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4724,(R Z7451 u118 118),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5565 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6160,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3536,Z6886,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,(R Z6913 u82 82),(R u1 Z18 1)⟩,⟨(R u79 Z793 79),Z4802,Z7591,(R u79 Z793 79)⟩,⟨Z1812,Z5604,Z1812,Z1812⟩,⟨(R u113 Z2738 113),(R Z6199 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z185,Z3830,Z7033,Z185⟩,⟨(R (R u22 Z1102 22) u24 24),Z4903,(R Z7732 u118 118),(R (R u22 Z1102 22) u24 24)⟩,⟨(R u104 Z2073 104),Z5749,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u42 Z2981 42),Z6416,(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨(R u1 Z414 1),Z4328,Z7162,(R u1 Z414 1)⟩,⟨Z1314,(R Z5028 u102 102),Z1314,Z1314⟩,⟨(R u44 (R u42 Z2255 42) 44),Z5865,(R u44 (R u42 Z2255 42) 44),(R u44 (R u42 Z2255 42) 44)⟩,⟨Z3197,Z6580,Z3197,Z3197⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),(R Z4576 u36 36),(R Z7279 u82 82),(R u79 (R u78 Z648 78) 79)⟩,⟨Z1497,Z5506,Z1497,Z1497⟩,⟨(R u113 Z2531 113),Z6078,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3316,Z6742,Z3316,Z3316⟩⟩⟩,⟨⟨⟨Z35,Z3649,Z6936,Z35⟩,⟨(R Z939 u20 20),(R Z4822 u90 90),Z7631,(R Z939 u20 20)⟩,⟨Z1871,Z5642,Z1871,Z1871⟩,⟨(R u63 Z2808 63),(R Z6231 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3880,(R Z7052 u82 82),(R u65 Z237 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z4969 u36 36) u90 90),(R Z7774 u118 118),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2109,(R Z5775 u36 36),Z2109,Z2109⟩,⟨(R u127 Z3049 127),Z6479,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z480 u14 14),(R Z4406 u90 90),(R Z7189 u82 82),(R Z480 u14 14)⟩,⟨Z1387,Z5053,Z1387,Z1387⟩,⟨Z2338,Z5970,Z2338,Z2338⟩,⟨Z3226,(R Z6623 u118 118),Z3226,Z3226⟩⟩,⟨⟨(R u78 Z712 78),(R Z4614 u102 102),Z7332,(R u78 Z712 78)⟩,⟨(R u78 Z1542 78),(R Z5531 u90 90),(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨(R u49 Z2548 49),(R Z6104 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3375,(R Z6777 u118 118),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3688,Z6974,(R u65 Z70 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z4855,Z7664,(R u88 (R u84 Z1014 84) 88)⟩,⟨Z1923,(R Z5674 u102 102),Z1923,Z1923⟩,⟨Z2860,Z6280,Z2860,Z2860⟩⟩,⟨⟨(R u15 Z309 15),Z4032,Z7104,(R u15 Z309 15)⟩,⟨Z1254,Z4988,Z1254,Z1254⟩,⟨(R u42 Z2145 42),(R Z5794 u102 102),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3099,Z6520,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z555 79),(R Z4478 u102 102),(R Z7221 u82 82),(R u79 Z555 79)⟩,⟨Z1413,Z5451,Z1413,Z1413⟩,⟨Z2362,Z6019,Z2362,Z2362⟩,⟨(R u127 Z3252 127),(R Z6694 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4696,Z7423,(R u15 Z734 15)⟩,⟨(R u88 Z1643 88),(R (R Z5549 u36 36) u90 90),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2624 113),Z6135,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3493,Z6838,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z141,Z3763,Z6998,Z141⟩,⟨(R Z1074 u86 86),Z4878,(R Z7695 u118 118),(R Z1074 u86 86)⟩,⟨(R Z1999 u40 40),(R Z5721 u102 102),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2940 113),Z6334,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z374 u24 24),Z4097,(R Z7126 u118 118),(R Z374 u24 24)⟩,⟨Z1295,Z5009,Z1295,Z1295⟩,⟨Z2215,Z5823,Z2215,Z2215⟩,⟨(R u63 Z3140 63),Z6548,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z602,Z4538,(R Z7244 u82 82),Z602⟩,⟨Z1464,(R Z5473 u102 102),Z1464,Z1464⟩,⟨Z2454,Z6042,Z2454,Z2454⟩,⟨(R u63 Z3269 63),Z6718,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4736,Z7478,(R u79 Z753 79)⟩,⟨(R Z1735 u36 36),(R Z5575 u90 90),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2681,Z6166,Z2681,Z2681⟩,⟨Z3542,Z6891,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3617,Z6917,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4808,Z7599,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1817,(R (R Z5608 u36 36) u102 102),Z1817,Z1817⟩,⟨(R u113 Z2745 113),(R Z6210 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z194,Z3854,(R Z7037 u82 82),Z194⟩,⟨(R Z1153 u24 24),Z4955,Z7745,(R Z1153 u24 24)⟩,⟨(R u104 (R Z2077 u102 102) 104),(R (R Z5753 u36 36) u102 102),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R Z3012 u106 106),Z6436,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z429,Z4354,Z7171,Z429⟩,⟨Z1356,Z5035,Z1356,Z1356⟩,⟨Z2295,Z5871,Z2295,Z2295⟩,⟨Z3201,Z6592,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z659 79),(R Z4583 u36 36),(R Z7287 u82 82),(R u79 Z659 79)⟩,⟨(R u22 Z1502 22),(R (R Z5511 u36 36) u90 90),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2535 113),Z6087,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3320,(R Z6749 u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3665,(R Z6944 u118 118),(R u1 Z39 1)⟩,⟨(R u84 Z949 84),Z4827,Z7635,(R u84 Z949 84)⟩,⟨Z1892,Z5650,Z1892,Z1892⟩,⟨(R u63 Z2826 63),Z6248,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z247,Z3884,Z7067,Z247⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z4974 u90 90),Z7807,(R u88 (R u84 Z1225 84) 88)⟩,⟨(R Z2131 u106 106),(R Z5779 u36 36),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3057 127),(R Z6486 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z512,(R Z4418 u90 90),(R Z7193 u82 82),Z512⟩,⟨Z1392,(R Z5420 u90 90),Z1392,Z1392⟩,⟨Z2344,Z5991,Z2344,Z2344⟩,⟨(R u63 Z3232 63),Z6660,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u78 Z716 78),Z4634,Z7354,(R u78 Z716 78)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5536 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2569 113),Z6112,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3395,Z6814,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3719,(R Z6980 u118 118),(R u1 Z92 1)⟩,⟨Z1023,(R Z4862 u36 36),(R Z7676 u118 118),Z1023⟩,⟨Z1932,Z5704,Z1932,Z1932⟩,⟨(R (R Z2884 u24 24) u40 40),Z6292,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z331 79),Z4046,Z7108,(R u79 Z331 79)⟩,⟨Z1274,(R Z4993 u102 102),Z1274,Z1274⟩,⟨(R u44 (R u42 Z2149 42) 44),(R Z5804 u102 102),(R u44 (R u42 Z2149 42) 44),(R u44 (R u42 Z2149 42) 44)⟩,⟨Z3112,(R Z6525 u118 118),Z3112,Z3112⟩⟩,⟨⟨Z565,Z4506,(R Z7226 u82 82),Z565⟩,⟨Z1426,(R Z5455 u102 102),Z1426,Z1426⟩,⟨(R u78 Z2384 78),(R Z6024 u118 118),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u127 Z3256 127),Z6700,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4708,Z7433,(R u15 Z741 15)⟩,⟨(R u88 Z1649 88),(R (R Z5555 u90 90) u102 102),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2635 113),Z6146,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3500,(R Z6846 u118 118),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3769,(R Z7007 u118 118),(R (R Z164 u20 20) u36 36)⟩,⟨(R u22 Z1083 22),Z4889,(R Z7703 u118 118),(R u22 Z1083 22)⟩,⟨(R u104 Z2006 104),Z5726,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2952 113),(R Z6342 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4106,Z7133,(R (R Z379 u24 24) u40 40)⟩,⟨Z1299,(R Z5013 u36 36),Z1299,Z1299⟩,⟨(R Z2236 u108 108),Z5831,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3154 127),Z6558,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z613 u108 108),Z4546,(R Z7249 u82 82),(R Z613 u108 108)⟩,⟨Z1471,(R Z5479 u102 102),Z1471,Z1471⟩,⟨(R u104 Z2495 104),Z6058,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3273 63),Z6722,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z764 15),Z4740,(R Z7486 u118 118),(R u15 Z764 15)⟩,⟨(R Z1762 u106 106),(R Z5580 u90 90),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u84 Z2686 84),(R Z6174 u82 82),(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3566,Z6898,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3632,Z6924,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4812,Z7609,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z1850 104),(R Z5616 u36 36),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u22 Z2766 22),(R Z6219 u82 82),(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨(R u1 Z212 1),Z3868,(R Z7042 u82 82),(R u1 Z212 1)⟩,⟨(R u88 Z1159 88),Z4960,(R Z7757 u118 118),(R u88 Z1159 88)⟩,⟨(R u104 Z2081 104),(R (R Z5758 u36 36) u102 102),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6444 u118 118),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z441 65),Z4366,(R Z7177 u82 82),(R u65 Z441 65)⟩,⟨Z1367,Z5045,Z1367,Z1367⟩,⟨Z2316,Z5955,Z2316,Z2316⟩,⟨Z3210,Z6600,Z3210,Z3210⟩⟩,⟨⟨(R u78 Z704 78),(R Z4590 u102 102),(R Z7291 u82 82),(R u78 Z704 78)⟩,⟨(R u22 Z1509 22),(R Z5518 u90 90),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2540 113),Z6092,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3327,(R Z6754 u82 82),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3672,Z6961,(R u1 Z43 1)⟩,⟨(R u84 Z953 84),Z4836,Z7642,(R u84 Z953 84)⟩,⟨Z1897,Z5655,Z1897,Z1897⟩,⟨(R u127 Z2841 127),Z6256,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z269 u14 14),(R Z3994 u90 90),(R Z7080 u118 118),(R Z269 u14 14)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z4978 u90 90),Z7816,(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u44 (R u42 Z2137 42) 44),(R Z5784 u36 36),(R u44 (R u42 Z2137 42) 44),(R u44 (R u42 Z2137 42) 44)⟩,⟨Z3068,Z6494,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z524 15),(R Z4434 u102 102),(R Z7199 u82 82),(R u15 Z524 15)⟩,⟨Z1397,(R Z5429 u90 90),Z1397,Z1397⟩,⟨(R u42 Z2349 42),Z5999,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u63 Z3239 63),(R Z6666 u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u78 Z720 78),Z4646,Z7384,(R u78 Z720 78)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5540 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2594,Z6123,Z2594,Z2594⟩,⟨Z3417,Z6819,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3735,Z6984,(R u65 Z117 65)⟩,⟨Z1049,(R Z4867 u36 36),(R Z7685 u118 118),Z1049⟩,⟨Z1942,(R Z5712 u36 36),Z1942,Z1942⟩,⟨(R u88 Z2903 88),Z6306,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4066 u90 90),(R Z7116 u118 118),(R u79 Z341 79)⟩,⟨(R Z1286 u90 90),Z5000,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u42 Z2153 42),(R Z5809 u102 102),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R Z3121 u108 108),Z6531,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4518 u102 102),(R Z7234 u82 82),(R u44 Z580 44)⟩,⟨Z1430,Z5462,Z1430,Z1430⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6031,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3260 127),Z6707,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4716,Z7440,(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5560 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2658,Z6155,Z2658,Z2658⟩,⟨Z3521,(R Z6881 u118 118),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z172,Z3799,(R Z7014 u118 118),Z172⟩,⟨(R u22 Z1093 22),Z4894,(R Z7710 u118 118),(R u22 Z1093 22)⟩,⟨(R u104 Z2013 104),Z5738,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u113 Z2958 113),Z6347,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u88 Z391 88),Z4114,Z7144,(R u88 Z391 88)⟩,⟨Z1303,(R Z5019 u36 36),Z1303,Z1303⟩,⟨Z2241,Z5854,Z2241,Z2241⟩,⟨(R u127 Z3165 127),(R Z6563 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4554 u36 36) u102 102),(R (R Z7255 u82 82) u118 118),(R Z617 u108 108)⟩,⟨Z1481,Z5486,Z1481,Z1481⟩,⟨(R u49 Z2515 49),Z6063,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3293 127),(R Z6729 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4745,Z7575,(R u15 Z768 15)⟩,⟨(R Z1787 u36 36),(R Z5584 u90 90),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2690,(R Z6186 u82 82),Z2690,Z2690⟩,⟨Z3577,(R Z6902 u82 82),Z3577,Z3577⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38041 ok38041)
