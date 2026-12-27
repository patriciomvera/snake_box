import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s29599 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342691) (lf 57349) (lf 57349)) (node (lf 88255274414891845003001860) (lf 6862945479326081286160) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13893165199) (lf 119859653066816) (lf 13893165199) (lf 13893165199)) (node (lf 7852679251) (lf 9395535884) (lf 7852679251) (lf 7852679251))) (node (node (lf 11476885643) (lf 107212048367632) (lf 11476885643) (lf 11476885643)) (node (lf 129753983303820) (lf 1080949679992504348) (lf 129753983303820) (lf 129753983303820)) (node (lf 9224371956933029675210) (lf 882782499154460684) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315739) (lf 8560262109091584475156) (lf 16846315739) (lf 16846315739))) (node (node (lf 10182836931262867980292) (lf 11678277678) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 66524279136309) (lf 963862687287787560) (lf 66524279136309) (lf 66524279136309)) (node (lf 1597603) (lf 882796792805621798) (lf 1597603) (lf 1597603)) (node (lf 17248952545) (lf 115459861659686) (lf 17248952545) (lf 17248952545))) (node (node (lf 14832345243) (lf 1008911876090232867) (lf 14832345243) (lf 14832345243)) (node (lf 680003) (lf 9298086850338686091310) (lf 680003) (lf 680003)) (node (lf 15772246187) (lf 972878680957845560) (lf 15772246187) (lf 15772246187)) (node (lf 3522871) (lf 127557845188696) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1204363) (lf 3252619) (lf 1204363) (lf 1204363)) (node (lf 127005875364007) (lf 9297933711458680799248) (lf 127005875364007) (lf 127005875364007)) (node (lf 12470404365078690807826) (lf 131955220676686) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 68727597867109) (lf 120955675049996) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 11610988677) (lf 963859940924637212) (lf 11610988677) (lf 11610988677)) (node (lf 63225878454323) (lf 6715389554328785485864) (lf 63225878454323) (lf 63225878454323)) (node (lf 16980353243) (lf 1004400583371014164) (lf 16980353243) (lf 16980353243)) (node (lf 141304224719085) (lf 13153894436) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14429642899) (lf 1597492) (lf 14429642899) (lf 14429642899)) (node (lf 11585104751532957909018) (lf 11543150636) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16443613413) (lf 12819251250) (lf 16443613413) (lf 16443613413)) (node (lf 3293453) (lf 97867943788586) (lf 3293453) (lf 3293453))) (node (node (lf 778267) (lf 113260637388878) (lf 778267) (lf 778267)) (node (lf 1035941177349128326) (lf 1008908577555300404) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 139104127639725) (lf 1004423676336767044) (lf 139104127639725) (lf 139104127639725)) (node (lf 3260741) (lf 8560262125584258891826) (lf 3260741) (lf 3260741)))) (node (node (node (lf 10000375941) (lf 3383707) (lf 10000375941) (lf 10000375941)) (node (lf 127555698237606) (lf 8265006115321614434320) (lf 127555698237606) (lf 127555698237606)) (node (lf 48934106587159) (lf 138552827412566) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121147495) (lf 9003056020057410568204) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187857) (lf 864783498371137576) (lf 1187857) (lf 1187857)) (node (lf 29140480991253) (lf 864783491727261736) (lf 29140480991253) (lf 29140480991253)) (node (lf 1827023) (lf 1062954525352886292) (lf 1827023) (lf 1827023)) (node (lf 909407) (lf 909828284765110308) (lf 909407) (lf 909407))) (node (node (lf 1515681) (lf 927841589735833654) (lf 1515681) (lf 1515681)) (node (lf 12550774941) (lf 8855301941074556616748) (lf 12550774941) (lf 12550774941)) (node (lf 16577781927) (lf 14496292952) (lf 16577781927) (lf 16577781927)) (node (lf 3522845) (lf 129754318340146) (lf 3522845) (lf 3522845))) (node (node (lf 1564815) (lf 16912769148) (lf 1564815) (lf 1564815)) (node (lf 99740291233317385788735498) (lf 1008923970718318644) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584210991) (lf 945866978798223434) (lf 7584210991) (lf 7584210991)) (node (lf 3408207) (lf 9002920936257845018680) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1187975) (lf 107212047810576) (lf 1187975) (lf 1187975)) (node (lf 129205167055019) (lf 8855446040869469945872) (lf 129205167055019) (lf 129205167055019)) (node (lf 66526963769431) (lf 1135026961187274842) (lf 66526963769431) (lf 66526963769431)) (node (lf 66527500640313) (lf 111060607123476) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10134659219) (lf 927836092177694764) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957911) (lf 837761897721184296) (lf 101717107957911) (lf 101717107957911)) (node (lf 942187) (lf 122608834625572) (lf 942187) (lf 942187)) (node (lf 1827007) (lf 972892974139195428) (lf 1827007) (lf 1827007))) (node (node (lf 14698111123) (lf 963877535123947578) (lf 14698111123) (lf 14698111123)) (node (lf 516143) (lf 8855446056262632734764) (lf 516143) (lf 516143)) (node (lf 131957033582760) (lf 882803389875388466) (lf 131957033582760) (lf 131957033582760)) (node (lf 3309867) (lf 129755526299716) (lf 3309867) (lf 3309867))) (node (node (lf 12953329809) (lf 123156242038880) (lf 12953329809) (lf 12953329809)) (node (lf 1941725) (lf 1008906380142968886) (lf 1941725) (lf 1941725)) (node (lf 62129856946281) (lf 990910671653404760) (lf 62129856946281) (lf 62129856946281)) (node (lf 3244381) (lf 8560262136579375169606) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 155659) (lf 3342701) (lf 155659) (lf 155659)) (node (lf 30239321546759) (lf 8264898028930557345808) (lf 30239321546759) (lf 30239321546759)) (node (lf 1843407) (lf 138551351017536) (lf 1843407) (lf 1843407)) (node (lf 16577896691) (lf 990868890009763852) (lf 16577896691) (lf 16577896691))) (node (node (lf 1155085) (lf 774708756574732316) (lf 1155085) (lf 1155085)) (node (lf 96218744414351) (lf 864776898415689756) (lf 96218744414351) (lf 96218744414351)) (node (lf 9224371956382669815962) (lf 1004418175020449804) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846119099) (lf 11140382756) (lf 16846119099) (lf 16846119099))) (node (node (lf 85771907383428) (lf 1080971124630487086) (lf 85771907383428) (lf 85771907383428)) (node (lf 35737953542185) (lf 9298167911833444024360) (lf 35737953542185) (lf 35737953542185)) (node (lf 7852597349) (lf 1044926379995160614) (lf 7852597349) (lf 7852597349)) (node (lf 3162371) (lf 129753513033766) (lf 3162371) (lf 3162371))) (node (node (lf 10805813389) (lf 1080971125838446656) (lf 10805813389) (lf 10805813389)) (node (lf 1728707) (lf 138550143057966) (lf 1728707) (lf 1728707)) (node (lf 68727060930661) (lf 1098983324787834936) (lf 68727060930661) (lf 68727060930661)) (node (lf 3506491) (lf 134155183489116) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597587) (lf 3473785) (lf 1597587) (lf 1597587)) (node (lf 8486322021408760414342) (lf 927820693310439440) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 133605361377491) (lf 8265105228598277226574) (lf 133605361377491) (lf 133605361377491)) (node (lf 13724936103172250681396) (lf 7305739392490930634764) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 3154255887) (lf 1008913529384468508) (lf 3154255887) (lf 3154255887)) (node (lf 102816619585683) (lf 94569274638376) (lf 102816619585683) (lf 102816619585683)) (node (lf 15101304989) (lf 882786897200971796) (lf 15101304989) (lf 15101304989)) (node (lf 139104664527069) (lf 14496235556) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1237141) (lf 123151745187875) (lf 1237141) (lf 1237141)) (node (lf 16845856947) (lf 7084369473998944649260) (lf 16845856947) (lf 16845856947)) (node (lf 1892455) (lf 13154902084) (lf 1892455) (lf 1892455)) (node (lf 3457297) (lf 111062083518506) (lf 3457297) (lf 3457297))) (node (node (lf 1319067) (lf 14362632278) (lf 1319067) (lf 1319067)) (node (lf 7047012421) (lf 1080969471201902644) (lf 7047012421) (lf 7047012421)) (node (lf 16980517101) (lf 1098986074036666436) (lf 16980517101) (lf 16980517101)) (node (lf 3211591) (lf 9003056040948131495986) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2617434119) (lf 89619861889040) (lf 2617434119) (lf 2617434119)) (node (lf 58827831877675) (lf 7896134284241535614992) (lf 58827831877675) (lf 58827831877675)) (node (lf 135804250415315) (lf 138553095848026) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986667575) (lf 828743699055018004) (lf 7986667575) (lf 7986667575))) (node (node (lf 149535729000462) (lf 1080971124227833896) (lf 149535729000462) (lf 149535729000462)) (node (lf 64325255864357) (lf 981877083783725096) (lf 64325255864357) (lf 64325255864357)) (node (lf 106390194929471084095537184) (lf 1099000914557960212) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105583) (lf 1062950674377408548) (lf 2105583) (lf 2105583))) (node (node (lf 972878685320429716) (lf 1008906383028650038) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 16980123821) (lf 7896134299634698403884) (lf 16980123821) (lf 16980123821)) (node (lf 62129454243881) (lf 14967079004) (lf 62129454243881) (lf 62129454243881)) (node (lf 3522847) (lf 111063023042616) (lf 3522847) (lf 3522847))) (node (node (lf 4362346525) (lf 1008923977362178134) (lf 4362346525) (lf 4362346525)) (node (lf 14698504331) (lf 1135030259721961524) (lf 14698504331) (lf 14698504331)) (node (lf 7449731119) (lf 1044946171204460618) (lf 7449731119) (lf 7449731119)) (node (lf 3162451) (lf 8560280143281303289912) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1384593) (lf 864780748316999696) (lf 1384593) (lf 1384593)) (node (lf 8633913991695816810658) (lf 1134986279257047056) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 15034163414) (lf 122607492390962) (lf 15034163414) (lf 15034163414)) (node (lf 113643491687329514818043960) (lf 129752305074196) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12013723795) (lf 963864889196724268) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 8043645199630836695080) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990885) (lf 118753631862820) (lf 1990885) (lf 1990885)) (node (lf 8658067569) (lf 1062968266563715108) (lf 8658067569) (lf 8658067569))) (node (node (lf 8043618171440365453450) (lf 1008913531397734458) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564847) (lf 1135001672419835948) (lf 1564847) (lf 1564847)) (node (lf 7315742763) (lf 1004421476105519154) (lf 7315742763) (lf 7315742763)) (node (lf 3457327) (lf 127556637229126) (lf 3457327) (lf 3457327))) (node (node (lf 303139) (lf 131954482544752) (lf 303139) (lf 303139)) (node (lf 15906414733) (lf 123157785346106) (lf 15906414733) (lf 15906414733)) (node (lf 1657395039200723048) (lf 1062968266563772504) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3318163) (lf 8560280160873489334360) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138821) (lf 3441009) (lf 1138821) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 7084324422609508073488) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1974497) (lf 1008911877701107776) (lf 1974497) (lf 1974497)) (node (lf 16577880275) (lf 8560036924712169029644) (lf 16577880275) (lf 16577880275))) (node (node (lf 9887580933094851559428) (lf 819744752848519196) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 855780147877691534) (lf 131951865233436) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 68725718605853) (lf 1062972117002059788) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658419804) (lf 1062940778772611108) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3691175943) (lf 107214597963828) (lf 3691175943) (lf 3691175943)) (node (lf 106115288719529) (lf 783720896652492844) (lf 106115288719529) (lf 106115288719529)) (node (lf 7315693637) (lf 14966669354) (lf 7315693637) (lf 7315693637)) (node (lf 3252619) (lf 7969822193439333613606) (lf 3252619) (lf 3252619))) (node (node (lf 14832345229) (lf 13825761358) (lf 14832345229) (lf 14832345229)) (node (lf 125357547602052) (lf 1135002771931463726) (lf 125357547602052) (lf 125357547602052)) (node (lf 13429788193594314408036) (lf 909834883244310596) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3408193) (lf 7231952437086679138354) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483134469) (lf 3219847) (lf 2483134469) (lf 2483134469)) (node (lf 57727112241189) (lf 1080943082922737680) (lf 57727112241189) (lf 57727112241189)) (node (lf 1089990970954113218) (lf 9298167932724164952142) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 138554908754148) (lf 8707691942095406694412) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 9731956871) (lf 1134996726765027356) (lf 9731956871) (lf 9731956871)) (node (lf 837769598262853778) (lf 774711502937882664) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1826911) (lf 909832138022010900) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345131228) (lf 16375513124) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1777815) (lf 131948911951907) (lf 1777815) (lf 1777815)) (node (lf 102816351084699) (lf 819749698234925100) (lf 102816351084699) (lf 102816351084699)) (node (lf 6912794663) (lf 13288333382) (lf 6912794663) (lf 6912794663)) (node (lf 3227925) (lf 129753781469226) (lf 3227925) (lf 3227925))) (node (node (lf 1826977) (lf 14631329882) (lf 1826977) (lf 1826977)) (node (lf 180326886998084) (lf 1008919572671742004) (lf 180326886998084) (lf 180326886998084)) (node (lf 139104127590573) (lf 945864779774967878) (lf 139104127590573) (lf 139104127590573)) (node (lf 3490121) (lf 8560172056890246201400) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1237127) (lf 102265520676922) (lf 1237127) (lf 1237127)) (node (lf 90068884532266470469812234) (lf 119856431841296) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 118211661586583) (lf 16107110512) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781943) (lf 1044916484390027284) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187981) (lf 1135014319756378152) (lf 1187981) (lf 1187981)) (node (lf 11363716797751741530132) (lf 7084369471799921393704) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 17248821465) (lf 778276) (lf 17248821465) (lf 17248821465)) (node (lf 2056431) (lf 1044942872669356068) (lf 2056431) (lf 2056431))) (node (node (lf 6107144219) (lf 100066497855542) (lf 6107144219) (lf 6107144219)) (node (lf 138551351525548) (lf 119858310889516) (lf 138551351525548) (lf 138551351525548)) (node (lf 7584161833) (lf 15839256684) (lf 7584161833) (lf 7584161833)) (node (lf 3309861) (lf 127555697705016) (lf 3309861) (lf 3309861))) (node (node (lf 6510092321) (lf 1008926174237950042) (lf 6510092321) (lf 6510092321)) (node (lf 1810635) (lf 8265006136212335362102) (lf 1810635) (lf 1810635)) (node (lf 16175194287) (lf 1099000918181838922) (lf 16175194287) (lf 16175194287)) (node (lf 3293523) (lf 9003056044246666379320) (lf 3293523) (lf 3293523)))) (node (node (node (lf 5033271307) (lf 963859940119330832) (lf 5033271307) (lf 5033271307)) (node (lf 1417261) (lf 8264898035527627112476) (lf 1417261) (lf 1417261)) (node (lf 67626206978123) (lf 860280996711710732) (lf 67626206978123) (lf 67626206978123)) (node (lf 8389615707) (lf 7969795161945964691476) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161436819) (lf 1008900885470511148) (lf 14161436819) (lf 14161436819)) (node (lf 7010591510958326464662) (lf 9298023796645367906344) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990887) (lf 127556167467044) (lf 1990887) (lf 1990887)) (node (lf 8658034785) (lf 1098999263142838308) (lf 8658034785) (lf 8658034785))) (node (node (lf 51129237020685) (lf 1135009371618508858) (lf 51129237020685) (lf 51129237020685)) (node (lf 11806492703664705568800) (lf 1008901980485484590) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040960235) (lf 1099000916571226162) (lf 16040960235) (lf 16040960235)) (node (lf 3309875) (lf 120959835799626) (lf 3309875) (lf 3309875))) (node (node (lf 1368227) (lf 6198808649475800924176) (lf 1368227) (lf 1368227)) (node (lf 12322848423038629232654) (lf 981886981401952314) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16175194345) (lf 1044956066809110620) (lf 16175194345) (lf 16175194345)) (lf 3473761)))) (node (node (node (node (lf 1138823) (lf 3539313) (lf 1138823) (lf 1138823)) (node (lf 127005338443943) (lf 8043555114444149587984) (lf 127005338443943) (lf 127005338443943)) (node (lf 1728595) (lf 1135012667536113728) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 101164465455116) (lf 16309182643) (lf 16309182643))) (node (node (lf 11610988683) (lf 864780749122306076) (lf 11610988683) (lf 11610988683)) (node (lf 8781505959233624260750) (lf 1008892086491807772) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1567320846287716380) (lf 12819005460) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 139105067245805) (lf 972870983906312228) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1237127) (lf 107215269134388) (lf 1237127) (lf 1237127)) (node (lf 105565532897448) (lf 8264925065921484406828) (lf 105565532897448) (lf 105565532897448)) (node (lf 6778560549) (lf 909820589593149482) (lf 6778560549) (lf 6778560549)) (node (lf 3326211) (lf 8560262118987189125158) (lf 3326211) (lf 3326211))) (node (node (lf 270351) (lf 981897981551394894) (lf 270351) (lf 270351)) (node (lf 98531217821735768159698950) (lf 1008906378532012084) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13429788193594314358828) (lf 1004418178778546244) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3522881) (lf 9002839868166017318962) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630814725) (lf 3441021) (lf 4630814725) (lf 4630814725)) (node (lf 12416524455) (lf 7600923328666862616592) (lf 12416524455) (lf 12416524455)) (node (lf 8929206034056095482002) (lf 119861129461846) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 138554908754148) (lf 8560262104693537964044) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 11745222791) (lf 92362466721827) (lf 11745222791) (lf 11745222791)) (node (lf 8929061901273685835922) (lf 8043564134837543878696) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 778319) (lf 1004418175557320724) (lf 778319) (lf 778319)) (node (lf 1007735) (lf 990889780730806308) (lf 1007735) (lf 1007735))) (node (node (lf 14563942549) (lf 138549404860468) (lf 14563942549) (lf 14563942549)) (node (lf 9224227823600260169882) (lf 105564659515436) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15638257831) (lf 14966931530) (lf 15638257831) (lf 15638257831)) (node (lf 3375389) (lf 107764085456946) (lf 3375389) (lf 3375389))) (node (node (lf 1826971) (lf 16107462768) (lf 1826971) (lf 1826971)) (node (lf 12175328519692063694914) (lf 15033172020) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1957999) (lf 1044943972181205062) (lf 1957999) (lf 1957999)) (node (lf 3260747) (lf 8560181064089500958776) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13355835527) (lf 734172510832263184) (lf 13355835527) (lf 13355835527)) (node (lf 102815948431499) (lf 138548129792016) (lf 102815948431499) (lf 102815948431499)) (node (lf 9076798002144061472918) (lf 1080981566367072342) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 70926621122617) (lf 97866467393556) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 5570207763) (lf 878301994438541356) (lf 5570207763) (lf 5570207763)) (node (lf 93696104730989123407855654) (lf 7084387486198430908456) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 843877) (lf 122607894986788) (lf 843877) (lf 843877)) (node (lf 2023647) (lf 1044943972181000228) (lf 2023647) (lf 2023647))) (node (node (lf 10537361547) (lf 927848738104918074) (lf 10537361547) (lf 10537361547)) (node (lf 138551351410844) (lf 138550008840236) (lf 138551351410844) (lf 138551351410844)) (node (lf 131957033582820) (lf 16375513183) (lf 131957033582820) (lf 131957033582820)) (node (lf 3424553) (lf 111063828348996) (lf 3424553) (lf 3424553))) (node (node (lf 15100813469) (lf 1135026963804553306) (lf 15100813469) (lf 15100813469)) (node (lf 15906463885) (lf 123157516910646) (lf 15906463885) (lf 15906463885)) (node (lf 16040911023) (lf 1044950569250971730) (lf 16040911023) (lf 16040911023)) (node (lf 3473751) (lf 9003056050843736145988) (lf 3473751) (lf 3473751)))) (node (node (node (lf 11476770955) (lf 1008895936393117712) (lf 11476770955) (lf 11476770955)) (node (lf 59926403915789) (lf 95667980976156) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510733439131) (lf 9396019212) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599027) (lf 7969876226739257507860) (lf 16980599027) (lf 16980599027))) (node (node (lf 29139004465157) (lf 107213927415852) (lf 29139004465157) (lf 29139004465157)) (node (lf 9076653868811560468630) (lf 131952670539816) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925315) (lf 134155384815652) (lf 1925315) (lf 1925315)) (node (lf 8657838145) (lf 93469628776486) (lf 8657838145) (lf 8657838145))) (node (node (lf 86322065875085) (lf 12886237248) (lf 86322065875085) (lf 86322065875085)) (node (lf 1597507) (lf 102266258800686) (lf 1597507) (lf 1597507)) (node (lf 16040943819) (lf 909828286174543928) (lf 16040943819) (lf 16040943819)) (node (lf 3359031) (lf 120960372670546) (lf 3359031) (lf 3359031))) (node (node (lf 29139809902597) (lf 8264843985735028801552) (lf 29139809902597) (lf 29139809902597)) (node (lf 13893198023) (lf 8043708263219759530048) (lf 13893198023) (lf 13893198023)) (node (lf 17248952553) (lf 666609713080860684) (lf 17248952553) (lf 17248952553)) (lf 3162467))))) (node (node (node (node (node (lf 90117) (lf 3178861) (lf 90117) (lf 90117)) (node (lf 88255274414894044026257412) (lf 7084306408210998558736) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 16040714383) (lf 123158187999296) (lf 16040714383) (lf 16040714383)) (node (lf 7852679219) (lf 828739301008506892) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624369291) (lf 1134996725959720976) (lf 13624369291) (lf 13624369291)) (node (lf 1433647) (lf 100066027552796) (lf 1433647) (lf 1433647)) (node (lf 8191345281055680184474) (lf 1004411577950584844) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315707) (lf 9002983966861419020308) (lf 16846315707) (lf 16846315707))) (node (node (lf 1243022086335799300) (lf 13087653934) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 35737953558569) (lf 8855419032465845207080) (lf 35737953558569) (lf 35737953558569)) (node (lf 8929278100447367282850) (lf 945847187588923430) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17248952513) (lf 118758396592166) (lf 17248952513) (lf 17248952513))) (node (node (lf 88521223348365) (lf 1008911880586788928) (lf 88521223348365) (lf 88521223348365)) (node (lf 1614019) (lf 123156980039726) (lf 1614019) (lf 1614019)) (node (lf 9224444023324234301610) (lf 1044940129259290680) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359035) (lf 129756868477016) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335435) (lf 3375481) (lf 1335435) (lf 1335435)) (node (lf 6715398561535624495238) (lf 95667175669776) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12470512451469747699730) (lf 13825409102) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 68727597867061) (lf 127552744914956) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11611119757) (lf 963877533110681628) (lf 11611119757) (lf 11611119757)) (node (lf 63225878470707) (lf 6862963506918730334248) (lf 63225878470707) (lf 63225878470707)) (node (lf 14832853149) (lf 860288693830090772) (lf 14832853149) (lf 14832853149)) (node (lf 17249050869) (lf 13288128548) (lf 17249050869) (lf 17249050869))) (node (node (lf 12282159239) (lf 117660831105076) (lf 12282159239) (lf 12282159239)) (node (lf 11585104751532957843482) (lf 963864884029063212) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15906676933) (lf 12819300408) (lf 15906676933) (lf 15906676933)) (node (lf 3326221) (lf 101166478721066) (lf 3326221) (lf 3326221))) (node (node (lf 188431) (lf 113262784872526) (lf 188431) (lf 188431)) (node (lf 1035945575395639430) (lf 1080966172666970164) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726061) (lf 1044942872669577284) (lf 15906726061) (lf 15906726061)) (node (lf 3293509) (lf 9002983983354093436978) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221601413) (lf 3473791) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 8855301925681393827856) (lf 1400875) (lf 1400875)) (node (lf 65426915254343) (lf 123159932829786) (lf 65426915254343) (lf 65426915254343)) (node (lf 8121147479) (lf 747678904554389524) (lf 8121147479) (lf 8121147479))) (node (node (lf 1224996691971784716) (lf 11275624488) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 64324987412517) (lf 927833887449972776) (lf 64324987412517) (lf 64324987412517)) (node (lf 1843297) (lf 1062930883168428052) (lf 1843297) (lf 1843297)) (node (lf 115457138689183988937637950) (lf 972878680487821348) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1777825) (lf 12215148598) (lf 1777825) (lf 1777825)) (node (lf 16980074669) (lf 864785694508711980) (lf 16980074669) (lf 16980074669)) (node (lf 15503777959) (lf 14967046232) (lf 15503777959) (lf 15503777959)) (node (lf 3359007) (lf 134152364916786) (lf 3359007) (lf 3359007))) (node (node (lf 1826959) (lf 16913031292) (lf 1826959) (lf 1826959)) (node (lf 14698537163) (lf 1135024762163740724) (lf 14698537163) (lf 14698537163)) (node (lf 7449960527) (lf 972888576562495562) (lf 7449960527) (lf 7449960527)) (node (lf 3440975) (lf 8117540271112959230008) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1384583) (lf 819744752043212816) (lf 1384583) (lf 1384583)) (node (lf 129204361715851) (lf 1008885489422041104) (lf 129204361715851) (lf 129204361715851)) (node (lf 8120901719) (lf 1080987063925211232) (lf 8120901719) (lf 8120901719)) (node (lf 113643749955258445950943320) (lf 118757188632596) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10403094675) (lf 927848737165393964) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669491) (lf 7600923341861002149928) (lf 135802102669491) (lf 135802102669491)) (node (lf 106994141370981130044981282) (lf 111057050353700) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445859000902036996286) (lf 1062964968028782628) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12550627467) (lf 981886984287633466) (lf 12550627467) (lf 12550627467)) (node (lf 1581247) (lf 1008900882584829996) (lf 1581247) (lf 1581247)) (node (lf 131957033566376) (lf 1004410480989077554) (lf 131957033566376) (lf 131957033566376)) (node (lf 3326251) (lf 134153572876356) (lf 3326251) (lf 3326251))) (node (node (lf 15100813457) (lf 123158389522528) (lf 15100813457) (lf 15100813457)) (node (lf 1810573) (lf 1080963974181027894) (lf 1810573) (lf 1810573)) (node (lf 13577380161132323242088) (lf 1004423677678944344) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3277149) (lf 8560262138778398425162) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 286739) (lf 3285391) (lf 286739) (lf 286739)) (node (lf 56628540153895) (lf 774698304234946576) (lf 56628540153895) (lf 56628540153895)) (node (lf 1974479) (lf 9298122889031309770816) (lf 1974479) (lf 1974479)) (node (lf 16846332147) (lf 1044912086343516172) (lf 16846332147) (lf 16846332147))) (node (node (lf 15944059559947) (lf 878296495806578716) (lf 15944059559947) (lf 15944059559947)) (node (lf 131403384971431) (lf 113260167282716) (lf 131403384971431) (lf 131403384971431)) (node (lf 1810525) (lf 990868890211549196) (lf 1810525) (lf 1810525)) (node (lf 9298289549712696230074) (lf 801731996492808228) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1237015) (lf 107214061633582) (lf 1237015) (lf 1237015)) (node (lf 66524816023605) (lf 1080956277599633448) (lf 66524816023605) (lf 66524816023605)) (node (lf 7047258181) (lf 1044957720237375526) (lf 7047258181) (lf 7047258181)) (node (lf 3187075) (lf 134151559610406) (lf 3187075) (lf 3187075))) (node (node (lf 14832378013) (lf 105564055994432) (lf 14832378013) (lf 14832378013)) (node (lf 1613893) (lf 9298122879135705120814) (lf 1613893) (lf 1613893)) (node (lf 62129722662957) (lf 891820484734795844) (lf 62129722662957) (lf 62129722662957)) (node (lf 3522875) (lf 129757942218856) (lf 3522875) (lf 3522875)))) (node (node (node (lf 7158066364012550996100) (lf 3506553) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 9664102416) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410953375891) (lf 8265123242996786741326) (lf 120410953375891) (lf 120410953375891)) (node (lf 13724918087124272316468) (lf 7969822179145682452492) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 5301739535) (lf 1080971123422527516) (lf 5301739535) (lf 5301739535)) (node (lf 133603213631667) (lf 7895981175048344272936) (lf 133603213631667) (lf 133603213631667)) (node (lf 139103322218653) (lf 1004410478975811604) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980549869) (lf 14764703780) (lf 16980549869) (lf 16980549869))) (node (node (lf 12416376981) (lf 123156241842228) (lf 12416376981) (lf 12416376981)) (node (lf 12550758555) (lf 7600878308063751618604) (lf 12550758555) (lf 12550758555)) (node (lf 7047274567) (lf 13154115652) (lf 7047274567) (lf 7047274567)) (node (lf 3490065) (lf 118758665027626) (lf 3490065) (lf 3490065))) (node (node (lf 1319063) (lf 14362894422) (lf 1319063) (lf 1319063)) (node (lf 7047159879) (lf 1135012667535654964) (lf 7047159879) (lf 7047159879)) (node (lf 139104396091565) (lf 1099000917779185732) (lf 139104396091565) (lf 139104396091565)) (node (lf 3227975) (lf 7305793459875714990136) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4764917767) (lf 107213926793251) (lf 4764917767) (lf 4764917767)) (node (lf 32438747488267) (lf 8855364976076177129488) (lf 32438747488267) (lf 32438747488267)) (node (lf 119311441748119) (lf 131956428636256) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577880279) (lf 882786895388770324) (lf 16577880279) (lf 16577880279))) (node (node (lf 149535729000460) (lf 92369916461096) (lf 149535729000460) (lf 149535729000460)) (node (lf 64325255864341) (lf 1008898681950601256) (lf 64325255864341) (lf 64325255864341)) (node (lf 12987084341976450695200) (lf 122606686879780) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105567) (lf 1098979471933243428) (lf 2105567) (lf 2105567))) (node (node (lf 1269787) (lf 1008913531129298998) (lf 1269787) (lf 1269787)) (node (lf 16980123805) (lf 927836089292013612) (lf 16980123805) (lf 16980123805)) (node (lf 62129454227497) (lf 15570108479) (lf 62129454227497) (lf 62129454227497)) (node (lf 3178789) (lf 115461069619256) (lf 3178789) (lf 3178789))) (node (node (lf 6509830173) (lf 1080981571400237142) (lf 6509830173) (lf 6509830173)) (node (lf 15772246155) (lf 1135039055815114804) (lf 15772246155) (lf 15772246155)) (node (lf 16175194347) (lf 1062960575552520266) (lf 16175194347) (lf 16175194347)) (node (lf 3195219) (lf 8707854095871248138296) (lf 3195219) (lf 3195219)))) (node (node (node (lf 92368641507460) (lf 927831143100301328) (lf 92368641507460) (lf 92368641507460)) (node (lf 8633859947400709554314) (lf 756690502795198492) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1794139) (lf 76972189581324) (lf 1794139) (lf 1794139)) (node (lf 113643749955258445145505848) (lf 134150351650836) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14161207443) (lf 963877534184423468) (lf 14161207443) (lf 14161207443)) (node (lf 135801968418983) (lf 8265006128515753967656) (lf 135801968418983) (lf 135801968418983)) (node (lf 1876163) (lf 122610042732580) (lf 1876163) (lf 1876163)) (node (lf 8658067553) (lf 1098997064119549988) (lf 8658067553) (lf 8658067553))) (node (node (lf 1286173) (lf 1080971125435793466) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 819750793317351470) (lf 1581121) (lf 1581121)) (node (lf 7449960523) (lf 990889780932476978) (lf 7449960523) (lf 7449960523)) (node (lf 3506479) (lf 129755660517446) (lf 3506479) (lf 3506479))) (node (node (lf 319523) (lf 1135039060579942512) (lf 319523) (lf 319523)) (node (lf 15906611341) (lf 131953878499386) (lf 15906611341) (lf 15906611341)) (node (lf 1657395039200706664) (lf 1062972122102333528) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3375457) (lf 9003002018643323879512) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 1204357) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 7600833256674315042832) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1843345) (lf 9298167925027583557696) (lf 1843345) (lf 1843345)) (node (lf 16577880243) (lf 93467883945996) (lf 16577880243) (lf 16577880243))) (node (node (lf 9887652990688889487364) (lf 878301993364799516) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1071961176664260774) (lf 10469965852) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 68725987057693) (lf 81370236092436) (lf 68725987057693) (lf 68725987057693)) (node (lf 14020102025499227619436) (lf 1098969576328445988) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 5838659591) (lf 102265520603188) (lf 5838659591) (lf 5838659591)) (node (lf 12953526455) (lf 6862972516317008347180) (lf 12953526455) (lf 12953526455)) (node (lf 7315693605) (lf 882810541734133802) (lf 7315693605) (lf 7315693605)) (node (lf 3285391) (lf 8117396146029278461990) (lf 3285391) (lf 3285391))) (node (node (lf 8117288054694580748428) (lf 13826023502) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1630279) (lf 837769590141796404) (lf 1630279) (lf 1630279)) (node (lf 13429734148749317144620) (lf 1004413780731969604) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3440961) (lf 7969822200036403380274) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630618117) (lf 3375485) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999399) (lf 7084369458605781860368) (lf 57728185999399) (lf 57728185999399)) (node (lf 981902380672499858) (lf 1080977168320561230) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 138554908754148) (lf 9002839847275296391180) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 11745239183) (lf 1135014318951071772) (lf 11745239183) (lf 11745239183)) (node (lf 1089973376620322978) (lf 783718697629237288) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 794719) (lf 909808494965243924) (lf 794719) (lf 794719)) (node (lf 1056887) (lf 882803388063301668) (lf 1056887) (lf 1056887))) (node (node (lf 14564139159) (lf 131952334995508) (lf 14564139159) (lf 14564139159)) (node (lf 138001260109995) (lf 7084387488397454164012) (lf 138001260109995) (lf 138001260109995)) (node (lf 16040927463) (lf 14966898758) (lf 16040927463) (lf 16040927463)) (node (lf 3277077) (lf 134151828045866) (lf 3277077) (lf 3277077))) (node (node (lf 1269911) (lf 15033720928) (lf 1269911) (lf 1269911)) (node (lf 1663051) (lf 1135020364117164084) (lf 1663051) (lf 1663051)) (node (lf 15906676909) (lf 1004418178912763974) (lf 15906676909) (lf 15906676909)) (node (lf 3162443) (lf 9002893914660080746552) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1368199) (lf 105564055560256) (lf 1368199) (lf 1368199)) (node (lf 102816082665643) (lf 123154966773776) (lf 102816082665643) (lf 102816082665643)) (node (lf 9076798002144061571270) (lf 138554572243056) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577650871) (lf 91269397528596) (lf 16577650871) (lf 16577650871))) (node (node (lf 1319057) (lf 94568939159596) (lf 1319057) (lf 1319057)) (node (lf 1499191) (lf 7896026211044618059816) (lf 1499191) (lf 1499191)) (node (lf 15101272225) (lf 1826852) (lf 15101272225) (lf 15101272225)) (node (lf 2056415) (lf 1062957271447273508) (lf 2056415) (lf 2056415))) (node (node (lf 3959644179) (lf 107214598504502) (lf 3959644179) (lf 3959644179)) (node (lf 138551351525532) (lf 123156845821996) (lf 138551351525532) (lf 138551351525532)) (node (lf 8121032745) (lf 15838576735) (lf 8121032745) (lf 8121032745)) (node (lf 3326245) (lf 129754720993336) (lf 3326245) (lf 3326245))) (node (node (lf 1319069) (lf 1008926176385433690) (lf 1319069) (lf 1319069)) (node (lf 1941707) (lf 8855301946572114755638) (lf 1941707) (lf 1941707)) (node (lf 16040943823) (lf 1004421478253002834) (lf 16040943823) (lf 16040943823)) (node (lf 3342675) (lf 8117540277710028996676) (lf 3342675) (lf 3342675)))) (node (node (node (lf 5033517067) (lf 963877532305375248) (lf 5033517067) (lf 5033517067)) (node (lf 24741897609229) (lf 8855193845887406506012) (lf 24741897609229) (lf 24741897609229)) (node (lf 51133398212635) (lf 765688908842614796) (lf 51133398212635) (lf 51133398212635)) (node (lf 8389615675) (lf 8560090972305744085012) (lf 8389615675) (lf 8389615675))) (node (node (lf 7748434236364146507923) (lf 1008913530458210348) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 113260972589096) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1892547) (lf 127550328922148) (lf 1892547) (lf 1892547)) (node (lf 8658034753) (lf 1062977062656868388) (lf 8658034753) (lf 8658034753))) (node (node (lf 10477894764999764770828) (lf 1135014320964337722) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1441222253865320480) (lf 7084369475098456277038) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16846266603) (lf 882806688410271800) (lf 16846266603) (lf 16846266603)) (node (lf 3375413) (lf 127556905664586) (lf 3375413) (lf 3375413))) (node (node (lf 1400995) (lf 702640710196887568) (lf 1400995) (lf 1400995)) (node (lf 12322920488879339945998) (lf 9298167921729048674362) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 141303419347177) (lf 1062970465587028060) (lf 141303419347177) (lf 141303419347177)) (lf 3490145)))) (node (node (node (node (lf 1204359) (lf 3178869) (lf 1204359) (lf 1204359)) (node (lf 100616656707719) (lf 8264916043329066860560) (lf 100616656707719) (lf 100616656707719)) (node (lf 50033618214931) (lf 117661569302606) (lf 50033618214931) (lf 50033618214931)) (node (lf 2007157) (lf 107761535320076) (lf 2007157) (lf 2007157))) (node (node (lf 10537279629) (lf 927831143905607708) (lf 10537279629) (lf 10537279629)) (node (lf 1466419) (lf 1080949680529866780) (lf 1466419) (lf 1466419)) (node (lf 15101305051) (lf 9932890132) (lf 15101305051) (lf 15101305051)) (node (lf 16980599029) (lf 990885382684229668) (lf 16980599029) (lf 16980599029))) (node (node (lf 1499287) (lf 113260637044788) (lf 1499287) (lf 1499287)) (node (lf 1531963) (lf 819749693805723692) (lf 1531963) (lf 1531963)) (node (lf 15906709733) (lf 990885382885965866) (lf 15906709733) (lf 15906709733)) (node (lf 3178765) (lf 8560280133385698639910) (lf 3178765) (lf 3178765))) (node (node (lf 778273) (lf 1008919577168183374) (lf 778273) (lf 778273)) (node (lf 118211393151111) (lf 1080963973643681844) (lf 118211393151111) (lf 118211393151111)) (node (lf 139104396091627) (lf 972885278027612228) (lf 139104396091627) (lf 139104396091627)) (node (lf 3547567) (lf 9002893911361545863218) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1155205) (lf 3506557) (lf 1155205) (lf 1155205)) (node (lf 128105521160359) (lf 105562780467216) (lf 128105521160359) (lf 128105521160359)) (node (lf 1761367) (lf 123159664394326) (lf 1761367) (lf 1761367)) (node (lf 16913440996) (lf 8707836057283482812428) (lf 16913440996) (lf 16913440996))) (node (node (lf 13892706439) (lf 92369915904040) (lf 13892706439) (lf 13892706439)) (node (lf 31339638579237) (lf 8855220874082240544808) (lf 31339638579237) (lf 31339638579237)) (node (lf 1843423) (lf 972858889748545556) (lf 1843423) (lf 1843423)) (node (lf 1007727) (lf 1044932977064558628) (lf 1007727) (lf 1007727))) (node (node (lf 1515669) (lf 138551552344116) (lf 1515669) (lf 1515669)) (node (lf 12953542829) (lf 7896071249239915102252) (lf 12953542829) (lf 12953542829)) (node (lf 16040911047) (lf 14094426194) (lf 16040911047) (lf 16040911047)) (node (lf 3391773) (lf 118759201898546) (lf 3391773) (lf 3391773))) (node (node (lf 1237135) (lf 16107044931) (lf 1237135) (lf 1237135)) (node (lf 12175256455500754599946) (lf 16107044916) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584211051) (lf 1062958370959122502) (lf 7584211051) (lf 7584211051)) (node (lf 3293515) (lf 7969903268128231079992) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11208417415) (lf 756694357259911184) (lf 11208417415) (lf 11208417415)) (node (lf 129205167038635) (lf 8855401004873196158992) (lf 129205167038635) (lf 129205167038635)) (node (lf 9076798001593970114710) (lf 9298239994716249522262) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528306077785) (lf 101165002326036) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5570224147) (lf 837764099630121004) (lf 5570224147) (lf 5570224147)) (node (lf 93696104730989123407855638) (lf 102265856147496) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 876645) (lf 107758515421220) (lf 876645) (lf 876645)) (node (lf 2023615) (lf 1062958370958917668) (lf 2023615) (lf 2023615))) (node (node (lf 12550643867) (lf 12483584058) (lf 12550643867) (lf 12550643867)) (node (lf 532543) (lf 8265105209906579554348) (lf 532543) (lf 532543)) (node (lf 1080992019110461608) (lf 16376389748) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3457321) (lf 118760409858116) (lf 3457321) (lf 3457321))) (node (node (lf 1319057) (lf 1135026965952036954) (lf 1319057) (lf 1319057)) (node (lf 1810629) (lf 131953610063926) (lf 1810629) (lf 1810629)) (node (lf 16040714415) (lf 1062964968028889170) (lf 16040714415) (lf 16040714415)) (node (lf 3391835) (lf 9003074065242245660740) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13624254603) (lf 1008913528579162128) (lf 13624254603) (lf 13624254603)) (node (lf 11611234445) (lf 819740897712701468) (lf 11611234445) (lf 11611234445)) (node (lf 138003407855819) (lf 14966423564) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599019) (lf 9002893894868871446548) (lf 16980599019) (lf 16980599019))) (node (node (lf 1243008891726479364) (lf 1135001675037114412) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1515577) (lf 11275272232) (lf 1515577) (lf 1515577)) (node (lf 1925283) (lf 12819152934) (lf 1925283) (lf 1925283)) (node (lf 17249050865) (lf 97867675353126) (lf 17249050865) (lf 17249050865))) (node (node (lf 10537361557) (lf 13087801408) (lf 10537361557) (lf 10537361557)) (node (lf 565315) (lf 105564793733166) (lf 565315) (lf 565315)) (node (lf 16040943787) (lf 945857083193573432) (lf 16040943787) (lf 16040943787)) (node (lf 3408183) (lf 127557442535506) (lf 3408183) (lf 3408183))) (node (node (lf 88253503491431971867082756) (lf 702640714760290320) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16040714443) (lf 927847084408291392) (lf 16040714443) (lf 16040714443)) (node (lf 1153054011731837160) (lf 81373255860236) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3228003))))) (node (node (node (node (node (lf 155653) (lf 3244397) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 92368640737296) (lf 1368103) (lf 1368103)) (node (lf 131405532717255) (lf 131954281152576) (lf 131405532717255) (lf 131405532717255)) (node (lf 7986896979) (lf 891789696731217932) (lf 7986896979) (lf 7986896979))) (node (node (lf 13624500363) (lf 756694358065217564) (lf 13624500363) (lf 13624500363)) (node (lf 11142328850567594852366) (lf 105563585773596) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9224371956933029675162) (lf 909804096918732812) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250203) (lf 9003001981259928535060) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537312403) (lf 981891932828155950) (lf 10537312403) (lf 10537312403)) (node (lf 66524816023607) (lf 8855446054063609479208) (lf 66524816023607) (lf 66524816023607)) (node (lf 1876069) (lf 972868785353195558) (lf 1876069) (lf 1876069)) (node (lf 17248821441) (lf 120957419880486) (lf 17248821441) (lf 17248821441))) (node (node (lf 10805813397) (lf 1008911876090257472) (lf 10805813397) (lf 10805813397)) (node (lf 1630403) (lf 131953073193006) (lf 1630403) (lf 1630403)) (node (lf 1941613) (lf 1044936275599810616) (lf 1941613) (lf 1941613)) (node (lf 3391803) (lf 134154915053656) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597579) (lf 3424633) (lf 1597579) (lf 1597579)) (node (lf 8486322024707362447522) (lf 819734300642934800) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12470512453668770955282) (lf 138552290541646) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 68727329300533) (lf 129751768203276) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 6346382602072256233604) (lf 981874339434151964) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 92487031301390908245950482) (lf 7084324435803647606824) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 139103053766813) (lf 828743701672427540) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249050861) (lf 13556596772) (lf 17249050861) (lf 17249050861))) (node (node (lf 14429642887) (lf 119857706909748) (lf 14429642887) (lf 14429642887)) (node (lf 12550824107) (lf 1008900880973856812) (lf 12550824107) (lf 12550824107)) (node (lf 16443547845) (lf 12348809272) (lf 16443547845) (lf 16443547845)) (node (lf 3375377) (lf 107763548586026) (lf 3375377) (lf 3375377))) (node (node (lf 778263) (lf 1135020366734786638) (lf 778263) (lf 778263)) (node (lf 8486466157489704943750) (lf 12885426228) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104396091621) (lf 1062957277017636932) (lf 139104396091621) (lf 139104396091621)) (node (lf 3342661) (lf 8560280139982768406578) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221666949) (lf 3506559) (lf 13221666949) (lf 13221666949)) (node (lf 32438747504683) (lf 864770301345923088) (lf 32438747504683) (lf 32438747504683)) (node (lf 103367511432038939215052822) (lf 131956025983066) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121147447) (lf 9932406804) (lf 8121147447) (lf 8121147447))) (node (node (lf 149534722342924) (lf 13087604776) (lf 149534722342924) (lf 149534722342924)) (node (lf 64324987412501) (lf 11274715176) (lf 64324987412501) (lf 64324987412501)) (node (lf 12987084341976450695256) (lf 1062972117538930708) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2105595) (lf 990893079265738788) (lf 2105595) (lf 2105595))) (node (node (lf 14564139169) (lf 13087719478) (lf 14564139169) (lf 14564139169)) (node (lf 16980074653) (lf 9298023798844391161900) (lf 16980074653) (lf 16980074653)) (node (lf 9076870068535266164902) (lf 14765514844) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473695) (lf 107764488110136) (lf 3473695) (lf 3473695))) (node (node (lf 8191210140627507527822) (lf 981902379597906006) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13893197963) (lf 1008926169741606964) (lf 13893197963) (lf 13893197963)) (node (lf 7449927759) (lf 1004421477716131914) (lf 7449927759) (lf 7449927759)) (node (lf 3457359) (lf 8560262128882793775160) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1187973) (lf 837759150552727568) (lf 1187973) (lf 1187973)) (node (lf 129205167022219) (lf 9298167898639304491024) (lf 129205167022219) (lf 129205167022219)) (node (lf 8120967257) (lf 1135030259722158176) (lf 8120967257) (lf 8120967257)) (node (lf 113643749955258445950943288) (lf 120956211920916) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12013707411) (lf 11544059948) (lf 12013707411) (lf 12013707411)) (node (lf 101717107859607) (lf 105564391079976) (lf 101717107859607) (lf 101717107859607)) (node (lf 1892581) (lf 122609103093796) (lf 1892581) (lf 1892581)) (node (lf 2105473) (lf 990910671452045348) (lf 2105473) (lf 2105473))) (node (node (lf 14698111115) (lf 981891933633462330) (lf 14698111115) (lf 14698111115)) (node (lf 1564859) (lf 9298167914032467279916) (lf 1564859) (lf 1564859)) (node (lf 1925227) (lf 909832140035276850) (lf 1925227) (lf 1925227)) (node (lf 3359023) (lf 118760544075846) (lf 3359023) (lf 3359023))) (node (node (lf 15101075617) (lf 1135030262339436640) (lf 15101075617) (lf 15101075617)) (node (lf 1941645) (lf 1135007169977974838) (lf 1941645) (lf 1941645)) (node (lf 1657386792662171752) (lf 1044953873624399960) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3293533) (lf 8117540285406610391122) (lf 3293533) (lf 3293533))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375473) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 30239724199943) (lf 6715389541134645952528) (lf 30239724199943) (lf 30239724199943)) (node (lf 1695889) (lf 981890279936835648) (lf 1695889) (lf 1695889)) (node (lf 16443662547) (lf 91268860657676) (lf 16443662547) (lf 16443662547))) (node (node (lf 15944059559941) (lf 89620667072540) (lf 15944059559941) (lf 15944059559941)) (node (lf 131403384971407) (lf 119857237147676) (lf 131403384971407) (lf 131403384971407)) (node (lf 68725987057755) (lf 1044912086343999500) (lf 68725987057755) (lf 68725987057755)) (node (lf 2072701) (lf 972868784883023908) (lf 2072701) (lf 2072701))) (node (node (lf 3691175955) (lf 100059182432291) (lf 3691175955) (lf 3691175955)) (node (lf 66524279119913) (lf 9298239969427482083368) (lf 66524279119913) (lf 66524279119913)) (node (lf 7047258149) (lf 1062940778773078054) (lf 7047258149) (lf 7047258149)) (node (lf 3219847) (lf 9002812839971183280166) (lf 3219847) (lf 3219847))) (node (node (lf 10537312397) (lf 107215269593152) (lf 10537312397) (lf 10537312397)) (node (lf 1459221259480481796) (lf 1008901982096457774) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 68727060930605) (lf 1004411581708681284) (lf 68727060930605) (lf 68727060930605)) (node (lf 3350935) (lf 134155988795496) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3539321) (lf 1089541) (lf 1089541)) (node (lf 1384489) (lf 963849490866274320) (lf 1384489) (lf 1384489)) (node (lf 133605092909203) (lf 8855419053356566134862) (lf 133605092909203) (lf 133605092909203)) (node (lf 13724936101522781798452) (lf 8117396131735627300876) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5301985295) (lf 89620667629596) (lf 5301985295) (lf 5301985295)) (node (lf 133602945163411) (lf 8264916056523206393896) (lf 133602945163411) (lf 133602945163411)) (node (lf 16980353181) (lf 891794096455729172) (lf 16980353181) (lf 16980353181)) (node (lf 16980549853) (lf 15570108452) (lf 16980549853) (lf 16980549853))) (node (node (lf 14563860629) (lf 123151745310772) (lf 14563860629) (lf 14563860629)) (node (lf 16845856939) (lf 100067101294636) (lf 16845856939) (lf 16845856939)) (node (lf 7047274535) (lf 14966882372) (lf 7047274535) (lf 7047274535)) (node (lf 3522833) (lf 120957688315946) (lf 3522833) (lf 3522833))) (node (node (lf 1319055) (lf 14630469667) (lf 1319055) (lf 1319055)) (node (lf 7047159877) (lf 13825065012) (lf 7047159877) (lf 7047159877)) (node (lf 16175177901) (lf 909835982755938374) (lf 16175177901) (lf 16175177901)) (node (lf 3375433) (lf 7969876246530466807864) (lf 3375433) (lf 3375433)))) (node (node (node (lf 4765048839) (lf 94568939282476) (lf 4765048839) (lf 4765048839)) (node (lf 58827831894059) (lf 927820696129224720) (lf 58827831894059) (lf 58827831894059)) (node (lf 119311441649815) (lf 15033368672) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577880247) (lf 891794094777729044) (lf 16577880247) (lf 16577880247))) (node (node (lf 1187983) (lf 107213658980392) (lf 1187983) (lf 1187983)) (node (lf 64324987297813) (lf 1080956277062271016) (lf 64324987297813) (lf 64324987297813)) (node (lf 12987084341976450662432) (lf 122606955348004) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2105535) (lf 891820483057057828) (lf 2105535) (lf 2105535))) (node (node (lf 1946378259) (lf 1080963977066709046) (lf 1946378259) (lf 1946378259)) (node (lf 16979959965) (lf 9298086849239174463532) (lf 16979959965) (lf 16979959965)) (node (lf 8121098345) (lf 15570821224) (lf 8121098345) (lf 8121098345)) (node (lf 3227941) (lf 118759604551736) (lf 3227941) (lf 3227941))) (node (node (lf 4362346513) (lf 117660831383638) (lf 4362346513) (lf 4362346513)) (node (lf 8634058124478159274122) (lf 102266795671606) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194343) (lf 1062960569982378058) (lf 16175194343) (lf 16175194343)) (node (lf 3227987) (lf 9003002001051137835064) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1138699) (lf 10939924496) (lf 1138699) (lf 1138699)) (node (lf 8633913990596238000266) (lf 7084306414808068325404) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 51133398278219) (lf 122604942032908) (lf 51133398278219) (lf 51133398278219)) (node (lf 113643749955257345633878072) (lf 7231925398996240449556) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12013756563) (lf 981879287706239020) (lf 12013756563) (lf 12013756563)) (node (lf 135801968418967) (lf 8855301938875533361192) (lf 135801968418967) (lf 135801968418967)) (node (lf 1876131) (lf 120952655151140) (lf 1876131) (lf 1876131)) (node (lf 8658067521) (lf 1044956066809085988) (lf 8658067521) (lf 8658067521))) (node (node (lf 18143888187405) (lf 102265521111098) (lf 18143888187405) (lf 18143888187405)) (node (lf 1441187619047669792) (lf 864786790262145070) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 8255266891) (lf 1004423675128807474) (lf 8255266891) (lf 8255266891)) (node (lf 3162419) (lf 134153707094086) (lf 3162419) (lf 3162419))) (node (node (lf 352291) (lf 138549404860536) (lf 352291) (lf 352291)) (node (lf 1062970471896088716) (lf 12483231802) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 132507192107241) (lf 1098997069152944216) (lf 132507192107241) (lf 132507192107241)) (node (lf 3408225) (lf 9003056061838852423768) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (node (lf 100617059377319) (lf 94567664025616) (lf 100617059377319) (lf 100617059377319)) (node (lf 1974417) (lf 1080969471739166784) (lf 1974417) (lf 1974417)) (node (lf 16846315731) (lf 7969759128750899150860) (lf 16846315731) (lf 16846315731))) (node (node (lf 9887652997285959254020) (lf 837759151358033948) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1071961176664260750) (lf 138548935098396) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1567320846489067610) (lf 122605478903828) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 14020102025499227619420) (lf 11408850980) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 5838921751) (lf 107214866432052) (lf 5838921751) (lf 5838921751)) (node (lf 12416639145) (lf 7084333445201925619756) (lf 12416639145) (lf 12416639145)) (node (lf 7852564549) (lf 882798991828877354) (lf 7852564549) (lf 7852564549)) (node (lf 3293443) (lf 8707691956389057855526) (lf 3293443) (lf 3293443))) (node (node (lf 270363) (lf 963883580894396494) (lf 270363) (lf 270363)) (node (lf 5839118407) (lf 864791188308672564) (lf 5839118407) (lf 5839118407)) (node (lf 13429788193594314407980) (lf 945863686705791044) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3473729) (lf 8117396152626348228658) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2483200005) (lf 3391869) (lf 2483200005) (lf 2483200005)) (node (lf 57728185999397) (lf 819734305072136208) (lf 57728185999397) (lf 57728185999397)) (node (lf 1089988771729391762) (lf 9298239990318203011150) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16913441010) (lf 7969876222341210996748) (lf 16913441010) (lf 16913441010))) (node (node (lf 11745222795) (lf 774711505823563816) (lf 11745222795) (lf 11745222795)) (node (lf 1089971177395601554) (lf 7084333443002902364200) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 778331) (lf 1004413777510744084) (lf 778331) (lf 778331)) (node (lf 1056879) (lf 891810587452260388) (lf 1056879) (lf 1056879))) (node (node (lf 1319061) (lf 131948912074804) (lf 1319061) (lf 1319061)) (node (lf 138001260109979) (lf 102266124582956) (lf 138001260109979) (lf 138001260109979)) (node (lf 16577798375) (lf 13557555274) (lf 16577798375) (lf 16577798375)) (node (lf 3293461) (lf 8707836073776157229098) (lf 3293461) (lf 3293461))) (node (node (lf 1269903) (lf 15033983072) (lf 1269903) (lf 1269903)) (node (lf 58829979639883) (lf 14362001460) (lf 58829979639883) (lf 58829979639883)) (node (lf 16980484269) (lf 972886377069330495) (lf 16980484269) (lf 16980484269)) (node (lf 3195211) (lf 7969885253729721565240) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1630343) (lf 123156241842243) (lf 1630343) (lf 1630343)) (node (lf 96218878664843) (lf 131951059927056) (lf 96218878664843) (lf 96218878664843)) (node (lf 8191327264458147414166) (lf 16912449656) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1112522164304265398) (lf 8560036929110215540756) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1204243) (lf 107213926858796) (lf 1204243) (lf 1204243)) (node (lf 31339772796967) (lf 8264961092519480180776) (lf 31339772796967) (lf 31339772796967)) (node (lf 17248821409) (lf 122607492284452) (lf 17248821409) (lf 17248821409)) (node (lf 2056383) (lf 1098986069003108388) (lf 2056383) (lf 2056383))) (node (node (lf 6107389979) (lf 864793393975787578) (lf 6107389979) (lf 6107389979)) (node (lf 1135012671697289372) (lf 131952938975276) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 132506789404841) (lf 15839518828) (lf 132506789404841) (lf 132506789404841)) (node (lf 3162407) (lf 134152767569976) (lf 3162407) (lf 3162407))) (node (node (lf 10805813393) (lf 1080983770423492698) (lf 10805813393) (lf 10805813393)) (node (lf 1663117) (lf 864791192066850870) (lf 1663117) (lf 1663117)) (node (lf 16040943791) (lf 990907373118521426) (lf 16040943791) (lf 16040943791)) (node (lf 3359063) (lf 8560262135479863541828) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9597722763) (lf 981874338628845584) (lf 9597722763) (lf 9597722763)) (node (lf 59926403964965) (lf 756690507358601244) (lf 59926403964965) (lf 59926403964965)) (node (lf 104576584825608357357961242) (lf 1004396184787566604) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255266875) (lf 8560117993903508357140) (lf 8255266875) (lf 8255266875))) (node (node (lf 1220629) (lf 1080971124496269356) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 927833890268758056) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1892515) (lf 129749620613156) (lf 1892515) (lf 1892515)) (node (lf 8657969249) (lf 1099005860212703268) (lf 8657969249) (lf 8657969249))) (node (node (lf 10478164982626875818004) (lf 927847087293972544) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 17248559289) (lf 100067235512366) (lf 17248559289) (lf 17248559289)) (node (lf 15906726091) (lf 891813887665029176) (lf 15906726091) (lf 15906726091)) (node (lf 3391797) (lf 134153975529546) (lf 3391797) (lf 3391797))) (node (node (lf 1466531) (lf 7084252365015470014480) (lf 1466531) (lf 1466531)) (node (lf 12322920488879339913230) (lf 1080966173204283450) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175177961) (lf 1062977062656868447) (lf 16175177961) (lf 16175177961)) (lf 3514795)))) (node (node (node (node (lf 1335431) (lf 3277173) (lf 1335431) (lf 1335431)) (node (lf 127005875314855) (lf 8855211853688846254096) (lf 127005875314855) (lf 127005875314855)) (node (lf 63228026183699) (lf 119860592590926) (lf 63228026183699) (lf 63228026183699)) (node (lf 66528306159669) (lf 108861046964236) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 11611021453) (lf 10940022812) (lf 11611021453) (lf 11611021453)) (node (lf 32439284441139) (lf 1134992876326813724) (lf 32439284441139) (lf 32439284441139)) (node (lf 139103322218715) (lf 14966489108) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599021) (lf 11945787428) (lf 16980599021) (lf 16980599021))) (node (node (lf 1761431) (lf 113262784528436) (lf 1761431) (lf 1761431)) (node (lf 11584834533905444192282) (lf 864785690750517292) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 16443580645) (lf 1004423674591936554) (lf 16443580645) (lf 16443580645)) (node (lf 3244301) (lf 8707908129171172032550) (lf 3244301) (lf 3244301))) (node (node (lf 221207) (lf 1008919579315667022) (lf 221207) (lf 221207)) (node (lf 1035945575865442498) (lf 1135007169977434164) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16175177963) (lf 1004421477313478724) (lf 16175177963) (lf 16175177963)) (node (lf 3178821) (lf 7969885250431186681906) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1220741) (lf 3539325) (lf 1220741) (lf 1220741)) (node (lf 15637749927) (lf 7896071233846752313360) (lf 15637749927) (lf 15637749927)) (node (lf 48934106587207) (lf 131955757547606) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023543) (lf 9002983962463372509196) (lf 2023543) (lf 2023543))) (node (node (lf 13892968591) (lf 92363473453096) (lf 13892968591) (lf 13892968591)) (node (lf 31339638579221) (lf 819747494782468136) (lf 31339638579221) (lf 31339638579221)) (node (lf 1827035) (lf 1004423673115541524) (lf 1827035) (lf 1827035)) (node (lf 1007711) (lf 882806686598234148) (lf 1007711) (lf 1007711))) (node (node (lf 1777813) (lf 837769597188259894) (lf 1777813) (lf 1777813)) (node (lf 12953542813) (lf 8043645201829859950636) (lf 12953542813) (lf 12953542813)) (node (lf 16040911015) (lf 14966997074) (lf 16040911015) (lf 16040911015)) (node (lf 3473693) (lf 120958225186866) (lf 3473693) (lf 3473693))) (node (node (lf 1564823) (lf 16107724912) (lf 1564823) (lf 1564823)) (node (lf 12175328513094792527882) (lf 983092) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584211047) (lf 1062972120894373958) (lf 7584211047) (lf 7584211047)) (node (lf 3342667) (lf 8560199078488010473528) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13355901063) (lf 774708755769425936) (lf 13355901063) (lf 13355901063)) (node (lf 129204227498123) (lf 9298122862643030704144) (lf 129204227498123) (lf 129204227498123)) (node (lf 1777753) (lf 1008926171352268890) (lf 1777753) (lf 1777753)) (node (lf 66528306077753) (lf 107762072190996) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5570256915) (lf 878304193461829676) (lf 5570256915) (lf 5570256915)) (node (lf 93696104730989123407757334) (lf 8264979106917989695528) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 942181) (lf 122608700391460) (lf 942181) (lf 942181)) (node (lf 1958111) (lf 1098987168514752548) (lf 1958111) (lf 1958111))) (node (node (lf 14698127515) (lf 13087752250) (lf 14698127515) (lf 14698127515)) (node (lf 516155) (lf 963864886311043116) (lf 516155) (lf 516155)) (node (lf 1080992019110461608) (lf 860288695843356722) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3506473) (lf 120959433146436) (lf 3506473) (lf 3506473))) (node (node (lf 1581217) (lf 1080987066810892384) (lf 1581217) (lf 1581217)) (node (lf 1941701) (lf 12214796342) (lf 1941701) (lf 1941701)) (node (lf 8855513644349823500462) (lf 1062972121699680338) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3490139) (lf 7969903275824812474438) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11476787339) (lf 1080953530431176720) (lf 11476787339) (lf 11476787339)) (node (lf 15906218155) (lf 10469408796) (lf 15906218155) (lf 15906218155)) (node (lf 120410684874907) (lf 801717705861644300) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599003) (lf 7969885233938512265236) (lf 16980599003) (lf 16980599003))) (node (node (lf 1243022086335799314) (lf 1135014320024813612) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 35737953558581) (lf 138549740404776) (lf 35737953558581) (lf 35737953558581)) (node (lf 1990851) (lf 14966636582) (lf 1990851) (lf 1990851)) (node (lf 17249050849) (lf 101166210285606) (lf 17249050849) (lf 17249050849))) (node (node (lf 121506572230805) (lf 963875884313002048) (lf 121506572230805) (lf 121506572230805)) (node (lf 581699) (lf 864786794020339758) (lf 581699) (lf 581699)) (node (lf 16846250187) (lf 1004418177973239864) (lf 16846250187) (lf 16846250187)) (node (lf 3424567) (lf 134154512400466) (lf 3424567) (lf 3424567))) (node (node (lf 88255274414894044227608610) (lf 6346436645261274316816) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 13893197967) (lf 9298086860234290741312) (lf 13893197967) (lf 13893197967)) (node (lf 1990771) (lf 7231790286609372577804) (lf 1990771) (lf 1990771)) (lf 3260771))))) (node (node (node (node (node (lf 155655) (lf 3260781) (lf 155655) (lf 155655)) (node (lf 30239724216359) (lf 8043537100045640073232) (lf 30239724216359) (lf 30239724216359)) (node (lf 8781650092016033906830) (lf 12885884992) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7718199347) (lf 972854491231846412) (lf 7718199347) (lf 7718199347))) (node (node (lf 7453250302387237781643) (lf 878294296783290396) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11142328850567594819598) (lf 8265006121918684200988) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9224371956933029609626) (lf 1004413776973873164) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250171) (lf 9003056024455457079316) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537312389) (lf 1008913530592428078) (lf 10537312389) (lf 10537312389)) (node (lf 66524279136297) (lf 1008898683561574440) (lf 66524279136297) (lf 66524279136297)) (node (lf 7315726437) (lf 1004421475300212774) (lf 7315726437) (lf 7315726437)) (node (lf 1157563658807279808) (lf 127554489745446) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 121506840682645) (lf 1080969474624847936) (lf 121506840682645) (lf 121506840682645)) (node (lf 1663171) (lf 11677925422) (lf 1663171) (lf 1663171)) (node (lf 68726792478765) (lf 1062950674377728056) (lf 68726792478765) (lf 68726792478765)) (node (lf 3440955) (lf 127558113624156) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (node (lf 8486285992611741450374) (lf 864770297587728400) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 102158438020456222074355730) (lf 8043744299713359953998) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13724936103172250681444) (lf 134149814779916) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1171471) (lf 1008895937198424092) (lf 1171471) (lf 1171471)) (node (lf 92487031319405306755432466) (lf 7600833269868454576168) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16980386013) (lf 882810540257738772) (lf 16980386013) (lf 16980386013)) (node (lf 17249050845) (lf 14093533220) (lf 17249050845) (lf 17249050845))) (node (node (lf 14429905047) (lf 119859854393396) (lf 14429905047) (lf 14429905047)) (node (lf 12550824091) (lf 1080958476085526572) (lf 12550824091) (lf 12550824091)) (node (lf 1099008067021611204) (lf 14966784056) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3408145) (lf 108863060230186) (lf 3408145) (lf 3408145))) (node (node (lf 86441664369572614215221262) (lf 1135020368882270286) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 5973270597) (lf 1008911876090232884) (lf 5973270597) (lf 5973270597)) (node (lf 16175177957) (lf 1062957271447494724) (lf 16175177957) (lf 16175177957)) (node (lf 3162439) (lf 9003001997752602951730) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1105927) (lf 3539327) (lf 1105927) (lf 1105927)) (node (lf 32438613270539) (lf 9298023783451228373008) (lf 32438613270539) (lf 32438613270539)) (node (lf 119311441748167) (lf 14630715482) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986798647) (lf 801722100888141844) (lf 7986798647) (lf 7986798647))) (node (node (lf 1224996691971784716) (lf 1080956280485314600) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 31339638464533) (lf 963862685005807656) (lf 31339638464533) (lf 31339638464533)) (node (lf 12986944728738600517664) (lf 1098983322371915796) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 2105591) (lf 1044936275599491108) (lf 2105591) (lf 2105591))) (node (node (lf 1777849) (lf 981891933365026870) (lf 1777849) (lf 1777849)) (node (lf 12953428125) (lf 113261241024556) (lf 12953428125) (lf 12953428125)) (node (lf 1908841) (lf 14764728412) (lf 1908841) (lf 1908841)) (node (lf 3490079) (lf 108863999754296) (lf 3490079) (lf 3490079))) (node (node (lf 2214830097) (lf 1008923975214694486) (lf 2214830097) (lf 2214830097)) (node (lf 15772377291) (lf 1080987063388209204) (lf 15772377291) (lf 15772377291)) (node (lf 7449927727) (lf 990902975072010314) (lf 7449927727) (lf 7449927727)) (node (lf 3490127) (lf 9002983986652628320312) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1384581) (lf 878304191582781456) (lf 1384581) (lf 1384581)) (node (lf 6862972516324592599178) (lf 1080943083460100112) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15101272279) (lf 1135039055815180400) (lf 15101272279) (lf 15101272279)) (node (lf 113643749955258445950812216) (lf 127553281785876) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14161191059) (lf 13087637548) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669479) (lf 7896071247040891846696) (lf 135802102669479) (lf 135802102669479)) (node (lf 1925349) (lf 122609640030244) (lf 1925349) (lf 1925349)) (node (lf 8658067577) (lf 1044953867785797668) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698373275) (lf 1008908582051905594) (lf 14698373275) (lf 14698373275)) (node (lf 1564855) (lf 1080958476622889004) (lf 1564855) (lf 1564855)) (node (lf 7315742795) (lf 1004418177570586674) (lf 7315742795) (lf 7315742795)) (node (lf 3408175) (lf 120959567364166) (lf 3408175) (lf 3408175))) (node (node (lf 1335331) (lf 1135030264486920288) (lf 1335331) (lf 1335331)) (node (lf 14832672909) (lf 113262180548666) (lf 14832672909) (lf 14832672909)) (node (lf 1657395039200723052) (lf 1044953867785855064) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3342685) (lf 8560262143176444936274) (lf 3342685) (lf 3342685))))) (node (node (node (node (lf 1106053) (lf 3408241) (lf 1106053) (lf 1106053)) (node (lf 56628540203047) (lf 6862963493724590800912) (lf 56628540203047) (lf 56628540203047)) (node (lf 16175079631) (lf 8855446067257749012544) (lf 16175079631) (lf 16175079631)) (node (lf 16443662515) (lf 6789149493632830849036) (lf 16443662515) (lf 16443662515))) (node (node (lf 24740957921293) (lf 107212853116956) (lf 24740957921293) (lf 24740957921293)) (node (lf 131403384938639) (lf 123155772080156) (lf 131403384938639) (lf 131403384938639)) (node (lf 53332555816989) (lf 1062926485121916940) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727329366109) (lf 990883183660941348) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5838659603) (lf 100060054863924) (lf 5838659603) (lf 5838659603)) (node (lf 66524816023593) (lf 1134999473396580392) (lf 66524816023593) (lf 66524816023593)) (node (lf 7852630117) (lf 12819185706) (lf 7852630117) (lf 7852630117)) (node (lf 3227907) (lf 7453313359374526644262) (lf 3227907) (lf 3227907))) (node (node (lf 14832345237) (lf 1135012670153392192) (lf 14832345237) (lf 14832345237)) (node (lf 15369543813) (lf 9298239972726016966702) (lf 15369543813) (lf 15369543813)) (node (lf 68726792429613) (lf 909834889686761540) (lf 68726792429613) (lf 68726792429613)) (node (lf 3375425) (lf 134156257230956) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1409392645) (lf 3187075) (lf 1409392645) (lf 1409392645)) (node (lf 31338833174565) (lf 1008885487811067920) (lf 31338833174565) (lf 31338833174565)) (node (lf 133605361344659) (lf 1008919574282502222) (lf 133605361344659) (lf 133605361344659)) (node (lf 13724936103172250566708) (lf 8560117989505461846028) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 9731956875) (lf 107212853674012) (lf 9731956875) (lf 9731956875)) (node (lf 133603213598867) (lf 8855211866882985787432) (lf 133603213598867) (lf 133603213598867)) (node (lf 1135030266232520860) (lf 1004411578487455764) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16980484317) (lf 15838576676) (lf 16980484317) (lf 16980484317))) (node (node (lf 1515671) (lf 123158389325876) (lf 1515671) (lf 1515671)) (node (lf 16845856923) (lf 8264961094718503436332) (lf 16845856923) (lf 16845856923)) (node (lf 7986798663) (lf 13289119814) (lf 7986798663) (lf 7986798663)) (node (lf 3178773) (lf 127554758180906) (lf 3178773) (lf 3178773))) (node (node (lf 1564833) (lf 14631067738) (lf 1564833) (lf 1564833)) (node (lf 180326886998086) (lf 963883575726948404) (lf 180326886998086) (lf 180326886998086)) (node (lf 16980484325) (lf 1004413780866187334) (lf 16980484325) (lf 16980484325)) (node (lf 3457353) (lf 8117450199120411656248) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1171591) (lf 10939293748) (lf 1171591) (lf 1171591)) (node (lf 90068884478223274941366282) (lf 117657408552976) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 135804116164807) (lf 138553498501216) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781975) (lf 972858889278357524) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805715085) (lf 1134999476013858856) (lf 10805715085) (lf 10805715085)) (node (lf 11363716797751741530148) (lf 1134999473396023336) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 15101305049) (lf 1564708) (lf 15101305049) (lf 15101305049)) (node (lf 2056439) (lf 972885277557686308) (lf 2056439) (lf 2056439))) (node (node (lf 3959660571) (lf 1080971125167358006) (lf 3959660571) (lf 3959660571)) (node (lf 105565599924380) (lf 117659287601196) (lf 105565599924380) (lf 105565599924380)) (node (lf 66528037642281) (lf 15571083368) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260709) (lf 120958627840056) (lf 3260709) (lf 3260709))) (node (node (lf 6509830161) (lf 1135024766928781398) (lf 6509830161) (lf 6509830161)) (node (lf 1663173) (lf 105565330604086) (lf 1663173) (lf 1663173)) (node (lf 16175194319) (lf 1062972121162809418) (lf 16175194319) (lf 16175194319)) (node (lf 3277139) (lf 8707908139066776682552) (lf 3277139) (lf 3277139)))) (node (node (node (lf 2885787659) (lf 13087408144) (lf 2885787659) (lf 2885787659)) (node (lf 8633913991695749628042) (lf 92369446043676) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51133398278171) (lf 1004393985764278284) (lf 51133398278171) (lf 51133398278171)) (node (lf 2056315) (lf 7305712375291212873748) (lf 2056315) (lf 2056315))) (node (node (lf 14161240211) (lf 981891932693938220) (lf 14161240211) (lf 14161240211)) (node (lf 135801968320663) (lf 864783495485456424) (lf 135801968320663) (lf 135801968320663)) (node (lf 1925351) (lf 122610311200804) (lf 1925351) (lf 1925351)) (node (lf 8658034801) (lf 1062970465587003428) (lf 8658034801) (lf 8658034801))) (node (node (lf 51129505521677) (lf 107214866939962) (lf 51129505521677) (lf 51129505521677)) (node (lf 1441222253865320504) (lf 11677368366) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7181262891) (lf 1062954527366152242) (lf 7181262891) (lf 7181262891)) (node (lf 3195187) (lf 118760812511306) (lf 3195187) (lf 3195187))) (node (node (lf 417827) (lf 138551552344184) (lf 417827) (lf 417827)) (node (lf 1695823) (lf 138550948364346) (lf 1695823) (lf 1695823)) (node (lf 16175194349) (lf 1099000919121363032) (lf 16175194349) (lf 16175194349)) (node (lf 3440993) (lf 9003056064037875679324) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1597573) (lf 3506545) (lf 1597573) (lf 1597573)) (node (lf 96218610196615) (lf 7895981161854204739600) (lf 96218610196615) (lf 96218610196615)) (node (lf 131956429406352) (lf 9298239982621621616704) (lf 131956429406352) (lf 131956429406352)) (node (lf 16846315699) (lf 97865930522636) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537246859) (lf 878304192388087836) (lf 10537246859) (lf 10537246859)) (node (lf 1071961176664227982) (lf 981870488727535644) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1567305453124927516) (lf 747678908379611156) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 14020102025499227553884) (lf 828755793682972708) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1237139) (lf 105564055535668) (lf 1237139) (lf 1237139)) (node (lf 12953526441) (lf 95669054717996) (lf 12953526441) (lf 12953526441)) (node (lf 7852564517) (lf 1004411579963850794) (lf 7852564517) (lf 7852564517)) (node (lf 3318163) (lf 9002839861568947552294) (lf 3318163) (lf 3318163))) (node (node (lf 270359) (lf 963883583041880142) (lf 270359) (lf 270359)) (node (lf 47834057990151) (lf 12214255668) (lf 47834057990151) (lf 47834057990151)) (node (lf 13429788191944845590572) (lf 945863680263340100) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3506497) (lf 8560118010396182773810) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630683653) (lf 3416479) (lf 4630683653) (lf 4630683653)) (node (lf 1333122668064743462) (lf 102264245534736) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 1089990970752647314) (lf 1135020364117508174) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16443654372) (lf 7969885229540465754124) (lf 16443654372) (lf 16443654372))) (node (node (lf 13892706443) (lf 878296496611885096) (lf 13892706443) (lf 13892706443)) (node (lf 1089973376418857106) (lf 95668786282536) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 778327) (lf 945837291984273428) (lf 778327) (lf 778327)) (node (lf 1056863) (lf 972875381952888868) (lf 1056863) (lf 1056863))) (node (node (lf 12416458901) (lf 131954482479156) (lf 12416458901) (lf 12416458901)) (node (lf 138001260044443) (lf 7600923344060025405484) (lf 138001260044443) (lf 138001260044443)) (node (lf 15638257863) (lf 13556768842) (lf 15638257863) (lf 15638257863)) (node (lf 3326229) (lf 101167015591986) (lf 3326229) (lf 3326229))) (node (node (lf 1564827) (lf 16107044899) (lf 1564827) (lf 1564827)) (node (lf 50033081278475) (lf 14630469684) (lf 50033081278475) (lf 50033081278475)) (node (lf 9298240007368016167084) (lf 1004423676470984774) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3244363) (lf 8117459206319666413624) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11208351879) (lf 138549404860483) (lf 11208351879) (lf 11208351879)) (node (lf 129204361732267) (lf 9664659472) (lf 129204361732267) (lf 129204361732267)) (node (lf 9076798002144061571222) (lf 8265123247394833252438) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528440393785) (lf 93468420816916) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 3422724115) (lf 819749701120606252) (lf 3422724115) (lf 3422724115)) (node (lf 65424633159703) (lf 819747499211669544) (lf 65424633159703) (lf 65424633159703)) (node (lf 9445746397716005191840) (lf 105015708942372) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2023663) (lf 972886377069330468) (lf 2023663) (lf 2023663))) (node (node (lf 10537361555) (lf 927843788759089210) (lf 10537361555) (lf 10537361555)) (node (lf 138550948757660) (lf 11543707692) (lf 138550948757660) (lf 138550948757660)) (node (lf 132506789388457) (lf 16376127604) (lf 132506789388457) (lf 132506789388457)) (node (lf 3211559) (lf 108864805060676) (lf 3211559) (lf 3211559))) (node (node (lf 12953329821) (lf 119854821228611) (lf 12953329821) (lf 12953329821)) (node (lf 13624713357) (lf 9298023804341949300790) (lf 13624713357) (lf 13624713357)) (node (lf 16040911055) (lf 1004423677276291154) (lf 16040911055) (lf 16040911055)) (node (lf 3424599) (lf 8707908145663846449220) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10403029131) (lf 981891930814890000) (lf 10403029131) (lf 10403029131)) (node (lf 59926403964941) (lf 94568469331996) (lf 59926403964941) (lf 59926403964941)) (node (lf 104576584825608357357895706) (lf 12818939916) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255135803) (lf 9002839851673342902292) (lf 8255135803) (lf 8255135803))) (node (node (lf 29139004465171) (lf 94568939716652) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653869361651826838) (lf 123156577386536) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990891) (lf 129757338239012) (lf 1990891) (lf 1990891)) (node (lf 8657969217) (lf 1099008059235991588) (lf 8657969217) (lf 8657969217))) (node (node (lf 10478164982626875817996) (lf 927848738507571264) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1153027620231119008) (lf 819750797746552878) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15906726059) (lf 1004411580903374904) (lf 15906726059) (lf 15906726059)) (node (lf 3424565) (lf 118761349382226) (lf 3424565) (lf 3424565))) (node (node (lf 29140078370853) (lf 85771570872336) (lf 29140078370853) (lf 29140078370853)) (node (lf 100949364644899552838074382) (lf 113262583201856) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17248952557) (lf 1099005865245966440) (lf 17248952557) (lf 17248952557)) (lf 3539297)))) (node (node (node (node (lf 1597575) (lf 3309941) (lf 1597575) (lf 1597575)) (node (lf 100617059360903) (lf 774698308798349328) (lf 100617059360903) (lf 100617059360903)) (node (lf 12470512453668972421186) (lf 123159127523406) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 68727329415221) (lf 118756651761676) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10537246853) (lf 13087506460) (lf 10537246853) (lf 10537246853)) (node (lf 32439150206995) (lf 774711498374479912) (lf 32439150206995) (lf 32439150206995)) (node (lf 123709890977949) (lf 860285395295158292) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980599005) (lf 12348489764) (lf 16980599005) (lf 16980599005))) (node (node (lf 12282159251) (lf 548916) (lf 12282159251) (lf 12282159251)) (node (lf 11585104751532957909034) (lf 927836086473228332) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15638241477) (lf 1062972119015325738) (lf 15638241477) (lf 15638241477)) (node (lf 3260685) (lf 9003056034351061729318) (lf 3260685) (lf 3260685))) (node (node (lf 221199) (lf 1080977173353726030) (lf 221199) (lf 221199)) (node (lf 963883583311200390) (lf 12482723892) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16980484331) (lf 990899676537126980) (lf 16980484331) (lf 16980484331)) (node (lf 3227973) (lf 9002902918560800620594) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1613957) (lf 3359103) (lf 1613957) (lf 1613957)) (node (lf 15637881001) (lf 8043645186436697161744) (lf 15637881001) (lf 15637881001)) (node (lf 65426915254355) (lf 14362280022) (lf 65426915254355) (lf 65426915254355)) (node (lf 8121147507) (lf 9003001976861882023948) (lf 8121147507) (lf 8121147507))) (node (node (lf 7600842263877932630150) (lf 819747502097350696) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64325255864371) (lf 837761893560385576) (lf 64325255864371) (lf 64325255864371)) (node (lf 1827031) (lf 1044916484390510612) (lf 1827031) (lf 1827031)) (node (lf 974959) (lf 891813885987192868) (lf 974959) (lf 974959))) (node (node (lf 14564139157) (lf 864791194952532022) (lf 14564139157) (lf 14564139157)) (node (lf 16980123835) (lf 8265006130714777223212) (lf 16980123835) (lf 16980123835)) (node (lf 16577781959) (lf 14497079384) (lf 16577781959) (lf 16577781959)) (node (lf 3490077) (lf 127555295051826) (lf 3490077) (lf 3490077))) (node (node (lf 1826967) (lf 1597560) (lf 1826967) (lf 1826967)) (node (lf 12175328519691862294538) (lf 16912449588) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584211023) (lf 1099000917913403462) (lf 7584211023) (lf 7584211023)) (node (lf 3359055) (lf 8707773031077955321912) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13356032135) (lf 89619861766160) (lf 13356032135) (lf 13356032135)) (node (lf 102816082649227) (lf 981863891657768976) (lf 102816082649227) (lf 102816082649227)) (node (lf 6510288983) (lf 1080983765390327898) (lf 6510288983) (lf 6510288983)) (node (lf 66528305946681) (lf 108861583835156) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5570453523) (lf 864785697394393132) (lf 5570453523) (lf 5570453523)) (node (lf 101717107957927) (lf 8855274917277769089064) (lf 101717107957927) (lf 101717107957927)) (node (lf 942183) (lf 108858027065380) (lf 942183) (lf 942183)) (node (lf 1958079) (lf 972888576092618788) (lf 1958079) (lf 1958079))) (node (node (lf 12550627475) (lf 963872585778118714) (lf 12550627475) (lf 12550627475)) (node (lf 516151) (lf 981879284820557868) (lf 516151) (lf 516151)) (node (lf 128108541542568) (lf 882810542271004722) (lf 128108541542568) (lf 128108541542568)) (node (lf 3162411) (lf 127556503011396) (lf 3162411) (lf 3162411))) (node (node (lf 1843361) (lf 1080987068958376032) (lf 1843361) (lf 1843361)) (node (lf 1613965) (lf 138550679928886) (lf 1613965) (lf 1613965)) (node (lf 1974385) (lf 1099000918718709842) (lf 1974385) (lf 1974385)) (node (lf 3178845) (lf 8117540278809540624454) (lf 3178845) (lf 3178845)))) (node (node (node (lf 13624270987) (lf 89619862323216) (lf 13624270987) (lf 13624270987)) (node (lf 15906218125) (lf 1008892084880834588) (lf 15906218125) (lf 15906218125)) (node (lf 138003407790235) (lf 882810539720867852) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980598971) (lf 9002902902068126203924) (lf 16980598971) (lf 16980598971))) (node (node (lf 1243022085866012676) (lf 878304193596047406) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 31339772813353) (lf 8265105207707556298792) (lf 31339772813353) (lf 31339772813353)) (node (lf 1990819) (lf 1004403883113906214) (lf 1990819) (lf 1990819)) (node (lf 17249050817) (lf 107763280150566) (lf 17249050817) (lf 17249050817))) (node (node (lf 10537361549) (lf 981890282822516800) (lf 10537361549) (lf 10537361549)) (node (lf 614467) (lf 113261375242286) (lf 614467) (lf 614467)) (node (lf 16846250155) (lf 972882535221231672) (lf 16846250155) (lf 16846250155)) (node (lf 3506487) (lf 120960775323736) (lf 3506487) (lf 3506487))) (node (node (lf 88255274378863047984037892) (lf 756683905725431824) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16040714439) (lf 117660629778496) (lf 16040714439) (lf 16040714439)) (node (lf 7986913395) (lf 747674506507878412) (lf 7986913395) (lf 7986913395)) (lf 3309923))))))
set_option maxRecDepth 524288 in
private def p29599 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc8a23ac4b508e9111625b844487e312e41f843f789720fda1fac4b907e90eee1bf83ba877f0dfc1df43b986fe0ee2212c3810849132625984c8898b12cc26244c78966131a87cc1d121f10e461c18390a04f12f4813437783ca0dda869c1f121a542de25f90b6a1bb07cc86e50d78712435a844c5432111443e0e790989fe31be47f850b38ade42ca845c619211540de1bd9036a0a3144c828505580aa4152834c35d20d140a61b49028a1fb147c8095007894a401a149c36905250a661b48298880f1304203426783e6099a135c1f304d509a60f98268890312f424043cd870e0f3231dc1f50c750bce1b382f285ef0d9c17b42f986ce0be2218c38908610ce61b28338845307c4114422583e20892115c1f1045509b60f9826c9fff01f47ff42b183ea0ac215ac1f5056910e61c4843888670e24219422383e2088a1d1c3850745116e25f845a88b312fc22c4457897e115a178c36705e10bd61b382f4857307d415c42b383ea0aca15bc1f5056d09be0f9826e874b0e141d243a1870a0e821cec38507390e7e1c2839e886f0e2421b4453897e114a22ac4bf08a9135e25d84d6891312f42444485897a1212241c4bd0905121e25e8486a1b70e1487e50d187124342861c1f32185140628090daa06312fc818506583ea4192820c367208116560f88594a21b1474319510b80ae089a14ac223045214f414a47358fd21cd407f510989e218ca3acc8270eb11df6413877ca20f407c15251058ba217ea881d0ab103d44062cd85a50a0543fe371828f038943f602f8543074943ee05c80b5005543e625986f9099110d61c48434a1ef0da40599028a1eb059405781c4a1e7146c2af50f183961fdc0ba87418f361d02870c1d121c1133625984cc872300fc1c850ef897e12ec23450ed8a72157a875c5cd0b96140a874c36702360bc2873c7ef104b209c41250e58a72156a871c6c70d9e1ac221ac61901e210d2870c4b30df2132486fd06b15ad43761c385810a05436e279801f045143662b4806f09c6093c40087638f1a1d8a86bc0e7086d435686790d380a608a2868c4bd097e10c2867c5410a7a1b8a152c1ef054943361c480e70869419e37d9066a1970e2421a50c982360bda863c3850a6e0e8280bc1f10a7208923b2d0170ec943160548286a1871604042826ca1831b9c3118694852f0da414b50bf852642f62ec85d50a0509460f6806f04a11d7e13b875e86ef1c141bb50bb87f60f3285cc6e90d2942de08e8456a16b00cc85850b383da01cc12850b18a220e323afc5110ad20dec0f6806f006609443af838c8f471fa43d150af81b200d41669033215b40b407f50ab8fd21cd2854c5210d5618ca853c6ad0c6942961bd8171206e4184851c7a50e6f1e3439b50a189de13c434550038a86400a3ecc4b70f7e1f1442088150e4a1f6406381970889427e2e0836101520a12407c835106e203a1b9c6eb06b607441b9509d8b8216342f3509b8dda0dc284cc4b30dea132a84bc5130ad207b40379051049e425680a874aa127180c06b80ff054a42463b6872ea11f0e1426084bf07494236039824e8edb20bc3b64fdba11a145c2898fdaa11b3b4c2878ed4a11703c421c42db86be0b6a7f8c35b1fe1422616f9002a10f00ac80582ad05e9421625f900d210700ac0ab81c4a1031e3c83fc8410ec941f63f6907b906e1cea83cc67b0cf2140a113c1f1044d400e0f89002a0ef0d8c1bb50758a3a156a839c15108ed41c62e085e8a0df17041038286a0db12cc0e88ff1099641ae3cb87f38fea1fca834c67702aa0c82343c3650d0e419e2e586e2a0cb186407882b4a0c7182431b505389c6414c2cb5061858a035c080505f8a1a080282ec0d100d5416e33f86e2a0b31bec3585057a07e1d32402c68f0b2d1c4638888050b25415627584e50741414e401882f0ff141460f4803104f2080a827c5670b2541360ee8148a097074c0a4504986560712823c597208b1e7c81fc8211009033e0c480cf01491d7e81f875ea0870f8c71547138e26207431650418ca6049c17a503b80ee40ea3d9c7b3207f20bc3ce503d8f6620bc3a541ff806607b4139851903fd40ee03a9039826a04a40e250378a2a00dc1c6503581b20402819c517059a080a818c653024e115a817c101205b1d3c399c80b0e6540ae0d681ab052e1b5c17b50298ba20a5a813c67d0909166603c80a48b2b14e411d82e500b608a226dc59909b61652812c12b0389408e2b38596a043140c2ee860b0dc5038607180e10389407e3b6882f103540761b48294a03713042ed84069ff707d47fd50198d8617a441f9017908220323d3c82f0f651c2e38587a6a02b20bc3af47cf823a07123d4c7130f9d1c3638687a890631edc41087cc8f77165c3d9882f10051d5e418875685230da414847178e2e1eea3aac82f0ea9404e1c18390a023039c084500f8fe21ca640a8728a01b0484092802aa017048c08f802aa013046408b802aa00f19f40ae8484a00b02a4064500380be08a25eac783108220ca56bc35b06e518ee07282b48c6b18ec274863485ff0bfc18582fd06122b5a17fd00317aa0bfc577500386020c345684f319c2609e479850019c023abc13b8e949fff07c414482669ffb09e47134ffb81ca183c15a4ff983d207fa7fbc1f109e20aac1154ff580ae016c0e24ff3808204227f8c1d106e1) (ReplayFast.packedGroup 6 0x11628f9c11d08b143d687a8694a3e312dc1ae8649053a0b6c3c08800a2ab1bac8aa51efa1f60a5a8f6c389070e120a8f5c0bd052d47a6122909f21fe0c8a8f3c60f2151479632482daa30b0f240b28486a17f1ba40e3858d011e42fa3e1d1850f85478e0b081c4a3c319cc3388bf0a3bf0c4483b91d78d8e1b248eb47418e8205da87fc7850ecd42be2c686eb221e43fc3f886bb215d47760208598a3b70104052473b89261cea8ecc2552039475610a829305221b5c8ea51d7842a0a5c8eac1bb05ed474e2a1805f0745446605e9118a3a31c8c3d251cf8e2a1d820a6c0f70299473601e80510055472e29f83a2a393147431b51498cfa45228e3c4e709ee18da8e2c67b04d9470e3ed87eca3832b5c0bb873f0f2d46fe05580c6a32b053c8ca51bd8eca179a8ddc15702b200aa8dcc15f038946de030802a8e8b1ca43a247c18fb61f028dac80d0bcd46ce2a89116a34f170405487eb0fe241fc3948813213e469c06351b18e4620228d7c64b0dc50fce2e483f2a35b184c37151aba0260fb28d4c5c90509469e13b85e6a34b1d2c30187f8a3471e5c3f984cca34300cc04a519f829e05da8cec6ed15ad466e0e385c7232d466605480c6a32f124c37584caa32b19cc19151938aee09a28c8c52520251f3e25f87cea31f1bb48c6cad70d2e20743c847af8f5e1fc28c5c107020a00aa8c4c2450645461e3e387fea30b1f5c22251838cfa05748a4518183a2437a895d12b0bcd45fe2c283eca1ff1bd487f910ea2ef023c8bb517d85220a5c2ea826ca2f71d4c3d25179a01e13328bbc0a9048a031c84f9175a0fe1c928b9c1df09ad45c612b8582a2df402c17b516d815a0fd28adc1c922b545ae3818802a2c31a24244480383ba45820a6c14d02e9191e0e5808f221e41f43f8819f0e52031a2e3c673029e0d7424986eb039612cc3f587ed0f0641ec40e8323064205d40bb86970d2a424c03785690c06035c2c98803202a1db43fc824f054a191c2e387fca2d3046c17a51678e0a07948b0516581521a0e56b913d018d0abe341815f055e0ce28b1c5c1228644b42f35161862e41da3a0c7411079457e0aa86770645385670a82791e69457639e80c6a2b7124c86f515984de0a028abc053044d455687f84caa2a714e41135151a27a2b5a8a7c15d090d45362df83f2a2970544248867108ed45261e18486a28f144c13c9051228b415c2cb507d839641f21e2c3c5010d449e339905d0b820914406907f0f06449c14246b5828e41da2f5c1670d12121a2f2c5eb0d6a17928a1c1c922831bdc56b513f819244f63958796a27702cc80e51398df22b5a89bc1711ccd41f6887907d02ed437e37c90dea26b14742af5133902617a2898c67d090d44be2df839507e944b63cc8818a257447426650dfa1be132a894c395075d449e0cf8322a24b014403551238aa244862df85e8a23f132c88ec7f3102d1cb639680c8a237174480e51198bb64072143c5c9050d445e064872d0bd11cf6394873ca22b1ea43d051138ce211d2407c80f0d2d43fe34b90f5903a1fb23b1d00f01910dde1b183768e931d8c3a450d98ffa1faa028c04f00a2071286ac7150e8d432628d855aa18b077483b50bf818e179c396c72d103142ee05580c8a1631bac24984c8a15f204c2f350a58ba20a4a84ec78b0fed426e0788619056d425e007801b0211424e34a850f0d2d42361b490fea10f07b486c5073870e42ea836c367210d0a560f88294a0cf0d9c864506186d242fa82fc1f121a907be0f79092a0bb1ba484e48058a1e2012819c35b20d940ae25e90f4908f19ec833484586c24312421c35b213521060f490ae907f0dec858483784f2425a41ac037214920be2b7908c904f12d48394821835e40aa40ac03520651fd60f4905e819f00ec06747e9806e41823eec03b20b907ee0f481fa850b0d84142424f83da093a1e0c37f07811e6e0e69004899712cc26542dd86be0b72109c1eb042508460f58210850f0d8414343bd86fe0ef216cc35f05b10c7e1ae831e840307a410041fd83d207f2101c1e904050a9e0f782a686e30d6c1b8436f86b60dba1b6c35b06d90e361bd838c88470e04211439986fa0e6220fc381083d109e1c0842688430e042104477896a11da1f9c4b907e51d0e3cd87428f331e6c3cc478b8f361e2a3c0c79b0f011cb63cd872c834f1fd40d3473f8fea1cfa3e3c7f50f8d1ec63fa87dc8e571fd4395478d8fea1ec2006c78d00191d4e3c687528e471e3439147158fd21c523f2c7e90fc91c863f487208fa31fa43e84813902a204a3e2c8150f891ebe40a87ae8ed320543b4475b902a1d6a3bbc8270eed1f5e41387d6903b20dc41a47db906e1f6a3c2c8370f091dd641b87748ffb21043fe471990821c623eac8410fa91efe42087be8f0721043c1477990821de2405c80b10391f8e40587e28fc320843f047b790421eda38ec8210e391fe641787f88e1320bc38447c9905e1f22361c8430d85200642386c28fff211436147fd907e1b0a271c7fd09c51fee3fd84e28ff31fe427147499002138a3a3c7ff09c5069e3a381a68e8b1d140d347438e92069a38cc743034d003638c800c8e2b1c54006470f8e1e0032384c70900191cee0e584b309961fb441b873b029e05d441a86730d2a1fac4208783058a0c82888c3f907990c761ae831c86430d74190432386ba)) (q (ReplayFast.packedGroup 6 0x82c687827b252d082e690820d1932083c105820d1aad082e06b851900720dec01681eb06ca0da43018c7f102a08041388b750412082c1038b79048e092486a420f85860b04663420d8a3200e41b2836307b2083464f838d0f4a1d4c651827104ea0d443558cc0841b01cc0168369259a32c416080d7041e2dd45b7851900720dec0f58207041a4aba5bac36506ce0da45e68b75048a2cb2658c36506c6357c6b743d987b2146401c8d6519620b049678dcb04ea4b12967c36506c6357a1ecd2cf07b23542107c51900720dec138820ea59f146401c8275259a327c63f8ca2a597037c9654ca38a3200e41b3836304063fe415d822d0632328a966c2750a3200e41bd92cd0582083e101820f0e954b3628c803906ce0d8c1c687a50ea6080c7fc82c7045a0c646ae52cb8c0e1092107c02d03d60d941b38369172e2e7c5b782a3041d4b1663f8202a56b15a42cb52a986e24a863cc882ca02f1bcc1b84ded82021ccc3d0838c9b2b1cdc07f4d5f8d5609fc1a84d358a6e4aa2296c52d199d344e384872e8a5b0a6c29685190a2e357a296cd29049a14b464c8d4d0072405c69a8ded1a6a00e4689836506ce0b1c6ca4d359a6a00b2913c38d208a164a80bc36706c608fc18c4ded859a08043a887a3206d369663f8ff89b2b4a446c44d8f8a364b126a2c36506ce4a42126c36506ce47da107c20f049a1fe269ac22f1a45344e63f82008a5b0d941b391f70a59329e32e862a8a5b32642968ca7007200b41188c7f0fe9329e1b28367059a0acc3078d5698ff4a843a8452d85360d941b3852d23ee357c1668ca68a5b4a646ca838118fe00b4296823103d60d941b38369056247dc1598021194e17f427b803504de1fd4689874b0ff215a42b78da507b2363a697c2791ff133ee2b4880487d301c423683be87af07f482b8592805b34bc1ef802d19f608b4933402da02e0f5c0168ccf0a1a3fe43a587510e9a1e9c390903f07d20f5c697802d199e405c2868c77079e0f6c69a8d452046159c91343e99aa20f7469743d79a5e0e2c6678cfb1bda0f5c1f44ded99f609c49568ccf04e6343a697cd29202e33ec6f68c71875234ba1f4ccfb04e24ab46678c7104ea4b2a1ebc3e907ae4ad4965402d99f6333c01c802d06ce0da4029822b09ca404c6945017a02e3532965ccfb04e24ab46948d511a1e0fa41398c76a5931834865501786ce33ec1b4823d202d4b1e27b826ea58b17d42ac47498ade1d2485952ad86ca0d9c1b48269255a099a931d2630eca2112961c05304554b0632e8bbca57f13dc31952bd8c1a433295dc36706c60c6295cc36506ce0da46d4c2b3056213c400d822a9abf0d941b38da92522357a95bc06f01254ad636a83650dbe0d9c1b48271256a13bc2c1822b0032099a95ac36506d209c413a82691a1d4ace2c0808504dd4ac62b783bca55f1c243a582009bef14241628df6a53f12e405681a6a05b035c160902c9bef180c94f4ded86ce0da46f2c54300be08aa6bfcd7f1bee37b432e8de49bef198432f8df69aff35fc6c1865b1b114ab6277801904554aae289820320ae408a913c071244e025294ec07125394aa622392a780aa0e8a952c0730ade0efa951c07101294a863d1838ca53f196c315529d8ea21c8404a529b8c1a18c294cc36506ce03c430c82b8a1fb011487e529786ca0da4942529586ca0da48c9529381fe440c31552918c1e0aca947d1b101294a3603780948e3b1c743a6528b808a4642944c6ab0c694a1e32d8bbca50b01e4133502d81fe40b43fa528382e229f293fc0d924fd49f601a927ca503111c86644238c0e037c211527f806a145c93ed0ad040149ee101862b24f3202c3a752778d1a49d60b58352a4e7011480952718a4a0e42937c6030c5549b628f8390a4d7183486b5269a01e490a933c36706d249960298222a4c717042f3526186ba19cc3fe525f8dee49760e68682885b13c41d0842ca4b707cc0f88292885b10b422d51ad8c2e46b234bc6730d2d476601590fb23b1496601a81faa4af077c08e84d70d8e11621f9c0ad07e5495636386d70bf543d624686710dd6072c87a9196a4a7059c3448484816302bc058802aa4a305640ab91b780ca46da927d13d06e149360a786730641492e32882f8a4931bac24684caa48f076426b52458df2490a8dfc1cf237d490e0e784cca4830cf48be523f892605da91ec77d0f0d48ee2498afca4733abc11a8f8aa46f16fc2f352358922313a919ce2304f23ab2918ce1904f23a7a587c54d161d44862a79120a45f3aa47c182791c3d48b6093845aa2ab19c48aa4ffd9d623ff47c7522b8c86199a914c0ef01d60712913c491077d48961b2815b03890f1e0ae83c7090d488e1398cce878b02dc1e251e5822a4792910c24522bd487e191921da4322b5a89cc2450cee055489c921b864648663c28790a42f15dc135521583a244e28c1c4a1230528d617e8a34a427183c31b51e9839a427c37b907f0f1e0dc28dac67723d1158e3fe91b48ac315842728562a4230f341f6520f8156071c906d197201e031a905c0b9043e0a5a3a2c745018d482601d80a4a3ff47fc0b082b0a40f148431951eb8bb647aa902c29103760be28ffd06523fe0aca901c57f04d948063388696a3ff185c24251fd8f8a1fc28fdc2f10c9a0ada8fcc29d20d147c608a91f0a3ef039415851f5824e) (ReplayFast.packedGroup 6 0x128c21b50f98a760e8284ac0590389420610d82f69f530db484088449f3f035c6aa4e7f9f3e0b0c1608e7e9f3f39bc1668f9e9d0f3a1c7d482cd1ce53a1e16182c11d0d360e0168231045e360a847c1b9036e422e8d682b6a067123c2644d9388c2364a817c29d05a137ae055913e8ba7174c2814de38df240ca6eec1e50e0a135a6ebc0392589374e03c826c9ba31b2436886b09b9f076c81591b7097a478a6e2c5bf25c936de0a88da09b57073c9244da1839605da6cec1c91b33023c055915d233d364e378922a9aef0b341628cd49adb063403c827b23b5359e18981489ac7183c3194d55806a40bc1004a8d951a2a3a699c2c70401341e23692af07d133f667e90ef1a0d33f61d58cfc9a3f001c07d4d1d81ae180c8838df6905f07a440a9095105d33fe16f8cc709e233fa1dac4bf09820ed267ec4bf098234cc86d8cfc9a2303940844cff85660c9414a4cef831a476a66cc2cb2581332e25f84c11aee436c67f4c6f897e13046374cc58472434a65ec07904d532d616f82b2990f0eac1d48d9c98eb31d49848c86995f0ad419c4cab9b9e11b46ee4c698926310a54ac31b0ebd00360068d4f152a4bec6994a95879e0ea469649ada61234422cbc27904e6347a006c00d193a334c1f080311a9e143469c8d5504f226b42b380710b2d26b669782350276349a3fcc0df054d1d1e1c691d101291c5e3d38d5e8b2f12ec25e87510e9a1c8481f80950b2e05ac34684ae8a53063c25d84bd26091266549808f14ad107609f8cd8883715dc13643b59996436c67040db83a21be41b8906b21f1011e2ef8416801b353c0068047197a32d406d83b5261e32ba1dac3a919550e5e1cb8c4681b7332406d8d4e872f31342478a9281b7142406d8cb90c020ed4657852b072d0ed625f84c1073a14a41cbc00b07ba159c66240db897e12f49884047801a352402380db0da61b2c25d84bd188e31342468c5507ba1ac206dcd49001a011c1cb92df21de12ec25f84bd076a37bc06d8dde876b353c36986cb097a196c6e9846d07ba1ac498a8dea872f353c1cb90ef1b890e5e1d5930f1b5d05be05581cf01bb45e40644047827a011a005c46d06fe0fa43dc87170f521d1c0058424808f35240068d4f008e364c6d58d9d0cb6037425e8c4681bb11b496f8d98808f00346a48d4f01ba011c32d8d4281bb353c1d68dee81b711b462184611871011e0238dd125be12f46ef846d188d011e019850b097612f41c687a11016011c6238c4d091a123c3138c55152617f43018601068a4c7c6b340478a1612fc25e83892116039c21c85fd0c56011c16183ad1ad1011e1d68cea801b02246a78c9d251645fc0068da107da00cc28592e11bae01c41c6879d0f4e1f2402383bf259615bc6b68d1d064a4c82023c0db0a42353c28592e11bae0dfc25f84c101ba26ac60d89a9076a011c06f841d1ada1fe430785290c72167c28140479a9e1c2402383a91b6d037620d8709008e36dc21e813d1bc5011e02384bf09820e7a06dc1e919dd00368bf92e1001a11b469e40918aee16da006d2e11a7a02241f6917f012212f425f8c39135a130460e852100e20dfc3558cdd0c7200c4278860f1ac64c8c06f87d3001a011c1cb908f1b19024626084bd183a12ec621808907da14842c2917f00e2186c258850b00660e343ce87a50f421e9c3e487230fc60fa499184e10ada109406d80dd02de1264048868d0dd602ac0e786930c7220ec3078c69034d05be8bf856b097612f4621808907da16140b5816f09262a542d48c45263a1bd422e912aa2ff45fc9448dcea2ff02248bf532388da4b2a990c60f263f039415b531d9a5a0eb46a14d658c1e359298dc27726334a348e8883ea62f439c33547cd8f6620fa001c5670f9a1ea43db87a1077e000c41f53158d1e3122989c56708da0ee2988c43321a2004c2749012a61f12fc26092d899f709dc67d530d89ee10e26cacd950f492a5625d84bd152a31242478c4ea6170c6c1a95309897a1304983c0850b020f32982c6ad095d4c0e30782b6a603006405252ff864a0d4297ec4bf097a4b7297dc4bf097a13041ce839f09de00641e652f9864a0d3a6d2c0391b494bde881862c8d07073c0558682a35302b48d452f58b52105a979c3e50d614bc60e5911d09954bbe2d485faa5db12fc25e848d18714bae25f8c40a5d31bdc2df81cd25cf44cc1b852e58dea443c88ed11d0bd14b8e37b836ea26744cc3ca52df897e12f496f52e18c1a434296fc0e708654b761c4908aa5b70b341004c6f9906436c63752d980aa0e7a923c6fd0956491a546ca95091a2a328c6c6ed0ce2463296bc567244f144491352d583e2090282dc6fb20b54b4e18a82f6a123035c30182c501fe424415352d1a452432a108c04d04214b3e13c8814a59b1e1419052af89c2109238fc7330e3d48b606c817108da4a3421287c90e35470619290c28fa31cdc07d47718fa21dc2856c67d0901372e27882289adf09ac2778226828b051409981c49acb0c9415b4d5f80e2159c1de42518ad209dc1284cc785be08a2660c2df056932c685690509947194c91647bb80e2159c3dd83bc993f44541c64c7f8ea21e8c5e6c0390a320e325bac23f02910f6637c84ca8417082c69442498a2e180c10082a50eda1d2a105cccf0a5a082c63b42478e321e3a107c60d0c6d08360e491c08417))) (q (q (ReplayFast.packedGroup 6 0x28d651a830b060a289251aca3517794d463229350a83f4e8c22d541d8c8a0c14a02539b809a4e6a957c6eb255d506e3118a58a833073c9c053518de64d42a0bc6ef18094fee1ff87d48bdb17b49fd54158ace414a3fcc6030ff1504e1d48e7e98271b9c60954119f6a3f141d48faca73b1b7c36e80e92739096612c8086a8071bdc1b853f98102500a3d7d3f90bba14f412043af8f5e0ebaa07c54d0f85503627a84fb0bb9502e31b86b0a813183c15a54078de21bcc60754058de64ddaa01c57b04dd500628e8532a7ef14ec1ce41e383c6135a840c4e527ed1dd63ba8790a0db4204836466da79a19b29ffc1f305014ff65ff8463180d4fee28d8532a7f31b7c36886dd0d924b2c29993f789ce17729f2c6df0da21b7436493e4a7eb01dc03a81c4a7431b7c36e828b051a4e82824c6df0dba4f849d99048a7e7003c00880bea7e3003c08453ef81da0c9c15853a380b20e82222c643072a4e8c22253ed960e117c580535ba6664d6a9f5c08103894fa636b87d527cf14ec99953e5a19e08aa9f1c2b705f1132623284c8a6fb19747f5534783e607d44bf937d12a940ce259934720654f862bd8268a40b07cc0f881f524094d6629d9358a3fb0e5426691fd22d94f7e00e83a0a7bb07241b853c58a8e4f129edc30b01b54f6627884f70bb94f5e87c845aa7ab12b42d48dd082470bd41798123044d4f4e2d486b089931b9c0e584c8a7a315c42db46b983e207d417944c98926188c35c84c88a6714cc2ac45d38bae174a841d00921054f3e99987d4824b115c229812507414f361c4838508a54f2e0fa83890c32140a8efc31123be085441053c991ee23e428148f391e223cc28153c78f8e44ba9e2c30526752d761628eb696b72d6c5b1845f16b92d6e232846316b54f0e5a7846316ad4f061608dd6a77f02ac1fa4aaf8a9a154c55746b383e607c499a466da01a1162334c66d0d6619a29dec15d03254eee05f81c4a76b188c37893b493eb072c4fa53b98942121a9dbc62315f94d3e378934ea76b131435cc7ef0fda209440e86670d7243029d3c459274e114a9d9c07d04d54ec605683f5822a0fd29d7c673063d0fd61ca864907e91296252914ea75b0c9413453898de21332878c021003602fa75dc12705f13a1e87884ca96171bc458547c39d0e4e2477a82c5059a3aea1fac7c307e94eae0ef939587c2135a894c49301b5178e377854d08c6178c9ca9128a7531b5c99e53a7824210da73cce791cfa0ea474053a58dea13329c4ce871ca139fe73f9388a747068c1fa53a1a6ae07129cfc03907194e7607681c4a73714c41cc539982ce057c21b5397824e0bda100c03904014e563c68816842314c41085393832237429c8c77905b94dbe076936ea56f072442147db8fb61e4238ec031256e1c747fc474182a21d04900503da07a0efa9c7c2cd1bad1cee375873aa71b0e8405c8290a65f4dec02f932e946728cc1808a26a717016c11453899dba39341628eb4a6cb01dc9b253879ba60cf42cc5385a1360be29c1c15902c60d5a9c0c6f1267d4dfe25086b0a6fb059c19c537b80be089a9aec05b26b94de63648802a6ef0dc4950866aa6eb2ea48d18bc6a6e7188c6295357836a4d5c148537182ce05741ab444d80ba11341d1536f864e0ada9b6c29d25894dae37386230ccd4c060079300a6d30f7c2935353a6a62cc417e8b429d170b1474553678f8e20aa9b2c17f01494d8e11f8560a6c30c5c2b0535fa08a20fa9aec2e504514d6e0a3812f08b1468e0e891a2a6b30ffc02f83a08f5b190c23187ac8fab119c8f947ad872a44a422287d50f592aae5558aa68f5f1ebc2665357865602048be5355865609b2555c39515554d4e180830b16513e867f68e81058a3e829a8c1d1267d4d3e0e5933ea69b0e54222534b83a211948d1c6f923463fc29a4c1e120ed4d1e33b90d8a68b2c845ac862316ad4d0e01080a4a68348a421c533f88ca4c5e98b84cca67b08548ce533b8c8a19aa99cc055218d439e87384cca66f2094408533581660a42995d32b155d4cce02a83a0854f1db415353318c06035c153532f8bb643e2996c3ff21f14cae2a68ab0a653072c8aa5327803209aa992c28b04d14c760ab80f287af144c1eb4cb1806232c2968d2e125a11d261bf8748a3b3496c8ec508784ee421a839c57920e541b627e906c994f14246534fa9839a3ea298ac037071909261618248a2ab12348aa502d806a40b2931c5c124c54c169198f8aa47f072c91f51638dee458a8b2c1cd22c9417e933905e83df0b140f7508f81da423a819c1cb206536de2478db69a5f00c46974d33806a34ca68ec2c51a39416e1b2905aa59f07a496752ed80660e32975d2ed25d54a7e1b0929ea46b123c91a50df839e437a837c36120dd4b9613b9304a5a708f497252578e0641da840c1232101467608d92d2a32f119c92b43c789460f1a8a4c1c9233942d60e59196a00f12848a4437b86f642d240ac1e91029342e25e900699fb33f4685531183ea07cc1a88359261f056c19c4dd78a32375a982c06f0ad2093a97dc0e1021147d632991f4a5cb147487652cb8a6614d437152c58c8a0b6a960c07900ea4072957c4cb23fa0fd28f1c4f309d615628e8c5530a9a231a8bcc68122f145fe02e839e835706cc0d58192a2f3057421484a3090910b600d8121085945762bc83cca20f) (ReplayFast.packedGroup 6 0x1834218498988122fea4bbc609239124661858bba8ef713c42ac46398ef6459c20886390fb31f6437b88818de631423ecd417180d18e63ec863908ce117404d8089082222040e68a12910328ac52a8a57149e0c2c2a686430cd64a841b747d98ef6459c04d87d9147621ce05588608fb3026c31c877b22ce301c233845d011210445ff8a3b180a190c3ec886188122fda3ecc3950fb118e63bd809b012e027c04484a90822076425d8ddd09ae491c37286c70d8a1b3420483df07aa453c31c83850f5a4ccc27284f10a6e4b6402a90b7210a462ca1180a70c62218492e8a2b14aa503c52b4861980e2e94a078c048f5b13d49ef46398d8e47cc36686c50dca028c04d8097013e523c31c87ac8fb31f6489747ad80c602243d681c526224024430891912ee49723d6d493291918e6051809b01121eb403180a30136025c04f8089142e286408d8129025e50e4988900909d613f48f1863910e649749fe8fa1131a15344c4487394662204a178872943305fc0e24a178332068c4bb8a171432290c5238a3d148a16342df85e2943328645338a690b1a28762df947694330c2c1b887930f2a1f5c4098a1914ba296c2c692369433190c231934c942f29245258a39149a190c231854d061650124bbc199015625dc509d151019525de4bb897521051eb650c81a30f5a02ac5a48b37169a2d2c231942c8f5b284c50e8a1f142e15343d64a1996760d6c92e8a13143a287c50c8a17144212e42df912f0ce2190c8c34b3b96762d0459b8b3d168a2d0c25b8643072a118c2df912f0ce236d48c3548f8d92018c0dd80bf24b6523ca49c23f1ead52460e6924f0185523e0a4918b23c63d5aa46c1b302f205223bdc4110ef60f7c2b08f570136027c9c2548b89e24e8aa44c4e509de16da77ecf511dfa3a7aa24cbad172e2ed45dd8a2b277f16fc9df543983ea045c08d9438a70b0154035477b8822026c04f840907be1dea638cafb0a9a2be23bdc56108ce076425d92d90ef605fc892477b9a5231c46a64741838e023c3a042db832e06543bd419d8f261e3c3be8783033a0b6a90fc6d10d8a17ea38dc6ef28911c2609391f520624cbc9c2438182360be2142c2450dee17041c082850332067c90f43818ece41fc3c2878f064606548a04209a3520fcc3e3876a820715542ab907881fb040c00280fc83f7037c303838103d21c6c390876d0e121d44152820903f54bc637a92f0a26f44dc711522da45a3e1aa43c28b1c75519e37a86eb182d3d9e7c38f6707523d72a2ac235289b388c1398f2ea273074489c54078a32519a9d2c58528a9304e3788c12a72f1bbca03516d8b9245b2992c57b264910b6325842c9a5f144c69744a58cfa12929bdc653272d4cbe2a1937a878f1a141e3473581b21cd27a3cf511e8a0ea47a34fc5a89a4e9278ccf07045e3ab229ecca30a7a4cba788cfc51d8608c47884efd84623bf2746cf19046a08cc7464f199dce08bc78c4e8f846608d47474f179e2e08c47654f139e263f241188ec4a00350fc32f86611f193cc68008e151e6209cc712548584623c22a41cb2d040e2c5aa40c2370eb21e4aa3fc12f038951f67548f8104623c0a202c53b080a4cca71dc05328c91f8624a879f8fc21e7a706ce2304623832417cf251eb2386c72e8f6304e620ba703ce071c7551ee2318c3ca88314f4112511f8dea447c2f34f35a882500a74ccaa515620c145504e15a00209d47984cb181ae32c2703ce151d3209dc7034e3b9e6a38ec1398ee8a8f314ec1ff85dca8ef51048a04a6d83a229b2a3acaeb039229c2536c1cb14d951ce2a9855118a151068969440a56301cc95854719c0239140b88eaaa8df38047508e9d1c8a3ac441a8eaaa1ab013486a546d8a2a3bd2a35c30f060e2ca2a34c5171f1d519e288850b1de53f5e28685130a323f5aa32c53d044d518e301862ca8c309d472b545f9e5609d47c1545d8f3a1e9c1df545b8c0218b2a2ccf5f28af375c75653ed88d2047422d4affa7da118c2328afe9c2b09d470a514584f24512a11c619284551562888fdaa34b3e0c7958f851f02387c7b2922f1d52398c79d850703da15a4017837d0a5646941014f57a8aa3d5c7b483a71ebd3d5e1d583ad1ead51567b28f5b07523e02a29cead1e5e09d47c554519e4a09d4750544f9d4609d4793544d8dea4472899c6f72266450aa25c245235151269d2854d2239511e2a685e8a88b387c7c08ea91e56143438e522d9e5e3dcc79f8f7b1cce388c7568607005e09cc91654439c461974713424981ae0922a20c6f70bcd50fe7a68f810cba3e12895c6f5225550f60e886f9099a41ac90a543ba25a450238ec2730e39427685a909d23294fee36b93fa9ac714846b150e78de211848738d92a8730ad427e9008a7f306cc0dd808720111dee3bd92c48f171b7c36e857b04de4fe403e81c48f030d743228301053a20043c0878b286f4b140cec19d06414d9e1ca846326ce48aaa1ad2a126d550ce2d693fea6cf4d9c8b65431809a084a966d2b305011dee966877aa85f118ca08514f893e453a609c6f3182550b631186e7039a0c2c42192a1245550ae233814897af2eac1808bd6a853074426645b18b62140aa13c241284b018c11553178de2190c23093168cd320943118668a84703c421b5421893a1ac25bbc30b060a2daa51ac2fd16ed28ce51a8a331489)) (q (ReplayFast.packedGroup 6 0x302e28b927a8c2b270c4df86231241184630a86110dc52ff632586e30c2a116a05ac0b504d92f5686385372746017c8144bc38dce19cc8ca8bd50d292ece30586090dc52ebe0e3808f02ed2e3e33f8338971707340644287815a0a1a5c0c5c9040e21122d8c51b0ab116862d085b0949707345254b45839a02ac37b85bf222d292e92780c8905f1bd492147e98de20c2c9548d928ecb153c37780a920e21d9483746638dde490c3f787f1104a204c33187d98d7e17a2228c45100ba0e8a2f1c2fd23e1141628a87e90c064bda0fdc5c1015246ca0acc4e509d204949d3843700360e82005c4a903b2002c282919703f606dc0ac84090f5a178c1c2805500ce42122f1c1d90952141423384d70d8e377425d800b023a48948cb84130bc61c2418c8149020e4e123eacefd0f5f3c6411a82331d1118e60a38f568a0b102431c85e303b212a420884bb0a0a491c37e8345027a064c1a681b702b220bc3ea83dd07a6167c34e85af0d562884555815702ba10cc52581470f5e1f64a37922d1e8e51546384aab873a4fdc52ec53f0dc5288696585588fb3055c0ae843314964b643d785611e8e51bc554823524591ebe03387ae8fab12a431c84bb03b210442f184130812141492386fd068a04f40c98159105e05740db834d149606ac22e834b16021f641e683ed1e622d143ea90e3028e0bd401f839124da288452e84e51cfe0bfc8ab8efd15551f5629290130c6e005427887d4968b0e7c1ce800f09ca46aa510cb2316362c445058b27163e02a42e083f48fb3139c27b87d88fab18248104505944212a431c87d50016141457ac15b06a1297603191bb09ea13b4524c55925a928862548ddd028e0dda40cd3b715f51f5625481d90682102431c800b0bc6104496c8505036605740ac815708661f5451085a3079a09bc0bd881900ce29242b084d1149629743eb922c9497423c9ec936e903312a431c800b0a0a05640ec83410bc61f5451085a302f610240ab863503664b642098411149211740a384d10f5e01ac029881905624dbc30990669033297487494488f5f018c3d7908f1032478c6c784f52375206696a88192375292696c8149292615847ab4a21a59a0fb23eac03f2026148c27391588a0b076425d8193207204f436684d6801710240da81fb168a002c00c839e83f718e425481d90326178c23387d4801712a431c81b503b2064c0838b4500fe01f4036841315ea04140e081bb0bc6104425d91971702135c92386e50d8e1b1431a9185086607ec809851f07ba14141408f3127863e147c08f7f1eca3cac70f8f831eee3dbc29585690c02002a0fdc193020a10cc083816b07da449409d8f57047a363c17b84f129120ad413881fb27fa18d45108a4914963db41d38f629497188c5254a4994922ef20fdc6351e9a3e147ad8f2b1c3e3ddc7548f3b1e0600cc94682c903f52e062548639036a076409e8192969b3d3c7a9868f1ea92d162f18413167b013c05f4af59bba04fc1bb4a6788c6111252dd1d3052e176c9fb4a4d820e04141b490fb038a05648c5482f89521bf41a6826d09ce13dc2cf87d98cf6502a3ebcbbd0aa61f622f1c36903b212ec2f181290fae056405a81c48faf076425485e3027a102426b86c90d8e041c08284110bda4f3496c91e307063d5a2f6d25b005643ec02982968bc718e4254841103b2064c0d581b502b605740ac81570826296c26b840908ba119c0a390770bc60d342f6901d04fa095c1e687d68bdb18d41389077086606d42dc915d0fae161413e85ed052207c4029882f169a29347bd8e671f1a2104756482f8c6a019c59e802b103320644de854d137d20663e189208faf4ffc58083ed24da00fc1c8802b09d2018c029936f0fad1f662a68acc8faf299c5de8af50aa63c6477e45e382ba055c219814702b2056c0da9357168a07c4029901d22ba178c58083ed007e00aa2f1c5b90dae014c0f892d905060f742f685e300d600ac99e84fd0fae0ae4355946f105e2484a09922c8bc7161496c8067169a3d1c2f18c05061e31422f1c7d90bce20643cc85e3061e293c52b45e3980e2ffc2f18bf6969b2b945028b3b15f1296e31c81d90952064c0da841302b205740ad81ab0d920a5c80e805309a20524204823900d600fc52d90c304da15dc1f64a5b84fa296a5a4c1f105312d16861826d0aee139c1c883ec9683005400e806a967b0ac49d4908e96770734a3b4b01870e0e0c1f64a678ac218d43e192d9007e39fc035805305e20bfc5268a67276e3b2c7cc82c11ced2936526855314952bd65638ac3088a2b3252ec6350ac21f0c73f8a5d18e1299e580839515e929762a9855118b20e546194a4d8aa6293252dc257242129262318a4894432934510846318811f560ec84a90826102426b86cd0d8a1b1c3e787d5216e4e8c02c84f1017e461486b4a4f839a2b5a524ca2d14922eba510ca21149a293c52d8c35182e316c9b985c90de60c2c9b34a5b8dde170451c88190f32296c5fe830b06dd296e2a6844514ba302c18592e8949f2ecc5e18445179529365348c19186e319c51ec1cd0dee28f2525cc51180e295c61186e91493073451ecdeb15ad28e6377944694432e3c5c88b81088a2e2a3ebc387070613e427585b707d911162df86ef0a9a17a440888170fae111250cc4f10c6d11163e38444942f148495f85b6931b) (ReplayFast.packedGroup 6 0x2d2265c86f12f6254c26549db93b6278c37a89e893b71bbc37889de92a70d2c30a84fd09d60d2c31894b5070e0e247ba8f891efa11b44d84927a20a08ec05a44cb92f62c040128017014a5314778916706760224a6384cb124e0d244b94927a16a1fb483d923f1b6e52f2265d1df038e41f449389db091e36dc39c907b0f061fb48fc84cb0de2254a4edc38707120d244ed88030d8a1202493cda1091e24eca5f89269b43053c0e38da120f61fb426586e5100541f60a7827106f2453485a909d0e7641f40f685c6a98f477c0e3833b011225a44a5834913ce45348cf87390f06493414e892ea98b009400b8b01014a3bc419d91df1126225c45783491166054c4474b0196023bc600f801700d53ae67788eb9057e3b12a61c029003e009427c84f3016a09b40b48229223606b40e181bb20ee0b9c84654bf870e0e2485654bd92ca052c8f654bb811e07dc7004b0187060e1c1f68b0122d613ac27c94ba960352f48ef833b297e2c042d6894f12d627ac49b815313d1530685a873b0b8d52fe2da8b00a97b49142ef9167082d52ee2db94b98dfe200a8a6c33b23be453444788971126054c457514d892625a44a5892f02a6278a413c89f092626d23e0d14d0f82209aa5bc11d08a91c6e232871aa5d30e1c1c4867d25d149162ed8385070e02f4203506b8df249148358a4ea96b05748f654b3870a0e1c2dc85bf080e264aa58d1bf22ea46a2a56c385070e02a405594aca03702f480d54af928a328c4d554ad9326406c48154aba606426c0769026a9532a94558830b153d529e0e99224a94b077438194a3862641da9dec1d3277952862058deaa93f2bdc2328afaa93b119460350f9a3d643e414b447b8dc611ec9b8549b88ca2ee29b8c611086d42869b8832f2141526623294978616468aa4ac2f7292714fc32992a6a91f051ca3e548d862643a20cbc645032d09660b18258875f1bd42a68465075d3a1e0e5848f1d0d51be2328553075d4eee20692d8a53715fc196826e986f0f841404b498b9e4f9a2b9cc37169115c62b885730dc53a0e9fa93ba9ce3148494d4e4f9d06393c1618e70a8db16cc2d18502a3730a248dc841aa8ab1b1c83b5449a17a140c2bb901ca88f3aec0789030a80f183421b4fd780fa01fc2c14ed39fae501c76985071da150de2bb9436a47b13dc91e4ecb9d8e196c765543995d60c1456a5437883609a403e8296a85f382c0b88e50a85b02cc14b5417860e2e529c4c1cf2711504e2d486fb22094ff608d938a9d77194c75d53f79e860b047354b4996923b5291ec25720c1479614e91f9247a47928e1c3f91bd544f627884e90ab1284e0e6808f1425426689e80c488eb072c2479099238611d295fc4e7257d365601b8d948d6b077435a51af897e46ba949c4f109d2157a3ecd1ad057111e630080d92525032e01e8478818b03140cc80ca8d231bbc3c98795104a204c3ec866a8c4318842c48690a43702ac92f44778996470c23b5143a286053c90d53eb9bd647d29e9c2c51d614ec6a4490c884cf32546bb8cf88247099c1348021024544262729108a723099c03e93eaa67f0c3c7f8511d8b821bd488e882ea58b1bd48d3882ea2ef071c8bb412389de13dc15b8122a39f508c65150d58a9e08da152c0df0549423e36b8e3b05ed3e6e367845a9cf713d42768558969330dc7cd82c11cf51e06285946c8ef313bc273855a8ee713cc275855a8e6313d4276855a8e2307cc5a447018616188c168469387f24ce22f0c27d25290c7e08d83670dc60be419a908e85b717249d8419788ca1bc42a98307040e4cec99f8823032e4e4216cc1eb21a90b3e36e86cb07ba17ea127c601084906968e7824e82a70c0414e86450ce61b9c31187790ee6208c419902f059e199434980350a0e06943c3924d06420c7c0d081530ad209d43c085e101f61c4439841a58c4619cc373829d06021de441986930b0a1a542458645104619942a38773205e4dac22e82cf01ea067416d88430e4a0b4c3be82d9258a08c40d1810b034a1e042dc85e108ca4f4c3808c03209b0c5c82647019bba077c26b870100d2032452153d3a7a6377418c93df83be05229e9cb0515d64f3638185fa85b70c0414e82da8ef31de43c19436a76f4cbc05e8dea885305942145115807644529d4c23d0ac14d9e28e8558a69b14dc953442982c200aa092c4290c960492988c1b5091145860b39160a5d3128424052cd896a12cc62146818d021a1428152a98df64f4a93dc4671885493e25c84b5183948b629a864b0a05484606a927ca40705c43dc91f18fc6125a021c043202546ae25c84b500e615bc1e04efda0de3bf48a84ff5897212d47fa5187859a03f28c2d1511a8d457609e8cbea2b3324c09e8ce8a2a312d42599084a29f12d425b8601083d445603d802aa0e312d425b860120e220fa842c68f0929420e09e8caca0e3445420f506f897212d42b383b8a04308d46994ff580e20eea7d0c171092d3e6625a84b701b2108278cc3bb1dfb1e9c3ef447981ce00aa152c607054910ce23c84370866192c8f943bf8ace0efa73bc205052d392e37b81fa9bd7017c6f54e379fea08aa61bcc37059a0b0c7364e359c6a38dc1d48e389bd7150c1d04db58f860eac73f4c5b8c9e116262cc32d240530de72582c51d6502d62e89029016a0a4a61ac4ef09ce157a619d1ad0565)))) (q (q (q (ReplayFast.packedGroup 6 0x3b5c28c82131f6a1c8c3d29315027639f2109c383070a3d5c3b184fd00520e147548f650a3200e4419822d047a3fe4781874b009a14c43aa821305a60b5415a8f3a9067007c27584f3002e20b603584150ab91dfe76b83a91dcd109e25b84b5084d1dce3b18017003e1dcc035822d07121dfc4008ee08eff005c00f877300d608b41c3877f10023b7a3bfc77f1efd200628c8da48eff11b41c38389136252fc8f694b50902270c0d486c509ae209a3b9c4eb09e601a42af87428ec70e0c7ad474387060e147ab473d9f260b0c7e346dd8a323fe22b7c531286101ce039856f28b9191e2a385fa8a970224265c5851c29065e2618197082e131e4bd916b0b5225ec27584f30abe4f320cbc97b0dfe045420a81971212242c1bcc5bf0e35065e26387eb0f7e45b41ca819706f215442a688031199065e1c2838913d2272c651894f032e200c46443798b924bc20f0c11d0ec5045608a8379099607844bd44cf912e22cc0a9889283c313f401484cf06760adc0f080b306d2007c275802509e60e1c1c482a30c6601a411490f7266a0a5c12186c90dba1b449a4812f027607140b486150902122c323854b1779191e3b98383070a39fc2b983a90f85152e447893b17862452267c069099e44ec059829706ae007c27982290a030c9415144cf83c2133c9d086c9025e4d22267c6c9269202cc1b4801f09e60a449bc8295198e0a8a265c379022a25ec974833f004a13e41a4826d22761b74059917d0dfe4d240f08369005213cc0b481c510064d721bcc11506f225ea254c383070e026c25683ec86f3254c1a383790166009427c9241095244ec19e826c8953075436b86c90dba1b449a482e5030242321bcc0b3004a13e4279834724820cf4136913b0d9233149a4411592f6132c08a8379099e1404254893709fa13ac27c834b127618cc1a388d50b6e163430a8f8e89530d1c254834b11fa23e40a9833d11b912a625684a910de26f424589c3215e26d2280c4cf248a13f41698029056a14042a58377082d152e4558887111e22bc3b9854b0a9e1ab409d87c28a9722cc44388ab111e13f427588af0ee618cc2a786231f19140618b888f0916009427c80170a0222cc19f83490d5e09b444580a51e6114061bb88a90712077483b86c7115e0c049da845d08c242dc45144cf85a6133c280916b110d140638184f903ae0d1c19e9257016a14041f08926899f007c27c84f3045a08a4580801f09e608b41149029111e104445481ad24ae0bec0dd848b115e133c9da88b3069241f2267c385071211742308455114511d6377847486f304544bd8379099511d605585bf0a9e445a1bcc86f004a13e41bc8475099e064419e834704da152c1f08f308b8b0b9c114454b86262362267c1d709d613e492b83470b6e13f4014802509f2064419e826d056e3cc415188d888eb13f401483850712224c44781dd1946477c18992571146221c23a833b056e0a8a23ac8ab1166122c27584f9070a0e2444585b703ee16348578edb1dc622a421e84cf1dd10de637f834b11260774a51411592f6132c23a854b067621bc92281150156269c4ac8379123a054c4d141158a960cec437848b022a0de627e8029056e2514151c1dd0626046ca2a82f4822b4914151833b003e13cc1c3838905a60d7c08a814b02a2053c4b2897312b2122433786c50da224544b788030dce191486083010c4608a441c8833052620943fe827d0cca16fc2a3910512d50a8e1c28389096612dc25c899d132e119ca5b41158676071c32387f7105a0a8c085811506f2171439e8ef08b8b212c2e28153216a24ba2e2d0b513c50de61c2838912e624544b78961060219149b5845d08a90a8e1af8719034e1ce43bf878912ba0a8c49d89ef06024db2151c83d06be491414183790ce6467c8ca924d053a0a8c48e8bbd0dce191434b909310021714843464786be0cec0e38743021604543238ef0916f1b5c149484b822a042c3b1892312c2054c4e64763870a0e2423384548c8f1cf432383850712459c401876313911cf61c28389139e1d8c4014647870a0e2440186c708b6248c39d89608a9721bc0e3924509fa13ac27c84f3070a0e242a588e311fa12e4055864723be23641af916711e642d43f5873d0e32042c08a880311d61d8e363845a8e7b0e1c1c48151029e23bc8b088dc8c8f21bc922854b11c602ac47e81c709fa13ac27c84f3116e191c92288e30156071c3b190b48c8f23cc20888f50b7e1ba48d9454b9de245ac437808f02d6009400b80a5038e122c92284eb09f216dc2a586471c4a16344d380ab018e1ca43f8910f22ce279a323c08f02d60e1c1c489eb0c8e27548b083568c8f071c0a8817720f61fb46d5916713bd152e437816b004a005c05284eb09f216dc047854b1c0238942c688d103ee24ea2a5c8c9297624da23ac97b0996368443784a702d641f437f924510061a34245833f1b32128423a88f513aa267c04791bf0a931cf46db44758966071c1bc86f50c8e443c42588e311de237445b87eb015616fc6e281510cee0d743fe911f0a9615243e084750c0a50526ccc1c709fa13ac27c84f311e626746cc8968a29b1bfc862507d804a13e483e9257035a0cfc136911aa0fb1bfc27c907d067e1abc493507d8dfe009427c838707120cfc34f826d29864c4488d4da1869225ea580c347067a) (ReplayFast.packedGroup 6 0x4ffc4724757858205ca3a1c58527fd1a2627f84ed0c6d199e04493fe8c8f1cc43ea438582ce0e1227ec6f3149513e629c823d21a513aea499066898f174484744c58a32142c75644a9846240b2222c03f00d50e261618c0a870f072c0e481c714810e160fa81f30d120ce21c1c1c9038e21a20f0caf714de2b948948afc832f1bdc97341159c5e0ea471440c184f63162014c23d0ab900962038416803f023c1228e12802f005c00f81e11369007e08a801f0b52478c3a18115004a0cfc1c2838903c211a465189bf0de21dfc4bd94290fee1e647f8830b1165007e01281e1070a0e2401493ed0d8e0304245801f0229030608a867f09fa13aca0540298efe23ac0604025832e257200bc01703c204540cb89bf0efe0d141a5891512d2525c4bd4017802e227a00fc77f067e23ca00bc1e1022a1dfc0128017005211a40608271014a007c2d4922e803f078400f9245082d007e8f181e113b6009400b877f018209c4052801f00d608b408a84f9088a09ac19f897b14265112014c1e1022a009427c8385070e0e24651811d08b61b5c3678383082e49142038445036a00a41a1826a805313f40148cae87070e0c1c28389023a116c36b811509164ba425484c70916239c4df86f303c21dfc870887b1156274a254c115069225ec13881e1022a065c4df877f068612a49ed896887070e141c4811d08b61b3c363811509fa13ac1c185a928150e0e0f089bf0efe105c922886f137a26d41c18902888b07840cb89bf0efe25a44b58867070623fa0f0c1e1088a10244c94445937e1dfc20889bd088a26aa1c1c54d223904560cb89bf070e0e241c1895d1386458437389b1096a19c43338115132649142058903137a17043234115937e270c3738389070e065c4ae9161136219c408a866707120e1c0cb895d22c226c425a8383137e104441689bc822b199c4e18389070e065c4ae9161136219c425a89bf0dce0e0c3bf89b5091a13143f587f70f321ff42e48903022a2334490466786b60d843ab44cf8f3a40da262c6f1098912a648a834311a9065e0cb800b0ccd065e4df84a909fa065c18d8029056e223c26782a306a5199e254889f136a209ca5a8667137e26c42468789128a054c4904827891626fc33386e70ce60d743bf84a30f120e0c4da8945096620cc4c988390f2e1ffc2e4882712051e264df86670dce19cc1ae877f070a0e2465188a9070626d44d881551066264c41c87890f2e1ffc2e48903022a3fc4187832305f6231412191d490731fcc26248338efe4914206840b120621bc4de882f0b824362413c115060a3fc2254c4a90ccf065c4e14615994611a2254c16b06ba26fc1c28387071219cc37384a90916209c2488413082226c41c1886f137a47b42408409036606d43678993295a52cc22d84b90ffe4f1c4d544a9937e1b9c339819706361dfc27e80290706185415b89210d2a054c41c8945104a199c18582a312f5065e974835d137e065c4d884b50cee12a42088383137a1bbc416c5bf0c8f153480c44a9932610240cb4383937e0e141c488f4832f26fc3bf882d0df6065c4e986f10706030447785ab082a21dc0e784cd0fde20946d089bf13a61bc43bf838507124fb423486d7194617ec9e2894687071bc420589990706105443b43838efe490c3f587f720fe1e645278115289624120cbc82d063600a400f802509f216a42058415032e04544bd826f017e0d8c1a588a302d211a40ee87ce832f065c20a887b081626742d486fb137e1dfc1c18385070e0e240e684a907da122c4198d9d018211a49f68ca30dae252c323941c8953105404489bf06d620f20cbc40b0b5212a43bf89bf113e123c4c9831b032e4f6c490419783961dfc01284f9070a0e2408a819704de1b5c9f688a2895316a43bf84a910de0d2c835897a905b26f44d889b513b620b4437840d112e16fc4c9489793b626fc1c28389112e23d63218645295d225e33b84b506ba1dfc3fe90330fd6227ca148896905b19dc25a835d137e1dfc41787eb11ea190c41648f58efe20bc3f584b5137e0e141c489ab19462514322882d8ffa16fc2e0882d132523ce870897a860f154c183941891d70344917483d90f620f44bd86f324b9238e37f934891bb0ea472e48d99e463a7c13a8f5291a3073c96248cd86163fc2464cf231d3e09cc70c48b3860a2442457c5c923f922ae0a8820c915312dc25a89c4907b02ac054883c91471dfc3b980c0912f0d2c4bd489383660522445c39522d9221e140833b04dd212e37b85e8907b267492289068eff1dfc23189be8eff1dfc4d54833895a22a2416d24512051dfe22e8385071252da106c08f04191dbe3b78ea88ee7517c754476f9e5609cc70f476383721b8a279c0390a32327c99142018a320802152c2d509e60a923abc115120513ce3b787570add084e3d98d5e81831dcc10980c109e6410c1c18385047e0f8c71a44f3803e005c035883307060e140688e348183084c3b1801f09d613cc00b838501823b0c3bf823f105903063b1883d0752084c1c380c11fc63eec11f883281831d8c28c8033003e005c038884b045a01ac06080930e461e94976484b8ec6146401986dd0ea21e8c976483d8ec600cc10984fd0052007c00b8385070e3f7476b8fb500e220f404980c100d604ec1168315047e39f415a8fe1205a3e7241ec763070a)) (q (ReplayFast.packedGroup 6 0x23c44538245038e023c8d491752331007e0118195002a02944dc8711004e07cc44d801f11c11c4618d834f06ae008c00a80a5004e23d43b4876b050e45ac45a8207111e235a0cac9cd004e1c441a3833d0696065444188fb12e226944f28245039e46a4221c4430ed50656388833d068e273401180270506007405f81950ffe266c4788967125609148d487670f0a4ebc14e888f12911ffe1a5833d068e075c1b181f503e21ffc4ab888b12be3aec49e889d10c619144b6489d8ce2258c0ae87ce91170cf41a3834b0ffe255c3758027039e22ba431c0270b921bac0e784b306c21ff439290ba8fff1bac0e7802701521ffc48d8863132a117c06e486383ea07c475d894102a626823ffc6730dd612cc013836103ea07c42e487690ed61ffc8d4824510c623a475d889c90c713fc27684fb09ea228a3b4c1cf08871cac85d4195804e0d840fa81f110d621e442e886510be12e42e486eb0ce609148d4876b0ece1da43f987c70f0a1b0c8b693af23120a740ca8863099a3aec22147119372273443680270e2225f444589e513360d141a6896711e2091410491a907661d9c2528785244227424bec02712ea263c1a2834d12aa237c122820923520ecc3b384a50f0a48844bf4711804e07d40f88711105a073c375888b12ea24fc75d88af12f9222e4e98026905b009c0fa81f11306266c4a486ed1d76293c3c8c9c70f2e1f1c4454711804e0d84388898313361bb425c85c922ca293c3cb878f0f221f1c83f881d07e646a44ea8967068220b41c288f10cde274413b87fd240211cc45549d5a4c219144f04711804e274c0e7802712ea1c444aa8341070a237c4bf924922aa1fac3f8907f0e5246a413b91be8e230c6c34683510b5a1c4244ec8fb113a235a4e9d215139f1e5c395879a853f053c0e384b9004e02a41b081e7018e1d14392872720fe1e0c3df907b23520a1c92683f3233e05cc1258049053e124407c870f8e1e1edc95249cd882226e23abce010eae385a4e5c089286517fe01385c9097222340e3893906c20d641a9891704e20c6c1c286ed229224943cb878f0f2219c4248918d0f621f1c83f87fd103a1a54287914b22da46a429785ff03d927261648bbc938b002c43c49c38016260a4dfd12712cd017602e90948e8312443a049bd861607340cb49b5811e49724d9c95d032526c64cc8192935f02142c0826a817702ec01549ab86720714144910a8fb7054488987db256d11de0a881cb08ed114e22991f50c960ad207fc517059208d4653927903f90006000800701fd109606c8424865f0cbc1a948478a06211c2ac472d8e5a28e2014c539005114ee29d8a5c90870c2ca1a8842802f005ca2449a9802e51b22d0c0170b41269e00b91ee9347005c91e40cb802e032a4cfc01722291a0600b8680933b005c9164429802e10a22f6c0170bd9266600b91ba8207005c0814997802e29324c9c01722dd25ee00b93f88ba7005c2e94973802e373a4b7c017236d25ae00b925092d3005c8ec40b1802e02c24b2c0172315258600b90bc92bb005c8e64959802e44024a9c01721d5253e00b90609297005c83c4947802e402a4a1c0172011201600b900c8057005c0154503802e140a1c4c4e1100907be0f782a783e21f54153813b12850a9e0f887d50276394a0f7c1f10faa523c49b8689004e07d41538207071200d41188f3f03de3e321c4c1f51d5a3a7468e8eb0854f009c0fa81f103e63a247838efb1df23c2c01a860301ae37dc32d838910360914153493781ea1a240fa89370f8608c44a2d3d31d39250e72282311ccd24ee1a1834d11290e263018388926f07d40f8892f1d260b04786492f83ea07c41668e8a924f154c9a74923805a33c41198cd69243383c1188e2e8ec706dc3b1484b8b82212a183c645060d04962788124923b0734725491581562e2a47ed3a111f923e627f88f885b7117c16d46dd80721b72488c67d2771242e28a92ec8f0314643c049098a1a4082483c1cd2805241637c9466818301e40604903802e0a0c01390fa92030bec80048ffa7f64fa247ec57b209123e6326906c915f117c45748f784f64e1a3a4c60d25a107b60f6874891eb07cc2d48f308b2314442c848f3804e244c12288d282ab05548da48ef860a2ef2475c6f313c1239e4aa814f113123562e086f5237a427a466c8d50926233246ac8a5091a229a466c49113a1231633786710ce64d1a459d215149e21e2455c78f20fe1e5c1b080a9039a211416b81a691531bb4527914910b1228e32193c8913f00cc946489d91a623dc0a988da912f2244447c1f503e252323a1c0890e85009e48081f103e64cd4013487b9d1a3c4243bd0e9117d21c62a785e890cf0a7474e4443888621c2388c0a327fd009e4808711004e219c20b486f8b6e3cc2433c1f103e6429241ec6ed149d20e60558a4a90673c547e782311d9120b60fa81f3261d209e4d9889d091e26ba3c4c0ab09f91dfe0e68a1c8e2302f42ed871087eb209c47440279202496c0f981f1052206b40da86d10d9247ac27f8027004613ec1fa83cd0936121426b846721950fd6480925b0d9207cc0f88291035a1dfc8f584d708ba029c36b92050b721e244c883f51285209e47083f511ad1e26480925b03e247ac0f982910efe1b440da801d037613fc0138487086e26a436b93d68eff0f8c0f983e11e62) (ReplayFast.packedGroup 6 0x1cc40bb8eb11d3a3ab432d82c51d5204fc722417782a2042c18b81f502ee0b0c8e88f8c82ef3d0c79f865b059a3cec09f8e5882a3007c0fa815082e70b4c046414d9c02385c1618e26811b1a2400f814d09ea13b42ac802701521a2414181f5284e0bec09d87c3011a073489f836c82a30b547a182c91d39053601380a902a2081c49f894d039a05342e0804b23d23cd492f827711ad054601380a91182231c0e6814d0b82012c8f48f3524be09dc45a401f83ea07c400f414d86120bf445f410b83ea03e67aa8e9f05863cda056c1cf038e229a046c98b0a9a261a026c0ad13b901260e780c6808f12443ed401f9df63a241618f0a803b007400f84c3008d0076013801f0b820124054804d011a00744c189e51676497c2c2858d01124ffc478401d811a013401380490152007c00e85c1001622644588b3b24be16142c6808927fe2222046c04d003a007c01380ad011a269444d8347067a23848938956815b009c4f288a7068e0cf44df88f0811b013400f8049003a002c01380a90b8222c4046833b112a223405687bf101a28e445640ad83ea07c489788a11d7622440a988ac811b177c276802309f607cc00a80a510de2222026c027009202a400f801d0506177ca06804d06c60d2c1a4833f0dfe229c44d8889112a12ec0aa8245114a082484f867d093a0ecc3b586e31bba12043e38449225e2282026c027009202a400f801d0b8207cc026889b12ea0d3459d925f0a962382026c049003e00740268a3d11310136346801f147a25f2024c01d138a216200ec86d003a0124026816b06ad007600f8049009a023405680270152170400e84f5074203e447884a71bba1174447919707e903e60e380270b82023c8bb91990e56205c51c896c815b009c46f917712a9023601380a90dee26d451e88e0809b01341a4801f12f2012e01380a90b82012a026c01f009201344c881c7011a27948b388cf08ea27b2046c4b9038e009c2e0836103ea07c4374808d015a053c339916710aa24ac14f808927fe161493192370ac6205c31e929f02160b5c17c894881ef39ac72c82c31c8902b68b38966811b177c461873103dd0136024927480972cec3a1925e8093007c024804b009a0cec1a1898f147a2692026c01f0092012c02688e111f60cfc51e88de809b007c024804b038e009c054808f2332497c393907b1382008c0b58015014a07d40f9833f171e052c3ab8916809705ac013802303e600544418343067e029442e88690996458a024c01f070a009c2e08049009602a485f88e480971ba4013887510ba19c4248858d101e4172024c01f0dd20e1418d80270b820d84138833b07060124435887510d212e405681510ce212448c68ad70f8216243cb878f0f621f1c83f87fd222645b48d4852f009501260248978809718140f64049804e1ba44e78a4e803f27340ca801f0092012c0268967114e0e1419d8343038e27444c189e5125619c441688cd231e16143ff404d84e2009c05481cf01f205cc07b83490676244c4ab89710b92124c85a92af0fd61fb483f87bf20f60fcc0a6920f050e022c0468851004e079c02687150ec242cc8d440f7839e12cc01380a906c2214c4ba89550b920e141a1897f131e17fc0a8848f216a1bac46280f722a905ce8c08493091e256c1c2834313b103e644a893b070a0cec4588899119a4602025c027009202a400f8195139a03e40bb81cf0096226489f92148097073c013804b02e6023c8cc87290fe21e5485a9215131e255433f93468097123c025918111bd05de01388f112ce229c0478385038e46644e8872702a241ec413817681f3012400f8195139a009c07c88f112ce229c0478385067e071c8cc89d113ca1c9c0a888cd049741ec5d740f98046065400a80a50092007c0f981cf01f2222444a8385067e229445884cb22a903e60e7802701f205cc04791990e521fc485a895b070a0cfc4ec417391b60e1447640f9839e12cc01380a906c20544247804b11b62384426833f0b9223ec46990b50dd6455433880f7a55e43d43f584771d0e159c3fe862501ed012e0e78027011e15248cc4049803e06544e6802706c22164435884910f221940e584b9015a17241c2887502a2123c024885d00960cfc441885f216a1bac8aa8671255e43d43f584771d0e163c2c387fd01ef187c49783b701f203dc29782d8809746044344049870a21d4247815106760d0c434888310be1be46f190f505963a1a00fc86d003e09c40ca89b9004e0d840f380a90ed212cc0e78049069216b49ff8089018e1c94393872920fe1efc83d87f10b56053c38890b51b6e1c640b989a510ae03e407b83f322da46a4025824b0e1d16ae1b5802711361d9c5c08896809306549858769039e12cc01380a9003e0c6c0ca89b906c2079c2d5866711ce22644298975122e4ffc04480c70e8a52c43928727049641fc3df907b050e0fcc0b98db7009203e407b870e8ccf009c37c866722c91da600f8195137227344cd88a70ed2260c3c289e50b5624ac3c888eb11651e460f881f5004e071c3ff89491d761e423ffc02701520bf41b687970e56199c0634785939a26e400f899b032a229c3b48983029e009c2e484b9115220b4376878f115649823b4c8550692279449589cb053d1d9e44c916b11091c460f38939109e466a00fc86d032a2734013801f1336))) (q (q (ReplayFast.packedGroup 6 0x99e28b82c30401065625e84bf032a4b740f68cb8849f0efc004824e848f145c161946284034e7c8bd820083f30b1428241e98a9a154453a41b98a164c520cccd95206d0036877800d048e350a0a8cd4f0462334a089cc7f0401003600684bb097a0e5a087c51d252618da039c6f50bcd00360068d39091606e40d8815107aa064a006c29f091606e40d881510326026c04f8089097a130400681130332043c60e8a5105ae02ac34686eb257e49741ef83e51802337467b88f7006e14441c6807319990666089800d091606e40d8815103261b4c36584bd0332099c5db848d25e62efa0ccc113001a0ecc24581b9036205440c9809b011233e41b082d70d1e0f9467b4113801a0a7c25d84bd1772310c236810f04ce07b2087c00d07664b841b0400d891606e40d881510326026c04484bb097a003408782d71885043e006829f091606e40d881510326026c04484bb097e13042388473021e044c0f4834b177e29640cc8c4083d312fc5ff8ba514760b3416381cf21ce301a089c6f902262eb43418a2a82270b1c1608ff10f2e1e3c395878320d2044c8df8a59068a28da089cc25068a2f9a087ca531772313c16382c1068a0d2c5f48c030642073490c836c801b0a7c01a81e906fe122c0dc81b102a2064c04d809f012e00340b584bb097e12c425e84c105b2294c5dc8c1f188630ec16381f708da0edc2398af70622300c0fc8113021e344c07d4311897e12ec61d84bd18860cf45f491e517b20c4447c90d11af90b66346829f091606e40d881510326026c25e848d25d62edc5288199859a0b1c0e790e703310b5e25e84c1183a294462480ab0696300437c925c853f054464e4199897612f40cc4247897612fc232819d88c630ea0cccc4d188e123462a4151831a0674006818d04e2091c0cc8151053e17d42db429f848e06642778d8e8333122c798930924e60fb20a8c34b001a066496f818d097a13042c285a9053e3074600815118890a7e69e8cd318f611b413989ad1a71091e245851b0a3e0fb49848f308333066409e8d4284770b246ad419989762ee425d819918060cf45f484bf097630ec25e8c430d9606c483b82fb23ca0c4c5ec419d89160b5a0ccc4bb097a310c96f819d189e19c425f8c3b0982307c25886ed0332312c69e846f088207e420a8a5283f30d6c055883d039a091a0ccc35b096216fc0cc419d897e12ec61d84bd1886130460f92df031a03d4006848b0da61b2c258834506962ee45f48c0306ba19dc0ce86b10b52312c14285bf0dee2e0c2f18bd903f2066669e846d087a10fc3fe86c30f1e1f1456b819907ed07e625d86d9267a2bdc0fb830905b106763558382801b12ec25f84bd001a310c5a88c39068e0d345db8c011892311c0e884610c86210a006c48b097606c40dc800d03f208ec5ac80a306820d1c0c98bef177e30240ce830b18a9067660484bf18822efc37c867703a206745ef81bf0db23fc43c7878320d20a6c17a82f9053e118462a423b897600340fc848b036206e4260834d06962d1c59c86f90476064c044809b0d06285211dc34d06962ce425f8b4f164212ec00681f90df20d1459a867703a2067459681bf0db203d411d82f505364874834423b897e2d3c59082fb1fe21e4c3c788250f0641a45ab84611b260b0c16c41f996a60d34627400d82d6122c25d84bf036206e42468b531876028c1a0834703262fa45dc8c0301ea0e148f28bd907ea0fcc25f84c121b6081496f80f509762ee420e8db318de11b40068daf04764c241e783d315ee0ed468b8d8d1b7a07e498c441d897e12ec61d84c1072a307a1fac1bf09761b6417c829b20d21e1c3bb870118990a7e16f813f19d618d414f43f3897e12ec61d84c1183e06fc36c82f7040a0e546654385898212ec60f81bf0db20bec17e830917b22bdc17a82f7267a0a6c1028b8320d243fc143419d8c920bf414e819d06e10e0e1c183852612165c67b827719990e16655827906c10e0e6488c6d191209d42368c7486c333942368ce6853f0a7c6f742d999d6107464a4267897e12f496f92fd131a099a16bc1b10372064c63d80f500190a9e00c806a853f0b0c6b441ed9bbe0b3467341958242332464a82c3194105462df81d128ed04866bb8d71058233e2056cb090c462c1a026cd831245012e31c8f46804716742d38502803f02040a0947e803b114c0908454802b007c42f804d003e007401181f3002a012c4698939015a245c19f834b11e62234052808f1c2502b605686f3177902b646980270152293c3c78783015a26d444640ad91a6009c1a289132442460c492404b803e013449c819512660d240258916809b007c00e840b0812217c34681ed039e07340e380ad009a05420f6c01f03da24ca104c08f241907b600f892b004e170400f81e78e362ef200fc01f032b102c00e4177839e1bc423284cd0fe21ca4802417383ea07c418a90e882a3073c4e1410b8cfa4dfa046c1f503e221da00fc08d003e21f443f868903ea39ec09d940e811b007c27684f5149207c4323885a803f07d40f8801f011a2544874831511961cc449b82a6811b042c01381f503e2023487482fb062a1cc40f788c1118e07341b685c10f2a204c51c408d811a042e00f8027111e25342e0810b1292073c38d410ba2ce2d0200fc1730d12009c0fa801f040e054408583171196) (ReplayFast.packedGroup 6 0x2ef247bc51328d1108e79e8f8908463de247ac1dd24ad23ce435916891e310fc87945958376165414b48ed81024d52475c00b06b123a624d930691cf0c9415984f71ba5239643582f891c341641ac48df810209b246dc43f20e9235e876924a8cd71bbc33548d38a2a14649d28ef6897b147434d84bc919f1474466c4730c65232e29c846e918f146c2d894890d4a1a7425e47f98a6e316a3b8c5831339108e3fc8771084522fe36788be90ab215426548ab8df622ac0f648c5889203ca460c6fb25dd229e2bf88a6917f160c435468b8a521a2a459c6fb0bf522c62d7859f10d522b62399206915714ec1d1864b12b122a682091d2914f0cb413448a588ee432a451ce390cba38f2450c021017d2276239863709ca195244dc05b044507560ea819290eb1a7c43a4899a55a06b49d984ef08dd225e43581ec912b0da4149901d00ae22222f6c0190bd9224627890ca911f00ec22f488d86ba1f52445c3e11bb922261da8228910b0b9c0f6401da0ca00722f6c00f0bd9193e8d7864f0a051ec63d88c1091071f0c2b983ad0dc3393c3708b5d1dd521fe27b826c90fb21f476683ab1da121f61d683a71db121e686183ec90ef0fd486548758d4e07b2437ce2b0cb638ba436c53b074121ae328864d0a05009e141802706d2097c195894303891a0634088698852121a2bec57d03d9219631a8637067e139c6e948639d7a3b1c1d48ebe90bf3b9c76783a91dad2176a1b829290b7152c0794859a83628aa42bc32b069d215619581c490a71a7435281ec90a3102c1d0484f80fa02fa080d2f7020104b609681390389213603b80a48b8b15042e24849840a00b420e82eb0a52140a2f6c01b0bd9211e02a8deb21f1210e163927c905b1a84239482790624c8a40bc141025e12c2407d217003f01f400f480d828204bc0e247ff88160e723fdc143026207123edc99903891f66072802a8ec31d844a247c592961ac23e0c2c705963ac23dfc94320951ec61808bd08f234d4c58d88ef16391e1e5088a0d060a287a3c2d1f316b51dee34084808ed7045c079476986560a023b3c6d5090d1d8616693f68eaf513c7b547458a2e00d496d4743a4623d4a398c80508a916ae2bb85aa8e031c045de472f8ace40f2392c08300fe1102298c7030d6907ae7b28f030a6207aa38fcea31e4e09cc70e4719883a0ad238ad0670a6a157a23fc47f0e2315f41e646c38d86282a387d48106e102560388171005e025438f80fc8dc719f40b444e3882215821c1cea91cc60b0479d424f81b205c401783830e5e04020f5cf831eee3dbc7818f7f1f0a07ac127437f85020d4c19686e2849f143c2b3837f08da18043fd84e30f6e1ea4127470188ca118c5e046e383da1ac41b283528dc3393c16682c11f451b667018ec502e239221e4c3c9090509de74d8e0904ee3bba369c1630d97057c01546c3964a0c1c58d468986ce046c0e240af816e02bc20b468783aa0fda341c6f1039e51ba336c36903a61f3c03389988ccf076c05981c48c9326743364125873a04949834647864a426a31ec6fd093a135a312c6fd094e135a30fc1df023a50aa02dc05b00ae0712308c02f02e240d2302c331038917fe22981790389179e04081c48bc702ac2df91b28b5709f49d645979f163d841d493e71ed502c632981270e12511c01580b102c607122c7c6310b0e182430585f10bf207b22c3c77b0c6107f628981fc8ae30bfc55e8bbd060a2b02006c00d13550176006805c8a77003429d401f801a007a2b1c00d1365156e00688468a9700346194549801a46e2297c00d1d0514a6006857088f7003423d4505801a4dc227dc00d294d05160068144899700349c844c3801a1f6218fc00d063d13060068bfc897f003484544bd801a288225dc00d132d12c600693f488ef00343084473801a2eca238c00d155511be0068e3688bf00348924453801a4bea220c00d207110fe00692ca887b003482d441d801a46b21fbc00d24490fd6006922887e700344ae4051801a01421dbc00d21190ed600690ce86bb003482f42d9801a1a1a16bc00d20750b3e006902481c3003407041ed801a1b8a0e2c00d038906c60e981ab02910546006861126810486006805d0741003600684bb097e11a46a1400d82a20e9c0068d4f075a0542006c151001a352426093390362320c1f08dbd06f6130499c81210f4a1d4c8288ce08387014c11e915282a30544696419589e206520dfc45f187d06c600683e31a910656274855a824306c4090813f19a606541668c9c832b06fc6ad4151801a0f6c6a44121836204ec64e8195037e13040f681c302424ce40a8843d1b7e0b346704151897e12ec61d8465187d04860e1812102a20b5c6a74151897613041678069082d04860908151038706fc6f782cd19d5054625d84bf15fd04860df812103621b840e1822d02a233f40298cfe85af0eb416c423b8a420b5a0cac41925c24b7c0ca41b19a4e06c411d835c870b03941cb41b1a1de06c20dfc635001a1ab46a441b185f606fc0d8838502910d761ae8cf9059632521aec2c70592332211dc35d001a352411d8cd501ca063c1cbc03d02110e1600685291a910e0e3d387c91a0d0d8613a92b486bb0afc15d8cf884031464163820086b7146415d820086234c341e642d9990e12fc26092d91b190b5e2bb86ab04fa16da14fc0311815)) (q (ReplayFast.packedGroup 6 0x2e6266ec4691e9933565de8ba5060a2e5a260c11d0981302e12990a4824310040904be1981644d2597cb3f16c60c1459747b18f620bf41858be099a710442344ccd90d6419a665d35f09b5179e03e85e683fb136c82b81fc9993004c9a14acfa766215245ec09f012e250a45cc10320b111ee224847a87932b3c55f8acb117222f41e48a6a8b23164441f4cb99406468c5044937a52e24dc6e94a159422468c50d482d8ad2489a34cc82d0d3214ec50a4caf8cfe0d3a655caa5287a2ab22c8d0450b2131762488c5c994f11dc2184ca19d660afc76a4c9f9f223af41618fb2934f17444d34715a1da1c5264ecb0715d60c2c5654c959f7a196c7e0430386063a625b3c55116cd32462fa856099130ed44c5439d9bd60e72643ca4f15f5320e55691a31549009e013835698ff0e8c52d932698f714dc2034c75958e2ef42308aca932325d44c88b1c98df0afc5de43c98b8e0f221ced37b073a45fc29f82f68533176c14c4851882a4c044284299817a0a62317c33102d118a631784dd0c511d062c686e90e8121be4378e3298db0b247544c5b8c1e4dba623c58d0bc931062e0912a987f0afc74e4c3b90fa0ada5e2d39718c5297627b8a5c8a8b3f546eb8ee68443174420a80150b3a008c43582210a89011e53f8bc5174e011c5e44c3985c20c9c0e24c338dea1ba4627418b831606040e24c1181ee1f5a605c69b087d30065f38ac497ff06240bf81c496632f9c4e9ca4f177922fe36b88be90fb03a44e9485f90fa217a2b9c5730dc129265248b3096772ceca084bfd8a4214a434c85b696bb2d741404bef9582468c5654b8f852a4cd22b8ce5f171e3db2076c0ed01d215c41594be9859a3aa25f3c7c11d3e396c1668f5497bf44dc7c34bd99cb63d541628f3697a30c947984bc38592375a5e0c5b505020d0c9594bb39d3e396c1608f368afb4f6423945798af215f2156c2ad05f12b4e1388ad2975f2ee406d8ba48f831f0472282c91cd52e3e1668ea28ec31d847564b8b84623c2a5aec25306a502c605881f51d752d664ee82b696830b3494347619cce0b347c640f78ec203da59dcb3b1f620e9c7dc4b3b87560eb47d54af180722bc2524c55314923052598ca4915d9225e1b3889685730cc496382b896134464861901a949b00e45264b018ca2455a4a4c03312912bc601880351bf92b7602a932c95ab52147574ad3935e3cc2568c52307212aae48b885294e73c147c382311d55297627485b6947328e47af4a519fd23f4c1d48fde83d307a454d855314e5293e480943f1ea2196c7aa4a4d80663802524c5510a9a2bba51cceff04623a8214ad26700a649940598294849f3d2c70c8f491e9e093c72d4a379cce3ab41608f3e824b13c40924a2182364f8a00bc6b3002d12ee0e984ba91cf09ec4734899851222621b0c51306c1269e92d89a69347139c4d14a1d8dee448a4e8c0332635253e359894e931f274469146178c2e263a1e4c1cb216105960b283c88ccf0da433340238046105400a46b38d66005250ac5a50b36105400a8502876b08141da4a138dc246924f7c6ef224118863778620886703bc21947098ca61c223f4c1d10fd109ce7228e5704e637ea4f6c2071f5127ae8208221279527a67508f6104f2386a4f3ce451cd209e46fd49e59cba3a841608f3893c73d8c75082cd1cb91d7e7c18f5b1e561d7c70f42a780220a9a4cbc60f132d278660986eb1831251e17a86b9128d235e46b855e93bf0a0413789dd864a0a0230cc6192732426a4c9c6b9132503fe7f28fe91fd63b9430080fe93b73ebc4d0c9a11f6d27661a1826e93ab097414049d381da07124e8c02d045e333a0cec19d1899273e0108163195d273617f89c52346272e5778ad115b22bc40a98ac0938f0724a0e94050c862b4a4e2cad516122b2c583815315b910b6158842d0565270e6da86e093831b9c3118664937f0eb479f49b3900a115a4d6c08104dd06fe23281be93571e2c14049a587ea14124d0c3a91f91034e06980cd0389193e32781ec8ec303d43b0499ba73a0ac24cbc60d01e526562e894408ae739fc1d3857293230c344ba8b42931f0ca4159498da3ea0c624c5c05b044d261e72282311ca5260e7ad8dd71d511a2e0ae868a8d0f0d64343835092ff081c58d497d965e081c58c497988e6472218fc68910d60c7a4bac309061e2ef24b8d1a316c51a2e0db876302b61a2a3b8c6cf0ee102c61b380b092db0fd421b496782be25ba3c2c45d0f090c0ea358b4306062cc24abc36512ad258e997949492bf194c234495d840a08941dac02d0769256e5ab846516a5256659291a31639255e36987fa92ab10a42414767836e1d9a4a8d23b14dd230e536947483df07bc461494d8bd610da4a5c0391c05252601b8df8928b08bc78f49219242380a217c42f204d25062e88e3a89e73d147a48f4f1e6e3d2c2798e9e927f389c49eceb104e63cca49dce0d1c0115c61b281c485ff0bfc2b849399c363a841398f2481c3250c01580e1029124de2bf81ec85b72b1c55e8ab315960b6c561493398ee354413c8cce866f0d9c0938653038a0cdc0f6492fa7d63aea302c367024e181482045718ae22ef41879416925751447b049258a6a1952491ce231c360ea470e491b9d5a3a8c1d48ea0922f09c494a891691bb399c46e8e5e922f343c9118c76922700dc72248fba936) (q (ReplayFast.packedGroup 6 0x3c6c16a8fa4978316d45e083ec9b8b0d2431a43bf80e20efa45ac1f1116936fea398c70916b1f5445a496d83b625cc4b641cb80d210542b081ca852b2bdca1e8ae48397104c0a3806903960a541b192671b7d0a5620682949b7f10545708bfd06063d4214ac069039611a409881471b7e034c06682949b7f1f5455441cb881a0344098891701a611a4066814700d210540e5829583e237ac0b18973052a36f68e790408397051c3ea81ca86f30f748098f3109ce23b20e5caf715e62bec5378af903960de2657cf311551234e4698fda913b22740f64c75995e1ac25fed37b08d128662728a18966f0c1459b4bf596a650f459c4b6196c215345b149278c8a249a198c081066221fc61d4be385fa0c2c5f14b6791de2e6a586c56113a5271e57f89c695c32b8499544c989923f4473a82c51f2d2b865578b66938b48e47a944c983d213242a8855318ce2fd439d8c6289932714586873b09922b82188c0ef062111f636786c517f90c46041847d062122ee0f887d517ce22ea317c3670d1221f431749c785fe271a4b3c9671e252bbe330937c95d714246de4ae791ee3abc2838eac94e331d45f7462f810218ba342d253218609b4342848094db153434849c7938e29b48d18ae715de292498b49c7960e29c45758b050a9a271a6dec65b0c4d0ae60e2887d057136de3eb866695632ac455684651955199e7f38fed1d022104773429580d20a52254cea91e7612a47314295a4ca434c14a866709de237a4b3ceed045e3c6a0b1c16312cd36ce1b283dd0ed2034a6d7c1bb01e602ea6d5c917099525f64be8aac947f28fc520848d148d14362628ea10a1a3d7a6d2d44d1d5900768fa801c9b4308548f54d9d974a378c5dc4d078b3e193a38cc65b1a0d10be00a802b085e0292197c32f0e3136667cf8f3899ab3dd47c4846d1ef914a62948cd484933d8c72e8f3904923a826cac2bb1e71364e7d982c31f2130a625984b7097230a24d1c9a31999272e4e582ff01b627126c6c3dd1a5b16b405849a3909223ca499c289109d10be4cc80f28573020415c416182c210ba111c0570445245e48b8932913306d444c457b8d66268a146c57b051911fe041847e8fb307d43ec49b9802a10544dc437f81a20dfa44ec6c71139219613d8864801b0d940064549804215223b8c6d70ee112f635184bc901f4a54407484983ea21222ffc0410bfd163e28e858e93d727ac9bd4cfd99fa2ee262ec8f9043a26a254bcc5d15322a742468a9697db2e1c5f68c55224e3142630cb1523462c6200bd48914ba005a3a0c741176d317662e8493091e31824c9cd2d1e150a3614693b2843f482c10f86d7132506fe36381be93eb073c4fa4c95992a3eea6c1cfcd1f86196c7e44d7d90fa0ac2222c053088935de0ef887c9a2f400c80d8d169a9f4dbc0c94d2d9ca60b3474442238512088a683cead05863cfa115c96904551cc6073873081634d8c0584cc79a5a0c62660ccc109e2331a058c0b10c712fa60c2894d82f601423c0cd070f023b542848ed08f5b0b8c19481ec8163051c05845459d5620047ae432f86ca0ac2058cadd0b6a18d419793bb00d204ec06880cd00ca050402a827107a6103499987ad09e2151405880f70d9502c684482b3285a02c21c0c9e507060eb451b433997d2398a197c5b5065e04bc0a083e107a61024445800b09ae4ccc96c86c70d8a13c422b833901e20e0219cc27d06a64e6419c46cb8fae51622a2c36504b21b2c3e74381929a0ada197c5b504e2105c2d985a3080204ec09781410c6a0cbc6bb81c507024cbc6a7854506264fbc07b438184fa3472197c5b5027616cc1f08141025e105c20083e50b46005402a823900ce0c5c14b89b10e0e0d4c1b28a83038a0cbc1c04a838d8e2a0c8e54d779a5234fc1d68d4c9ae30dd43834d699a3a37926adce451bae39726a7c015082e1c1c200831f863e0c6219ac6450669347688c8d1c94b7296c05c80bd073d0abe4a782af0521347668e8deb09ca4e324cec99d23e5319602c80be8b0f146c2c3499b9b52152c147899a8523240c1484c5d98ba31926a4c1cb0999228684b8453114204226a1c3d3203534f616f8da88afb15f431b4d39a3a640c46f24d2d90d6061a693cba523462ee268ed1191bd6253ca458290855b22dc1564a9381ee1c023b1c903203919ae85b86db15250ab64a7829103760ab448143358a9a179499b866a85c30b8417183350ec6071268bd32f0446510402b84069a27153433145dd8bba07b205dc0b701750e06294947903d9061e1c0831882fb061c0be81c48bbb0ed42ee4335838a0cd461d4d078f02145c2868fd899ff0ac42a582b310fa100c9ec4b0f95e628f45024b0d961e2c3267ecbbf091a2eda67ccbb914fa124c2da8bbe93ef27dca01495192a22bda67bd03106312a4e08e84570d8e2a0a012c3d300492a0e36786d70c9d27de89685e4837f1b3c36b86db0c9d03b607682b4833b06fc0ce45458fae23ec2a242998532400c80d476595262a445418a7913ee1d945374cd58a76140a4c8c99129511b8e11283b50cfe081401682250446226c1da801900361b8a5eeca8f011e294a5e7cbcf19aa0c2c17e8bdc97af2f5c60c4bcf99aa2f3c1808c0699e323d417f4ceb8032106a673d25520cd339632f86611c8108260e78208878f0f1c8bc850299c31ec45de8ba7060a) (ReplayFast.packedGroup 6 0x5963a081650d0a44623a0c0bd0e820c4c0ee80ec8e831d040ee88d48e8322d407b8bbf177628ac3a08a7c91ab02f41b48313062e04ac14c88ed03891d96026866d03ae0f942d3851b11aa237c189831707c21d946df8bde91ab04ec336c1d7009a0f942d385210a3616bc1f083d311aa19b24a4c03d029119b62c28a4f0cd9237e2d781d706b123562d781d706ee0d62336cbbd06ae17ac54b866d11aa29dc4fd8a9b153a42bc54c48d591aa298c534932914bd23560e3808f16be2d8c8aa8b688cdb38b471f82c91c1119867898e8f12cd13b676586610cbe3bd20ebc04d0a46148428d84e909ce13b41f283e111c619b41b181d7067a377461d88d511be04ec45a876f01ee23ea336c4ed07ca0f8433688e3836a06b446ac13b032519b627685af025e19b245dc00b082d13b6290851b09da293c5ab466d89f60d42276c5210a36169c336834b067a13b45278bec89db19b41f283e109da06c40eb8363129a22ea466c1cf200919b62d7866c848b091446a466d8b4e148428d84ed09ca16141e98a4f14ae31546038c51107a0734a3b87950efe16e42e0881318462e1c623901b017a17b46df866d254d22ee09484ba916b220c59042e185c203b2455c51d03da040c466489da0ca494c8ff4885a3d62f5241acf4f1cb638647a28f37106a3d5230ec61d0a1e414a16ec2dd10ff08148f5410194da241a06bc60301ae040243bc6350d362272425c84b0dea2c2a425cb050dde2c1a423c2b10566008443f46b9962225fc54f42f38d720bcc307850290332bc44a446d5a876212a343cfad10023b0a333cf4510023a7a327cf6310023ac22bed0810af913fe2f88978818b403c06244f580320044035c04d00d5132602680a4895707b4171854a81d7432c86680eb029112a6208819c889700c47fc44338bb609f421993e1242e0d140088021021209f42f084330d3a1a9425486ab0486161422585db0b56103420480f716de2eec51588d51771112e13e85e1086607cc0668853089615dc0f99217276600645418406895315dc0f985cf0c9e112c90b93b3003222ac203444b94b6406a219c40b01210e9616293308703004c00d806a859f3c0c2548f8083df016c2e241db9b7e514a0ead1eb0bb622120b3c55118cd058e5aa854d16ad034e35f9380819b1a9434e8d06813b229c47e81ec813725c45a1408d889621da034c50f0a0e3e32030c10b0e221ac2026c415011a018404d8069019a04ec09e809d1a7e013431a9247293d0336034806106ca0d9c04d91f706c6105409d813d0ac20bfc6bf8d5d1b122ef41618cd6813701840de81db013601a495d81488137023404d808d00c206dc0ea814700d211740de81c106c60334343898f122e12ac65540cd811a0d340a38069011a002c030845d06ca0d9c1b1898f139902ce0bd82ce80c310540b1806080cb0b240894061811a026c04680cd00c205ec220406180c2076c0468065019a034c0348415016607bc4b589b10ff6429c0b341ef83e613fc45a88bb21523cc2059c1db011a034c0348415068e07bc0a4811b016507be04680cd00d207bc3fd40d3825e01a404680d303df07bc4b540db96b62ce406d8b5286f3527c7a642f185e22c048b441e38a264514697408d882a02340b1c0690ac1027650c9074811b023404e8d3f00d2058c0268413293d058e03492bb013b10540348561019a019404e808d03b6058c08e81e282c70334032809d011a076c0b1811b03c7114c0a44163819a01940ed8453013a02340ed814900d210540b3863511c6058a0b3cbe71619058e20a8a190c6a429c9c586a303c61f544e3409d813a49b404e8069011a076c20a806501a2033409d812f07220714206841309d213b4292905512da058c1c083791876059a1c0c08d013a10341c8905509da04bc06684e912da076c0e2852508260f7409d80d100d210541388281010225bc43e8167a96e059c6da870082cf1b846db409d80d210542b0812f01a60334068809d00d202340b38313025e04ec03081db082a4fbc1d28f570702400c87c87d710aa36921d2c3811641059e034809d025e059c069437f875a27920b3c061011a0d3c0b1816702be3d5c27a84ff086e33dc1d141e1a32e10cca5b41cb9d76492c1d2409d80d210542b08415016203449ff80cd03b604bc0e2813b04e201a40468281010225bc43e83f5013a37146df87c30cce104c47d409d882a02c406893ff019a076c09781c5050202044b783f500d2023467b93bb1ead02360a3840d082611a408e81db011a0d9c5fe839d2082328c0f88dbd01e240ac4b7408d839601a40a3840d082611a404e808d082a158493287d4816715846df82ff1ea1027608e81db06d202cc3598973108e36f45c7825512de0fd422d86c70d9e1b5c1ae942c811b104c234811d028e01a4066809d05a60d9c4b1808d12e636f204ec0cd027a104c234811d039602740a3806903c20f849ff837f06c60d244b984ae86ff01940308069019a072c04e8147082611a408e813d03c20f849ff89570916103420a845d1396158435682ff085a2fbc6df87c283c3499420984150ac207841b1834901a618d419d93ef12a22af426488191d0a0af47d341e18826103404e845d06fe2f0417f81e086ff105493883dd1b660e4414084e7210226b406986db0d9a1b54358837e957b15843eb8abd1f92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6be0318067005503660d7820b011232640de8d2906ca0d8c94c8d451a76355c06c8515206e1e844058369164e49dca2d4369859a333a0decd291a42333c48b93c0835f34a40de81af06d2099c63b8033199e245c36f85191ff21d44390878d1aa21784687871d113e071c6a68369035e06f43c68d510bc2343c1338c771a52333c28c86df0066245c7fc87510e42227c0b585f5049a34841b28363069e1b9c05886668f1b34a466786df04ce31dc48b851900663fe43a887a306f51cd60268a328e07099c10546e7805a0b5415d836706d20d8c5b58b950daa2e6a0a8c1b502ba054236dc44725911a6615f926e8d0706fc4d945ff8bf217c446745c787da102c983406180c20fb22e1d49305f1152637788708a6300fc4b8447b8036004c035444b8ea200d416687348793099c2ff428d8a26112a0e0c1c1051906de0da81b683df1b6c0f741e188ce078216bc26705ad027637e809c8763045c46a405780ae24ca1bec1d1009a27d21afc47b114908862d3822086af2aac79842db86d215220d3d2b91335069637d8698822301344fe409d8cfa5082045d4a503ba0b6c01f836322d610541ab808b08be4fbc9e68add11ea04bc09d8531022226542e792550e06441493881a7082206940ce809d14250b6e1ab808b279a2b742988f56834f0d8c20a84b100762cf41f181c51bba4fbc9b283490c6a067407b947d05b5069619d89aa82230d5c04593cd0b9e173492a935b11e90436949910c8117104442c8347067609c454b88e3177a45ac2ef808b159611941e4408b882a52948b588f505f6238c5de8859068e102c492833b04e22a5c2a385df06fa2f244968b9912522ec453f8ba10dce19cc47d814f038e02ac25c864506be4cec41588230f1a1cac0d3907f0f061ff41d880c3022204345c083230b8600cc04581a486fb1a0c183846527120df45ce8b9314f624342e3492593e628944ff8927145d21668b58363082a25ac2f888f506ae2a5c8b59293221a2a7461a88e3177a1c0ca5281dd06c610547988ffd11da273c196833d03da24943e780a708222efc42c8bb9041229f25f0c7a521221d4c74e8f41259e385a54ec8e3177a529458d8415141645ac54e8a9e952f238c5de916b294a10541a48a97153e282c58d8a9d860e10445924a9791ea0d241ab916b03ba30d419f8363082a17c44e7896b1e61273e134826d0b2a179a471c9cf11c5081e103829d1df5238e471916b0e060d8c5f088e30e060cfca5283630be2152c07b48e391c6273e09d88f491c70d8c38185f122d6529447a81dd082a238c2a58617065e0b8420e8325139e006c44a840b017d238e1b187030be2233c07b46b9808a40421abc5f519ae17bc47a916b0e0652940ee8363082a16a44568531027604bc1c0832f01ee2ef4677896b06ae10441f083d30bd623ec54b435786ae2a7435c911b07c2238a35cd2650aa6369435c8f0699df16a419d834719dd335e67b85ef06c61c0c2d488ad11ea45aca52841512ae335a67bd16b158933be2d6835699af04ec07b45b1a52a464c33f843f0b6132ae7fb8503043a0ad22f0c57704fa1784567445788ae115429f83a09363074c4d84c7ba4d2012262ac469029127664ec8280989f002407d472f87f24cca225c0711a5e1cbc2b38279089612440f14bed850634e25efc03f00d52f562f6806a97830aec7a1471f927236941d4871e975709041da9426971f1dbc6d2865b127d2da6a178eec931f0b3408948df9eba044c7554849a08221249bd47158a361c523b3c53318f61562366c6f722c914b62ea88de84cf02241ef852d1a521b3436f8ccf1aae099c69046df8276263a366c6cd0ece1b7c69147678d9a0d9c1b182fe8dbf0d9c7fd802d040a1b6c1b181868d9b04ec016820504820f8c0d786cd027a135c69f804d07aa1d9c36f926b082e4ce4a5b84a88dbf04f436f81c10db61d9c203926b216e4d32182cbbd173a0c145d54b638a062d7e10e8ccc8e8f00cc3a34b5b809e1102593c0371bd92c3628d94890ab12c2e58f8a0b16362c9c9df8b22851b01f41464b07809a005445e4b01a09e2bc6038928e87e7013400a83f2957b013403e8b3c91a32e246278c5311a229620dbc1b3036e215254ec5770bce09b2316c5150c590b8620e82e0953710a421b462b8c0218aa54cc6f3061e4dda06ec6f108ca037254bccfd1efd23c60d681bb029117ce2f988f09507149402149fb94320e820ccc2cb033127363558a16939701349c249c7845e34ca4bfc23d12e7014c3ee497180a601aa4b7c04d020a33224b6c1710895020e04187fa824306240908bfe92d700ec9b282a7019e117a4b3c03b26ca33bc03a844092c7426c75d442da136328c216495787020cba4a8c63720c618344d9494da132241a46fc67b22e12356082931c916b1bcc332478993222c7c5de8a0b0f122c7242dc4ef09ce471c3e2479f9ba61e7a2eec205005a1a6c8e385dc9033329c42d479f91da064a3b2c81907191d0607b91190d0b2c845158b6f176e2eec0aa8b9e811b02340e2466d88124c1a291c79f071911461ce8ca2889700c494e844a851b316414681ec85334a348d892b483af1c0c88241658eca0f4c02685a70a4619b446f888b082e406c05e85af07c20da40eb85210a3613a427384e502ca114414c939903ba071214cc3170bb60c4c14c8d17286d) (ReplayFast.packedGroup 6 0xae601682b882fb00b40be487d805a228243cc02d19fd0d7e016835e898300b42604875805a329a438c02d12f1069601681a490db00b46444865805a229242cc02d18752156016887c831700b40c5447d805a11f2429c02d17fd15e60168578905700b44d24823805a214a070c02d01c1200e0168874897b00b425e47fd805a22b23fdc02d119504b6016812c8feb00b43fd47db805a231a3e7c02d10d91f0e01688888f5f00b444d405b805a016a2c7c02d0b1d0176016805c8a7700b429d401f805a007a2b1c02d0ac5156e016855a8a9700b42a5452f805a14ba282c02d0a0905160168144899700b426544c3805a130a25fc02d097d12c601684b088ef00b423b4473805a11ca238c02d08e111be016846e88bf00b422f4453805a114a3c6c02d0f9d11060168440887f00b421f441d805a10721fac02d07e90146016805083db00b40f641c5805a0712046c02d01191c5e01686fb0cfa10fa382c0550fb9175602b82408afb2a3491a8c691891018603083768a5328a45338a2c83b72b145dd8a7d14562eb437781c70bc5058615d82c71ce639b41d48e6e826700848e3863702c20f32030c41126c20d2419f8409094e1044209857d0e2e01846e885af026600b420d86d10dae0bec00a870503b614a402541db85f64f6468e804a826700b438284090e2e0184368801910da18e2030c02d0e2e15f41a4833f0812129c00584130e0a04cc25584bf0d3a00846648060826700b438b84090826005409985af019a00b4382869d08e218e2099c4a70afa438c38286b106920cfc0f2862508ba1024208841308ce200c189813f0baa04cc49b81da8e2f15f40f286250812104c25384110e0a0f741ef813f0d6237448718133805a0d2419f845d03ca1c142338803062604cc2a585d506ae179c62c45d596162b843e1457d86920cfc0f2862508ba102420984110e0a1aac09f857d07be149480991c7242600441368f3108ce200c18987168afb15f40f2862506920cfc20484110826471c134878c8afb00b4382869b0afa07b42ea901d052602e418b85c48bab00b4382857d08e61aac1a4833f094e430c43283ec8afb1aac1a4833f03ca10242098625094e10442be85d50f1a374c43c478d862e1c14233813f0d560d2419f845d06264a440ed871796162b8438b457d805a1c142be47498376507a38ec02d0bce09ba38dcbbb176a299c5d64717805a28dc07b869b11b5034e38d854d01a51c0e01685e701c11b9e01681d30fb51b7e0538e768bc3124c6f1457ba2d22f3a1f5cd1d23e9072e01684470e91025601681cb05320fac75694530bc208b43ea81410276013404a8a39271e375c7c68a370c1e4dbc2bd888f050115ee01685e105323ab40e583eb28a6025451c822d0faa375c09d8a37271e3e347c58f2f009a0e044b59303152a24ea04ac02d0532072c1f594530bc208b43ea81410276013401f845f07b60f7c1e78a7312763dcc04a876118b628da262c3df05010fae14c83eb07ba3d7a1f5c22d009a0fac53984c50a0f00b413f896a898b13143ea85e105323ab401a838d0f4a1c8c0e58f2f027624ec6d29137113d0fae3ea85e105323ab40e5813b07d61abc6d2938f1bae3e346b18a36853315ec2f08703127600bc0e586df07b629cc0b883dd1e622b5428382990d1e49c4373470387be15ee3ea81470af651f236fcef904623a522bdc3ad1471072e01681cb045a013413d896a839700b42f0893b005e1f540a3947d03961b9c00f86df0af609f420d831b15a242444df8a388af71f540a3947d0bc2072c373857b250e3ab47c58cb11e7d1b9e7588b8b1f191b7e01687d5003e191c19286df04fa106a36fc5e1127600bc2bd81cb0faa051ca3e8ae70dce1b7c7c68f7b260a210236fc2311e161b7c78046e79d5a3ac475386df8cb611e22bdc1cb045a1f540a3947d02761d844c98231075a0eac7508ea303d300fc4e541cb845a1f540a3804d002a1c0c0f491eb04a615ec1c09303214e29cc0e5803f0a4a269c36f8cc6839708b43ea812f0f5e012c02a81cb0dce0c620f4d0a7005a1c0c13d827d0faa08b4026801f025e1ebc00a81e9257e221c4ef8319198e14942e1804a83d300b4381827b1276178453981710faa007c94d827d04e204bc0a0813b0d460d0c1a692b30f1617ec25581e9146e02547b941e9845a07a2381c02d0faa007c38191c704d51c0e8e38635005a08b402687d5003e09b419291eb028204bc381804f0f5e005419f8319198e072c292804a8e0700b447e829710a91b9e04587d5028e013424586df9bba105a2f0c7d50276261c733444b805a01340a1845e833303540cc436981160c621b3c7170e950d960168ace855f094c15743638aa62a6214fc0310a260a62133c02d1aed093603180670da5036632e8e6a805b00b41b48d56805b00b469f8363028e348a016c367199e036464c82cd006a00b411887f50e9e112c4058d3b1bee4a6469040d981b209346ab40d9a5160362126cccf04ce245c1b28d4d18ee0d8c691824d1a420b0c301813f1a7e196c14f436386c60d9e6a6926d01b10d9687e80d886c70d941b385e11a424a442f08d21049a0d8c64c45e181b217849458d570cba31ba2f0cc9906c60da693880d886c733646ab40d981b20d8c48b8ccf1a5200b4118880086c70224381420b9a5a0a020dec04d082d)) (q (ReplayFast.packedGroup 6 0x356428a825100da323c64584fd8a4645420ffc07b00f207fa1c4c7cd20dd0c4612883e318f109466ac83110a1e0e240199071071a1ecc3d087e322a209446e083d11ba909461c48d590622143c3d984fd04a20f44659855d027a370a2aec0330a1e0e343d287530f660e9c6d6803d009a4e14671822d04f21b72128c0330a1e0e343d087e322a21e943a9879d202a33b482882c31ad6426c323831b04a2346a27ecd5906220e24019850f071a1e943a992cf0f421f8c8a884fd07a233b227ec50f0f6634da1c4c3111ab21f843dd83cf07b60e2407a84fc8713356418887e10f760f6c1e78dc722a21f9440f87e3100e1a3c65990fd0aba37246718dc304f20e2457544fd99c6371c659915109fa4b3a3ddc7e11b220c440368d5909721eec6cf868f22a21f8c4038cfb1a2a232c336809d07863092465d2cd07861ffe25c84b3183d1eee3dd87e19ab20c4469583db0972357c3dc87e323091eee1e88d908edb12e425b939a8abb0c446ac868f0a1e34ac1e784b9027a324c65982790f75125603884b9096a3c641dc431180da354a183c44707f20e7c614831109a601720ffcd1523563642036c3dd1a5601b46ac85150f660f9463c406d80da0f741e9849507ca35646428d91196607fc1f08dc683ff07fc09e88ca83ff1f84671890b0f3a1f248a78dc10f4a1d4c346830702ca370c1d68dc90bea14dc2ae8091045a07fc68c4307a502111c27887ff14b901b61ee83d3092a0f946ac84b5096601b44678d5907ca12541e983dd060e142403687b311a90ee625a84b31f4101b625c84b51902321481b879d0eda1e9c8d583bb077231cc036856504da0c6c19283a518f90c1e46d8c81190a323428d85f507c240dc645879d0f421e9c3f191ab060e31cc346809091b712d425988db119f36441f090371b8e233c3d048db91aa14543d948d5896a12cc1f08ff52406367a467c17123e11f8625a84b30fc2242a3d9cff50f664bb2465c51500660e343ce87a71fea370c1d38dac892b12546ac44fd8ea61f9a24ac27119a20f746c68d2b17863492183c4b509661252041c07f01050c0e1818a151906318404d80a909fa2ca41838b3e848f1a3c12347678ece4bd2415c191050120660268015020e04a437347c3809a005403380630dcd1cee7af8a3728ad1c6e02680150802015437346bb80ba0e7a331c1df0c49053e08e81d312921b9a080cb8702022e0c0a7808b16f6119438d414f970e2e0c232814e86c707341b141018cc6459c3318b8702022adc0458b850dde2dfc0268a23170a178c00581c714f1198e0808b8708222dec5bf804d14462e142a68b4482032e1c080846508122e0a080cb8702022e0c205814f970a1f0c5c38b83029e2c5c1a4833b068e2dbc5c48b790e7629e20a7c54d009a288c37892430fe2204c3f58783039e311c7e2866301a62e2435d833f06962dbc5bc8a79057e053a3e1cb7b0e371c6c8d141018202103c5c2410182022dec8b385df0ac22e1c2a68377028e3e02080c04d14462e1c080871b86162dba14cc5470531186630c81c48d6712b46e8467780b61f0a33acbbb26e631422f0c6231fa114a65378af715ca178457e44ff8d3607b226bc4bd08271a8c27f438f864a12aa03ed27100fa129c37e81df082210241ee84d724e6404c3588dd108ce004c33f84bf01ee0c7638d8bbc849f076c5de414f829e0c82107ca770392071c50841e38bce31620accaf9161e2b9203ec5af094e1bf429286b1063a19fc273815904de26b403e87f522e50566107851f063a05641448095094e1bf40d684d7071e240c0dd81b50b5e149435880c100c219fc005834f08223744871810b08ce206499e852903c629243b0420f894e1bf40ac81ad027a135a0acc38f001605640ef845282b3129c2d785251ba20a5c37e86b102b203dc5f382df0c2d056637e84e90b5e149408584a721c63744358831d0182104c0ac820f052e01841c7824e8a5316bc25386fd0a4a1ac418e80c100c219fc005834f03c62b02127cdd117aa08e410a8bcf049d1316735865d1ccd104e2d786fd0a4a0c74085866c863b01842d784a70a4a1bf4358867f001613141a742f394562eec5d2921b17590a2e5798af915ca486c50241598b5e129c37e852521c6042c52d846708120562107c8751056134c9d341e3894e10441a484130b6a0a0412b8343069a1acc33b8adb0a52078c1078a0683c7129c37e8a6f039a1bdc56b878f0f06090c346814f22860c74337867505361ac42929063143207b4145818705e60bfc74f8f5303c6386233bcadf094e16d42948b03041f0274292820f14320f3c3bd452995f216d4140824322be1e0c3c78677069a232c294914314e9232ea018907039227c2294c30b094e1bf40ef840909ae119c2948a3d158505460a88920918f231c11782351e3905460a8822f046a3842463cef304663a420a8ce0b046637fa016c02d02a1205e0168816915b00b44e745ff805a17fa406c02d101922ae0168b5a87e700b41f94725805a1c92452c02d12cd22860168be8824300b40904083805a020a2f3c02d0bcd2066016881890ef00b443b45f3805a17ca44fc02d1155226e016896a819b00b406644ab805a12aa170c02d05c1223e0168c3883ab00b40ea44ff805a13fa059c02d01650cc60168330911300b46be47ad805a1eb2443c02d1315) (ReplayFast.packedGroup 6 0x1ea406f8d111ac106ce0ba806d00ea01ec03b86890f1a3fec95e81b307ce07fc6cb87e11ac106ce25c84b5096e12cc2418c270812315a0cdc00102ea0f7c6c5418382ea01b40cd860d193643340c181df0342047425841a182ea0104026801501ce1eec015418382ea039c0d981a103063fca0d9c175009a0054073804101761ffa0d0c175034206cc1e441a180da18343c690cc8337066c0d083ad197d06860008cad0a6e1a4c6498cb300720e246c78cc28337066c1d6845d034205d4068801502ea010416b81d9800205d425c84b5096e0f545e6879d0f4e1f24210800901aa0eec01580551b5906860ba8041000201b46d88dd9009a4d3416b851d002a25420cdc3ad08ba33cc0008cdf02ea0104026813b00aa4ce416b8015026a100407040018342066c00081d90752379a1ccc3e51bd107661d381a18336000424a8da30756366a0cdc49502ea066c18887b50e1a1db44bf8d00833705d41ea81d90002066c3d587b7074e37a48378dc28337151c000876d074e0682000c06d000218348e4817507320f9424a819a873312541cc83c19b46051c6b98cdb027a32a4484874b0f4e0c421ccc17507820ea42888dc920de1ef43da87530e1a125c3b68d0900a6051c3ee8d85084e33ca0cdc19b1b4d000624a800102ea01b46cb83a91bb207649698ddb1a061db43d587b720de0e621e0c3d502e90e661ea8dc0862305d41f283d50622369a003c07500ee1fd2002c973012900060ba83df000a00041e08ca88003001c0028d9b1f321f4c3e587370e1a1db468084b9096e13746d1852b0732051c0008d73058e336a26ed2d300d9133e1f181748783001c002813d1b35001e00280070f961c340ba83df0eda34040ba83ab12fe368a003c00502ea01b425c84b5096e3e64210841f0012001c27084df07321eac3db83c109ba4a2c26744dd82ea13661ef8ca8800b0e9c00243b98a3a484a002c0050f3a1c2c3e4876d07523e6426c4005896a12dc1dc8421083e001426e838c87731f2c386876d07720ea426cc1a1092f0ea43b6806d22ba4b4c09e8c9687731f2c386876d0752068401b83a90f961c343b687d30ea605d41dc8d09028e014c6798d850fba1464213c22d1a650ee63b6817512fe076441f8d0c83b30f940ba41a182ea34144bf8de682eb0ee41e883b902ea127c21381a119760eb41d38cbf0d2632b20d0c1a1084e37740ba849f18f21b0425c84090822125c0ec8a8b17ee13f461044978342104420484d9084e37741dc849f18f21b0425c84b50cda2fe4616849709fb05c489983ad1bc1125e24f8c7906f61e843f184b50966125c4e88d1a89b30ee426c83d3084e127c6f483ad1be9136621383b9093e0f4c6f483a70d2636ea213c3b918f2127c25a84b31a8e109c26c8171092e1f7c3f187c90f423e641bd83d3077236ec1838dda89b305d428a8cac884f31e424f83b902ea01b427e84d9197e0f4c661837b084e1e7226ccc79093e00cc25c84b5096e12cc0b884970fbe1f9c3f1870b0e6e1e8497684d91a3e0e6228ac1a109a20ee403683f900aa4cb482a87cf08e6493c33e8630884f1c2c3b692d3192d0ee628a817518f2127c03684b509660ee46e38cb302e2125c3f187a103720dec6e4853b1b990ee628a817518f2127c019806d1fea1ee43f18389084e0ee429dc5f50a431aac2c343b9893e31e43d9850b02ea37c41dc8cbe8397111c96c8401039514560d0849b034212e425a84091839068625a84b318860684250863500d906860d0840b0ffd120629086a10b3e14ec28141a1809a127c1c5806d082e0f0c1f681a108fa145424041a1882e127c1c583c307da16d403692071ce2182c240419b875237d20bac06d0c6a01b40ba87e50f9a127c1c584a10a2a0fb20bac7cd0fca127c1c5806d02ea42b424083ed0c16481a0bac7e50f9a458431e84b309462a3c3f284a1091618f407a8c7900da186c35e84b90342066c35b84b302ea1ce439f878310761a546188bf3081a0c8c5328243011e30dc5b247e58c7a4b323f0c83101bd18f603684b9096a12dc0ef84090c7a309c23386250c6918f603681df0fc2183486684670c7a18d23f0c7cd0812126c24087e10d9e119c85b47cd919610243e647e1897212dc60d47cd91960f4403684b9096e1eec4fd919718351eee00590968abb37ac6514523a64234441a286348a2b183485444fd8752127e6958495a4e201b2213ccc31be612546e642518a3a17e421f855e83b3127c0ae81d903250666945806c81bf181c06f842680db0664128806d09fa323c6ac83db079e322c77e8c8489fb0f7c0cc4311a0de36420ccc31104a201b46ac81991902369c6cf8efd099f0f546c841998a460c4403681991be633b401c83890a290666291806d1ab2157401b84fd007606646f483a71b76272c67a822d131d06660368d59006e13f402681991bea25fc686803b0f7636ec3b6870b099d1eee0268015062212d425986931a6a01549a6895524f5066601d8d59006e13f400a806d075a0ea46f48dbb00aa04c40a381430962361c0cc802a8abb148c2ae915900da356401c84fd198604f46f4455d80da35642ae8cc319ea0eb46fa897f027634346c38065845e01922aecd5922a213f41d687df00721e9c83783a719e6338c3498cde8a470c441288523007231aa28ac3d51b8d13f628a84fc8a47))) (q (q (ReplayFast.packedGroup 6 0x44f412041d981660624026808d069600540398dd121c60684005868d02d607640f1c3df038107665f38bbd272e0764519879119c2073c232943d27122ea48d38b6c83b33d147aa8e5b03f23cda059c0b302f60134450801512ca02dc22041558fb2251a059c04d117601cc02680150df602cc9ea92ee816717d445c408d80e612b41a6808d016607040828107134e240c10b881881670d34059808d809a002c106804d002a01cc0c484ad068a074c00590c3094a07ac3cf81c109ee098c0bf81d9086e023400987be811b074c0aa808c83b301cc0c484ad068a430c0f581c103a61e7c27381d911ce0e441a581e283d705ec0828107120611020f1cbcf09e507660e984ad031201cc02680150236475499e864d0ca2179c87183450b42106a0c4c189027601cc25681c18356074c0c981b50f85068640188b9116506261a28189030a0f940c890e3016601340058417213606440dd80bd08020ff469e845b27da066e0ce81ea831302cc09d804d001606141a2834d07aa105c25280bd250a1d020c2c04d002a22f442940b38b5201cc02680150166064445c40b38df64e4c2fd407380e602cc0c2804d002a002c082810701764bd20c2c07311422062095c3b710d902e60268015116102ce1a68073031a02e41a2818503123cc40598105020e04ac4818daa831301cc0c790e3030a02e41a6804d002a0d2c0058aa916a62ce490a878f20fe1e0c0d080b3020a041c0958903017604045a38287040a0be4a4140b980e606341a6834b0d1a05ac1a280b913223a7c7aa8f531c3200c428b829f1e46430c7a4812395e2408a05cc073031e438c0bd8185068a06341a6804d002a0d2c798874305fe046c3448123017212ea039c07303121bec2b04189831212b41a6819b0d6207041a681cb809a226a0e0c1ab1e62074c0f1418980e61a9434e843f219201cc34e85f280e701341a6889b00e5055605e841680e701cc352819b069a1b1c36486a70df60d5c98281d3032606d41988c1080e705540398345069a074c08d81e30bce106c0ec415583120554039819b068a002c49f8da504e6336446481470ede2bfc1f5870883130554039819b068a0d3404a81b303124c946d289410fad06260cd8073012a06cc0aa8345069a06240e086cf05ce0bbc5de81d305e204841a285e70512106c0c586b083830d341a2819b00e6055404a8189100607b41ab81ab0cf609b400f82f483130bac25f81ed06ae00848e2415580e6066c1a2804d0696002c0c4819102fe05540e0805b28ca0a3c34441c1809a01cc00a81c11162208a0e0c00b009a066c0c8807306960d140c481550bf61ac40d980c10fae514a0d9c0f705be2f9a0aac089012a141c6e886b10bf619bc33e80c1052606cc07b8be70f820a6c17080a70382280c56c8aed15d2055455a41c183822c0c5828adf22722aea0e0d2e30f1e1e0c0e0925f140107061429069157106ce5608abf159a0a145594073809a0d2c00581b30da207042c281cb011206240bf8677012a01cc18c8be680e716e45608acb13fe48543cb87950e56204c8df80731586173c56641cb83821abc0d986d106ba066c1a2834d0696002c04a81d3032605749f793570489070635981b383360d141a6804d002a0d2c005854b0366072c0ff869f0cfa19ec114809503820a4c122c0f715822b2c55f8ac922722aca0e0c6cf114e070414b422983360d141a682291e62074c3cf4229869a0d14026800b031205fc6e987af041b446420b41ff801601341a6834503360d2c00a854b0366072c0ecc4ad0d61072e2a585850d3a208c07b81cb012a217456589ff159a2afc1228ab2839725742a0822919d622520d9c5fb0d3a208c2cd85a501ee06fc17f8319111a29c20cdc34d00162d4c1a5834d16720d340cd92150f1e1e0c07b81a1868a2cd414d909b20d2342c5a8419b869a0d2c0058bbd13222c949a58b1c8307046c37341759f9a3b141618f9482432324077cda50cba24f4a2140df936a067c10640d188ae0e7a036c51d08e6140a02ec17f0241000602e8d41099e000406f806d0a3a14dc2ac80d10002105400a80df0a6e01b428e8175097212d425983d50822102c3bd8c2a81a3133c036860d088e1b6c1838431003603bc898910907450006000805d028e3502000c18300ba00040ba806d096a03446c08d7507aa04f46bc8143194a0f940e58d871af6000c7cc40d18306066c285805d02ea068467480d1007208d40d987bd0ea63fe46998271114a32ea0d9c05d02ea0f546e1906f073106860cd818300020684841819b0002060c0d08cdf12121d443d181830372066a0d0c17501a2001c00a803b00da01541ea9385027a00ac116814307ca03540e581b3006e0684671838919e906ce0ba80d1002a00ec64981d9196d068628588428337060c02e800102ea379c6dc8cf300aa034401d8519270a04f400a8007045a32fc0a3802b1b0a0354421418380da060c93883c0833322a46b4418380ba05d41ef8d9a80bb060c0ba805d093e00dc1ea8199075a127a0cccdc907120f946fa418381be05d401d805d093e272c116823f19a2080469240df800234c202ec1750306136409a8183033605d402680150366037c0bc805d12c9037e0c1804d002a05d402081b3033601b40cc80df0c1a433407381a100560e6c3ff40df82ea01046cb83110f72) (ReplayFast.packedGroup 6 0x183c0788437080a17aa039c04d0d5601cc0098d650d5a01ec04683ed0166183c9b786a30d36046c3fa81ad07fa4fcc08b814701e9045e17583b68167013430782b500261aac039c08d00f6183c9b786ad07da484c2738073056a227401083cd07fa1fd2039c08d00f61ab41f6860f26de01cc803840907f2508c30a4073a426139c046807b0d5a0fb4307936f0d4601cc15480b303120d7c1769027079a01fc0a181c481671ab403d808d07da02cc039c6ad0c1e0adca5580728167484c03d845d0c1e4dbc1a1833f016610445e88bf481670aa484084171206134c344408d8c1e023405982b6811b0234059c0132321023608b860f0a4a07d405985d3011902ce30782b5064a14940fa80b2822f183c15a83250a4a07d44a980b383120f3c45f408d80fa105a03dc02d00f60d0c664808d0d46102c30782b526024dbc34d91c90c6e045c882852505d21f3c29781ad0165045e046807b005a0d0c3078cc9056a472492a919d11350236307802d00f60d0c66482b5067e0c9404492130a3a023488c8101022e047c12082e32339047e04a8ac515f62b94185809515f62be45728a050dde02a4a484117950600b403d834319920c94046911924261474273860f056a0bac1748189241212c4a3c81431ead0236909802d00f60d0c664860f056a4c0419286a3011a0b7c17585dd23aa1f72046c51d0686332430782b5067e0c9404486a3012a02343d6824105150236664908100760a4203dc07b011903d645b82f6811b183c1c082b680f7183c15b83df0566006c84d86a30d3601ec208840b0f9e328c234860f23923d5a03dc60f056e0acc00d802126de01ec04682eb042a062407a8409017e099a07acadd07be105c20180b38fea3d5a046c315048101ee016860f056e0f54664827b0566047c00d936f0d461a6c0fa851d087e22fc28181890a5a174c29781df082d01ce01083cd09ce04ca016c0b30112074c03d8073009a0d2c005802d0c1e06341a2930325222164010801b02ae045c05391c90d461a6c07a86d7011a04ac05f9067214a025417d8a0515ca212ca4840f581ea0134039802d068a4c0c30792910d361a8c8e48021002601ec00a834b0016062425582eb0f7e1f5422e8294831b02cc1a68073238e0d146e9402d868a02cc0e9807b00e60d2c005818d0c1a07ac01683192392046c351869b02fe07bc32982e7012a2bfc14a41ef8256061a0f5c073069a471c6e9402d81ea07ac03d834d069600b417f8bb311b22c82016c18d016603d40e9807b023645a482081490d8e1b5c016803b089506361a6834b068a02cc07a81eb00f601cc68583b1031a07bc17f916921d219448e386d70076455c6e9876283df3d2c5d9819116422edc7a788d908da430c7a4418d869602cc04481d303d601ec039804d00160c6408d8853014e06d40c681ef0d8e1b5c43885fb012a2814572884b24b906360da8a19030e221c1478188816703d40e981eb00f60d34039861b0696002c059818d09f607140ae8157280e07e4981818911fa3cc44c881ff166a2d4459c8b531fe21e3c3c191f9165a0be45ab87e90a7a2d3a0ffc34d03d6074c03980f5016607e40c488fd1e622c820fcc0730d5a03d405981d3031a13ec0f5834d03f23cc48e3879e83f301cc0e9860901ea02cc0c684fb10b201ec1a686c703d61b5c43885fb16422b8451b418d836a1ab40c940f58252041c08281d300e6063429181f9068a03d40f5807b069a01cc30d804d002a0d2c00586a30d3606240bd812b0b7223f40e2829105f23cc405d899103fe083458e8b151666081c594420d841a286c4be8fa9163108367f8878f20fe08345058b11163e2e0458d420d9fe21e4c3bb82d1041a0a7458989ed141d083637c8b2b107228320ffc991153e2ab45528aa115463fc43ba902e83f3041c039818d068a0d3403d8129020a074c0f586c70d9e1b5c438817b038a240c43684cb012a32ba0f5c6ab00e501ee03986ab00f507667a08eaf058239a2000c0012031069e000926083131a8c27f4185831a48ba059c6ad035502361a282b701d2100c429407b830a02cc1a2807300f60c54948808d02fe06340e9804d002a07640f581890bb2051c93881a683d7019c6d7880c83b302cc03d808d02fe0764201880c83b301cc3068185016601ec046817f03a6013400a81890bb225842928147034f4ccc7ab418980c604bc2974185816601cca0085f1016701cc3518871011a01cc1a6807b0d461a6c0f6812f068a013405981d309620c54948818d00ce018c0a3842f24e2113c7ab40b380e61a8c18a887680f702340bf818d00e61a6c351834503a6013400a800b016607b40c288530d12062403c807b2582160c5d5853500d9062601d8942830b1a6c35181ed08e600540dd80750292018c033802b030a06244388240834306844898ea0834300e401a8e5c83130ed410a8655034e11243b5418580c6052434d86a30a5e102c25e895f175502ce046817f00e6074c02680b30376018c0c284030a5d06162e8828f28020902059c185011b12b40e0817b00e612b408281d3009a005493885630e4a0fb2039c34d095a02cc046807307ca0702046c18921c60d140ec808d213645a2046d0e300e60624059804d011a00546e881a117ce0d14685868483b30134046801500e6374487181a1068a06240ec8da90566)) (q (ReplayFast.packedGroup 6 0x10c20a83808027004c07983b10da60d4a036c277269a09bc021808b0ba217b409d85f5082a00542fc84f50fba30d4143811f04da02d45848f310a721e2403681b2823f09bc14382770086022c09d82fb082a09445de811f0f122c8c207846312b1047e145826f050e010c2e885ed0fba13d42fc8277027617d45e8922f1e62316408f8a9303aa23a48b9428b84de010c09d808b050e09442e885ed0fba13d413b934d24da17d420a901b0f12047c469828484a3010c61a85f90ba209442ff87ad01ed09462fc80430ba2105400a843d04a20b8c07b428780860da4137427784de010c0458c3504ee2632142c31b03422f444f489e71ffa2f841c642778bf2010c0a085d10bda431c3498d1d110a02f468b8337115909be2fc826e84e73ac46eb8f6284df010c2e8826f007a2f52137c26f04e6010c47a821711e240a427c90410d12077c0ce86e11e9a2e944ba8ac484e7010c2e8851d21da23c414b426f84de010c2e8841512ad09be2e88043082a2f5408d8381007a05240d6882122360bac0f68333097d048e09192711ea9048e30d83df07ba1d0c1e783df07ba3d5472d81231c623efc01783db1f9605c495187210ea22054764412387b63d5428783df1cb638647a78f49005e05c4347812284d314c404a4267809a2962132c04d0029098e026801509ca13bc5af4261a6ce010c89a425180da094429c867f0169096e130900304b62c22130c225005a1b8a12ec61727de19da12dcd17067e096c88c8225844a1ebc850895c84b71604476832d0ced08769bd821d1091091623292428487073c0694229840a025210bc1a91125085678b8fd0841b08cc74941f38dfa45ca008c0110bea0832008d2170aee09a433f880f01024ecc3fa92170022008400c857704d207cc0b2806b04822eac65588f2841b146c2bb93b3135e01342d886fd0ecd081e90b80810aee4ecc406824083ff077408d8d6683f315dc280826c82af077483b86ff0c6a2f9a099c04d002a047485b814900aa0a9c0654103818a4e22078c6f118f503b601d9384810b013c203404381e203b475480ed01e2021487e8e630bea02140898415002a010c08183db20b1010e2fa80ed22d603c409980850aae010c87e83cf022648bc2ef822d02ae49643a6903f1f0623dc8278f6e82af0494370411389ae18d2042c085026603c48b580ed0bea08b47ad8ea91002044c138945f25f20e0a042c411010904ce00580850bea04cc0e980f122d603b420a8015045a2dd408d823f117a48bc5e7868681e303c4099c557072103c6208916b0aae155407685f5082a00542ef822d033a047411f806300ce02145ba81a903a6055c20583a108ae2674078842b0aca07e4346813311f507e62c784af0afa2f9c46f4157882a0054015815708164cca0abc01523e62674a5b86c70d9e1b5c1e581570a0a160c488826506a9055e04c89d4824b0d4c4ee8358810b0214076823d0aae17d42aa822d082a005411f92a709523e0c7548f031e9a3d9409285671ede1c94031803d0fb2032c79d8f7705760a92092c4150bbe3e0c75481571e9a0f5c16482bb1f0a484c79d408581da155c2fa822d082a00542ef81251f063aa42898157010a0f5c2c98809047e1d4c7a686dd05923d6c9458f84810b15942b385691ede3cac042803d0c921a0c02a80ca82af055c917417d826a1c0a092c12508164ce2092c11d024a03b42ab85f5082a005422c84550d9e1b5c3b881bf0c9649cc0fc8fd700f2097413283ed21ae05f4250916b06a907e62fa80ed08b2155c22a927301ce192c20a8015024a1dc42aa81f9078e441c6b685c683f3105400a80ed08aa032c07393f0824b0f5411e85f503fe221456981f901da155c2aa90dd07f204920ffc0ed0aae105400a81ff0b0226720ffc5f51e6207e6140895a83eb3e3c13a8f3283df130423441eb8e9e1384389418d883a2d6208bcbe7021f3d140898e9e81db043c11e85570bea155420a80150bf217c4076806700c645ac09e813103d6001c1ea83e3081600ac05288b90d024ce43e18999017e0a4c97f8117031a21d20f5ccd3047a08fc9bd916b0bea07ac5e7874283d745ac076926d047e08b43c8866681db019c0a18cd301da08f411f937b082204f48b5810f0a8e07aa076c23d047e4dec2f885f90aae152c15780ec83d72f3c0f740ed882a00542aa85570bf2107428185f5065e152c076802105b2096c0f5877083df2f645de8b97174a4d445dc41eb87fa2cf20ecc40b1679063626085030afe09840f6842d118906164cc852e82ef40c4323904080b7016c40287d90056071482080e708de02f422b415784e206148ee8772826706844f2859103b104ae4cb8632823f3cc462c8250821f043c208863512ee155420a80150a3a1bec2ad889f0c1a2d249f64117800e10ba07aca0b164a05dc58840b38bf221c2046c079241101ee121858504ea09da039c021055209ba00ec0730d5a1a8c355860f03ea023415a889d004218dc42d8525009a01ec1f6911120e6007443b408d80e61ab435186ab016602340c482e305da0bac909851d0a4a0134016807b292a0e1407a9173033903d67a6885f1c6a294473c82c725050236355804d011a01ec05980730c1e4dbc3568435204e03d415b802120e60fb207ac343064a0c6c5e893c30ebd02ce329818900e647d4818909b0d5a) (ReplayFast.packedGroup 6 0x59468b8091012a2bec5c78aaf153e04ec3b04055a29a05d420581dd20ee1b1c099827f02ea03ac07f93d10b6e15d402a840d0122446452e8d8f25aa222c033815506ae038495393830f19055647880b702aa509a099c27f1116013404581dd20ee1b1c3648133254e00940da88f1007a117a154d32f2006474c4f5903084ff0aa413f85ad05d90d5e2e9802485db09fc278833b221215845988a4f263e03e45de42a981d609fe045948882eb013444582ec81ff0594075c5ad111606f413e83d305520f84075824100a64b5413f83470b6a09c444590c503ba019c4bd86c5209a21a431a839708a615f41c280e7080205d447d80ff13b50aa62d9839081d709f42d985ad227a08f44a7804d053639ec1ab854706760d1c2d185b511160f8486281dd02e6267436282b300c6019c1cd802101c20404075819d036a0aa4242857d02e90e6e1cb8101033a083415443998bea2c321c4c73701f90dee00e863486cf050c2f381ae86bf04140e04357808614821a5c0d51aa90d160828396863b0f5420341b1820a06c20cfc493033d0bde0e4848f07b1078602682f7068a07342ef81e101921ca43ca914083c3077c5e7811b05f6029c05581c508120e7461181e106160c721a2c04d147621cc0268a3b00162a140e38861180e16fc3964337802a04c40a1806700c6132c369884f0fe90cce5958b3716950cc602b87f481e302a4078432f902e48220d2c1a50ff90ca61ee80b1139907e60fc9264862307141fa8a9a82fb00f4094817c85cb209c98942c981ca0414084420d97b20b94164820c842b499410a81f8830b00540c243078016300a182c0210e610c0e04a8c8682f7153c580410787ee2222082c04d03a60414083817b08bd0c068fd906685db022c20b410582760bb48b581050016074c0bd83f3015e110217ec1d1039e291217bca2b14ae0c2c51d42f1860a2f5c17e830b17c90bb609e800b009a0bc40168063002a2064082810701760bb41ce91f5033a3d3431a8f85120231b45de42ed814e2f3c7a682f706020bb42328a4b14ad0c066268a531826292a17bd49d18050bc60bd804d002a0414083800b0086105c05d844085df11ac1df42ed8df22782174c08b06b10a460308c7483eb07d475840dd839e037210fc1d50e79003e007821e82e705cc148428b8dee0a2a0dbc1a9036d098e18a82628493068412442e387161d92148c31516c5092e0ea8d92846b231c41940cd8b5e0332110c3fb086507e608d82f0824302ac61040ed95a20a446488221009a0a9c1c0813d03f2051c171928908ba092c07690030faa2bec0908467046a22449534121882e47ac90b81210605092e648822103f2051c1254291992208840fc81470522119c2078ad125b2092a148cc91044204f40fc814725122b442348235088e092e17f8f46846b06843c08be705fe396c7aa8f511e960a442a984788443051c38a82e3009a0a9c00a813103f2051c11a84c7082216a42ce85a710d6102c2fb839d03de088459e87f50d160d6211ac2e303f2051c944813d046a0134153802d24120ba4222824b17ce0f845de82ed0aa63d42176c4c5061e29247af8ead1f1a3e1c89b90372146461a125c02d17ce2bec12583e1022e237c262817114d50ba602680151162419a11ac147046a1f540a39289027a300211ac2e32912051c944813d17ce0134153814322ae08d40058409049d08d6a4484170bb6446405e841b0aee181463f802483f30b8c944845d028e022c1bb86b5009a04f435293b10d8e52241538417046a419c8ab81f9223108d602683770116105c5f390d30faa47ac4ff8bbd15660ba45654215865e0bac13b420d857e0b2c7234209842a082411a820c8467396c17682350466390a176ce51045e3952174d389201e2332172ce6b1e860af45ec42e387ba04f40a392890b5a15841388be70d95092ea218e188413251477a419f841242d40cf824b0fd90b6643f870e82f30d44016834e812f028c04b87bf03a605e44b783f285a30b4416c42e185c22ddc51a8bbc85c32dcc5b6830116f90b665e98ba906023052168cbe316cd0b0e56b9141178903e607c81d5187e3ac2160c2e50512071215dcb5909ee277a157c08b26c1084e1398d5b04263abc6eb8f608427084c6eb88151eb20d9c70d42139c023a94750821306f50aa65158bb9223a2eea152c2ff17b107c663a835882eb07c40ba40cf8032003c067804d26ca014214fc7f324910a760d98992810b1a3c5df405580aa021207ac0f5177904ce08e813308b10a6e29b8d8e852f0df41c38a8683e30bec0ea8eb880b7014c1c884e502460f6c01f8f4d07be1d0c094813500b60a044ad93c3081237ac8cb405b83e2179c38181b505122af4204805b03390a5604c83c485233a7c7a5927f1ea9047e27784e7023d0a3e148943d051e29fc0e38a2e8523289c5d48b6d223a2e9a147d43d16e21b545e3428b8de61bb463340d188020342143c88f10b109de0f68329097d094623e86a108e612020eac2c91781047e2af80430ab102d633e85c680db17d4137806d016a17442f689690076010c9498b59011604ec2ca82fb0a8e0c6446b851d023e081407b8bbd174a2b14379948106dd047e02185d10bda01b405a896904de16542fa803b25262d64045831911ae147409d82fb1d761044079819d0dc103ce3808d26816b)))) (q (q (q (ReplayFast.packedGroup 6 0x158204fd09b030d023e82b82028063105437d8043252600c422e808f082610440a38381027a1ad45fe82ff056a0a94693408f8062051c29c82610bea1bec208840b021637ac2348dbd09f101ee6de84688063010c018897300f600c408f802d0bea17c420a80150df6010c15383810fba0cbc01d81410116013c22f8343063e05a428e810a80f700c41ef811f005a17c420a80150df6010c03d82a707021f74904811904e2104404f84e50e2e14d421f87f9199a10f4261816911561a6c047409f882a00b402182a708220f8c90482710fba013c382838107be17c42fa86fb04c20d0c08590e302d209dc8f98441011f08340ce898280f700c40218972806349b403d826f023e17d402184150bbe1a3415389d9011609ac79889911ea638647a28e9f0062332a03dc41324da17d437d807b0502023c05a86b0811f023c02183690be2200c32984a8811f49b42fa807b0d1a177c138808f1eb501ee93685f50bbe1a3403d8f5b245e023e7c18a4d199501ee08f85f500f63cc4036812f02820d9203dc04306d249b42fa85f10df64f0c8fa8653087a07b440187090cfa171c68e4049977601ec57c8c51061a012404f80a9011e314c33a8635018a126c2b08dbf1bba051c7e840a998a202a462986750c6a2eec04f807b15f20c3405583131ea902ae5dd809f17b6054c19d8bea81530d2404f4049813e023c62280a9189601245488c530cea43d2054cc4518a619c40248a9109222eec0268a55038e102461080ab01921c9c40e90c118a1027e5dd807b15f2013452a80491522071c602830906da1e5c3958915184202a46298409013d02a6602807b15f22eec18480c3188a02a4625934b18a102a624e80a88187013452a80491522071c602807b17762be4184836d0f2e1fcc17b817f1895027e0268a5500922a440e38c0500f62eec57c830906da1e5c3f9809e811f01240818a9080f701ec06180c5011e459c602408f80f6030c06280491522013452a8b55011e071c41e87970e56102409080c6818b01245488b55009a29540cf8c4a8187314c03d8b550186312c06280611809031662880491522013452a86f30152122c06f40c398a22eeca5c9499180901ee03d8c0501860d2462940c380f630140248a91009a29544db89bb22ce312c19d813317d501ee062807a813f012454890b5189501ee04f8c3d18a201ec3cb87f30382312c23080c28383314404f947b18a201ec3c988250de6027c61e922b0cea05fe25380a8813f01245488c510de601ec3cb87f3013e077c0e08c4a813f314403d879702fe314437987f3013e312a0e0c4651a91068e2f3828082ff05fc02489b908ce0474033834501ce0c120bfcc5100f61e5c39587f30de6013452a8bbb013e312c233861f04720c5447f8bdb0c4a314c0a98beb0f3604041298292813f01341228a5480f71bcc02493dd15210126024800b18950126628802d18a61bac0268a5508ca490c3f6881d005a314c024848b0946311433890c117750126024800b1896068c602802d18a6041419e8beb068e2d540268a55039e4ef46229249091a45543f5878300f6457a024c1a3180a2eec1a38b55013e2be40fb800b189600b462986eb020a0cf45f5804d14aa073c0e989b9011205fc45e81c5014e012439487f1099a492422e8c4503fe2f6c44e8866813f002c62581a3180a00b462986eb020a0c5c04f81c08347002c62586f9020a013452a802d034607946228c21277a02ac044925c83cb00b40058c4b0df204140268a551372068c62293bd011222f44299165017a04020d1cc53009a29540e792490fee1e641b9410380c2312c0268a5506922d540478c51009a295423281028267067ca6040c398962204026924314a902a6440804d14aa073400581f31522119c61e80a90112023c5aa85b500fa102406283ed18420dc41d980ab072a1e5c3e383f08153013452a888122ca04040f9845d18a2119c61e864306c62be40e6836b018a0dc43c987970efa1cac05480c2818b246462840a9809a29540d180ab015230845ed8bcf05b9027e04f8089009a29544dc809708ba031492140a9815202ac0808da1184103c60c4835280ab363402a802d02660c5c08281d301e1055609787c280ab01542d680550b5204cc18b83588163041435c4055828e04cc058804d082e08e48f5823f1b1a0f741f28207047e08b40aa805512b505567ad8ea90ede2002058c04d07ba04cc18b80b0819b04fc0f940b181621024099823f002a0bec02592d915ba0332058c0b111d504ce02681e502aa077c00581330c4a138c204813f0652093a0f2cd8d03ca055409993b1001601342048359111604fc127cdbf0ec2093a0f2c133142d05d62bb836482ab36340aa8133009a105c1e98d1705ce05d405e85db01da0594411801682eb05541ee8c91265e04220aac1331922013420b8d8d07ca47ac04a80ed00222bec4078ab1139a2e3a099c08b0b5a04ec0a085a901e20d62084c0ed1ead03fe0f2907681e30f941f08af50325039e84b84530212039c06840eb977a1b0c54f4091959627fc0788ab280ab36941d689388023022c02a804d01221bfc2da82fb1116161418b833f062607749b089cd082e096c04a91eb15f62be4008887907ba0f945c7864f15422a7c38c8334812301546c68055009a222c1cc8a17062e0c4c20b83e507a6) (ReplayFast.packedGroup 6 0xc46132831081eb013407a4297809a0a5a1fbc04d21e1004e1328012851f013414743f5809a1262128c26504a10236026808c841f013410743f3809a2f72179c04d05e50566026815883b701340ed424d84ca09321f8c26511c90fae02688d087cf013459e43d984ca1f121ebc04d147d0f361328868879709944ce40bb84ca02ea1e4c2650cd50f1e026887c837f09940df43c5809a213a1e0c04d19910efe0268cb88777099466643b9809a1e1a1d9c265112d038613280e08763099447943a984ca1efa1d2c04d10990e1e0268386874709944d440cb84ca032a1d0c265133d0e7e0269364873701348ed439984ca250a05fc04d017d0e5e0268a2a872b01345134381809a28ba015c26500550dce0268a0286e30134505436d809a28421b5c04d143d0d8e132850286c301345314357809a28121aac04d14750d2e0268a60868b0134521433d809a28c219bc04d14110cd60268a68866301344fc4329809a290218fc04d14890c2e0268a64860b01345234275809a297a047c275011e0d82181d28b02450c061f6857908120f3200ac131009a005421487f5080202ec2158f9b09110b962a682d080131e9400487d0806f00dc07d87330f4206e441f8f8a814b3cfc7b982e51ef5001e026800701490be602a836924aa0be2153c14f1ead041e184830b15f5030e1f1802301864164018921e818700c418184150702030c0838343260625cc153803b002a250c180808b082200b417f8095293e2fbc1cb8bb28187030c0168303004610541c0832f12e6022c1a1930324aa061a083c415020e0a9c90443038086008c4598043081608b434680230bbe0f7c01685971da60c0c13884db10121d4c9f38f57123604f40d08ff8860717340218415002a33244288f57000e06ba16ec48b03d90ade0119254818b1afc062426f87a6345a0c2cf8b1f1a1a3c7c340578086053c02b8f5682fb00540be40578046102c8b5804300f6105400a813104820a0402b83670307057c1a940819d460eac756407780ee0204140414f881637ac16e407b820e45ac15b8bcf00f6041c033811b0e360e7203dc2b7020e018c20a801500ce01b48b581d3020a1044011840b029e1e4408d826f029206144d884a300f5053e083840b056e018c20a801500ce26648b581050046028c4d881830fea053c4154183820a105400a88f103062f3a15bc105020e010c091840b048237ac025421780863d1a0a7c043082a1752083c10703a60414208814f01160bfc08d904118a9053e083806d029e0cf41a08990829f10541c081d3020a104484d82b102360c040a4840b0aba11a2083c14f042e0adc25684a3081604c420a838103a60414208863503a20834a118451056a041c27886130e910ade10b841507020a9c082812308160c0c0e5840b020a048c0e98415002a008c2b181a507da056c1e684f7056e2eca181c1050046028c1a0834d034a0fb41e684f7056e4afc10642178822053c22e81d99772468c0458ba4829f105408281d30822005410b88f11e9a01440a7819c80db01b41818cf103b101b604b806d0481042e37d810a8607025c036802319cd062e138809700da09040e5409780da09c420a801500a6062c01d87dd06060c142cc8b07012e1f0c2058289066d0c1601d827100461054a29892b26ca0eb41d487730eae1fd42008dea86070f7c0c5c06d0316008c20a921f088a09c41ed835f22d6008c93888e0831701b413880230606495498289e9075a48bc0c58fff11322f448b4418b804601b41388131028623f4459808b038a23b4195858106aa062c1f6430380463cc2142c2711e620a14136406d8606047c20a8043054e09c4205806c8607010c176c2710395076613882ed03b20bde02181ca83b309c4176803b082a4d9417b83050fea001c18181d8860b09c4176803b082a005404b808d00462362181c271004609bc46c889904810bde13881cb05db008c3a142dd80860902036c08b02f2008c20a8f310e862f44195826b05fe01b419890e8858705ac1a542a5977a4dd40698a6d05862e9a0e4c1c915ad09de2de908684df010c8eb910484c3010c88241efa3a60e8c29f9066834b04149de40238816008c1ee81a50bea3d5a011c5ad03de0f741f28415027a17d402a80ed04820f841e9822d034a008c10c8261127223744918f671eb214344b68ea083df17d402a80ed048210541f283dd034a008c10c82610e3e09ba011c5f70bde069420881ef004509be1f080ed07ca04f41ee827704dd09fe7a388dd0402246a13bc22d0bea06941af8a7704ee20041d48e0502e2393213bca7710022da2137c5f5034a3d9a130c33701d9096e02a82631345069612d80ed0349057e0af87f4834b069412dd4a104b506962fb85ef139600f40d285f500aa2cc212dc0550bea0902129c2410605093e02a80f8848b185c3584207808a0b220ffc3e30bd507b6051835e83cb171c14041d1833a33720e0c6c7089221920cfc05518b902bea1d85e4810f02bc0434127a06224bc093861882ff15342a88afa82a704ec120412196ba0d62000c6570cb219740004119807a1f6204dc09b01a62cfca018a6d0135040e1468c9481bf407c1d240c997ce18ec07c40c79d6e0afc77540c5916a4a8480b40c38772022c02183190236147446b40b5839a074450d40aba8c23912054c23d0062)) (q (ReplayFast.packedGroup 6 0xa8484340a38146072a04fc05d00a20bec00580010aa64d2c056809f032218d40c240ad982e090c182409f88ca4d2c482800b013e490c0e787ef0cd20a9204fc00b072a0f5c9da405d80a20bec016800b18e22bec57c805d15f6002c18380ad066e2b2c4de81cd0189017623280d3039e0efa028c00b00020144021926d0226234c27a847b2526047c0a3805d0322122c082808b05f6441c04f9031033a2ebc3708b59050a036a04fc05100860da2028c1d300ba0604028880d025e051c245810501160bec005809f062a00b41ed8635009603446ce90651105027e04f81d300ba06040288bdf101a04bc0a381910916041404582fb00160da425684a3017e194c22c9031276e508c2e140bf8c6a00040ce8baf01b6220c97f8e06813f102c1b4834d0682074c02e818100a22f7c27a880d028e022c17d800b000202fc31a92551056149c16082570096027c1e486ba80bb05940f6814702ca028c02e808b0016000418c81490d8e067c14041a986fe28da0cfc1a5001600042e3847b0a620e442748a2082930414045831900ba002c000814902ca441438484f508f60d3417d8635033a076415d86e082cb017404581788293010c02e808b02f2028c1b4810503a606ac0d28043001600049498d4f11ae147c0f2405d820a002c0e9815b005a064c1a082f7020a022c1a881d302b6064c1ef840b160e214c25882fb00960174a5083f9221242940a392ff01ee23ec16740b9870e0df41018296804b00942048000804b02e48f380010172009401e800b1a210096012810980aa2f9a012c023004a03a60248397175a28f45d240b9802e000426884d3004602e402a858520ee01241cb8bad0efe2e9205cd289049d005e00b80b900e3008c3ed4017817201c400b802300aa09c42b0926d045a093c5de86671306197c13940c79e9a087c06340b980e2005c02a80f900e201544e94087804a0002038c6350d5207cc0004017802e01c415a84f1281201546c782530002005c03882b509e20ac40ef90d3284a06bc033825f0ec61b249ca407181ca03a402a93df0001009602a8376802f00049d5805509aa002c08d8385029100564378ce5114500466c18aef1fde197c7f44001804a008c00094891b1e01c4008802500460004a4484012745004603880250002008c043801500221c1c02a824100464d640b2801704390056012800107ba008ca448071089a0154043824100be474c6f583e107a604f405c822d17ce237c3e18067002a15f205cc023142d021e01280010046021c00b80ed004a0592043c07100aa4cbc04a8afb01da13ac0d8407187ba042403883e107ca0d7a038c02300e206f46a180250002522402a83e507ba3d5c084813d045a0904961827f0e3e0b4c11d85ab049101c61f2802514ee0f841ee8f571ece248c0b8813d11b9000601280230fb601540008241004606f40388d430b3e16bc012869d0d4a2eac1da83b306c6100c1e983e5044202e40d4808700ce23e205cd07702f209343444071804606f402a80010482167c2d7802d004a474c0df882300aa09042a1836300be474c364819f20820aac862834e8003008c0de85610002025413780b907ba04241ff88228003008c2b08025037a2be457d83dd07ca0f4c1f78055004605fc0848f511a963d7c7b98e2307fe01c41288f8d12161e743d383bd0ad615b40004025804a37140e8402583a201540da802517ce03e419d91f6804b0f741f081d1068e009413881ac836b16cc2d1805503a20d1c012827107620f841ee81b5035b03b411681ac836b01540da41d1804606f40e8827d2231074601185b30b4606f4012805504b21b5c2eb947903a20ec49e593ec83a301540e880230b66096429986d10b6a1c1c5d5425980460f741f283e10b6a1c1c2d985a303a2009422e87fd04b609645de835f051e151c10e82e50095096601183dd03a208b4012845d0b0a096413187b105a20b8417e8c4084c709c402a866684b30f742da81d1045a09c402a82590c460bc43334259804a117401180551eaa1ec439a8d1305a1087602a8241043a37920e8c0ed004906d605b8be6835b33e42a240b7807a0b22012c0b7004600942b081ad012a2bec0d8c023035a025457c801100aa0f841f283dd0362230c084854d07263d441d79438835b008c13781bc804b16cc02a802504820a6c08f83cb002202dc02a8bcf03a1009605b802300aa16d4008870704b20fec6a180250da214cc5d54025804616d40088707016e09646a18025036a06b43fd83911ead09662d18deb23a6017c2a183c9033e11dc1d1419f8bb64f9205bc263016e16cc02a85a307ba0eec1548f56816f098c01180550482019c0de83e107a60f942da8011033e0d7c05b825906a5087602a8241043a474a131c0231b1e098c2b043fb804606f20ebc02303ad02b60568aca87af122c0d283d680370ac4159801b1b950cc60978141003e1c741f3832b1019036606c8e5a84cb0c342a785490d7e2702101c1cd0661023e0d08ea11e4a2794047419584061d2c3d381950d1e124479992a51ee90656101874d207e4aac95a8f2882fb01541a983190186438c0ca80a914410136026817c84b7099412d419f84ca067a05ac04d01690d9e1328366804b013401243f9809a31920d7c265035d0246026809081d7013407542fd809a0bf2197c04d065d) (ReplayFast.packedGroup 6 0x8c004801305f6102c6f585310095008e00480330026008c023847b00a6022c01886fb06b20d4c01c81f91fee2d6201cc03300460482018c009002611ec0458033008e2504011821501a200c409040098126004c004803900da004c045847b012600cc01180b28013004c04b8afb008e1044036808b0172024c026800905fe32749bd84eb00861bc4205809129320dcc0b78ae28013025c049841100260de4049806d04e20024081838b012e04f485381168013040c1c580330026008c205800907d9025e04a806d0026022c23d80930066008c04b80b385fe046c83390e9098e1b1c0c640978026024c01c406d8126104404b806d0166030c4ad887a8187004c2088afb02222ab423280c48167004c2088093012e01b4061804714ee117409e80b315f6044455680c58de205bc2058aa6816700cc01185df02a208d4119802f02e219848538209041a0b2c1668103016620b48e08e9681872ef454f8b2506e203ac23280dd20ce43a443d80a70c9a4dbc3fa40978062011c1744093812e024c018808b017f01741ac40978116024c02e8031023e00cc011840b16ba0cc414040938026022c0498051069e10440198023056e02540c38bd11561024e009836909ea011c23d812f0116102c02683e705f2022c0a08023050e223c406860f06a6042c0b4409195662b1c56188af159501ee1ed8eaa809b00cc011804c8087117457f8afb23ea1194a1c40338026022c208897308f600ec044807b08ba051c09e80930086269c5f38bbd0066024203dc3df00261c14061807b0bfe3d5a03dc01312e6030c023808b082201ec17d803b08f60f7c1f1813b0a5202540a0806b009e2034205870502fa0c9c1b481270ae603ca03dc01312e611ec1ef83e307aa011c04584110e0a030c01180931eae4a4c17f835323ea043421c819a80e7258c8184043818618d2019c9751749004e019807b008600cc120801307be030c05f84110076014c0a783e307aa0f342be8f6680670144009832f22d600ca02bc1031002218a019c2390026030c097814100a212c401983530816302c1f340138026011e028807a8027011c009404da8262d72023c047009a036a009c013008e010ca0981d700ae0d62023c013018a1b94021941303ae104415b80230716011c06b814f0816090403d809702062d745978785077205bc199404d8086004ca0981d7004601445ae40478086004ca0981d7004601445ae804c8027004c023807301b745ac02182fb00a2012c5a488c106b101ce0218047002610440a7806d042e0a9c48d813d11ba0b1c07a404da2d6008c02883590df649c41ed81f0808f004c8b58043017e49c41ed835f25520d62009c043004601cc46080db0502018c08a801307b605541af840b078a060a009c11500c6008c14080430026102c1e2804d24e22cc2009c11500c6008c20880730502010c06d88c1056e02fc17d8051025e050409d85e7024a0d4c0d7832b0026203420c927107b60fdc0b3840108b2270c5d287012346011a08ac02300e60a0402180db1182015c028812f0282179c1a981af0656203420583f680e7048c01182810b96173c02182b700c604548b483c513be0c940398077260605542208b308247008c14085cf0d92010c05f8bab022b04bc03181410f160f1419581c4821b0f540ff403380ba20341268352802b063c1c282a2801300e4081838b021a00e4049800902060e2c0118ed31cb60b8c3d280330db2005440040339cb611ec0818093006600e41c481150e5e0e7427882b51432083208ac7230e6e045462791a08013040c1c580231da600cc0298deb00d600f472d89a1022a05c417180090e8d043601e813d13962cea019c033129502ce01185df01663b2496b8ec08167008c2ef8801046a4b5c0c040938076272c01c810307163d1a01cc4e3007215840008743020629347a985f10bbe4b5c6658f4901660f445a640398ac2000408185df0316030c74f810d07c600e45a68ccb1ea501be037874b0ea240543d3872125ca357c04985c908862112081c0111e89027e116926d04d1016e34782cd013d00560a881710cc10046091813d02ea016c936824124da0c0c7a683db07be0f3c0c28afb09da00540818010830b49b402d809483033c3c76082311f7905d65688f5282cf07141fe848682cb119c8b9413982720f1a0aec1c914f9056e16d8174800f00ec003415582620d9a02cc1bb00b1052e01189cc829304141d440198dae0702007c019001d036e01193cc81af475c06240d180464412062c02304c102fe011921e815b008c11d40a3858a035a02dc3dd00b5016602c80d0813f144c82881eb228d017602e80510ac208fc02ec09f00ba04141ed81e2813f01740a3805100163d5c0de840102a90176016805d00a20bec005809f060e0a2c1b787930f2a209440980a30aa602b41c0834b04ca0c2a056c307039a08a438740a385160dbc3ca881318c60d840bf891d143a07345c682d9185d027e18c805d00a20bec482809f05fa028c056816718ce306419a891d032e292c5c885b90dbe1c3a056c2fd03a602b45248c15063e07ec2f18b7d17f647ac05e82050d1208dc0ae875d053e3032056c2fd177a074c0828ff11bc61e5c3c7848b091a1cac3c18193034a052c0ad8c5f04ea275c3cd91e117e205fc0cb89f7129a0c8419185bd0b12))) (q (q (ReplayFast.packedGroup 6 0x9c400883e5007604bc0a084b10992005400980ab019e00ac06a802d02d60e7c089803712561494095401584e200540828041074a0e6c03a8440802b04f4008c025015a09c40098f311ffa143c00889e9149a0114039838d0f42202c01387430d3203a48e08bd107da09c45de8847002a2f9a013c045055e009a039c045004e02b47fe922f0026197c1579230808b02b47fe922f002601cc13880450cbe02fc9184045802227a452680ad1ffa004c2878f3100e609c41c687a1101601143a1869925fe03a2022c07304e202fa013c01113d248bc00983ad246500460568ffd1e6248bc009807304e203cc0ee926d2466004432d831706260dd45de8afb012a010c1118225020a011401340f3a4da02b47fe8f31245e004c03982712466196c5de835925fe041407b4073815a03cc9178ffd00e627a407e865b24da4c1207ec10b015a00b45de80fd07ea0532085c0f300e627a4056926d003101ce0798013015a3ff42878f31005a1a341388a4d071a1e8440580730c4e180c07492f901fa4532039c0ad01e63ff491780130cc600b432f923100e603f40a6846507e503f60798f31005a09c45e892f90626211a039c0f3002602b47fe922f0cbe48c4526850f071a1e8440586631e621a34138862d28c617f40748bd1196a211c039870081e7000435781f2815b02b400b811301e503d6144836481e7004c9199271075a27a2075d14d0c6902b691780ad0edd03a674e82791c2d000e7be8e6b19aa3d8c7ba8f430c0e000c21240e38dfa0a4206ec2bd058e007474e40dba23200c206ccda10061035e116803881a305fc0684009801203a2024c009009103460048af8818b00245aa40c380120bca05dc00902b102ce0048162816300240ed40a380120faa04cc00916c1025e004913c812700246df409180122922047c00915c1022e0048d70810700249d4407b80124e5a037c009150101b60048ba280c700241a2405980120cf2028c009181d013e0048bca809b00244984035801224d2017c2cd00b100661ef801187b600bc00c8a4f0022272404f8ad1002600bc7138f89051a014200cc13d17ce006401a80d9177900d61ef804f003200bc04f8ad10026004401a815515f61974a218ffd009900d6004804f005e2b4447b809f002234cc00c813d17ce004c798828115c209040d7820501060f6c1af8a77006a06547108f2d1ee205b4037404f813e00bc09e8be715a223dc908403f804209ac136828902bd0066017813d17ce027c56888f71cce013c00c8271260a514c00382c302a90066017804f00c6027c7c6813d1cce050c0988be715a223dc01f88411ef60e4427284e90622484400480bb0032432c9e781bc809f027c7c6802f027a399c3a2874b0eaa050c0988ad100222f7c29881e9009e3c1c7b4856f04220b5416982831e7e0ae4a29884120ca3dea017c07b1d5a3ac4017808b1d4e3aa474f865d07ba004c3478509013e0f7c57d83ab0482380475191c300da3a92045c0b11d5a3ac45f38e4500f63a7c04583df1c01022e32e817101fa42ac40f86290d1e2b44009402f9d5a3a7c758865d0a120f7c1ed8e011d56022c75383dd00261a3c1e78ea5027a2f9c7229471005e028c3148e9d1036508c3d382ee81173ab41ed8eab07be380474f8eb10cba142409e8eb117ce391431591030c2101b6300856708da0fa43dc880b0f521f8c313841f08c24212034c06500b2278c3b08be7075a051c19c405997ce01947c680591ec60eb40a38f8480cb2f9c11f803880b349b40328be71f1a3e1407b83ab0ae207a418a8141025e41949f78059038901960a38be680a30f3c7ba404d806a3e3403483cf07b63dd47c4828d02e205ea00dc9dd0035010e0d980f706320dd412e4033801209c41a48099014200cc00e8113238e0c641cc804307e202542928af915f604ec023c54d0e75010e1a680330d461a6c50c8349013202841cc831905ce011c089801d04f6015434682710026010c7698028808f3fcc84b80e3026e0edc11340298342023c01485691d2a395c9e08f20808700cc0509190806700cc02a803926d100ce13d8349014200cc18c82ad011204040048049007202541ab86cd15c900e6004856080670d2413d80a100664cbc00490e505f6404c025403380120c641028089223200cc14e82f28067002409b813f0c4a06f200dc2df003500c600481bc80531444823883e8047041409c4013802604f475780131f0600a47b0926d1f16008c7c7865b027627247a940239f0600a40118f60805300240198f5300623e3c75780390a3a010c11780291e11010e757835b24263d02019c13b002500c6009803102763d4a018c0311e1201947574031802600f402983ad00d608f47c54023a516004e018801300463e0a009c009002608b40198561138900ce00480311ec24d8c01c40139d5e00c47b08e6900263e0c0198039875a3e2a019c113131e3e3a009c0311ec23abc28c8e69028e3d4c69980130ea100c6734926d1f1600c47a9927119b23e3a018ceaf24da3e2c0a38f8324e22d047c740138f46004a011c00900261e943a98e691ec23abc28c80230226051c7c78f53271e1d144e3822d1e1213d43bc897f0509008e7578e691f1624240a38f5280273d8473490371f1e044c0dc8f8a8013008c004801300a2022c01880a9007100c600481c30027) (ReplayFast.packedGroup 6 0x7400a802b00020504097822d290e014c2e2813b00360174006401b80aa006a006c05501ee03c40c48769065a4424006401d80a608b400a801f005635bc010828910ae203200ac13b00aa08b40158003013e001410580130a260054016803106b21a3400e8028806304ec0a08043000100b6000813b012a044c032402b800207dc116802b0532008e029808f00d600f4011815680570004116847b00720254029806b007a055c6608a36804f08b40474021805a050409d8001002a0c4c0104023828204ec18983490002008666291090085001611680d7000900560088003001602d4062801512b6026a00ac011020e0002008c0910072008457280030002301c03d830d002201444c08985002a081486a875b0eb220a440880230bc90046603801100022b940e7830d01a60122011c30d0bd2099435f85bb0b7a18743324011863e0084194800306da018c01c8ae500020c34011831f00020c34031805d069a0c1431a8010804702e406940218042008c0058a8880470084024831f000e30643748ae5038e178c4c44021801601245728a8506aa071c23a8860802b0254572400f993e092c650400997ce000600780010012459c5d2400f80022ef40058409016100260048049072e28f45d64009881200061cb800f000204042e08bb9039e079a000c009002a00041a38015177229f42498349177d00260078bb900121e5c3f9882f08ca2ef2004c009005a003c5d28bb90dea0572004c02114fa005400482dd000100865dc8ba522b62efa004c00f174a2ee45de8ac50a9e4cfc4ba88fb0d2100065dc8027002a008c0108bb9001e443c3f8881300022b145de89ef175a0d1c189800880470364010c015004600845ce83491772009e86f8ba48043008c5dc800f221e1fdc3cc8015004229ec1a38026804300545dc800f221e008c48787ed103a41ec3f58283039e1bd48ad8ba506762e4c5de86730042467c34b909d2126190431f9086804f20f45d240239772008c5d288ef1bc500863c186f50041008e00a833b1772003c88787ed103a41ec3f58283039e0d1c1a48bbd0c8a1e0c5dc800f0dea2efc48f8a7d173e00868cf8673249a1a5c0d3909d0c4242e43018276802b000c590400f800603145dc800f174a0d24027804d006a016419d834700da04cc037400f97722ef4232943c80130774138833b223202f400782a304f6095442a862f10b2359408c83c3252600641094007894e001c2da8003018a001c02a83770016083c2c28b39016602ba003c0610dfa45cc00380cd00160054358809d03e2102403e800900420fb40198315048a03da010c71108fe01fc0a2401588121bf4003816500fa1a6c23881130c71001e0038061081200540898241012a02ea00ac007002a1024030807d0dfa45cc358809d048a00841f6871108fe01fc0968bcf1069008600586fd000e005420482450d62374403091730112030407180a10526008c10680c2802b43a4833801d21c5001e00a800700fa018420480a90042086437e917300ce008c0348008800f01f437e801509ae001c116816523a6000c02b40078dfa001c07f8bce802b001c37e80150d360d7200ad0e30029001e08d800680431bf429383d8800f001c17a801d0dfa1ac433c867b010600540b9807d0a4d005604e86fd09ea25cc2988300800f438c328801500c244d404980071ea1005601386530436005487185250042147411682eb03de000c346891b02c22ef4009804703f9008687180150a4a0084013c6fd027a45ca010c22d05d62ecc0874015a1c6193431b40118a9e1782003c1e10091000e00180870006012400a80130b1a001c8a6801117ce2efa008c003000e03aa001c0490006005413881790636004408980710026279c5e88ffd0b16163407480f701be518a008c003002a09c40088f3100aa052c08488c901de2ef2008c00704e205e41928015004200440138a190a86150400c857b009500460018011002a09c40aa8143026200fc0ad91c70e86279c9828cd91ff9009e00a827102f20c94010832d065600449fe81430019008612090e9012a0bfc5d98ac4800f051c0084003804e00c40038271000602f4010811d10a60232001c3ef04e20f9400980490b1a009c00383df0022117400a89af197a4a140db80a309ce13dc18d8325005a244419f83c1086e11a421d811f0c6e0f8c07b80030846349c5de865d0149008605e85db14b60c72003c271002200841f28011002601242c6845d04e2036c003802d0145009e13880110043002c003401180220f7c138801107ca004c01d80cf004e008401580791256144400a81a10ee602ac1c6879d0f4e23641d082ed045a080474a8ea5075a0e9c95894530eae0fbc8634021804205241e04027802a0044138803b073e04bc0a084b1099200b41ef80270182002c0c8816b101a0f9400980371d4239747ae8513008200bc0428f628083005472e8ea104e223f408992bf011603d41c7809513ca366201bc271028204bc01380110076033c258802b01aa13240058191005a05ac1cf880d014e0f940098015071614440d0838d0f4a1e8439b880b01f6391431a8e6505f6022473580490d1e091c61982671cb2524447383131811009e008803b04e2033c0978141096200ac06a84c902d60f9400980150156009c0fa83df0a1e24ac0348b26804f)) (q (ReplayFast.packedGroup 4 0x543ec80cb01c206645f680288063003409e803d0252041409a80e6803f007c006813b027a000401285431bd6474c02f803d01f2039408c807726b208ac0bb8294803f0034018801f004d00c6006813d004200041d6802d012e04ec09494950191007e9368012801b007c089800c80573d341d3802a803f0034938801f005a009c1d6814700410036000806907be03dc006801f8002007c5f3801d01ba18d2017c11317cd00160028080805b0014756402b800a3afa014c2890201009e0028ea080430014754401f800a391200ec0051d3d006e0028eb4803300147514017800a3b72008c10700210026062854d16860dac51e943d1696102404c400580120014103838b00024a2c09d81d50205004e09d8018800b0024938800907be0014004400d95a2277418a82b309d20e42002cad100020014009802f1bf60f3c1ed800d051a3992004c0170012051c09d800101ee0e0c08981a8802f002409d800106f601a2004c0090006000400288011b2a199a004c0b706f6002200ac2d7034500367308f7100b63dd2002c22d002a0014029800d0056004423d806b007a00041848be71aca2eca002c22d000a03b400b4005801a08b4015801100060014140801301ae03140138f2f1ea2388c184830f106e24741b5401581ae0252006c02d000a) (q (ReplayFast.packedGroup 3 0x3c0104005828e000c000800d08ba00b40028008802b00141ac4013800a4d12008c005011d003e002895a801b04f40174005801a001401c802d003a03440028001002200e4016827100460252006c147000a00e4016802101a20eb404f8026800b004c089800d02760014000800d0026025c1a1931f24da04f4063800f0062005a009c00d002604ec945813d002a3d5a009c00d027a00640098f568033003409d8015802a0902002c01f001a04f401080190106001200bc3a70056005c15f801a8033007c00c800d027a0084012926d074e009a012c1530019007e31a801e802b0034012805f027a00f409d8129026a) (ReplayFast.packedGroup 1 0x8007000600e4008863500263e32000c00122ce0012003c0070003000c0048001028e001409e8156800b0014003800b0029001600280030013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29599 : (runProg 6 (evenMask 217) (s29599,get4 s29599 0) p29599).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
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
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 43] [30] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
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
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h36 h42 h68 h76 h82 h88 h90 h94 h100 h102 h104 h106 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29599 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3774,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z888,Z4772,Z888,Z888⟩,⟨(R u104 Z2010 104),(R (R Z5733 u42 42) u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2920 49),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4044 u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z5112 u90 90),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2342,Z6063,Z2342,Z2342⟩,⟨(R u127 Z3162 127),Z7164,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4342 u42 42) u106 106),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1398,(R Z5301 u124 124),Z1398,Z1398⟩,⟨(R u113 Z2539 113),Z6255,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3298 127),(R (R Z7314 u24 24) u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u94 Z707 94),Z4537,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5487,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2745 113),Z6475,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3579,(R (R Z7558 u24 24) u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3854,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z961,Z4798,Z961,Z961⟩,⟨(R Z2105 u42 42),(R (R Z5820 u42 42) u106 106),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2976,(R (R Z6955 u24 24) u88 88),Z2976,Z2976⟩⟩,⟨⟨(R u102 Z292 102),Z4166,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1242,Z5195,Z1242,Z1242⟩,⟨(R u102 Z2382 102),Z6120,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3214,(R (R (R Z7205 u24 24) u82 82) u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4396 u42 42) u90 90) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1470 u30 30),(R (R (R Z5333 u42 42) u90 90) u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2572 113),(R (R Z6350 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3378,(R (R Z7398 u24 24) u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z734 15),(R Z4642 u124 124),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1814 u100 100),(R Z5528 u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2788,Z6556,Z2788,Z2788⟩,⟨Z3637,Z7624,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4855,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2193,(R (R Z5842 u42 42) u106 106),Z2193,Z2193⟩,⟨(R u63 Z3023 63),Z7035,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z353,Z4210,Z353,Z353⟩,⟨Z1296,(R Z5224 u90 90),Z1296,Z1296⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6162,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3244 63),(R Z7230 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u76 (R u68 Z608 68) 76),Z4438,(R u76 (R u68 Z608 68) 76),(R u76 (R u68 Z608 68) 76)⟩,⟨(R u94 Z1534 94),Z5370,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u113 Z2635 113),(R (R Z6383 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3458,(R (R Z7499 u24 24) u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4670 u42 42) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1897,(R Z5573 u90 90),Z1897,Z1897⟩,⟨(R u63 Z2815 63),Z6607,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3682,Z7666,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z172 68) 76),(R Z3996 u90 90),(R u76 (R u68 Z172 68) 76),(R u76 (R u68 Z172 68) 76)⟩,⟨Z1064,Z4898,Z1064,Z1064⟩,⟨Z2248,(R Z5868 u124 124),Z2248,Z2248⟩,⟨Z3091,(R (R Z7087 u24 24) u88 88),Z3091,Z3091⟩⟩,⟨⟨(R u65 Z434 65),Z4282,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1370,(R Z5256 u124 124),Z1370,Z1370⟩,⟨(R u49 Z2518 49),(R Z6200 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3262 127),(R Z7278 u82 82),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4492,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5412,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2698 u100 100) u124 124),Z6411,(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,⟨Z3524,(R (R Z7529 u24 24) u88 88),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z792 79),(R Z4714 u124 124),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5648 u124 124),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z2860,Z6675,Z2860,Z2860⟩,⟨Z3745,Z7788,Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3817,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z925,Z4780,Z925,Z925⟩,⟨(R u104 (R u102 Z2058 102) 104),(R (R Z5737 u42 42) u106 106),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u113 Z2940 113),(R Z6913 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z247,Z4126,Z247,Z247⟩,⟨Z1167,(R Z5146 u124 124),Z1167,Z1167⟩,⟨Z2347,Z6080,Z2347,Z2347⟩,⟨(R u127 Z3166 127),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4360,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1405,Z5309,Z1405,Z1405⟩,⟨(R u49 Z2543 49),Z6283,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3317,(R (R Z7318 u24 24) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u94 Z711 94),Z4544,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5493 u42 42) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2764,Z6490,Z2764,Z2764⟩,⟨Z3595,(R (R Z7563 u24 24) u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3862,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z967,(R Z4818 u90 90),Z967,Z967⟩,⟨Z2121,Z5824,Z2121,Z2121⟩,⟨(R Z2988 u42 42),Z6973,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u15 Z308 15),Z4176,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1273,(R (R Z5201 u42 42) u106 106),Z1273,Z1273⟩,⟨(R u102 Z2389 102),Z6131,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3220,(R (R (R Z7210 u24 24) u82 82) u88 88),Z3220,Z3220⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),(R Z4405 u90 90),(R u76 (R u68 Z593 68) 76),(R u76 (R u68 Z593 68) 76)⟩,⟨(R u94 Z1480 94),Z5341,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2594,(R (R Z6362 u24 24) u88 88),Z2594,Z2594⟩,⟨Z3395,(R (R Z7403 u24 24) u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4650 u42 42) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u36 Z1821 36),(R Z5539 u90 90),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u102 Z2793 102),Z6566,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3644,Z7631,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3895,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1032,Z4877,Z1032,Z1032⟩,⟨Z2218,(R (R Z5846 u42 42) u106 106),Z2218,Z2218⟩,⟨(R u63 Z3037 63),(R Z7041 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R (R Z378 u4 4) u24 24) u40 40),Z4244,(R (R (R Z378 u4 4) u24 24) u40 40),(R (R (R Z378 u4 4) u24 24) u40 40)⟩,⟨Z1303,(R Z5230 u90 90),Z1303,Z1303⟩,⟨Z2477,Z6168,Z2477,Z2477⟩,⟨(R u127 Z3250 127),(R Z7236 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u76 Z614 76),Z4454,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨(R u94 Z1541 94),Z5391,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨Z2654,(R (R Z6388 u24 24) u88 88),Z2654,Z2654⟩,⟨Z3467,(R (R Z7504 u24 24) u88 88),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z761 15),Z4680,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1906 102),(R Z5583 u90 90),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2826 63),Z6619,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3697,Z7682,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z184 68) 76),Z4006,(R u76 (R u68 Z184 68) 76),(R u76 (R u68 Z184 68) 76)⟩,⟨Z1071,(R Z4903 u124 124),Z1071,Z1071⟩,⟨(R (R (R Z2289 u100 100) u106 106) u124 124),Z5902,(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R (R Z2289 u100 100) u106 106) u124 124)⟩,⟨Z3095,(R (R Z7093 u24 24) u88 88),Z3095,Z3095⟩⟩,⟨⟨(R u65 Z446 65),Z4290,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1381,Z5263,Z1381,Z1381⟩,⟨(R u113 Z2527 113),(R Z6215 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3266 63),(R Z7285 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z669,Z4500,Z669,Z669⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5417 u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2707 49),Z6432,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3540,(R (R Z7536 u24 24) u88 88),Z3540,Z3540⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4724 u124 124),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1969 102),(R (R Z5689 u42 42) u106 106),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6683,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3756,Z7843,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3828,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z940,Z4788,Z940,Z940⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z5748 u124 124),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u113 Z2952 113),Z6929,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z269 u38 38),Z4138,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1176 u88 88),(R (R Z5175 u42 42) u106 106),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2358,Z6096,Z2358,Z2358⟩,⟨Z3198,(R Z7186 u82 82),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z529 15),(R Z4372 u90 90),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1425,(R Z5313 u90 90),Z1425,Z1425⟩,⟨(R u49 Z2547 49),(R (R Z6296 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3322,Z7338,Z3322,Z3322⟩⟩,⟨⟨(R u94 Z717 94),(R (R Z4622 u42 42) u106 106),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5508 u124 124),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R Z2774 u38 38),Z6539,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3615,Z7568,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3868,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z974,(R Z4823 u90 90),Z974,Z974⟩,⟨(R Z2130 u106 106),Z5834,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R (R Z3012 u106 106) u124 124),Z6980,(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z331 79),Z4186,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1282 u90 90),(R Z5206 u124 124),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2401,Z6138,Z2401,Z2401⟩,⟨Z3224,(R (R (R Z7214 u24 24) u82 82) u88 88),Z3224,Z3224⟩⟩,⟨⟨(R u76 (R u68 Z600 68) 76),(R Z4409 u90 90),(R u76 (R u68 Z600 68) 76),(R u76 (R u68 Z600 68) 76)⟩,⟨Z1490,(R Z5350 u124 124),Z1490,Z1490⟩,⟨(R u49 Z2610 49),(R (R Z6367 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3415,(R (R Z7409 u24 24) u88 88),Z3415,Z3415⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4656 u42 42) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R u36 (R Z1844 u4 4) 36) u40 40),(R Z5562 u90 90),(R (R u36 (R Z1844 u4 4) 36) u40 40),(R (R u36 (R Z1844 u4 4) 36) u40 40)⟩,⟨Z2797,Z6579,Z2797,Z2797⟩,⟨Z3658,Z7649,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3927,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1048,(R (R Z4884 u42 42) u106 106),Z1048,Z1048⟩,⟨Z2230,(R (R (R Z5850 u42 42) u106 106) u124 124),Z2230,Z2230⟩,⟨(R u127 Z3062 127),(R Z7050 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u104 (R u68 Z392 68) 104),Z4252,(R u104 (R u68 Z392 68) 104),(R u104 (R u68 Z392 68) 104)⟩,⟨(R Z1311 u30 30),Z5236,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u104 Z2497 104),(R (R (R Z6179 u24 24) u82 82) u88 88),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u127 Z3254 127),(R Z7254 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4462 u124 124),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u94 (R Z1548 u90 90) 94),(R (R Z5398 u42 42) u106 106),(R u94 (R Z1548 u90 90) 94),(R u94 (R Z1548 u90 90) 94)⟩,⟨(R u36 Z2666 36),(R (R Z6394 u24 24) u88 88),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3495,(R (R Z7509 u24 24) u88 88),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z768 15),Z4694,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5604,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u127 Z2841 127),Z6628,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3704,Z7686,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4026,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1076,Z5069,Z1076,Z1076⟩,⟨Z2303,Z6042,Z2303,Z2303⟩,⟨(R u63 Z3127 63),Z7102,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4298,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1388,Z5267,Z1388,Z1388⟩,⟨(R u113 Z2531 113),(R Z6222 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3270 63),(R Z7289 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z689,Z4510,Z689,Z689⟩,⟨(R Z1629 u30 30),(R Z5427 u90 90),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2727 113),Z6448,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3560,(R (R Z7542 u24 24) u88 88),Z3560,Z3560⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4751,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1999 u40 40),(R Z5700 u124 124),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u104 Z2891 104),Z6691,(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3832,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z950,Z4794,Z950,Z950⟩,⟨Z2083,(R Z5752 u124 124),Z2083,Z2083⟩,⟨(R u113 Z2958 113),(R (R Z6947 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u102 Z283 102),Z4146,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1181,(R Z5188 u124 124),Z1181,Z1181⟩,⟨(R (R Z2373 u38 38) u42 42),(R (R Z6114 u24 24) u88 88),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3208,(R Z7197 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4380 u90 90),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R (R Z1442 u90 90) u124 124),Z5323,(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R u49 Z2551 49),Z6319,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3327,Z7389,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z728 15),Z4632,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1791,(R Z5517 u90 90),Z1791,Z1791⟩,⟨(R Z2779 u38 38),Z6548,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3619,Z7577,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3876,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u68 Z1004 68),Z4851,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2135,(R (R Z5838 u42 42) u106 106),Z2135,Z2135⟩,⟨(R (R Z3016 u90 90) u106 106),Z7028,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4197 u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1287,Z5217,Z1287,Z1287⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6148,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3237 63),(R Z7223 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u76 Z604 76),(R Z4418 u90 90),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1499,(R (R Z5366 u42 42) u106 106),Z1499,Z1499⟩,⟨(R u113 Z2624 113),(R (R Z6372 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3451,(R (R Z7491 u24 24) u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4662 u42 42) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1892 u38 38),(R (R (R Z5568 u42 42) u90 90) u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2806,Z6591,Z2806,Z2806⟩,⟨Z3666,Z7657,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3978,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1057,(R (R Z4888 u42 42) u106 106),Z1057,Z1057⟩,⟨Z2240,(R Z5860 u124 124),Z2240,Z2240⟩,⟨Z3084,(R (R Z7082 u24 24) u88 88),Z3084,Z3084⟩⟩,⟨⟨(R u1 Z415 1),Z4264,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1363,Z5247,Z1363,Z1363⟩,⟨(R u49 Z2509 49),(R Z6188 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3258 127),(R Z7262 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4484,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u94 (R Z1552 u90 90) 94),(R (R Z5402 u42 42) u106 106),(R u94 (R Z1552 u90 90) 94),(R u94 (R Z1552 u90 90) 94)⟩,⟨(R (R Z2694 u100 100) u124 124),(R (R Z6399 u24 24) u88 88),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3510,(R (R Z7523 u24 24) u88 88),Z3510,Z3510⟩⟩,⟨⟨(R u79 Z788 79),Z4706,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1960 102),(R (R Z5634 u42 42) u106 106),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2850 127),Z6663,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3721,Z7767,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4034,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1095,(R (R Z5095 u42 42) u106 106),Z1095,Z1095⟩,⟨Z2328,(R (R Z6047 u24 24) u88 88),Z2328,Z2328⟩,⟨(R u127 Z3151 127),Z7132,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z476,(R Z4308 u124 124),Z476,Z476⟩,⟨Z1393,(R (R Z5295 u42 42) u106 106),Z1393,Z1393⟩,⟨(R u113 Z2535 113),(R Z6232 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3274 63),(R (R Z7293 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z702,(R (R Z4526 u42 42) u106 106),Z702,Z702⟩,⟨Z1659,(R (R Z5447 u42 42) u106 106),Z1659,Z1659⟩,⟨(R u113 Z2738 113),Z6463,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3572,(R (R Z7553 u24 24) u88 88),Z3572,Z3572⟩⟩,⟨⟨Z878,Z4764,Z878,Z878⟩,⟨(R u104 Z2004 104),Z5727,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u104 Z2902 104),(R Z6884 u82 82),(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3810,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z889,Z4773,Z889,Z889⟩,⟨(R u104 Z2013 104),(R (R Z5734 u42 42) u106 106),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u49 Z2921 49),(R Z6905 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z238 65),Z4046,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1129,(R (R Z5120 u42 42) u106 106),Z1129,Z1129⟩,⟨Z2343,Z6068,Z2343,Z2343⟩,⟨(R u127 Z3163 127),Z7166,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),(R (R Z4344 u42 42) u106 106),(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨Z1399,Z5304,Z1399,Z1399⟩,⟨(R u113 Z2540 113),Z6271,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3299 127),(R (R Z7315 u24 24) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z708,Z4538,Z708,Z708⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5490 u42 42) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2750,Z6482,Z2750,Z2750⟩,⟨Z3589,(R (R Z7559 u24 24) u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3858,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z964,(R (R Z4806 u42 42) u106 106),Z964,Z964⟩,⟨(R Z2107 u42 42),(R (R (R Z5821 u42 42) u106 106) u124 124),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2978,(R (R Z6956 u24 24) u88 88),Z2978,Z2978⟩⟩,⟨⟨(R u102 Z293 102),Z4168,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1248,Z5196,Z1248,Z1248⟩,⟨(R u102 Z2383 102),Z6122,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u94 Z3216 94),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4400 u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1471 u30 30),(R Z5334 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2573 113),(R (R Z6354 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3380,(R (R Z7399 u24 24) u88 88),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z735 15),(R Z4644 u124 124),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1815 u100 100),(R Z5529 u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u102 Z2789 102),Z6559,(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3639,Z7626,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3884,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,Z4856,Z1023,Z1023⟩,⟨Z2197,(R (R Z5843 u42 42) u106 106),Z2197,Z2197⟩,⟨(R u63 Z3024 63),(R Z7037 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z375 u4 4) u40 40),(R (R Z4226 u42 42) u106 106),(R (R Z375 u4 4) u40 40),(R (R Z375 u4 4) u40 40)⟩,⟨Z1297,(R Z5227 u90 90),Z1297,Z1297⟩,⟨Z2454,Z6163,Z2454,Z2454⟩,⟨(R u63 Z3247 63),(R Z7233 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u76 (R u68 Z609 68) 76),(R (R Z4442 u42 42) u106 106),(R u76 (R u68 Z609 68) 76),(R u76 (R u68 Z609 68) 76)⟩,⟨(R u94 Z1535 94),(R Z5371 u124 124),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u113 Z2636 113),(R (R Z6384 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3460,(R (R Z7500 u24 24) u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4672 u42 42) u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1899 102),(R Z5576 u90 90),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2820 63),Z6611,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3683,Z7678,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),Z3998,(R u76 (R u68 Z175 68) 76),(R u76 (R u68 Z175 68) 76)⟩,⟨Z1065,(R Z4899 u124 124),Z1065,Z1065⟩,⟨(R u36 Z2250 36),(R Z5869 u124 124),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3092,(R (R Z7090 u24 24) u88 88),Z3092,Z3092⟩⟩,⟨⟨(R u65 Z437 65),Z4284,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1371,Z5260,Z1371,Z1371⟩,⟨(R u49 Z2524 49),(R Z6203 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3263 127),(R Z7281 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4494,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5413 u124 124),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2699 u100 100) u124 124),Z6412,(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,⟨Z3525,(R (R Z7530 u24 24) u88 88),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z793 79),(R Z4716 u124 124),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5650 u124 124),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R Z2880 u40 40),Z6676,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3746,Z7809,Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3823,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z926,(R Z4785 u90 90),Z926,Z926⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5742,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u113 Z2943 113),(R Z6914 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z249,Z4128,Z249,Z249⟩,⟨Z1168,(R (R Z5165 u42 42) u106 106),Z1168,Z1168⟩,⟨Z2348,Z6087,Z2348,Z2348⟩,⟨Z3175,(R Z7175 u82 82),Z3175,Z3175⟩⟩,⟨⟨Z512,(R Z4364 u124 124),Z512,Z512⟩,⟨Z1407,(R Z5310 u124 124),Z1407,Z1407⟩,⟨(R u49 Z2544 49),Z6284,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3318,(R (R Z7319 u24 24) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u94 Z713 94),(R Z4546 u124 124),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1712,Z5498,Z1712,Z1712⟩,⟨Z2766,Z6535,Z2766,Z2766⟩,⟨Z3596,(R (R Z7564 u24 24) u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3863,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z969,(R (R (R Z4819 u42 42) u90 90) u106 106),Z969,Z969⟩,⟨Z2122,Z5828,Z2122,Z2122⟩,⟨(R Z2989 u42 42),Z6977,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u15 Z309 15),Z4180,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1274,Z5202,Z1274,Z1274⟩,⟨Z2390,Z6132,Z2390,Z2390⟩,⟨(R u94 Z3221 94),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4406 u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u94 Z1481 94),Z5344,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2597 49),(R (R Z6363 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3397,(R (R Z7406 u24 24) u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4652 u42 42) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u36 Z1826 36),(R Z5541 u90 90),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2794,Z6568,Z2794,Z2794⟩,⟨Z3645,Z7643,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3910,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1037,Z4880,Z1037,Z1037⟩,⟨Z2219,(R (R Z5847 u42 42) u106 106),Z2219,Z2219⟩,⟨(R u127 Z3056 127),(R Z7043 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R (R Z379 u4 4) u24 24) u40 40),(R Z4246 u124 124),(R (R (R Z379 u4 4) u24 24) u40 40),(R (R (R Z379 u4 4) u24 24) u40 40)⟩,⟨Z1304,(R Z5231 u90 90),Z1304,Z1304⟩,⟨(R Z2478 u40 40),(R Z6172 u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3251 127),(R Z7237 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z618,Z4456,Z618,Z618⟩,⟨(R u94 Z1542 94),(R Z5395 u124 124),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2660,(R (R Z6389 u24 24) u88 88),Z2660,Z2660⟩,⟨Z3488,(R (R Z7506 u24 24) u88 88),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z762 15),Z4684,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1907 102),(R Z5585 u90 90),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u127 Z2834 127),Z6622,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3699,Z7683,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),Z4018,(R (R u68 Z190 68) u100 100),(R (R u68 Z190 68) u100 100)⟩,⟨Z1072,(R Z5059 u90 90),Z1072,Z1072⟩,⟨Z2295,(R Z6035 u82 82),Z2295,Z2295⟩,⟨Z3096,(R (R Z7094 u24 24) u88 88),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z447 65),Z4292,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1382,Z5264,Z1382,Z1382⟩,⟨(R u113 Z2528 113),(R Z6216 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3267 63),(R Z7286 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z671,Z4504,Z671,Z671⟩,⟨Z1606,(R Z5418 u90 90),Z1606,Z1606⟩,⟨(R u49 Z2712 49),Z6435,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3542,(R (R Z7537 u24 24) u88 88),Z3542,Z3542⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4728,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1970 102),(R (R Z5690 u42 42) u106 106),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6684,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3758,Z7845,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z941,Z4791,Z941,Z941⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5749,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u113 Z2953 113),(R (R Z6932 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z270 u38 38),Z4140,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1177 u88 88),(R (R (R Z5176 u42 42) u106 106) u124 124),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2364,(R Z6103 u82 82),Z2364,Z2364⟩,⟨(R Z3199 u30 30),(R Z7187 u82 82),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4374 u90 90),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u76 Z1426 76),Z5315,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u49 Z2548 49),Z6310,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3324,Z7339,Z3324,Z3324⟩⟩,⟨⟨Z719,(R (R Z4624 u42 42) u106 106),Z719,Z719⟩,⟨Z1765,(R Z5509 u90 90),Z1765,Z1765⟩,⟨(R Z2776 u38 38),Z6540,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3616,Z7573,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3873,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z979,Z4827,Z979,Z979⟩,⟨(R Z2131 u106 106),(R Z5835 u124 124),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z3013 u90 90) u124 124),Z6981,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R u79 Z334 79),Z4188,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1283 u90 90),(R Z5208 u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6139,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3233 63),(R Z7217 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u76 Z601 76),(R Z4410 u90 90),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1491,Z5352,Z1491,Z1491⟩,⟨(R u113 Z2621 113),(R (R Z6368 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3417,(R (R Z7410 u24 24) u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4658 u42 42) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1871,(R Z5565 u90 90),Z1871,Z1871⟩,⟨(R u102 Z2798 102),Z6580,(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3661,Z7651,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3931,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1051,(R (R Z4885 u42 42) u106 106),Z1051,Z1051⟩,⟨Z2236,(R (R Z5851 u42 42) u106 106),Z2236,Z2236⟩,⟨(R u127 Z3063 127),(R (R Z7054 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u104 (R u68 Z397 68) 104),(R Z4258 u90 90),(R u104 (R u68 Z397 68) 104),(R u104 (R u68 Z397 68) 104)⟩,⟨Z1341,Z5241,Z1341,Z1341⟩,⟨(R u104 Z2498 104),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u127 Z3255 127),(R Z7255 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4464 u124 124),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u94 (R Z1549 u90 90) 94),(R (R Z5399 u42 42) u106 106),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u36 Z2667 36),(R (R Z6395 u24 24) u88 88),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3496,(R (R Z7510 u24 24) u88 88),Z3496,Z3496⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4696,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5605,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u127 Z2846 127),Z6656,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3706,Z7759,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4028,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1082,Z5070,Z1082,Z1082⟩,⟨Z2304,Z6043,Z2304,Z2304⟩,⟨(R u63 Z3128 63),Z7104,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z455,Z4300,Z455,Z455⟩,⟨Z1389,(R (R Z5285 u42 42) u106 106),Z1389,Z1389⟩,⟨(R u113 Z2532 113),(R Z6223 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3271 63),(R Z7290 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z692 u30 30),Z4512,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5432,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2731 113),Z6455,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3563,(R (R Z7543 u24 24) u88 88),Z3563,Z3563⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4754 u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2001 u40 40),Z5704,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2896,Z6695,Z2896,Z2896⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3842,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z951,Z4795,Z951,Z951⟩,⟨Z2096,(R (R Z5817 u42 42) u106 106),Z2096,Z2096⟩,⟨Z2965,(R (R Z6949 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u102 Z288 102),Z4158,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1235,(R Z5190 u124 124),Z1235,Z1235⟩,⟨(R u102 Z2376 102),(R (R Z6115 u24 24) u88 88),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u94 Z3210 94),(R Z7198 u82 82),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4390 u90 90),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1447,(R Z5327 u90 90),Z1447,Z1447⟩,⟨(R u113 Z2568 113),Z6335,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3372,Z7392,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z730 15),Z4634,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1809,(R Z5518 u90 90),Z1809,Z1809⟩,⟨Z2781,Z6551,Z2781,Z2781⟩,⟨Z3620,Z7596,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3878,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1005,(R (R Z4852 u42 42) u106 106),Z1005,Z1005⟩,⟨Z2189,(R (R Z5839 u42 42) u106 106),Z2189,Z2189⟩,⟨(R (R (R Z3017 u90 90) u106 106) u124 124),Z7029,(R (R (R Z3017 u90 90) u106 106) u124 124),(R (R (R Z3017 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4198 u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1290,Z5219,Z1290,Z1290⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6151,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3238 63),(R Z7224 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),(R Z4420 u90 90),(R u76 (R u68 Z605 68) 76),(R u76 (R u68 Z605 68) 76)⟩,⟨(R u94 Z1528 94),Z5367,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u113 Z2632 113),(R (R Z6378 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3452,(R (R Z7496 u24 24) u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4663 u42 42) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1893 u38 38),(R (R (R Z5569 u42 42) u90 90) u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2808 63),Z6595,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3668,Z7662,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3982,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1058,Z4891,Z1058,Z1058⟩,⟨Z2241,Z5861,Z2241,Z2241⟩,⟨Z3085,(R (R Z7083 u24 24) u88 88),Z3085,Z3085⟩⟩,⟨⟨(R u1 Z421 1),Z4266,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1364,(R (R Z5251 u42 42) u106 106),Z1364,Z1364⟩,⟨(R u49 Z2510 49),(R Z6195 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3259 127),(R Z7263 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4486 u42 42) u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5404,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2695 u124 124),(R (R Z6400 u24 24) u88 88),(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3512,(R (R Z7526 u24 24) u88 88),Z3512,Z3512⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4708,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R (R Z5635 u42 42) u106 106),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u127 Z2852 127),Z6667,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3735,Z7768,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4036,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u94 Z1110 94),(R Z5102 u90 90),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2338,(R (R Z6048 u24 24) u88 88),Z2338,Z2338⟩,⟨(R u127 Z3152 127),Z7136,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4310,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1394,(R (R (R Z5296 u42 42) u106 106) u124 124),Z1394,Z1394⟩,⟨(R u113 Z2536 113),(R (R Z6238 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3292 127),(R (R Z7307 u24 24) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u94 Z703 94),(R (R Z4528 u42 42) u106 106),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5457 u42 42) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2739 113),Z6471,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3574,(R (R Z7554 u24 24) u88 88),Z3574,Z3574⟩⟩,⟨⟨Z885,(R Z4766 u124 124),Z885,Z885⟩,⟨(R u104 Z2006 104),(R Z5730 u124 124),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R Z2907 u88 88),(R (R Z6887 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3813,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z917,(R (R Z4777 u42 42) u106 106),Z917,Z917⟩,⟨Z2015,(R (R Z5735 u42 42) u106 106),Z2015,Z2015⟩,⟨(R u49 Z2926 49),(R Z6908 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4122,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1153 u24 24),(R (R Z5141 u42 42) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2344,Z6071,Z2344,Z2344⟩,⟨(R u127 Z3164 127),Z7169,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 Z486 76),Z4352,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1401,Z5307,Z1401,Z1401⟩,⟨Z2541,Z6275,Z2541,Z2541⟩,⟨(R u127 Z3300 127),(R (R Z7316 u24 24) u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u94 Z709 94),Z4539,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5491 u42 42) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2753,Z6483,Z2753,Z2753⟩,⟨Z3591,(R (R Z7560 u24 24) u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3860,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z965,(R Z4813 u90 90),Z965,Z965⟩,⟨(R Z2108 u42 42),(R (R Z5822 u42 42) u106 106),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2983,(R (R Z6957 u24 24) u88 88),Z2983,Z2983⟩⟩,⟨⟨Z294,Z4170,Z294,Z294⟩,⟨Z1259,Z5197,Z1259,Z1259⟩,⟨Z2384,Z6123,Z2384,Z2384⟩,⟨(R u94 Z3218 94),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4402 u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u94 Z1478 94),(R Z5336 u90 90),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2575 113),(R (R Z6355 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3392,(R (R Z7401 u24 24) u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z737 15),Z4646,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1817,(R (R (R Z5535 u42 42) u90 90) u106 106),Z1817,Z1817⟩,⟨Z2790,Z6562,Z2790,Z2790⟩,⟨Z3641,Z7627,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3885,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1025,(R Z4857 u124 124),Z1025,Z1025⟩,⟨Z2214,(R (R Z5844 u42 42) u106 106),Z2214,Z2214⟩,⟨(R u63 Z3025 63),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R (R Z376 u4 4) u24 24) u40 40),(R (R Z4228 u42 42) u106 106),(R (R (R Z376 u4 4) u24 24) u40 40),(R (R (R Z376 u4 4) u24 24) u40 40)⟩,⟨Z1298,(R (R (R Z5228 u42 42) u90 90) u106 106),Z1298,Z1298⟩,⟨(R Z2475 u40 40),Z6164,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3248 127),(R Z7234 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u76 Z610 76),(R (R Z4444 u42 42) u106 106),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R u94 Z1536 94),Z5372,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2645,(R (R Z6386 u24 24) u88 88),Z2645,Z2645⟩,⟨Z3464,(R (R Z7502 u24 24) u88 88),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z757 79),Z4676,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1901 102),(R Z5577 u90 90),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z2823 63),Z6612,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3684,Z7679,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),Z4002,(R u76 (R u68 Z178 68) 76),(R u76 (R u68 Z178 68) 76)⟩,⟨Z1069,Z4900,Z1069,Z1069⟩,⟨(R u36 Z2259 36),(R Z5871 u124 124),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3093,(R (R Z7091 u24 24) u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4286 u42 42) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1375,(R (R Z5261 u42 42) u106 106),Z1375,Z1375⟩,⟨(R u113 Z2525 113),(R Z6204 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3264,(R Z7283 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z659 79),Z4496,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5414,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2700,Z6418,Z2700,Z2700⟩,⟨Z3536,(R (R Z7534 u24 24) u88 88),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z794 79),Z4718,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5652 u124 124),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6678,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3747,Z7833,Z3747,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3826,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z934,Z4786,Z934,Z934⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z5745 u124 124),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u113 Z2946 113),(R (R Z6918 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z258,(R Z4134 u90 90),Z258,Z258⟩,⟨Z1171,(R (R Z5173 u42 42) u106 106),Z1171,Z1171⟩,⟨Z2351,Z6091,Z2351,Z2351⟩,⟨Z3177,(R Z7183 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z524 15),(R Z4369 u90 90),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1409,Z5311,Z1409,Z1409⟩,⟨(R u49 Z2545 49),Z6287,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3320,Z7331,Z3320,Z3320⟩⟩,⟨⟨(R u94 Z714 94),(R Z4548 u124 124),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5504 u124 124),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2768,Z6536,Z2768,Z2768⟩,⟨Z3613,(R (R Z7565 u24 24) u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z35,Z3864,Z35,Z35⟩,⟨Z970,(R Z4820 u90 90),Z970,Z970⟩,⟨Z2125,Z5829,Z2125,Z2125⟩,⟨(R Z2990 u42 42),Z6978,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4182 u124 124),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1277,Z5204,Z1277,Z1277⟩,⟨(R u102 Z2394 102),Z6135,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u94 Z3222 94),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4407 u90 90),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u94 Z1482 94),(R (R Z5345 u42 42) u106 106),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2598 49),(R (R Z6364 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3399,(R (R Z7407 u24 24) u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4653 u42 42) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 Z1832 36),(R (R (R Z5559 u42 42) u90 90) u106 106),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u102 Z2795 102),Z6571,(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3652,Z7647,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3911,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1038,(R Z4881 u124 124),Z1038,Z1038⟩,⟨Z2224,(R (R (R Z5848 u42 42) u106 106) u124 124),Z2224,Z2224⟩,⟨(R u127 Z3057 127),(R Z7044 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u104 (R u68 Z386 68) 104),(R Z4248 u124 124),(R u104 (R u68 Z386 68) 104),(R u104 (R u68 Z386 68) 104)⟩,⟨Z1308,(R Z5232 u90 90),Z1308,Z1308⟩,⟨(R Z2479 u40 40),(R Z6176 u82 82),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3252 127),(R Z7248 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4458,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u94 Z1546 94),Z5396,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u36 Z2664 36),(R (R Z6390 u24 24) u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3491,(R (R Z7507 u24 24) u88 88),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z766 15),(R Z4688 u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1923,(R (R Z5591 u42 42) u106 106),Z1923,Z1923⟩,⟨(R u127 Z2837 127),Z6623,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3701,Z7684,Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4022 u42 42) u106 106),Z194,Z194⟩,⟨Z1074,Z5062,Z1074,Z1074⟩,⟨Z2300,(R Z6036 u82 82),Z2300,Z2300⟩,⟨Z3097,Z7097,Z3097,Z3097⟩⟩,⟨⟨(R u65 Z449 65),Z4294,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1383,Z5265,Z1383,Z1383⟩,⟨(R u113 Z2529 113),(R Z6219 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3268 63),(R Z7287 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z682,(R Z4506 u124 124),Z682,Z682⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5420 u90 90),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2717 49),Z6436,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3553,(R (R Z7538 u24 24) u88 88),Z3553,Z3553⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4730 u124 124),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1975 102),(R (R (R Z5691 u42 42) u106 106) u124 124),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2886,Z6686,Z2886,Z2886⟩,⟨Z3759,Z7847,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z948,(R (R Z4792 u42 42) u106 106),Z948,Z948⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z5750 u124 124),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u113 Z2955 113),Z6941,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z272 u38 38),Z4142,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1179 u88 88),(R (R Z5177 u42 42) u106 106),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6104 u82 82),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R Z3200 u30 30),(R (R (R Z7188 u24 24) u82 82) u88 88),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4376 u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u76 Z1428 76),Z5316,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u49 Z2549 49),Z6311,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3325,Z7341,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z726 15),Z4626,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u36 Z1770 36),(R Z5510 u90 90),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2777 u38 38),Z6546,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3617,Z7574,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3874,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z985,(R Z4836 u124 124),Z985,Z985⟩,⟨(R Z2133 u106 106),Z5836,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R (R Z3014 u90 90) u106 106) u124 124),Z6996,(R (R (R Z3014 u90 90) u106 106) u124 124),(R (R (R Z3014 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z340 79),Z4190,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1285 u90 90),Z5211,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6140,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3234 63),(R Z7218 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u76 (R u68 Z602 68) 76),(R Z4411 u90 90),(R u76 (R u68 Z602 68) 76),(R u76 (R u68 Z602 68) 76)⟩,⟨Z1492,(R (R Z5356 u42 42) u106 106),Z1492,Z1492⟩,⟨(R u113 Z2622 113),(R (R Z6370 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3418,Z7481,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4660 u42 42) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1885,(R (R (R Z5566 u42 42) u90 90) u106 106),Z1885,Z1885⟩,⟨(R u102 Z2799 102),Z6581,(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3663,Z7655,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3959,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1052,(R (R Z4886 u42 42) u106 106),Z1052,Z1052⟩,⟨Z2237,(R (R (R Z5852 u42 42) u106 106) u124 124),Z2237,Z2237⟩,⟨(R Z3068 u124 124),Z7065,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z406,(R Z4260 u90 90),Z406,Z406⟩,⟨Z1343,Z5243,Z1343,Z1343⟩,⟨(R u104 Z2500 104),(R Z6184 u82 82),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨(R u127 Z3256 127),(R Z7256 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4470,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u94 Z1550 94),(R (R Z5400 u42 42) u106 106),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2680,(R (R Z6396 u24 24) u88 88),Z2680,Z2680⟩,⟨Z3498,(R (R Z7511 u24 24) u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z786 79),Z4700,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5606 u124 124),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u127 Z2847 127),Z6659,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3716,Z7760,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4030,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1083,(R Z5071 u124 124),Z1083,Z1083⟩,⟨Z2318,Z6044,Z2318,Z2318⟩,⟨(R u63 Z3139 63),Z7115,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z459,Z4304,Z459,Z459⟩,⟨Z1390,(R Z5290 u124 124),Z1390,Z1390⟩,⟨(R u113 Z2533 113),(R Z6227 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3272 63),(R Z7291 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z694 u30 30),Z4522,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u94 Z1645 94),(R (R Z5436 u42 42) u106 106),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u113 Z2732 113),Z6459,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3564,(R (R Z7545 u24 24) u88 88),Z3564,Z3564⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4757,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2002 u40 40),(R Z5705 u124 124),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u104 Z2897 104),Z6703,(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3847,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z952,Z4796,Z952,Z952⟩,⟨Z2102,(R (R Z5818 u42 42) u106 106),Z2102,Z2102⟩,⟨Z2969,(R (R Z6950 u24 24) u88 88),Z2969,Z2969⟩⟩,⟨⟨(R u102 Z289 102),(R (R Z4162 u42 42) u106 106),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1236,(R Z5192 u124 124),Z1236,Z1236⟩,⟨Z2377,(R (R Z6116 u24 24) u88 88),Z2377,Z2377⟩,⟨(R u94 Z3212 94),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4392 u90 90),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1468 u30 30),(R Z5329 u90 90),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2569 113),Z6336,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3375,Z7395,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z731 15),Z4636,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1812 u100 100),(R Z5520 u90 90),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u102 Z2782 102),Z6552,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3632,Z7600,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3879,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1006 68),Z4853,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2191,(R (R Z5840 u42 42) u106 106),Z2191,Z2191⟩,⟨Z3018,Z7030,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z346 79),(R Z4199 u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1291,(R Z5222 u90 90),Z1291,Z1291⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6156,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3239 63),(R Z7228 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u76 (R u68 Z606 68) 76),Z4422,(R u76 (R u68 Z606 68) 76),(R u76 (R u68 Z606 68) 76)⟩,⟨(R u94 Z1529 94),Z5368,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2633 113),(R (R Z6380 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3455,(R (R Z7497 u24 24) u88 88),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4664 u42 42) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1894 u38 38),(R (R (R (R Z5570 u42 42) u90 90) u106 106) u124 124),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2811 63),Z6596,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3670,Z7664,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3986,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1059,Z4893,Z1059,Z1059⟩,⟨Z2242,(R Z5864 u124 124),Z2242,Z2242⟩,⟨Z3086,(R (R Z7085 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z424 1),Z4268,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1366,Z5254,Z1366,Z1366⟩,⟨(R u49 Z2511 49),(R Z6196 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3260 127),(R Z7264 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4488 u42 42) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5406 u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2696 u100 100),Z6402,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3514,(R (R Z7527 u24 24) u88 88),Z3514,Z3514⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4710,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R (R (R Z5636 u42 42) u106 106) u124 124),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z2855,Z6668,Z2855,Z2855⟩,⟨Z3739,Z7771,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4038,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u94 Z1111 94),(R (R (R Z5108 u42 42) u90 90) u106 106),(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨Z2339,Z6051,Z2339,Z2339⟩,⟨(R u127 Z3153 127),Z7140,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z4312,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨Z1395,(R (R Z5297 u42 42) u106 106),Z1395,Z1395⟩,⟨(R u113 Z2537 113),(R (R Z6240 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3293 127),(R (R Z7308 u24 24) u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z704,Z4530,Z704,Z704⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5462 u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2743 113),Z6472,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3575,(R (R Z7556 u24 24) u88 88),Z3575,Z3575⟩⟩,⟨⟨Z886,Z4768,Z886,Z886⟩,⟨(R u104 Z2007 104),Z5731,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2912,Z6891,Z2912,Z2912⟩,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3814,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z922,Z4779,Z922,Z922⟩,⟨Z2029,(R (R (R Z5736 u42 42) u106 106) u124 124),Z2029,Z2029⟩,⟨(R u49 Z2932 49),(R Z6912 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z244,Z4124,Z244,Z244⟩,⟨(R Z1154 u24 24),Z5144,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2345,Z6072,Z2345,Z2345⟩,⟨(R u127 Z3165 127),Z7171,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 Z496 76),Z4356,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1403,(R Z5308 u124 124),Z1403,Z1403⟩,⟨(R u49 Z2542 49),Z6276,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R Z3316 u124 124),(R (R Z7317 u24 24) u88 88),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z710,Z4542,Z710,Z710⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5492 u42 42) u106 106) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2762,Z6487,Z2762,Z2762⟩,⟨Z3593,(R (R Z7561 u24 24) u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z966,(R Z4815 u90 90),Z966,Z966⟩,⟨Z2109,Z5823,Z2109,Z2109⟩,⟨(R Z2986 u42 42),(R (R Z6958 u24 24) u88 88),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z300,Z4174,Z300,Z300⟩,⟨Z1260,Z5200,Z1260,Z1260⟩,⟨(R u102 Z2388 102),Z6130,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u94 Z3219 94),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4404 u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 Z1479 94),(R Z5337 u90 90),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R Z2593 u82 82),(R (R Z6356 u24 24) u88 88),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3393,(R (R Z7402 u24 24) u88 88),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z741 15),Z4648,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u36 Z1820 36),(R Z5538 u90 90),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u102 Z2791 102),Z6563,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3642,Z7629,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z88,Z3886,Z88,Z88⟩,⟨Z1031,Z4858,Z1031,Z1031⟩,⟨Z2217,(R (R (R Z5845 u42 42) u106 106) u124 124),Z2217,Z2217⟩,⟨(R u63 Z3036 63),(R Z7040 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4242,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1302,(R Z5229 u90 90),Z1302,Z1302⟩,⟨(R Z2476 u40 40),Z6166,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3249 127),(R Z7235 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u76 (R u68 Z611 68) 76),Z4452,(R u76 (R u68 Z611 68) 76),(R u76 (R u68 Z611 68) 76)⟩,⟨(R u94 Z1540 94),(R (R Z5390 u42 42) u106 106),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨Z2647,(R (R Z6387 u24 24) u88 88),Z2647,Z2647⟩,⟨Z3465,(R (R Z7503 u24 24) u88 88),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z760 15),Z4678,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1905 102),(R Z5581 u90 90),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2824 63),Z6615,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3686,Z7681,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),Z4004,(R u76 (R u68 Z181 68) 76),(R u76 (R u68 Z181 68) 76)⟩,⟨Z1070,(R Z4901 u124 124),Z1070,Z1070⟩,⟨(R u76 Z2275 76),(R Z5872 u124 124),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3094,(R (R Z7092 u24 24) u88 88),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4288 u42 42) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1376,Z5262,Z1376,Z1376⟩,⟨(R u113 Z2526 113),(R Z6212 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3265 63),(R Z7284 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4498,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5415 u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2706 49),Z6428,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3538,(R (R Z7535 u24 24) u88 88),Z3538,Z3538⟩⟩,⟨⟨Z811,Z4720,Z811,Z811⟩,⟨(R u102 Z1968 102),(R (R Z5680 u42 42) u106 106),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6679,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3749,Z7834,Z3749,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3827,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z935,Z4787,Z935,Z935⟩,⟨(R u104 Z2064 104),Z5747,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u113 Z2947 113),Z6920,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z261,(R Z4136 u90 90),Z261,Z261⟩,⟨Z1174,(R (R Z5174 u42 42) u106 106),Z1174,Z1174⟩,⟨Z2352,Z6095,Z2352,Z2352⟩,⟨Z3194,(R Z7184 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z525 15),(R Z4371 u90 90),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1412,(R Z5312 u124 124),Z1412,Z1412⟩,⟨(R u49 Z2546 49),(R (R Z6294 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3321,Z7335,Z3321,Z3321⟩⟩,⟨⟨(R u94 Z716 94),Z4550,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u102 Z1757 102),Z5507,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2771,Z6538,Z2771,Z2771⟩,⟨Z3614,(R (R Z7566 u24 24) u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3866,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z972,(R Z4822 u90 90),Z972,Z972⟩,⟨Z2128,(R Z5833 u124 124),Z2128,Z2128⟩,⟨(R Z2991 u42 42),Z6979,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4184 u124 124),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1280,Z5205,Z1280,Z1280⟩,⟨(R Z2397 u106 106),Z6136,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u94 Z3223 94),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),(R Z4408 u90 90),(R u76 (R u68 Z599 68) 76),(R u76 (R u68 Z599 68) 76)⟩,⟨(R u94 Z1483 94),Z5348,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2608 49),(R (R Z6366 u24 24) u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3412,(R (R Z7408 u24 24) u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4654 u42 42) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R u36 (R Z1843 u4 4) 36) u40 40),(R Z5560 u90 90),(R (R u36 (R Z1843 u4 4) 36) u40 40),(R (R u36 (R Z1843 u4 4) 36) u40 40)⟩,⟨(R u102 Z2796 102),Z6572,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3656,Z7648,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z3919 u90 90),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1046,(R (R Z4883 u42 42) u106 106),Z1046,Z1046⟩,⟨Z2229,(R (R Z5849 u42 42) u106 106),Z2229,Z2229⟩,⟨(R u127 Z3061 127),(R Z7048 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u68 Z390 68),Z4250,(R u68 Z390 68),(R u68 Z390 68)⟩,⟨(R Z1310 u30 30),(R Z5234 u90 90),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u104 Z2491 104),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u127 Z3253 127),(R Z7252 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4460,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u94 (R Z1547 u90 90) 94),(R (R Z5397 u42 42) u106 106),(R u94 (R Z1547 u90 90) 94),(R u94 (R Z1547 u90 90) 94)⟩,⟨Z2665,(R (R Z6392 u24 24) u88 88),Z2665,Z2665⟩,⟨Z3493,(R (R Z7508 u24 24) u88 88),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z767 15),Z4692,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z5601 u42 42) u106 106),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u127 Z2840 127),Z6624,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3703,Z7685,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4024 u42 42) u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1075,(R (R Z5066 u42 42) u106 106),Z1075,Z1075⟩,⟨Z2302,Z6040,Z2302,Z2302⟩,⟨Z3124,Z7098,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z450 65),Z4296,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1387,(R Z5266 u124 124),Z1387,Z1387⟩,⟨(R u113 Z2530 113),(R Z6220 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3269 63),(R Z7288 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z686,(R Z4508 u124 124),Z686,Z686⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R (R Z5424 u42 42) u90 90) u106 106),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u49 Z2719 49),Z6442,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3555,(R (R Z7541 u24 24) u88 88),Z3555,Z3555⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4732 u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1977,(R (R Z5692 u42 42) u106 106),Z1977,Z1977⟩,⟨(R u104 Z2888 104),Z6688,(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3760,Z7850,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3831,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z949,Z4793,Z949,Z949⟩,⟨(R u104 (R Z2081 u100 100) 104),Z5751,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u113 Z2956 113),(R (R Z6946 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u102 Z282 102),Z4144,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1180 u88 88),(R Z5185 u124 124),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R Z2370 u38 38) u42 42),Z6107,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R Z3201 u30 30),(R Z7190 u82 82),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4378 u90 90),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u76 Z1437 76),(R (R Z5320 u42 42) u106 106),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u49 Z2550 49),Z6316,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3326,Z7342,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z727 15),Z4628,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1783,(R (R (R Z5514 u42 42) u90 90) u106 106),Z1783,Z1783⟩,⟨(R Z2778 u38 38),Z6547,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3618,Z7575,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3875,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z995 u4 4) u24 24),(R (R Z4842 u42 42) u106 106),(R (R Z995 u4 4) u24 24),(R (R Z995 u4 4) u24 24)⟩,⟨(R Z2134 u106 106),(R Z5837 u124 124),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R (R Z3015 u90 90) u106 106) u124 124),Z7004,(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R (R Z3015 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z341 79),Z4192,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1286 u90 90),(R (R Z5215 u42 42) u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6147,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3235 63),(R Z7222 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u76 Z603 76),(R Z4412 u90 90),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1493,Z5365,Z1493,Z1493⟩,⟨(R u113 Z2623 113),(R (R Z6371 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3420,(R (R Z7489 u24 24) u88 88),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4661 u42 42) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1886,(R (R (R Z5567 u42 42) u90 90) u106 106),Z1886,Z1886⟩,⟨Z2801,Z6588,Z2801,Z2801⟩,⟨Z3665,Z7656,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3971,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1053,(R (R (R Z4887 u42 42) u106 106) u124 124),Z1053,Z1053⟩,⟨Z2238,Z5853,Z2238,Z2238⟩,⟨Z3075,(R (R Z7068 u24 24) u88 88),Z3075,Z3075⟩⟩,⟨⟨(R u1 Z414 1),Z4262,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1361,(R Z5245 u124 124),Z1361,Z1361⟩,⟨Z2503,(R Z6186 u82 82),Z2503,Z2503⟩,⟨(R u127 Z3257 127),(R Z7260 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4482,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u94 (R Z1551 u90 90) 94),(R (R (R Z5401 u42 42) u106 106) u124 124),(R u94 (R Z1551 u90 90) 94),(R u94 (R Z1551 u90 90) 94)⟩,⟨Z2686,(R (R Z6398 u24 24) u88 88),Z2686,Z2686⟩,⟨Z3500,(R (R Z7522 u24 24) u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z787 79),(R Z4703 u124 124),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1957 102),Z5607,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2849 127),Z6660,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3719,Z7766,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4032,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1086,(R (R Z5081 u42 42) u106 106),Z1086,Z1086⟩,⟨Z2319,(R (R Z6046 u24 24) u88 88),Z2319,Z2319⟩,⟨(R u63 Z3140 63),Z7117,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z465,(R Z4306 u124 124),Z465,Z465⟩,⟨Z1392,(R (R Z5294 u42 42) u106 106),Z1392,Z1392⟩,⟨(R u113 Z2534 113),(R Z6228 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3273 63),(R Z7292 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z695 u30 30),Z4524,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1657 u88 88),(R Z5441 u124 124),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2733 113),Z6460,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3566,(R (R Z7552 u24 24) u88 88),Z3566,Z3566⟩⟩,⟨⟨Z875,(R (R Z4761 u42 42) u106 106),Z875,Z875⟩,⟨Z2003,(R (R Z5725 u42 42) u106 106),Z2003,Z2003⟩,⟨(R u104 Z2899 104),Z6706,(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3848,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z960,(R Z4797 u124 124),Z960,Z960⟩,⟨(R Z2104 u42 42),(R (R Z5819 u42 42) u106 106),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2972,(R (R Z6954 u24 24) u88 88),Z2972,Z2972⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4164 u42 42) u106 106),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1241,(R Z5194 u90 90),Z1241,Z1241⟩,⟨Z2378,Z6118,Z2378,Z2378⟩,⟨(R u94 Z3213 94),(R (R (R Z7203 u24 24) u82 82) u88 88),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4395 u42 42) u90 90) u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1469 u30 30),(R Z5332 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2570 113),Z6344,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3376,Z7396,Z3376,Z3376⟩⟩,⟨⟨(R u15 Z732 15),Z4640,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1813 u100 100),(R (R (R Z5525 u42 42) u90 90) u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u102 Z2787 102),Z6555,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3635,Z7604,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3880,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1016 68),Z4854,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2192,(R (R (R Z5841 u42 42) u106 106) u124 124),Z2192,Z2192⟩,⟨(R u63 Z3019 63),Z7033,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z349,Z4202,Z349,Z349⟩,⟨Z1292,(R Z5223 u90 90),Z1292,Z1292⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6159,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3241 63),(R Z7229 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u76 Z607 76),Z4426,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u94 Z1530 94),Z5369,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2634 113),(R (R Z6382 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3456,(R (R Z7498 u24 24) u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z4668 u42 42) u106 106) u124 124),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1896 u38 38),(R (R (R Z5571 u42 42) u90 90) u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2814 63),Z6600,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3680,Z7665,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3994 u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1063,(R Z4896 u124 124),Z1063,Z1063⟩,⟨(R u36 Z2247 36),(R Z5866 u124 124),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3087,(R (R Z7086 u24 24) u88 88),Z3087,Z3087⟩⟩,⟨⟨(R u1 Z426 1),Z4270,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1369,Z5255,Z1369,Z1369⟩,⟨(R u49 Z2515 49),(R Z6199 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3261 127),(R Z7267 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4490,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5410 u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2697 u100 100) u124 124),Z6410,(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,⟨Z3517,(R (R Z7528 u24 24) u88 88),Z3517,Z3517⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4712,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R Z5637 u42 42) u106 106),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2859,Z6672,Z2859,Z2859⟩,⟨Z3742,Z7787,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4042 u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u94 Z1122 94),(R Z5111 u90 90),(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2341,Z6062,Z2341,Z2341⟩,⟨(R u127 Z3154 127),Z7144,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z4324,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1396,Z5299,Z1396,Z1396⟩,⟨(R u113 Z2538 113),Z6248,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3294 127),(R (R Z7310 u24 24) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u94 Z705 94),Z4534,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5481 u42 42) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2744 113),Z6474,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3578,(R (R Z7557 u24 24) u88 88),Z3578,Z3578⟩⟩,⟨⟨Z887,(R Z4770 u90 90),Z887,Z887⟩,⟨(R u104 Z2009 104),(R (R Z5732 u42 42) u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2914 49),(R Z6901 u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3773⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29599 ok29599)
