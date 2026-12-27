import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s33401 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506491) (lf 7674647268860702900266) (lf 57349)) (node (lf 7046766629) (lf 7895963154052764991516) (lf 7046766629) (lf 7046766629)) (node (lf 43435743043599) (lf 8265123246295321624660) (lf 43435743043599) (lf 43435743043599)) (node (lf 7047274567) (lf 108858027212870) (lf 7047274567) (lf 7047274567))) (node (node (lf 5033271307) (lf 3514795) (lf 882808886963765308) (lf 5033271307)) (node (lf 1089971177395601554) (lf 9298059825442386935848) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 118211795902611) (lf 1004392886789505044) (lf 118211795902611) (lf 118211795902611)) (node (lf 7449731119) (lf 7305649320498383061004) (lf 7449731119) (lf 7449731119))) (node (node (lf 1237015) (lf 1008913529384468508) (lf 990906275016179792) (lf 1237015)) (node (lf 138001394393243) (lf 136351925076026) (lf 138001394393243) (lf 138001394393243)) (node (lf 66526963769429) (lf 90167738884132) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905775456441) (lf 6936741465019331723284) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 778273) (lf 1080949679992307728) (lf 778273) (lf 778273)) (node (lf 127008023109831) (lf 7896134315027861192776) (lf 127008023109831) (lf 127008023109831)) (node (lf 1135030266232520860) (lf 909828286174543928) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658067569) (lf 801730899531415588) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1204359) (lf 3424585) (lf 7674728338052042227762) (lf 1204359)) (node (lf 10994736874783047434250) (lf 131951865233436) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8781650092566125297806) (lf 9150593986731289870426) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129453998121) (lf 1004423676739420234) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9887580933094851559428) (lf 3457393) (lf 103361878360124) (lf 9887580933094851559428)) (node (lf 3825508373) (lf 9150539916047970631720) (lf 3825508373) (lf 3825508373)) (node (lf 64327403610195) (lf 945860935041040404) (lf 64327403610195) (lf 64327403610195)) (node (lf 17248952553) (lf 8117396131735627300876) (lf 17248952553) (lf 17248952553))) (node (node (lf 1515669) (lf 13087752250) (lf 1515669) (lf 1515669)) (node (lf 139100906021021) (lf 123158724870216) (lf 139100906021021) (lf 139100906021021)) (node (lf 121510733439179) (lf 1004423674323501094) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599027) (lf 828743703081713684) (lf 16980599027) (lf 16980599027))) (node (node (lf 1826967) (lf 13825064976) (lf 1826967) (lf 1826967)) (node (lf 57729796874309) (lf 9298167929425630068808) (lf 57729796874309) (lf 57729796874309)) (node (lf 106390194929471084095537232) (lf 882810542942093372) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3285391) (lf 846766897684250660) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1220741) (lf 3490127) (lf 846777890921480248) (lf 1220741)) (node (lf 1548453) (lf 8043735265026314502172) (lf 1548453) (lf 1548453)) (node (lf 44535388905489) (lf 765688908842614796) (lf 44535388905489) (lf 44535388905489)) (node (lf 136905372803273) (lf 114362028032080) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 11745222791) (lf 3441021) (lf 8117504248913009967172) (lf 11745222791)) (node (lf 135802102669491) (lf 837765193303277614) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327672045589) (lf 860280998322323492) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727597867093) (lf 8560181039900245147660) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14698373275) (lf 16107724912) (lf 14698373275) (lf 14698373275)) (node (lf 1663171) (lf 131955220676686) (lf 1663171) (lf 1663171)) (node (lf 53332555817037) (lf 93466273767466) (lf 53332555817037) (lf 53332555817037)) (node (lf 14020088513050675216444) (lf 909808496374530068) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1368227) (lf 113254932774928) (lf 1368227) (lf 1368227)) (node (lf 50033081294923) (lf 1008923970718318668) (lf 50033081294923) (lf 50033081294923)) (node (lf 942187) (lf 1044940129527726140) (lf 942187) (lf 942187)) (node (lf 3408159) (lf 8117504231320823922724) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1368199) (lf 3490135) (lf 8560199078488010473528) (lf 1368199)) (node (lf 8781505959233624260750) (lf 109962437656616) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123159329751240) (lf 1004417075508805644) (lf 123159329751240) (lf 123159329751240)) (node (lf 1925291) (lf 127558314950744) (lf 1925291) (lf 1925291))) (node (node (lf 12013723795) (lf 113260637044752) (lf 1044943972181147718) (lf 12013723795)) (node (lf 136901614297257) (lf 116560447045686) (lf 136901614297257) (lf 136901614297257)) (node (lf 103367511432038939215151126) (lf 1004413778584485924) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781943) (lf 990868891620835340) (lf 16577781943) (lf 16577781943))) (node (node (lf 88521223348365) (lf 123156241842252) (lf 88521223348365) (lf 88521223348365)) (node (lf 8412670170696942895236) (lf 136354072559706) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 51132995575837) (lf 1004423675128807474) (lf 51132995575837) (lf 51132995575837)) (node (lf 2105583) (lf 6936723459416915230756) (lf 2105583) (lf 2105583))) (node (node (lf 100617059360903) (lf 1117009263874179088) (lf 100617059360903) (lf 100617059360903)) (node (lf 51132727140427) (lf 8043744299713359953998) (lf 51132727140427) (lf 51132727140427)) (node (lf 1990819) (lf 107758515585092) (lf 1990819) (lf 1990819)) (node (lf 3244331) (lf 828753596807315494) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 548869) (lf 3178821) (lf 846770196219133994) (lf 548869)) (node (lf 11342766245) (lf 9150341751067296202780) (lf 11342766245) (lf 11342766245)) (node (lf 100949364644899552838074382) (lf 9298167936022699835476) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040927463) (lf 1044943972181205062) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476770955) (lf 3228003) (lf 7674737350748855124028) (lf 11476770955)) (node (lf 3825623077) (lf 981877083783921704) (lf 3825623077) (lf 3825623077)) (node (lf 133605361377491) (lf 1004396185324437524) (lf 133605361377491) (lf 133605361377491)) (node (lf 16175194287) (lf 8560027917512914272268) (lf 16175194287) (lf 16175194287))) (node (node (lf 1237127) (lf 11275624488) (lf 990907374527807570) (lf 1237127)) (node (lf 7010609527555859234970) (lf 954865381221695546) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12691792317210438565960) (lf 1004400584578973734) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 140754200477880) (lf 7231925398996240449556) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 86441664369572614215221262) (lf 900812289282998288) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7896134315035445444742) (lf 8043735289215570313288) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 794719) (lf 105015709204536) (lf 794719) (lf 794719)) (node (lf 8657969249) (lf 6936804524210208047140) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1597579) (lf 3195211) (lf 891810588660383794) (lf 1597579)) (node (lf 15772016811) (lf 8043681221830785957916) (lf 15772016811) (lf 15772016811)) (node (lf 44535523156041) (lf 122606687084582) (lf 44535523156041) (lf 44535523156041)) (node (lf 108807456308923179341512744) (lf 111058459811914) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9887797112474236461060) (lf 3252619) (lf 7453376426261984362564) (lf 9887797112474236461060)) (node (lf 7852236837) (lf 9298122875837170237480) (lf 7852236837) (lf 7852236837)) (node (lf 51132995624981) (lf 81370236518420) (lf 51132995624981) (lf 51132995624981)) (node (lf 1990771) (lf 846753701665669132) (lf 1990771) (lf 1990771))) (node (node (lf 3959660571) (lf 1597516) (lf 3959660571) (lf 3959660571)) (node (lf 516151) (lf 13825065036) (lf 516151) (lf 516151)) (node (lf 121510733373595) (lf 91267250511910) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846315739) (lf 7674692292762348781588) (lf 16846315739) (lf 16846315739))) (node (node (lf 1318945) (lf 15033171984) (lf 1318945) (lf 1318945)) (node (lf 114912455614661) (lf 963883575726948428) (lf 114912455614661) (lf 114912455614661)) (node (lf 106390194929471083827036192) (lf 909832140706365500) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3195149) (lf 882795692824231972) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221601413) (lf 3244369) (lf 7453367412465659838520) (lf 13221601413)) (node (lf 1433647) (lf 8265105201110486532124) (lf 1433647) (lf 1433647)) (node (lf 62128917192777) (lf 1004403881369075724) (lf 62128917192777) (lf 62128917192777)) (node (lf 9150666052579048063176) (lf 122609640079442) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1140973581) (lf 3383707) (lf 8117513256112264724548) (lf 1140973581)) (node (lf 135801968418983) (lf 116559910174766) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510330785989) (lf 860288694903832612) (lf 121510330785989) (lf 121510330785989)) (node (lf 112434676557187077582389332) (lf 8117477196528920117260) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 33537050976269) (lf 16913031292) (lf 33537050976269) (lf 33537050976269)) (node (lf 55530505183301) (lf 119860995244116) (lf 55530505183301) (lf 55530505183301)) (node (lf 68725718605909) (lf 882810542271004722) (lf 68725718605909) (lf 68725718605909)) (node (lf 17249050845) (lf 936830094138802196) (lf 17249050845) (lf 17249050845))) (node (node (lf 10773348921001831055364) (lf 123151745384464) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 99740291179273090748661770) (lf 1080983764853276748) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1925349) (lf 122608163913788) (lf 1925349) (lf 1925349)) (node (lf 3178789) (lf 945846089486581796) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208417415) (lf 3293529) (lf 936849885348102200) (lf 11208417415)) (node (lf 7583637521) (lf 117659019165736) (lf 7583637521) (lf 7583637521)) (node (lf 131956429430984) (lf 122604942458892) (lf 131956429430984) (lf 131956429430984)) (node (lf 16846250155) (lf 1044956066809110620) (lf 16846250155) (lf 16846250155))) (node (node (lf 14161436819) (lf 138549404860432) (lf 936859779073704010) (lf 14161436819)) (node (lf 1531963) (lf 136351656640566) (lf 1531963) (lf 1531963)) (node (lf 1108007568553951430) (lf 945846088077295652) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528306077785) (lf 6936714443421567451156) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 103914386137229) (lf 1008919579315667022) (lf 103914386137229) (lf 103914386137229)) (node (lf 43435608825863) (lf 138553498501216) (lf 43435608825863) (lf 43435608825863)) (node (lf 123709890978005) (lf 105015306780722) (lf 123709890978005) (lf 123709890978005)) (node (lf 2056431) (lf 7674593222366639472676) (lf 2056431) (lf 2056431))) (node (node (lf 8486322024707362447522) (lf 1117010363385823248) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 51132458688525) (lf 9298122896727891165262) (lf 51132458688525) (lf 51132458688525)) (node (lf 7047258181) (lf 1044942878508122180) (lf 7047258181) (lf 7047258181)) (node (lf 3178801) (lf 846767997195878438) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 155659) (lf 3293509) (lf 828760195756130354) (lf 155659)) (node (lf 15637749927) (lf 100066027552796) (lf 15637749927) (lf 15637749927)) (node (lf 131405666967751) (lf 8855419057754612645974) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040911047) (lf 936859785985917002) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476885643) (lf 3178857) (lf 909830484728037436) (lf 11476885643)) (node (lf 4094058517) (lf 1134999473396219944) (lf 4094058517) (lf 4094058517)) (node (lf 8929206034056162730178) (lf 1004406080929234964) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16040911023) (lf 7305712370893166362636) (lf 16040911023) (lf 16040911023))) (node (node (lf 14429642899) (lf 981877088682983464) (lf 14429642899) (lf 14429642899)) (node (lf 9224227823600260169882) (lf 9150548933142830039098) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1794139) (lf 1004406082137194534) (lf 1794139) (lf 1794139)) (node (lf 2056315) (lf 801722103438393364) (lf 2056315) (lf 2056315))) (node (node (lf 1564833) (lf 1008898681950502928) (lf 1564833) (lf 1564833)) (node (lf 1646665) (lf 8043744296414825070664) (lf 1646665) (lf 1646665)) (node (lf 1843423) (lf 990893079467360312) (lf 1843423) (lf 1843423)) (node (lf 17249018097) (lf 8560118002699601379364) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1089541) (lf 3375437) (lf 936846584934170674) (lf 1089541)) (node (lf 8633913991695749628042) (lf 981870486714155036) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 53331750412361) (lf 860268902083624972) (lf 53331750412361) (lf 53331750412361)) (node (lf 136905372803303) (lf 114355585351760) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1171471) (lf 3449251) (lf 8560181070686570725444) (lf 1171471)) (node (lf 31339772796967) (lf 8855446054063609479208) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133264076869) (lf 1044940126843371540) (lf 51133264076869) (lf 51133264076869)) (node (lf 7718199347) (lf 7453367388276404027404) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537361555) (lf 14228676692) (lf 10537361555) (lf 10537361555)) (node (lf 1564847) (lf 15033172044) (lf 1564847) (lf 1564847)) (node (lf 138003407790235) (lf 882810541734133802) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846119099) (lf 846758101591228436) (lf 16846119099) (lf 16846119099))) (node (node (lf 1319069) (lf 109956263641104) (lf 1319069) (lf 1319069)) (node (lf 14027399367) (lf 1117005965339246668) (lf 14027399367) (lf 14027399367)) (node (lf 1013431976714698912) (lf 936852082962071612) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3490065) (lf 891802892078989348) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1105927) (lf 3195219) (lf 8117450199120411656248) (lf 1105927)) (node (lf 96218744414351) (lf 9150593952646429409308) (lf 96218744414351) (lf 96218744414351)) (node (lf 101553901350691461298487368) (lf 882782499154460684) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 9150666052579047833768) (lf 1044957723190165586) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1204243) (lf 3506559) (lf 107759924871236) (lf 1204243)) (node (lf 9076653869361651826838) (lf 131953073193006) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120960574963908) (lf 1004406082002976804) (lf 120960574963908) (lf 120960574963908)) (node (lf 7986667575) (lf 8560226075896518934540) (lf 7986667575) (lf 7986667575))) (node (node (lf 85837127663781805736280076) (lf 963880277192015907) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 97926090784102505085681668) (lf 138552693194836) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 68725718605853) (lf 891810589130145842) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056891) (lf 990873288056700948) (lf 1056891) (lf 1056891))) (node (node (lf 1368103) (lf 981897974504865808) (lf 1368103) (lf 1368103)) (node (lf 120410416439435) (lf 1117015860944044108) (lf 120410416439435) (lf 120410416439435)) (node (lf 1925351) (lf 909834889686761540) (lf 1925351) (lf 1925351)) (node (lf 3326245) (lf 8560280132286187012132) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1646727) (lf 3490139) (lf 1044936275599753272) (lf 1646727)) (node (lf 1466419) (lf 136350717116456) (lf 1466419) (lf 1466419)) (node (lf 50033618214931) (lf 1044940126306500620) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980517093) (lf 127556167565416) (lf 16980517093) (lf 16980517093))) (node (node (lf 10182981046450943836164) (lf 900809546141335580) (lf 945866980207509578) (lf 10182981046450943836164)) (node (lf 94902964506261946789871642) (lf 9150566945342316298294) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 9076798001593970114710) (lf 122606553071652) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926621024313) (lf 7748371182666264117268) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 8117288054694580748428) (lf 1008923975214694486) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 98531217785703672605851654) (lf 927851479636213832) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 121510733455517) (lf 1004406083345154104) (lf 121510733455517) (lf 121510733455517)) (node (lf 2023647) (lf 8560036937906308562980) (lf 2023647) (lf 2023647))) (node (node (lf 1384489) (lf 1080987063388209168) (lf 1384489) (lf 1384489)) (node (lf 51132458639373) (lf 8855446074954330406990) (lf 51132458639373) (lf 51132458639373)) (node (lf 6778560549) (lf 107759924928580) (lf 6778560549) (lf 6778560549)) (node (lf 3326257) (lf 8560181054193896308774) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1204357) (lf 3227975) (lf 8117414167024857743410) (lf 1204357)) (node (lf 15637881001) (lf 10469605404) (lf 15637881001) (lf 15637881001)) (node (lf 113813078204559) (lf 9298167937122211463254) (lf 113813078204559) (lf 113813078204559)) (node (lf 15503777959) (lf 111057050468426) (lf 15503777959) (lf 15503777959))) (node (node (lf 1155085) (lf 3342697) (lf 8117504244514963456060) (lf 1155085)) (node (lf 7852154901) (lf 7896161319033439420456) (lf 7852154901) (lf 7852154901)) (node (lf 8929206034056095482002) (lf 891794096455729172) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7584161873) (lf 7231952416195958210572) (lf 7584161873) (lf 7584161873))) (node (node (lf 1237141) (lf 13087653934) (lf 1237141) (lf 1237141)) (node (lf 68723570860061) (lf 113263120072776) (lf 68723570860061) (lf 68723570860061)) (node (lf 50033349713947) (lf 1004413778718703654) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389615675) (lf 7231952420594004721684) (lf 8389615675) (lf 8389615675))) (node (node (lf 1564827) (lf 12214255632) (lf 1564827) (lf 1564827)) (node (lf 48933703852103) (lf 8855419050058031251528) (lf 48933703852103) (lf 48933703852103)) (node (lf 1843297) (lf 1044957721445335096) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 7674692301558441803812) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483200005) (lf 3359055) (lf 990889782341763122) (lf 2483200005)) (node (lf 12684976269) (lf 7822347314543632957468) (lf 12684976269) (lf 12684976269)) (node (lf 53331750412305) (lf 738667311078342668) (lf 53331750412305) (lf 53331750412305)) (node (lf 136904835915945) (lf 1004423677142073424) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5301723143) (lf 3219847) (lf 909834882774548548) (lf 5301723143)) (node (lf 93696104730989123407757334) (lf 9298275998224501112872) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48933972254741) (lf 81371645861908) (lf 48933972254741) (lf 48933972254741)) (node (lf 16846315699) (lf 8560172032700990390284) (lf 16846315699) (lf 16846315699))) (node (node (lf 12550627475) (lf 14631329882) (lf 12550627475) (lf 12550627475)) (node (lf 614467) (lf 116562057658446) (lf 614467) (lf 614467)) (node (lf 9224371956933029609626) (lf 93464864423978) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14020102025499227619420) (lf 8117450179329202356244) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 319523) (lf 981894675969933328) (lf 319523) (lf 319523)) (node (lf 15638012101) (lf 1008922871206674508) (lf 15638012101) (lf 15638012101)) (node (lf 843877) (lf 103360469073980) (lf 843877) (lf 843877)) (node (lf 3473693) (lf 8117477209723059650596) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4764917767) (lf 3424597) (lf 8560181064089500958776) (lf 4764917767)) (node (lf 855780147877691534) (lf 7895990182247599030312) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 132505178595529) (lf 909804096918732812) (lf 132505178595529) (lf 132505178595529)) (node (lf 7181262891) (lf 120952655151192) (lf 7181262891) (lf 7181262891))) (node (node (lf 10134659219) (lf 1335312) (lf 8117504250012521594950) (lf 10134659219)) (node (lf 8120639543) (lf 9150512897748741242926) (lf 8120639543) (lf 8120639543)) (node (lf 1761367) (lf 891817740586237988) (lf 1761367) (lf 1761367)) (node (lf 16712130743) (lf 990868890010189836) (lf 16712130743) (lf 16712130743))) (node (node (lf 103914386186389) (lf 113260637044812) (lf 103914386186389) (lf 103914386186389)) (node (lf 117111478853765) (lf 136353804124246) (lf 117111478853765) (lf 117111478853765)) (node (lf 68725987057741) (lf 1004417078058942514) (lf 68725987057741) (lf 68725987057741)) (node (lf 1007735) (lf 1044916485195890708) (lf 1007735) (lf 1007735))) (node (node (lf 96218610196615) (lf 1135020364117164048) (lf 96218610196615) (lf 96218610196615)) (node (lf 1053955576127045770) (lf 8043735292514105196622) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1990891) (lf 936856481008582724) (lf 1990891) (lf 1990891)) (node (lf 3309863) (lf 8560090982201348735014) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1646761) (lf 3408225) (lf 7305793462074738245692) (lf 1646761)) (node (lf 133602945163411) (lf 7896107275837910876200) (lf 133602945163411) (lf 133602945163411)) (node (lf 102158438020455122562727954) (lf 76973599350796) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 138554573144292) (lf 666609718449569804) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 10537312389) (lf 927831143905607708) (lf 945870278742392912) (lf 10537312389)) (node (lf 103916399648939) (lf 117660227125306) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332287348809) (lf 1044940127917113380) (lf 53332287348809) (lf 53332287348809)) (node (lf 113643749955258445950812216) (lf 6936723450620822208532) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 8117414157133615890572) (lf 1117012567442522202) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 127007486189767) (lf 1008916274136842312) (lf 127007486189767) (lf 127007486189767)) (node (lf 139103322218653) (lf 891817741928415288) (lf 139103322218653) (lf 139103322218653)) (node (lf 1827007) (lf 6936777502612443775012) (lf 1827007) (lf 1827007))) (node (node (lf 3825541159) (lf 92369446043676) (lf 3825541159) (lf 3825541159)) (node (lf 1695823) (lf 8043744303011894837332) (lf 1695823) (lf 1695823)) (node (lf 1876165) (lf 936857586962661446) (lf 1876165) (lf 1876165)) (node (lf 3522871) (lf 8560235097389424853030) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 90117) (lf 3522875) (lf 801734199945347114) (lf 90117)) (node (lf 7046897705) (lf 8043537106642709839900) (lf 7046897705) (lf 7046897705)) (node (lf 100948774286038799349235726) (lf 9150566961834990714964) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7047274535) (lf 122608834773062) (lf 7047274535) (lf 7047274535))) (node (node (lf 5033517067) (lf 3539297) (lf 8117450201319434911804) (lf 5033517067)) (node (lf 1089973376418857106) (lf 927833887450169384) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 133605361361107) (lf 860278798225293332) (lf 133605361361107) (lf 133605361361107)) (node (lf 16175194347) (lf 7453223273088327909388) (lf 16175194347) (lf 16175194347))) (node (node (lf 5838659603) (lf 1116982328255512604) (lf 1044949470544724048) (lf 5838659603)) (node (lf 138001260109995) (lf 138550948364346) (lf 138001260109995) (lf 138001260109995)) (node (lf 66526426865737) (lf 122606553301028) (lf 66526426865737) (lf 66526426865737)) (node (lf 141303956185273) (lf 765693308298412052) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 221207) (lf 783718697226534928) (lf 221207) (lf 221207)) (node (lf 118211393151111) (lf 8265069196502723313736) (lf 118211393151111) (lf 118211393151111)) (node (lf 1135028616763703452) (lf 936853738202202168) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8658067553) (lf 8117369123332002562084) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1335431) (lf 3457353) (lf 882803389405626418) (lf 1335431)) (node (lf 10994736881380117200906) (lf 136349911810076) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8781650092566125265038) (lf 9298167939321234718810) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 66527500509225) (lf 1044946177043005514) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9887797105876965343236) (lf 3482023) (lf 8560280145480326545468) (lf 9887797105876965343236)) (node (lf 7852204069) (lf 9298113868637915480104) (lf 7852204069) (lf 7852204069)) (node (lf 48933972369429) (lf 945837291984273428) (lf 48933972369429) (lf 48933972369429)) (node (lf 16175145169) (lf 8560117989505461846028) (lf 16175145169) (lf 16175145169))) (node (node (lf 1515681) (lf 13423108168) (lf 1515681) (lf 1515681)) (node (lf 16980091037) (lf 131954818023496) (lf 16980091037) (lf 16980091037)) (node (lf 138003542139091) (lf 1044926379995160614) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599019) (lf 7231970434992514236436) (lf 16980599019) (lf 16980599019))) (node (node (lf 1564815) (lf 14227767312) (lf 1564815) (lf 1564815)) (node (lf 57730333745221) (lf 9150666034429723279432) (lf 57730333745221) (lf 57730333745221)) (node (lf 106389051217826615441096736) (lf 882808887433527356) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3293443) (lf 7305793448880598712356) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1351813) (lf 3539279) (lf 8560136028093227171896) (lf 1351813)) (node (lf 1351821) (lf 8265096193911231774748) (lf 1351821) (lf 1351821)) (node (lf 62128917192781) (lf 860285394758287372) (lf 62128917192781) (lf 62128917192781)) (node (lf 136905372803241) (lf 114356994695248) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 13892706439) (lf 3506557) (lf 8560226106682844512324) (lf 13892706439)) (node (lf 101717107859607) (lf 109962840309806) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327135043605) (lf 1004396186398179364) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389599349) (lf 891789699818504204) (lf 8389599349) (lf 8389599349))) (node (node (lf 8043618171440365453450) (lf 16644333688) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1728707) (lf 136353267253326) (lf 1728707) (lf 1728707)) (node (lf 68725987057755) (lf 860288695843356722) (lf 68725987057755) (lf 68725987057755)) (node (lf 14020102025498824769596) (lf 936830092259754004) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1400995) (lf 116553870311440) (lf 1400995) (lf 1400995)) (node (lf 58829979639883) (lf 1117010363385823308) (lf 58829979639883) (lf 58829979639883)) (node (lf 942147) (lf 1044938474623066172) (lf 942147) (lf 942147)) (node (lf 3440927) (lf 8560226089090658467876) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1630343) (lf 3178841) (lf 936849883469054008) (lf 1630343)) (node (lf 3154452497) (lf 11274911784) (lf 3154452497) (lf 3154452497)) (node (lf 131955422773448) (lf 945832893937762316) (lf 131955422773448) (lf 131955422773448)) (node (lf 16040943819) (lf 12818743384) (lf 16040943819) (lf 16040943819))) (node (node (lf 14161207443) (lf 119857706909712) (lf 108859436499014) (lf 14161207443)) (node (lf 16711622839) (lf 117659958689846) (lf 16711622839) (lf 16711622839)) (node (lf 103367511432038939215052822) (lf 936853736860024868) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577650871) (lf 6125057704176870785044) (lf 16577650871) (lf 16577650871))) (node (node (lf 121506840682645) (lf 123158389325900) (lf 121506840682645) (lf 121506840682645)) (node (lf 1026937276495052932) (lf 138553095848026) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 68725718556701) (lf 1044940128856637490) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105567) (lf 7231871364596804927524) (lf 2105567) (lf 2105567))) (node (node (lf 127005875364007) (lf 981902372551442448) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388921869) (lf 8265105228598277226574) (lf 44535388921869) (lf 44535388921869)) (node (lf 8929278100447367282850) (lf 122608700555332) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309867) (lf 8560118003799113007142) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 90119) (lf 3195205) (lf 6936804531906789441586) (lf 90119)) (node (lf 128104447402149) (lf 9297915703657241051164) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912858300615) (lf 9298239993616737894484) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577798375) (lf 1044957722384859206) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624254603) (lf 3260771) (lf 891816086218522684) (lf 13624254603)) (node (lf 3825623061) (lf 1008898681950797864) (lf 3825623061) (lf 3825623061)) (node (lf 120410953375891) (lf 860285395295158292) (lf 120410953375891) (lf 120410953375891)) (node (lf 16040943823) (lf 738667312487628812) (lf 16040943823) (lf 16040943823))) (node (node (lf 1499287) (lf 13087604776) (lf 1044956066809086040) (lf 1499287)) (node (lf 9224227824150620029098) (lf 981886979388571706) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12691900403601495457864) (lf 860288695038050342) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 136905708339384) (lf 7305712375291212873748) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1319067) (lf 92364077334544) (lf 1319067) (lf 1319067)) (node (lf 8486430125394151096454) (lf 8265096218100487585864) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 778331) (lf 101161445818424) (lf 778331) (lf 778331)) (node (lf 17249050873) (lf 7674674287159932289060) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1335443) (lf 3244363) (lf 891810590539431986) (lf 1335443)) (node (lf 12550758539) (lf 8265042150715703230492) (lf 12550758539) (lf 12550758539)) (node (lf 53331750412365) (lf 122608700391487) (lf 53331750412365) (lf 53331750412365)) (node (lf 108807751456828358694338600) (lf 122609103437898) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10537246859) (lf 3375481) (lf 7674737355146901635140) (lf 10537246859)) (node (lf 7852236821) (lf 8265123222106065813544) (lf 7852236821) (lf 7852236821)) (node (lf 64327135158341) (lf 122605479329812) (lf 64327135158341) (lf 64327135158341)) (node (lf 7852679251) (lf 8560136003903971360780) (lf 7852679251) (lf 7852679251))) (node (node (lf 6107144219) (lf 13825761358) (lf 6107144219) (lf 6107144219)) (node (lf 516143) (lf 14227767372) (lf 516143) (lf 516143)) (node (lf 138003542139035) (lf 122606687518758) (lf 138003542139035) (lf 138003542139035)) (node (lf 16846315707) (lf 846758099712180244) (lf 16846315707) (lf 16846315707))) (node (node (lf 2214830097) (lf 16107044880) (lf 2214830097) (lf 2214830097)) (node (lf 128106595147973) (lf 981897974504865868) (lf 128106595147973) (lf 128106595147973)) (node (lf 141302345474257) (lf 909830485197799484) (lf 141302345474257) (lf 141302345474257)) (node (lf 3293453) (lf 8560172045895129923620) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074183301) (lf 3260753) (lf 7674728341350577111096) (lf 11074183301)) (node (lf 3154468903) (lf 8265123215508996046876) (lf 3154468903) (lf 3154468903)) (node (lf 53331750363153) (lf 860290892316508172) (lf 53331750363153) (lf 53331750363153)) (node (lf 9150666052579048063144) (lf 990907373118521426) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 2214731789) (lf 3408255) (lf 945863681672626244) (lf 2214731789)) (node (lf 7010591510958326464662) (lf 117659421818926) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510330785941) (lf 828752497765449764) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023543) (lf 8560199054298754662412) (lf 2023543) (lf 2023543))) (node (node (lf 51129237020685) (lf 109962102145096) (lf 51129237020685) (lf 51129237020685)) (node (lf 42336097181701) (lf 123159530176596) (lf 42336097181701) (lf 42336097181701)) (node (lf 51133398294557) (lf 882803389875388466) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249050813) (lf 945837291514511380) (lf 17249050813) (lf 17249050813))) (node (node (lf 11342749829) (lf 131948912148496) (lf 11342749829) (lf 11342749829)) (node (lf 99740291233316286277107722) (lf 1117012562409111628) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1990885) (lf 891820491177246788) (lf 1990885) (lf 1990885)) (node (lf 3195173) (lf 990882084149723172) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355901063) (lf 3359067) (lf 945857082723811384) (lf 13355901063)) (node (lf 167128854757392) (lf 119858042454056) (lf 167128854757392) (lf 167128854757392)) (node (lf 1728595) (lf 990896930777956364) (lf 1728595) (lf 1728595)) (node (lf 15772246187) (lf 1044957723861254236) (lf 15772246187) (lf 15772246187))) (node (node (lf 7748434236364146507923) (lf 837759151358033948) (lf 8117504252211544850506) (lf 7748434236364146507923)) (node (lf 33539064487979) (lf 138550679928886) (lf 33539064487979) (lf 33539064487979)) (node (lf 999917328870719638) (lf 1004418176631062564) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 66528306077753) (lf 7231862348601457147924) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 121506572181645) (lf 1080977171206242382) (lf 121506572181645) (lf 121506572181645)) (node (lf 56630687899719) (lf 136355548954736) (lf 56630687899719) (lf 56630687899719)) (node (lf 139103322218715) (lf 97864320278578) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056415) (lf 7748380198661611896868) (lf 2056415) (lf 2056415))) (node (node (lf 8486285992611741450374) (lf 1135024762163740688) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 51132727140421) (lf 8265123242996786741326) (lf 51132727140421) (lf 51132727140421)) (node (lf 7047258149) (lf 1044942872669577284) (lf 7047258149) (lf 7047258149)) (node (lf 3211569) (lf 7305793449980110340134) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 7231970451485188653106) (lf 77978150488493595035746308)) (node (lf 12416524453) (lf 102265050841116) (lf 12416524453) (lf 12416524453)) (node (lf 114912858267791) (lf 9150566962934502342742) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040911015) (lf 936859779543466058) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624369291) (lf 3211625) (lf 8117477222917199183932) (lf 13624369291)) (node (lf 7852236851) (lf 7822347321140702724136) (lf 7852236851) (lf 7852236851)) (node (lf 8043744303020015894674) (lf 882810540257738772) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16040714415) (lf 8117369110137863028748) (lf 16040714415) (lf 16040714415))) (node (node (lf 12282159239) (lf 1080956280485314600) (lf 12282159239) (lf 12282159239)) (node (lf 1548349) (lf 9298140900131284402234) (lf 1548349) (lf 1548349)) (node (lf 51133398278219) (lf 882796792805621798) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615731) (lf 8560090972305744085012) (lf 8389615731) (lf 8389615731))) (node (node (lf 1826977) (lf 1080956277062172688) (lf 1826977) (lf 1826977)) (node (lf 44535120453701) (lf 8265105225299742343240) (lf 44535120453701) (lf 44535120453701)) (node (lf 1827035) (lf 1004423675531460664) (lf 1827035) (lf 1827035)) (node (lf 17249018081) (lf 828752499174735908) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1409392645) (lf 3391821) (lf 936846586813218866) (lf 1409392645)) (node (lf 12684976293) (lf 1008892084881031196) (lf 12684976293) (lf 12684976293)) (node (lf 62127843434569) (lf 666609717040283660) (lf 62127843434569) (lf 62127843434569)) (node (lf 132506789404873) (lf 122609505861712) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 3154255887) (lf 3473785) (lf 891820486144081988) (lf 3154255887)) (node (lf 65424767508519) (lf 9150593959243499175976) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327672078421) (lf 1044916484390510612) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577880275) (lf 7674728317161321299980) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537361547) (lf 14362632278) (lf 10537361547) (lf 10537361547)) (node (lf 1597507) (lf 16107044940) (lf 1597507) (lf 1597507)) (node (lf 9224371956933029675210) (lf 882798991828877354) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9298289549712696230074) (lf 7674728321559367811092) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 15100813469) (lf 927851479636181008) (lf 15100813469) (lf 15100813469)) (node (lf 15638012103) (lf 1135020364117164108) (lf 15638012103) (lf 15638012103)) (node (lf 1153045214564941984) (lf 1004417078730031164) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3326229) (lf 8560181053094384680996) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2617368583) (lf 3227987) (lf 8560172056890246201400) (lf 2617368583)) (node (lf 131403384971431) (lf 9298167905236374257692) (lf 131403384971431) (lf 131403384971431)) (node (lf 101553310987325458780586000) (lf 1004410478438940684) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 9150666052578913616040) (lf 115461539659858) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 3422724115) (lf 3539327) (lf 990899677946413124) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 136351119769646) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120960574963860) (lf 882810541331480612) (lf 120960574963860) (lf 120960574963860)) (node (lf 16712130803) (lf 936825696092291084) (lf 16712130803) (lf 16712130803))) (node (node (lf 85837127663780156267462668) (lf 981894680869027912) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 97926681079912863791333380) (lf 119861129461846) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332555767885) (lf 1004411580500721714) (lf 53332555767885) (lf 53332555767885)) (node (lf 1056887) (lf 1044916484390453268) (lf 1056887) (lf 1056887))) (node (node (lf 88859811120685952419553314) (lf 1008919572671741968) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 129207314768011) (lf 1135030259721961548) (lf 129207314768011) (lf 129207314768011)) (node (lf 1990887) (lf 909834883244310596) (lf 1990887) (lf 1990887)) (node (lf 3162407) (lf 990882085760368676) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1384581) (lf 3244381) (lf 101162855104568) (lf 1384581)) (node (lf 3959873587) (lf 138549740404776) (lf 3959873587) (lf 3959873587)) (node (lf 102158438020456222141603906) (lf 1044912086343999500) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1974501) (lf 127551134302303) (lf 1974501) (lf 1974501))) (node (node (lf 10537312403) (lf 900827138327379996) (lf 990902974870650954) (lf 10537312403)) (node (lf 94905178124558541550665770) (lf 109963645616186) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332287348821) (lf 990896932388569124) (lf 53332287348821) (lf 53332287348821)) (node (lf 66527500640313) (lf 738671708655091732) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 8117414157133615939732) (lf 1008923977362178134) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 98531217821732469624815622) (lf 954873077803089992) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139103053766813) (lf 882810542673657912) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023615) (lf 747687705881919524) (lf 2023615) (lf 2023615))) (node (node (lf 2751782949) (lf 1117015860944044048) (lf 2751782949) (lf 2751782949)) (node (lf 12249052440094493458500) (lf 9150593980134220103758) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1908965) (lf 122608700784708) (lf 1908965) (lf 1908965)) (node (lf 3359031) (lf 8560199068592405823526) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335429) (lf 3260743) (lf 8560136024794692288562) (lf 1335429)) (node (lf 1044936279962468516) (lf 116558702215196) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 131405532684431) (lf 9150666042126304673878) (lf 131405532684431) (lf 131405532684431)) (node (lf 9076870068535266164902) (lf 122609103208522) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 42332338626571) (lf 3285391) (lf 8560226102284798001212) (lf 42332338626571)) (node (lf 4094107685) (lf 8043735271623384268840) (lf 4094107685) (lf 4094107685)) (node (lf 1744981) (lf 1004411578487455764) (lf 1744981) (lf 1744981)) (node (lf 13577380161132323209296) (lf 7453313345080875483148) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 12416376981) (lf 12215148598) (lf 12416376981) (lf 12416376981)) (node (lf 8389107741) (lf 116561655005256) (lf 8389107741) (lf 8389107741)) (node (lf 104576584825608357357961290) (lf 1004417077253636134) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8255332443) (lf 7674674278363839266836) (lf 8255332443) (lf 8255332443))) (node (node (lf 1826971) (lf 12482723856) (lf 1826971) (lf 1826971)) (node (lf 57729796874311) (lf 9150566955237920948296) (lf 57729796874311) (lf 57729796874311)) (node (lf 53332555800657) (lf 105015709433912) (lf 53332555800657) (lf 53332555800657)) (node (lf 3187075) (lf 846766895805202468) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630683653) (lf 3408207) (lf 1044932977870307378) (lf 4630683653)) (node (lf 1548459) (lf 7896134290838605381660) (lf 1548459) (lf 1548459)) (node (lf 62127843434513) (lf 1004392886252634124) (lf 62127843434513) (lf 62127843434513)) (node (lf 136905372803301) (lf 1044949475577888848) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5301985295) (lf 3375485) (lf 8117477227315245695044) (lf 5301985295)) (node (lf 93696104730988573316399126) (lf 6863008546213539004462) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 64327403610133) (lf 122605479559188) (lf 64327403610133) (lf 64327403610133)) (node (lf 16309182643) (lf 882782500563746828) (lf 16309182643) (lf 16309182643))) (node (node (lf 14698111123) (lf 15033720928) (lf 14698111123) (lf 14698111123)) (node (lf 680003) (lf 117661569302606) (lf 680003) (lf 680003)) (node (lf 9224371956382669815962) (lf 1004423674591936554) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020102025499227619388) (lf 8560172037099036901396) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 352291) (lf 1008916274136809488) (lf 352291) (lf 352291)) (node (lf 15638077641) (lf 1117009263874179148) (lf 15638077641) (lf 15638077641)) (node (lf 876645) (lf 122608163684412) (lf 876645) (lf 876645)) (node (lf 3490077) (lf 8560199067492894195748) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4765048839) (lf 3359063) (lf 7674755362948341383224) (lf 4765048839)) (node (lf 1071961176664260774) (lf 100066832859176) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 132506252353743) (lf 1004413776973873164) (lf 132506252353743) (lf 132506252353743)) (node (lf 1958123) (lf 122610311200856) (lf 1958123) (lf 1958123))) (node (node (lf 10403094675) (lf 1597456) (lf 8560226107782356140102) (lf 10403094675)) (node (lf 66524279136297) (lf 102266795671606) (lf 66524279136297) (lf 66524279136297)) (node (lf 48934106587207) (lf 891802892548751396) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880279) (lf 1044912086343942156) (lf 16577880279) (lf 16577880279))) (node (node (lf 121506572230805) (lf 117658683621452) (lf 121506572230805) (lf 121506572230805)) (node (lf 1026937276696404162) (lf 138552827412566) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 53332555702301) (lf 1004418177570586674) (lf 53332555702301) (lf 53332555702301)) (node (lf 115457138689183988937637950) (lf 6272640672762163413028) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 127005338443943) (lf 963886874261880848) (lf 127005338443943) (lf 127005338443943)) (node (lf 1053962173196812426) (lf 8265096221399022469198) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1925315) (lf 1004417079266902084) (lf 1925315) (lf 1925315)) (node (lf 3424553) (lf 801732000922091558) (lf 3424553) (lf 3424553)))) (node (node (node (lf 109962438164612) (lf 3440993) (lf 7453367414664683094076) (lf 109962438164612)) (node (lf 133603213598867) (lf 8265042157312772997160) (lf 133603213598867) (lf 133603213598867)) (node (lf 102158438020456222074355730) (lf 122604942688268) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1957999) (lf 6125057699778824273932) (lf 1957999) (lf 1957999))) (node (node (lf 14295474325) (lf 927848736091652124) (lf 990906273405534288) (lf 14295474325)) (node (lf 103916399648923) (lf 119859250413626) (lf 103916399648923) (lf 103916399648923)) (node (lf 66526963769431) (lf 1044925280483532836) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643491687329514818043960) (lf 7674593213570546450452) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 270363) (lf 1117015865977405536) (lf 270363) (lf 270363)) (node (lf 113812943986823) (lf 1080973869248512072) (lf 113812943986823) (lf 113812943986823)) (node (lf 139103053717661) (lf 891813887665029176) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445859000902036996286) (lf 7231925407792333471780) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 7046766631) (lf 7379454319987958022172) (lf 7046766631) (lf 7046766631)) (node (lf 44535523139655) (lf 8265105231896812109908) (lf 44535523139655) (lf 44535523139655)) (node (lf 1876133) (lf 1004417079401119814) (lf 1876133) (lf 1876133)) (node (lf 3359035) (lf 1044926379995103270) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 828755795830571050) (lf 155653)) (node (lf 10920940896786378440740) (lf 8264898035527627112476) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 100949364644900102929465358) (lf 8855446078252865290324) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449927751) (lf 990900776048754758) (lf 7449927751) (lf 7449927751))) (node (node (lf 9597722763) (lf 3162467) (lf 8560172059089269456956) (lf 9597722763)) (node (lf 8929061901273685835922) (lf 954855485617045544) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 120410819158163) (lf 1004393986301149204) (lf 120410819158163) (lf 120410819158163)) (node (lf 16175194343) (lf 7674584201973245181964) (lf 16175194343) (lf 16175194343))) (node (node (lf 5838921751) (lf 1134996726765027356) (lf 990907372917162066) (lf 5838921751)) (node (lf 138001260109979) (lf 900822185156345914) (lf 138001260109979) (lf 138001260109979)) (node (lf 66526963769417) (lf 1004396186532397094) (lf 66526963769417) (lf 66526963769417)) (node (lf 140754200477928) (lf 6789203541226405904404) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 221199) (lf 837761893560287248) (lf 221199) (lf 221199)) (node (lf 127007486173319) (lf 9150512912042392404040) (lf 127007486173319) (lf 127007486173319)) (node (lf 1135030266232471708) (lf 936849883938816056) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 8658034801) (lf 8560090981101837107236) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1204363) (lf 3490121) (lf 882803391284674610) (lf 1204363)) (node (lf 12550791339) (lf 138548935098396) (lf 12550791339) (lf 12550791339)) (node (lf 8781650092016033906830) (lf 9298276025712291807322) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 108807751488355205487820872) (lf 1044946171204460618) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 9887797112474236461066) (lf 3506545) (lf 990895279899902012) (lf 9887797112474236461066)) (node (lf 7852204053) (lf 8265105207707556298792) (lf 7852204053) (lf 7852204053)) (node (lf 51132995625029) (lf 1004418175557320724) (lf 51132995625029) (lf 51132995625029)) (node (lf 17248952529) (lf 828739305035202572) (lf 17248952529) (lf 17248952529))) (node (node (lf 101165808402580) (lf 13423370312) (lf 101165808402580) (lf 101165808402580)) (node (lf 138551150198940) (lf 136352864600136) (lf 138551150198940) (lf 138551150198940)) (node (lf 121510733439131) (lf 1044957720237375526) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599003) (lf 7305757411287486660628) (lf 16980599003) (lf 16980599003))) (node (node (lf 1826959) (lf 14362001424) (lf 1826959) (lf 1826959)) (node (lf 57730333810761) (lf 9298276015816687157320) (lf 57730333810761) (lf 57730333810761)) (node (lf 106390194929471084095537184) (lf 1004410481660166204) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3318163) (lf 7453367401470543560740) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1613957) (lf 3178833) (lf 846777892800528440) (lf 1613957)) (node (lf 1548429) (lf 9150539909450900865052) (lf 1548429) (lf 1548429)) (node (lf 53331750395921) (lf 860288693293219852) (lf 53331750395921) (lf 53331750395921)) (node (lf 132506789159081) (lf 122609506091088) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 13892968591) (lf 3539325) (lf 936856482417868868) (lf 13892968591)) (node (lf 135802102669479) (lf 11677564974) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726248130400632852) (lf 860285396368900132) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121131093) (lf 7674755338759085572108) (lf 8121131093) (lf 8121131093))) (node (node (lf 1286173) (lf 16644595832) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 138552290541646) (lf 1613893) (lf 1613893)) (node (lf 53332555816989) (lf 860290894866645042) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599005) (lf 8117504222524730900500) (lf 16980599005) (lf 16980599005))) (node (node (lf 1466531) (lf 117653516156944) (lf 1466531) (lf 1466531)) (node (lf 99740291233317385855918146) (lf 1135024762163740748) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 106994141370981130044981282) (lf 1044957721713770556) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490079) (lf 936838890231824420) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208351879) (lf 3211609) (lf 8117504242315940200504) (lf 11208351879)) (node (lf 7583686697) (lf 113260972589096) (lf 7583686697) (lf 7583686697)) (node (lf 131956429430990) (lf 1004418175020449804) (lf 131956429430990) (lf 131956429430990)) (node (lf 16040943787) (lf 7785406552) (lf 16040943787) (lf 16040943787))) (node (node (lf 12013756563) (lf 123156241842192) (lf 1044943972986585158) (lf 12013756563)) (node (lf 16711622825) (lf 123157516910646) (lf 16711622825) (lf 16711622825)) (node (lf 135804116164807) (lf 936838888822538276) (lf 135804116164807) (lf 135804116164807)) (node (lf 9150697582724241866934) (lf 6567779561946705330196) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 121506840682637) (lf 131952334995532) (lf 121506840682637) (lf 121506840682637)) (node (lf 1630279) (lf 131956428636256) (lf 1630279) (lf 1630279)) (node (lf 68725718491165) (lf 1044957721042681906) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105535) (lf 7305658340891777351716) (lf 2105535) (lf 2105535))) (node (node (lf 127005338427527) (lf 1008923970718318608) (lf 127005338427527) (lf 127005338427527)) (node (lf 51132458688581) (lf 8855401038958056620110) (lf 51132458688581) (lf 51132458688581)) (node (lf 1876069) (lf 990899676537126980) (lf 1876069) (lf 1876069)) (node (lf 3326251) (lf 7674692302657953431590) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 155655) (lf 3227973) (lf 7674674294856513683506) (lf 155655)) (node (lf 12416524455) (lf 6862972507520915324956) (lf 12416524455) (lf 12416524455)) (node (lf 131405666967755) (lf 9298276022413756923988) (lf 131405666967755) (lf 131405666967755)) (node (lf 15638257863) (lf 108859436556358) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476787339) (lf 3309923) (lf 8560181066288524214332) (lf 11476787339)) (node (lf 7852204083) (lf 1080956277062467624) (lf 7852204083) (lf 7852204083)) (node (lf 133605092909203) (lf 1004400583371014164) (lf 133605092909203) (lf 133605092909203)) (node (lf 16040943791) (lf 8560036924712169029644) (lf 16040943791) (lf 16040943791))) (node (node (lf 1761431) (lf 92369916100648) (lf 120954064437336) (lf 1761431)) (node (lf 9224227824150620029082) (lf 7896134307331279798330) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12691900407449987498056) (lf 1004403883113906214) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1153058410315186360) (lf 7674647256766074994708) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1319063) (lf 927833887449874448) (lf 1319063) (lf 1319063)) (node (lf 8486466154191170060422) (lf 9150539933640156676168) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 778327) (lf 122607895248952) (lf 778327) (lf 778327)) (node (lf 17249050865) (lf 828752497295687716) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1597587) (lf 3293515) (lf 7674755359649806499890) (lf 1597587)) (node (lf 15772115115) (lf 9150485866255372320796) (lf 15772115115) (lf 15772115115)) (node (lf 62127843434573) (lf 107764958093380) (lf 62127843434573) (lf 62127843434573)) (node (lf 108807751488355205487591464) (lf 945870277333106768) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 10537246853) (lf 3408249) (lf 891820484265033796) (lf 10537246853)) (node (lf 7852040213) (lf 8855419032465845207080) (lf 7852040213) (lf 7852040213)) (node (lf 46734814781461) (lf 990873288258060308) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852679219) (lf 846753703544717324) (lf 7852679219) (lf 7852679219))) (node (node (lf 6107127827) (lf 13826023502) (lf 6107127827) (lf 6107127827)) (node (lf 1564859) (lf 14362001484) (lf 1564859) (lf 1564859)) (node (lf 138003407855819) (lf 1004400584847409194) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846250203) (lf 8117414150532183326740) (lf 16846250203) (lf 16846250203))) (node (node (lf 6509830173) (lf 16643981328) (lf 6509830173) (lf 6509830173)) (node (lf 13490512069) (lf 1008919572671742028) (lf 13490512069) (lf 13490512069)) (node (lf 123709890896033) (lf 1004413780195098684) (lf 123709890896033) (lf 123709890896033)) (node (lf 3326221) (lf 882795694703280164) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221666949) (lf 3342673) (lf 7748515317645549535288) (lf 13221666949)) (node (lf 7449468967) (lf 9298140883638609985564) (lf 7449468967) (lf 7449468967)) (node (lf 62127843385361) (lf 1004406080392364044) (lf 62127843385361) (lf 62127843385361)) (node (lf 8855486620552901755048) (lf 1004423677276291154) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5435957261) (lf 3441023) (lf 990899676335767620) (lf 5435957261)) (node (lf 9076653869361651925158) (lf 119858445107246) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 117112149942421) (lf 1004403882979688484) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147479) (lf 936825694213242892) (lf 8121147479) (lf 8121147479))) (node (node (lf 51131384569869) (lf 927851485340483656) (lf 51131384569869) (lf 51131384569869)) (node (lf 55531042086981) (lf 131955623329876) (lf 55531042086981) (lf 55531042086981)) (node (lf 68725718605901) (lf 1004410480989077554) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980353213) (lf 8117513229723985657876) (lf 16980353213) (lf 16980353213))) (node (node (lf 15369314469) (lf 954876376337989648) (lf 15369314469) (lf 15369314469)) (node (lf 99740291233317385788735498) (lf 1135026961187029068) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1876163) (lf 891820484734795844) (lf 1876163) (lf 1876163)) (node (lf 3227941) (lf 1044925280483475492) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13356032135) (lf 3391835) (lf 945857084602859576) (lf 13356032135)) (node (lf 167133283991592) (lf 123156577386536) (lf 167133283991592) (lf 167133283991592)) (node (lf 50033618231379) (lf 990868890211549196) (lf 50033618231379) (lf 50033618231379)) (node (lf 1974507) (lf 120954064461916) (lf 1974507) (lf 1974507))) (node (node (lf 1220629) (lf 10940022812) (lf 8560226109981379395658) (lf 1220629)) (node (lf 33539064422427) (lf 900819986133090358) (lf 33539064422427) (lf 33539064422427)) (node (lf 1108007568553951382) (lf 105014367027236) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66528305946681) (lf 7305649324896429572116) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 121508719730837) (lf 1008922875703066708) (lf 121508719730837) (lf 121508719730837)) (node (lf 47834057990151) (lf 138554572243056) (lf 47834057990151) (lf 47834057990151)) (node (lf 123709890977949) (lf 122607492825138) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056383) (lf 747687704002871332) (lf 2056383) (lf 2056383))) (node (node (lf 8486322021408760414342) (lf 1008926169741606928) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535388872717) (lf 9150566958536455831630) (lf 44535388872717) (lf 44535388872717)) (node (lf 7852564549) (lf 1044957722250641476) (lf 7852564549) (lf 7852564549)) (node (lf 3244337) (lf 7674728331454972461094) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1106053) (lf 3162439) (lf 7674692309255023198258) (lf 1106053)) (node (lf 128105521160357) (lf 9297996768450533867548) (lf 128105521160357) (lf 128105521160357)) (node (lf 131405666967695) (lf 8855446079352376918102) (lf 131405666967695) (lf 131405666967695)) (node (lf 16577781959) (lf 1004417079669555274) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624500363) (lf 3260777) (lf 8560199080687033729084) (lf 13624500363)) (node (lf 3422855189) (lf 8265069178910537269288) (lf 3422855189) (lf 3422855189)) (node (lf 8929188018558074372242) (lf 882786897200971796) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8855513644349823500462) (lf 801717707270930444) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14429642887) (lf 1134999476013858856) (lf 14429642887) (lf 14429642887)) (node (lf 4094124061) (lf 9298167921729048674362) (lf 4094124061) (lf 4094124061)) (node (lf 67626206978123) (lf 1004410480183771174) (lf 67626206978123) (lf 67626206978123)) (node (lf 8389615723) (lf 801722105317441556) (lf 8389615723) (lf 8389615723))) (node (node (lf 1269911) (lf 1116985074618007568) (lf 1269911) (lf 1269911)) (node (lf 48933166964805) (lf 9150548940839411433544) (lf 48933166964805) (lf 48933166964805)) (node (lf 1827031) (lf 1044940129259290680) (lf 1827031) (lf 1827031)) (node (lf 17248952545) (lf 7231970443788607258660) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 2483134469) (lf 3457357) (lf 945853786067976242) (lf 2483134469)) (node (lf 11476967565) (lf 1116978477548535836) (lf 11476967565) (lf 11476967565)) (node (lf 44535523123217) (lf 1004384090159480844) (lf 44535523123217) (lf 44535523123217)) (node (lf 132506789404841) (lf 990906280049344592) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5301739535) (lf 3506553) (lf 7674755369545411149892) (lf 5301739535)) (node (lf 93696104730989123407855654) (lf 9298167911833444024360) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51133264076821) (lf 1044957719029415956) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577880243) (lf 882782498684698636) (lf 16577880243) (lf 16577880243))) (node (node (lf 12550643867) (lf 14362894422) (lf 12550643867) (lf 12550643867)) (node (lf 565315) (lf 16643981388) (lf 565315) (lf 565315)) (node (lf 8191345281055680184474) (lf 1004410480452206634) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2072701) (lf 7748515297854340235284) (lf 2072701) (lf 2072701))) (node (node (lf 1843361) (lf 954873077803057168) (lf 1843361) (lf 1843361)) (node (lf 128107132035269) (lf 963886874261880908) (lf 128107132035269) (lf 128107132035269)) (node (lf 9445746397716005126304) (lf 945859282216828988) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3375389) (lf 891802893958037540) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4764852231) (lf 3277139) (lf 882806689819557944) (lf 4764852231)) (node (lf 131403384971407) (lf 9150666010240467468316) (lf 131403384971407) (lf 131403384971407)) (node (lf 101553901350691461298454544) (lf 891789698409218060) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1925227) (lf 115456506323026) (lf 1925227) (lf 1925227))) (node (node (lf 5570207763) (lf 1597475) (lf 1044942873474957380) (lf 5570207763)) (node (lf 1515577) (lf 138550143057966) (lf 1515577) (lf 1515577)) (node (lf 117112082825364) (lf 882795693293994020) (lf 117112082825364) (lf 117112082825364)) (node (lf 16712130791) (lf 945832893468000268) (lf 16712130791) (lf 16712130791))) (node (node (lf 85837127663781805736230924) (lf 1008916278633300040) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 97926681115941660810297348) (lf 123159664394326) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 68725987057749) (lf 1004413779524010034) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056879) (lf 81371645804564) (lf 1056879) (lf 1056879))) (node (node (lf 88859811084653856798556166) (lf 1080977167783411728) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1053962173398212802) (lf 1135043453861691468) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1892547) (lf 1004413780731969604) (lf 1892547) (lf 1892547)) (node (lf 3211559) (lf 1044925281288912932) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1646725) (lf 3318163) (lf 8560280143281303289912) (lf 1646725)) (node (lf 102816619585683) (lf 900812289551695912) (lf 102816619585683) (lf 102816619585683)) (node (lf 102157552558725185994768402) (lf 1044957718492545036) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2072817) (lf 127558315049064) (lf 2072817) (lf 2072817))) (node (node (lf 14295408787) (lf 89620667269148) (lf 8560280153176907939914) (lf 14295408787)) (node (lf 94905178124558541550665754) (lf 12482871354) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 48934106603593) (lf 990882084351082532) (lf 48934106603593) (lf 48934106603593)) (node (lf 113643749955258445950943320) (lf 8560027921910960783380) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 8117414157133615939724) (lf 1008926174237950042) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 98531217821735768159698950) (lf 963880277192048712) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139103322218709) (lf 882806688410271800) (lf 139103322218709) (lf 139103322218709)) (node (lf 1958111) (lf 8560054952304818077732) (lf 1958111) (lf 1958111))) (node (node (lf 31338833174565) (lf 1117024657037197328) (lf 31338833174565) (lf 31338833174565)) (node (lf 12249052440094493458444) (lf 9150666037728258162766) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 15638241477) (lf 909835982755938374) (lf 15638241477) (lf 15638241477)) (node (lf 3424567) (lf 936839987864404006) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597573) (lf 3293511) (lf 846774594265645106) (lf 1597573)) (node (lf 1400875) (lf 117658213859356) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125297862) (lf 9298239994716249522262) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1908841) (lf 990902981514461258) (lf 1908841) (lf 1908841))) (node (node (lf 42332338626565) (lf 3408241) (lf 936852084371357756) (lf 42332338626565)) (node (lf 4094107669) (lf 8265096200508301541416) (lf 4094107669) (lf 4094107669)) (node (lf 51133264076883) (lf 1004413777510744084) (lf 51133264076883) (lf 51133264076883)) (node (lf 16175194345) (lf 7674674273965792755724) (lf 16175194345) (lf 16175194345))) (node (node (lf 1515671) (lf 13087719478) (lf 1515671) (lf 1515671)) (node (lf 12685107357) (lf 117661166649416) (lf 12685107357) (lf 12685107357)) (node (lf 104576584825608357357961242) (lf 1004418176765280294) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255266875) (lf 7748461254658811691028) (lf 8255266875) (lf 8255266875))) (node (node (lf 1237135) (lf 13422362640) (lf 1237135) (lf 1237135)) (node (lf 57730333745223) (lf 8855446071655795523656) (lf 57730333745223) (lf 57730333745223)) (node (lf 70925010313305) (lf 101162855161912) (lf 70925010313305) (lf 70925010313305)) (node (lf 3195139) (lf 8117414159328276348964) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630814725) (lf 3440975) (lf 7231970454783723536440) (lf 4630814725)) (node (lf 1400973) (lf 9150512887853136592924) (lf 1400973) (lf 1400973)) (node (lf 53331750395977) (lf 747674510333100044) (lf 53331750395977) (lf 53331750395977)) (node (lf 136904835899593) (lf 1044949469739343952) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11745222795) (lf 3391869) (lf 8560199085085080240196) (lf 11745222795)) (node (lf 101717107957927) (lf 100067235512366) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327672045637) (lf 860278799299035172) (lf 64327672045637) (lf 64327672045637)) (node (lf 1126035163082014898) (lf 7453376395475658784780) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 12550627467) (lf 15033983072) (lf 12550627467) (lf 12550627467)) (node (lf 1614019) (lf 119860592590926) (lf 1614019) (lf 1614019)) (node (lf 1810525) (lf 1044940128319766570) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658288700) (lf 882786898610257940) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 417827) (lf 1080973869248479248) (lf 417827) (lf 417827)) (node (lf 1044949476249747652) (lf 1135023662652096588) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 876647) (lf 990895278490615868) (lf 876647) (lf 876647)) (node (lf 3522845) (lf 909817292467552292) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1171591) (lf 3424599) (lf 909828285704781880) (lf 1171591)) (node (lf 1071961176664260750) (lf 102265856147496) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 132506252353737) (lf 936853735249412108) (lf 132506252353737) (lf 132506252353737)) (node (lf 2056427) (lf 127556167467096) (lf 2056427) (lf 2056427))) (node (node (lf 12013707411) (lf 109962102112272) (lf 936857581929496646) (lf 12013707411)) (node (lf 8120639529) (lf 109963377180726) (lf 8120639529) (lf 8120639529)) (node (lf 65426915254343) (lf 1004411579561197604) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880247) (lf 76973599293452) (lf 16577880247) (lf 16577880247))) (node (node (lf 121506572230797) (lf 119857706909772) (lf 121506572230797) (lf 121506572230797)) (node (lf 954873085387358340) (lf 123159932829786) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 68725987057693) (lf 105015306551346) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105595) (lf 6567788577942053109796) (lf 2105595) (lf 2105595))) (node (node (lf 100616656707719) (lf 1008922871206674448) (lf 100616656707719) (lf 100616656707719)) (node (lf 8634058124478159274122) (lf 8855392031758801862734) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1925283) (lf 945863680263340100) (lf 1925283) (lf 1925283)) (node (lf 3162411) (lf 6936804525309719674918) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1138699) (lf 3473761) (lf 7674728343549600366652) (lf 1138699)) (node (lf 837769598262853778) (lf 8855337967672552390696) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 120410953392339) (lf 860277698713649172) (lf 120410953392339) (lf 120410953392339)) (node (lf 7584211023) (lf 6936714439023520940044) (lf 7584211023) (lf 7584211023))) (node (node (lf 14295408773) (lf 963877533110681628) (lf 1044949469739286608) (lf 14295408773)) (node (lf 138001394393267) (lf 123157785346106) (lf 138001394393267) (lf 138001394393267)) (node (lf 66526426882121) (lf 1044957720103157796) (lf 66526426882121) (lf 66526426882121)) (node (lf 113643749955258445145505848) (lf 8560036929110215540756) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 270359) (lf 756690501989793808) (lf 270359) (lf 270359)) (node (lf 127008023060679) (lf 1117002666804346952) (lf 127008023060679) (lf 127008023060679)) (node (lf 1135030266232520916) (lf 1004411580903374904) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2105473) (lf 7305712384087305895972) (lf 2105473) (lf 2105473))) (node (node (lf 57728185999399) (lf 756690504405811228) (lf 57728185999399) (lf 57728185999399)) (node (lf 61028331806791) (lf 8855401042256591503444) (lf 61028331806791) (lf 61028331806791)) (node (lf 15369543845) (lf 945864779774967878) (lf 15369543845) (lf 15369543845)) (node (lf 3391803) (lf 8560280133385698639910) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 286725) (lf 3547567) (lf 8560118005998136262698) (lf 286725)) (node (lf 101716168335525) (lf 8855193845887406506012) (lf 101716168335525) (lf 101716168335525)) (node (lf 100949364644900102929432590) (lf 9150593983432754987092) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 6912794663) (lf 1004423676470984774) (lf 6912794663) (lf 6912794663))) (node (node (lf 10403029131) (lf 3195235) (lf 882808888842813500) (lf 10403029131)) (node (lf 4094107699) (lf 963862685006004264) (lf 4094107699) (lf 4094107699)) (node (lf 133604958691475) (lf 860280997248581652) (lf 133604958691475) (lf 133604958691475)) (node (lf 16175194319) (lf 8117306059743079727116) (lf 16175194319) (lf 16175194319))) (node (node (lf 1237139) (lf 783718705078321192) (lf 115456506265682) (lf 1237139)) (node (lf 138001260044443) (lf 9150485882748046737466) (lf 138001260044443) (lf 138001260044443)) (node (lf 103972048137830297584173128) (lf 860285396503117862) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 1153058410315186360) (lf 6936777493816350752788) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 778267) (lf 11274616848) (lf 778267) (lf 778267)) (node (lf 8486466157489772093634) (lf 7896161336625625464904) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1826911) (lf 945857083193573432) (lf 1826911) (lf 1826911)) (node (lf 8658034785) (lf 801730901410463780) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1335435) (lf 3162443) (lf 7674737345251296985138) (lf 1335435)) (node (lf 11745452171) (lf 7896107269240841109532) (lf 11745452171) (lf 11745452171)) (node (lf 1712209) (lf 9298240000213807661152) (lf 1712209) (lf 1712209)) (node (lf 108807751488355205487820840) (lf 1044957722653294666) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 9887797112474035109892) (lf 3277173) (lf 1044938475428446268) (lf 9887797112474035109892)) (node (lf 4093943829) (lf 9150548923247225389096) (lf 4093943829) (lf 4093943829)) (node (lf 64327672045651) (lf 105013293285396) (lf 64327672045651) (lf 64327672045651)) (node (lf 1153054011731804368) (lf 7231970430594467725324) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1269787) (lf 1335372) (lf 1269787) (lf 1269787)) (node (lf 516155) (lf 138551887888456) (lf 516155) (lf 516155)) (node (lf 138003542139083) (lf 105014501474342) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980598971) (lf 7453331363877431509012) (lf 16980598971) (lf 16980598971))) (node (node (lf 8191210140627507527822) (lf 14630469648) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12101532535098593321030) (lf 954876376337989708) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 106390194929471084095471648) (lf 1004411581171810364) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3178765) (lf 7674728330355460833316) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10000375941) (lf 3211601) (lf 7305793459875714990136) (lf 10000375941)) (node (lf 103365502861452) (lf 9298113862040845713436) (lf 103365502861452) (lf 103365502861452)) (node (lf 62127843418129) (lf 828739303625916428) (lf 62127843418129) (lf 62127843418129)) (node (lf 136904835670185) (lf 115455096979538) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 927837190347636870) (lf 3359103) (lf 945863679793578052) (lf 927837190347636870)) (node (lf 100617327796375) (lf 113261375242286) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762974726248130400518164) (lf 1004400584444756004) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8389566549) (lf 909804096448970764) (lf 8389566549) (lf 8389566549))) (node (node (lf 33537319477261) (lf 16912769148) (lf 33537319477261) (lf 33537319477261)) (node (lf 46734412161093) (lf 117661971955796) (lf 46734412161093) (lf 46734412161093)) (node (lf 51133398294605) (lf 1004406082942500914) (lf 51133398294605) (lf 51133398294605)) (node (lf 16980598973) (lf 8560226080294565445652) (lf 16980598973) (lf 16980598973))) (node (node (lf 1351717) (lf 119852807847952) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 1008926169741606988) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1892581) (lf 105015977869372) (lf 1892581) (lf 1892581)) (node (lf 3522847) (lf 8560235096289913225252) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355835527) (lf 3277145) (lf 8560226100085774745656) (lf 13355835527)) (node (lf 7583686673) (lf 116559507521576) (lf 7583686673) (lf 7583686673)) (node (lf 1080987069898670280) (lf 76972190007308) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16846250187) (lf 14966227032) (lf 16846250187) (lf 16846250187))) (node (node (lf 14161240211) (lf 131952334995472) (lf 7748569370736682729546) (lf 14161240211)) (node (lf 136351858475176) (lf 131953610063926) (lf 136351858475176) (lf 136351858475176)) (node (lf 118211661586583) (lf 1004417077119418404) (lf 118211661586583) (lf 118211661586583)) (node (lf 2039929) (lf 6789140490831622602772) (lf 2039929) (lf 2039929))) (node (node (lf 121508719763613) (lf 1008919577168183374) (lf 121508719763613) (lf 121508719763613)) (node (lf 47834058006599) (lf 136354475212896) (lf 47834058006599) (lf 47834058006599)) (node (lf 105181121531399715726983244) (lf 97864320016434) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2056439) (lf 7453232293481722200100) (lf 2056439) (lf 2056439))) (node (node (lf 6715398561535624495238) (lf 1080981565829988368) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 42336231399437) (lf 9150548944137946316878) (lf 42336231399437) (lf 42336231399437)) (node (lf 7852597349) (lf 1004423676336767044) (lf 7852597349) (lf 7852597349)) (node (lf 3359023) (lf 8560136018197622521894) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 286727) (lf 3260741) (lf 828760193877082162) (lf 286727)) (node (lf 128105521160359) (lf 95667980976156) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912858300559) (lf 8265123247394833252438) (lf 114912858300559) (lf 114912858300559)) (node (lf 15638257831) (lf 122608835002438) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624270987) (lf 3342691) (lf 7674755365147364638780) (lf 13624270987)) (node (lf 4094058533) (lf 1116985074618302504) (lf 4094058533) (lf 4094058533)) (node (lf 133605361344659) (lf 1004403881905946644) (lf 133605361344659) (lf 133605361344659)) (node (lf 16040911055) (lf 6936777489418304241676) (lf 16040911055) (lf 16040911055))) (node (node (lf 12282159251) (lf 927833893154439208) (lf 127551134302296) (lf 12282159251)) (node (lf 9224227824150619963546) (lf 8265105217603160948794) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12691900407449987481672) (lf 860290894061338662) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 140754200363192) (lf 7748434233061047418900) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 1319055) (lf 981877083783626768) (lf 1319055) (lf 1319055)) (node (lf 8486466157489704943750) (lf 9298113886230101524552) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 778319) (lf 990896933730746424) (lf 778319) (lf 778319)) (node (lf 17249050849) (lf 8117396144929766834212) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 7158066364012550996100) (lf 3342667) (lf 909824989048946738) (lf 7158066364012550996100)) (node (lf 102816082649227) (lf 954848888547278876) (lf 102816082649227) (lf 102816082649227)) (node (lf 44535523155985) (lf 12818571352) (lf 44535523155985) (lf 44535523155985)) (node (lf 108807751488355205353373736) (lf 1004418179583852624) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 85771370446980) (lf 3424633) (lf 8117459212916736180292) (lf 85771370446980)) (node (lf 1499191) (lf 9298140890235679752232) (lf 1499191) (lf 1499191)) (node (lf 64327135158293) (lf 1004423673115541524) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986896979) (lf 7305793435686459179020) (lf 7986896979) (lf 7986896979))) (node (node (lf 6107389979) (lf 14228414548) (lf 6107389979) (lf 6107389979)) (node (lf 1564855) (lf 14630469708) (lf 1564855) (lf 1564855)) (node (lf 120410684874907) (lf 860288695306485802) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846250171) (lf 8560136008302017871892) (lf 16846250171) (lf 16846250171))) (node (node (lf 6509830161) (lf 16912449552) (lf 6509830161) (lf 6509830161)) (node (lf 128107132035271) (lf 1080977167783411788) (lf 128107132035271) (lf 128107132035271)) (node (lf 1153045214564942032) (lf 936853738470637628) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3457297) (lf 7674737337554715590692) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221798021) (lf 3162451) (lf 882806687940509752) (lf 13221798021)) (node (lf 91277957943849737030778894) (lf 8855446047466539712540) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62128917192721) (lf 882810539720867852) (lf 62128917192721) (lf 62128917192721)) (node (lf 9150634525732254580904) (lf 1044950569250971730) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10035389081661512728588) (lf 3473791) (lf 1044942872669519940) (lf 10035389081661512728588)) (node (lf 9076653869361651925142) (lf 123156980039726) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510330671253) (lf 860290893927120932) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147447) (lf 8117504218126684389388) (lf 8121147447) (lf 8121147447))) (node (node (lf 85837127663781805736280084) (lf 954873083104755784) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 97926681115943860034904130) (lf 136353669906516) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 51133398229021) (lf 891817741525762098) (lf 51133398229021) (lf 51133398229021)) (node (lf 1153060609606779068) (lf 945837293393559572) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1026913085091496068) (lf 963883575726948368) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 129207314800843) (lf 1080987063388209228) (lf 129207314800843) (lf 129207314800843)) (node (lf 1876131) (lf 1004411581708681284) (lf 1876131) (lf 1876131)) (node (lf 3309861) (lf 90167738826788) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1384583) (lf 3473755) (lf 990893079266000952) (lf 1384583)) (node (lf 167133283942416) (lf 131952670539816) (lf 167133283942416) (lf 167133283942416)) (node (lf 47834460741651) (lf 1004423672578670604) (lf 47834460741651) (lf 47834460741651)) (node (lf 2072811) (lf 122610311397468) (lf 2072811) (lf 2072811))) (node (node (lf 5704491029) (lf 13087506460) (lf 8560235117180634153034) (lf 5704491029)) (node (lf 67623924883483) (lf 954863182198439990) (lf 67623924883483) (lf 67623924883483)) (node (lf 1108007568553853078) (lf 90166329540644) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 70926621024345) (lf 7674584206371291693076) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 6936696433977169445004) (lf 981902377450422358) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 98531217821735768226848834) (lf 138555109113976) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 139103053766869) (lf 860290895269298232) (lf 139103053766869) (lf 139103053766869)) (node (lf 2023663) (lf 8117315080136474017828) (lf 2023663) (lf 2023663))) (node (node (lf 8486322024707295297670) (lf 1080983764853276688) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132727140365) (lf 9298140911126400680014) (lf 51132727140365) (lf 51132727140365)) (node (lf 7852564517) (lf 107764958265412) (lf 7852564517) (lf 7852564517)) (node (lf 3309873) (lf 8560172046994641551398) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1138821) (lf 3211591) (lf 846774592386596914) (lf 1138821)) (node (lf 15637749925) (lf 109961632350236) (lf 15637749925) (lf 15637749925)) (node (lf 131405532717255) (lf 9150593984532266614870) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577781927) (lf 1004418179181199434) (lf 16577781927) (lf 16577781927))) (node (node (lf 7453250302387237781643) (lf 3309929) (lf 909830486607085628) (lf 7453250302387237781643)) (node (lf 7852154917) (lf 8855364989270316662824) (lf 7852154917) (lf 7852154917)) (node (lf 8929206032956583854226) (lf 1004410478975811604) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1974385) (lf 6936804511016068513804) (lf 1974385) (lf 1974385))) (node (node (lf 14429905047) (lf 11678277678) (lf 14429905047) (lf 14429905047)) (node (lf 8389107771) (lf 13422395464) (lf 8389107771) (lf 8389107771)) (node (lf 51133398212635) (lf 1004411579695415334) (lf 51133398212635) (lf 51133398212635)) (node (lf 8389615707) (lf 6936804515414115024916) (lf 8389615707) (lf 8389615707))) (node (node (lf 1269903) (lf 11677319184) (lf 1269903) (lf 1269903)) (node (lf 57729259987013) (lf 8265123239698251857992) (lf 57729259987013) (lf 57729259987013)) (node (lf 1827023) (lf 1044936275599810616) (lf 1827023) (lf 1827023)) (node (lf 1157563659344281824) (lf 7453331372673524531236) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 4630618117) (lf 3490125) (lf 97864320221234) (lf 4630618117)) (node (lf 1400997) (lf 1134992876326453276) (lf 1400997) (lf 1400997)) (node (lf 62128917192783) (lf 860277698176778252) (lf 62128917192783) (lf 62128917192783)) (node (lf 136904835915977) (lf 990906273606893648) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5301723147) (lf 3187075) (lf 7748542345840383574084) (lf 5301723147)) (node (lf 93696104730989123407855638) (lf 9150666016837537234984) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327403610181) (lf 105013293514772) (lf 64327403610181) (lf 64327403610181)) (node (lf 16846315731) (lf 8117450174931155845132) (lf 16846315731) (lf 16846315731))) (node (node (lf 14698127515) (lf 14631067738) (lf 14698127515) (lf 14698127515)) (node (lf 581699) (lf 16912449612) (lf 581699) (lf 581699)) (node (lf 9224371956933029675162) (lf 1004413778987139114) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329235005) (lf 882786896731209748) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 303139) (lf 963880277192015888) (lf 303139) (lf 303139)) (node (lf 14027399365) (lf 981901273039798348) (lf 14027399365) (lf 14027399365)) (node (lf 1153045214564843680) (lf 105015977639996) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3391773) (lf 7674755351953225105444) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617434119) (lf 3391829) (lf 891813887195267128) (lf 2617434119)) (node (lf 131403384938639) (lf 95668786282536) (lf 131403384938639) (lf 131403384938639)) (node (lf 123709085573321) (lf 1004411577950584844) (lf 123709085573321) (lf 123709085573321)) (node (lf 7449960491) (lf 122609640308818) (lf 7449960491) (lf 7449960491))) (node (node (lf 5570453523) (lf 89620666875920) (lf 936857580050448454) (lf 5570453523)) (node (lf 3825655849) (lf 8265069182209072152622) (lf 3825655849) (lf 3825655849)) (node (lf 120960574849172) (lf 1004410480049553444) (lf 120960574849172) (lf 120960574849172)) (node (lf 16712130775) (lf 945832895347048460) (lf 16712130775) (lf 16712130775))) (node (node (lf 86322065875085) (lf 1135017068199903304) (lf 86322065875085) (lf 86322065875085)) (node (lf 97926681115943859833552900) (lf 131955757547606) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 53332555767837) (lf 936853737799548978) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056863) (lf 990873289667346452) (lf 1056863) (lf 1056863))) (node (node (lf 100617059377319) (lf 1117005965339246608) (lf 100617059377319) (lf 100617059377319)) (node (lf 981897982089117834) (lf 7896161339924160348238) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1892515) (lf 936856487451033668) (lf 1892515) (lf 1892515)) (node (lf 3227943) (lf 7674647266661679644710) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13490266245) (lf 3375457) (lf 1044936276405190712) (lf 13490266245)) (node (lf 133603213631667) (lf 7822320299542938452008) (lf 133603213631667) (lf 133603213631667)) (node (lf 102158438002440724053245970) (lf 105012756643852) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2072805) (lf 6936642381429482881036) (lf 2072805) (lf 2072805))) (node (node (lf 117108525670547) (lf 107212853313564) (lf 8117513262709334491216) (lf 117108525670547)) (node (lf 94905178124558541550600218) (lf 116560715481146) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66526426882133) (lf 1004423674189283364) (lf 66526426882133) (lf 66526426882133)) (node (lf 113643749955258445950943288) (lf 738671710534139924) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 8117414155484147122316) (lf 1008926176385433690) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 118211393167559) (lf 981894675969966152) (lf 118211393167559) (lf 118211393167559)) (node (lf 123709890928797) (lf 1004410481391730744) (lf 123709890928797) (lf 123709890928797)) (node (lf 1958079) (lf 6789203550022498926628) (lf 1958079) (lf 1958079))) (node (node (lf 57727112241189) (lf 6420223628153316507676) (lf 57727112241189) (lf 57727112241189)) (node (lf 12249052440094493409292) (lf 9298239990318203011150) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 15638241445) (lf 1004413780866187334) (lf 15638241445) (lf 15638241445)) (node (lf 3506487) (lf 8560226090190170095654) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1138823) (lf 3342663) (lf 7305793456577180106802) (lf 1138823)) (node (lf 10994520702000933650442) (lf 123155772080156) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8191291231262545068174) (lf 8855446081551400173658) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 66528037642313) (lf 990902975072010314) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 42333143965709) (lf 3441009) (lf 1044938474623008828) (lf 42333143965709)) (node (lf 7852236857) (lf 8855392010868080934952) (lf 7852236857) (lf 7852236857)) (node (lf 48933972369477) (lf 1004417076045676564) (lf 48933972369477) (lf 48933972369477)) (node (lf 16175194321) (lf 828739303156154380) (lf 16175194321) (lf 16175194321))) (node (node (lf 1319061) (lf 12483584058) (lf 1319061) (lf 1319061)) (node (lf 16980091067) (lf 119860189937736) (lf 16980091067) (lf 16980091067)) (node (lf 104576584825608357357895706) (lf 122606687289382) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255135803) (lf 828743701202665492) (lf 8255135803) (lf 8255135803))) (node (node (lf 1564823) (lf 622608) (lf 1564823) (lf 1564823)) (node (lf 48933703852101) (lf 9150593976835685220424) (lf 48933703852101) (lf 48933703852101)) (node (lf 53332555800609) (lf 122607895478328) (lf 53332555800609) (lf 53332555800609)) (node (lf 3219847) (lf 8560136017098110894116) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1155205) (lf 3457359) (lf 7674692312553558081592) (lf 1155205)) (node (lf 12684927117) (lf 7896161312436369653788) (lf 12684927117) (lf 12684927117)) (node (lf 62127843418185) (lf 1004393985764278284) (lf 62127843418185) (lf 62127843418185)) (node (lf 136904835899561) (lf 1044957723055947856) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 13892706443) (lf 3416479) (lf 936856480538820676) (lf 13892706443)) (node (lf 101717107957911) (lf 102266258800686) (lf 101717107957911) (lf 101717107957911)) (node (lf 51132995510293) (lf 1004393987374891044) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727329415253) (lf 891789697939456012) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14698111115) (lf 16107462768) (lf 14698111115) (lf 14698111115)) (node (lf 1630403) (lf 123159127523406) (lf 1630403) (lf 1630403)) (node (lf 53332555817045) (lf 1044957720505810986) (lf 53332555817045) (lf 53332555817045)) (node (lf 14020102025499227422780) (lf 891794097865015316) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1351843) (lf 1117002666804314128) (lf 1351843) (lf 1351843)) (node (lf 1663051) (lf 981902372551442508) (lf 1663051) (lf 1663051)) (node (lf 942183) (lf 1004423675799896124) (lf 942183) (lf 942183)) (node (lf 3359007) (lf 936838888352776228) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1237127) (lf 3473751) (lf 8117477220718175928376) (lf 1237127)) (node (lf 1071961176664227982) (lf 7379535391378320605224) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1080987069898670280) (lf 936825694683004940) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1925323) (lf 127550328922200) (lf 1925323) (lf 1925323))) (node (node (lf 14161191059) (lf 10939367440) (lf 990900775847395398) (lf 14161191059)) (node (lf 12416639145) (lf 12214435894) (lf 12416639145) (lf 12416639145)) (node (lf 48934106488855) (lf 909817291058266148) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781975) (lf 8560280119092047478796) (lf 16577781975) (lf 16577781975))) (node (node (lf 121508719730843) (lf 119859854393420) (lf 121508719730843) (lf 121508719730843)) (node (lf 1026930679425286276) (lf 131956025983066) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 68725718556749) (lf 990896933328093234) (lf 68725718556749) (lf 68725718556749)) (node (lf 2105591) (lf 6789149506826970382372) (lf 2105591) (lf 2105591))) (node (node (lf 127005875314855) (lf 1080980466318344208) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535388921925) (lf 9150539936938691559502) (lf 44535388921925) (lf 44535388921925)) (node (lf 1990851) (lf 1004418178778546244) (lf 1990851) (lf 1990851)) (node (lf 3195179) (lf 7305739406784581795878) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2885787659) (lf 3490145) (lf 7748515319844572790844) (lf 2885787659)) (node (lf 1089973376620322978) (lf 9150485872852442087464) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 133605092925651) (lf 738671709124853780) (lf 133605092925651) (lf 133605092925651)) (node (lf 7449960527) (lf 7231862344203410636812) (lf 7449960527) (lf 7449960527))) (node (node (lf 954848892909928580) (lf 981874339434151964) (lf 114356994637904) (lf 954848892909928580)) (node (lf 138001394393259) (lf 131953878499386) (lf 138001394393259) (lf 138001394393259)) (node (lf 53332287332425) (lf 105014367256612) (lf 53332287332425) (lf 53332287332425)) (node (lf 113643749955257345633878072) (lf 747678909788897300) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 270351) (lf 10469212176) (lf 270351) (lf 270351)) (node (lf 118210990497927) (lf 1135017065582264392) (lf 118210990497927) (lf 118210990497927)) (node (lf 1008927827197329564) (lf 909832140437930040) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8658067577) (lf 7674647265562168016932) (lf 8658067577) (lf 8658067577))) (node (node (lf 3825541157) (lf 7822176177757792567324) (lf 3825541157) (lf 3825541157)) (node (lf 61028197556295) (lf 9150548947436481200212) (lf 61028197556295) (lf 61028197556295)) (node (lf 1892455) (lf 1004418178912763974) (lf 1892455) (lf 1892455)) (node (lf 3440955) (lf 1044926380800540710) (lf 3440955) (lf 3440955)))))))
set_option maxRecDepth 524288 in
private def p33401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cf212fc33104bd46ee2f4862aa373096c346c6910d1a178a8dbc4db0a150d4619a83508b6f11743ca85b6a36b0fbc1f683e3217546ce3b3875d0e1946c608684ec844706ec0418222902321d440841cf8bfa013c0e747b3900a1eca8d7c5d10ba61cca8a1c619228546b63b687690ece078c169819d04c146ae28085a4a35316243c4844f0b4d0586055816100ca00ba8d3c7210f161dea8d2c33f0b2e16541c747038e021c0c3bd51a384c2023c06283d8a343020c110519f837e012c0e7519d84ca265a8cdc0e909310ade19482b6a3330cfc03380c5071d465e15e9142a32b00bc8a58279059d464e04583d6a323165408a802f0262069a8c7c44f086e27023f3c8c90fcd463643c9189917e1eda390c7230e42178a0f5c1c103d5461604583d8a28707048a151818cce0f641ea80270e52178a8bdc12b0a3d457e2cb80c522bd45e604583da88430cfc12f842100da0e3a8bbc6670bc521fe440887ea00b1c7c09782f49e3f0cb4397882d8d061dea413c5910aee16ca3f1c593065a1cc43bd47dd809a0d7a3d2c1cf009e012c26b479b8c6e1c120bcc6bb01d20a020bbc177031605e2387c60700b60dca0e4c1c910591c2e01f80ae8ce311ac26845c38e1e1d7c38541c9a312170c83781c90f361f8a2e1d0730ce21aac83581c9004a17342e587a520ba022c78f85211d3e126401b84d90b86418c1f687e28b8741cc355906b0a42170c2df85e50b9a17241ea83f90816415c1cb835506de1f4e8aa88088f4b41cc3d28e9f0bf63e3412282a920811e961f387e28ce307242fc904f0fc61e6c8378671200a022404a917a8f370fc41f291848ce317943e985fb1f1a461c3e787a510221f8c2fc904f066a0724012801f20e617342e3867120ba022c78f8e9f06aa0fb41c8839722f2418a338c5e50fa617ec7c691870f921e6c44288270fba1f8c2fc904f066a06dc0e4807d003e173c2e685c71b1236341f383df0cb23a7c83185c50442021c04286010c06092482b8fe103de0ec41c6838b022e0fe40d383cd0b5a06c428884690ce2160278fc5cd0b96126c25591808fc7179483981c90bf2413c3f18f1f10221e943e785fb1f1a1f4c8c34f1f866a0d4c01b8e9f010e45da0e4d073039217ec78f8f8ca31317e48274f1f8b9e173415682971e3e403c02080dd005d45ee74f83e720b920560d88124839307243e9c5fb0bf23e3401e904e83931f4c8bd80611fc206e42f281f703911f4e031905700a2008440a904f0fa617f47c647d380a2018c82b87c90f361f4c0308fe1037218040fb81d52312462e1259004902b1f3c3d288110f921e6c40a8601066e41cc2f285cd0b960e5c1b9835509b2126c255849520d5462603190570c021f243cd80510f9e1e944088815066e17942fc823d209e3a7c1cb837106a60fe41f3916120b945f68be87dc8fc70e443f15187840244ba8c2d05d01163a7a8c1c047015d45d60d881a6a2e71b8c08b82ce905b17cc83847e3905a1f8c2f29172905b36246c6803700763a7c4168f1ea2df0e8483847e3a0e60cd42f283570936172c01480251b1236348b784ab1e3e41ac24b813f0fc645d28c0d06b0a42125a8bfc82722fb22dc404517390221e943e7917322f717ec7c65173803e005c8b9912ea2f3415c205838aa2e707c403d482d810e45ca3f1c13f0a22007c00b807b00fa36246c6811f0232069c047808d20ba40143f1904f0bf200a400b835e8fc719640dd833903e20f9c1e58827105a1e6c3d287c90fc645e47c682091fc2092c1105179806e06ec2f881c8a2ef0cd48b78f1f1b1236341a9803722eb3a7c8b9c08522e3047c08c81a6a2df17b401d84c306ad45b6350869d0ef545ae371811709d91f060c4886d117e1f028b4c04906bd459e344825ea2cb1c9429b51638b2216da8b0c34122c1046e08d81a6a2c319ac04a83d881b3036c06c81a6a2bf1a4c210515d8662097288ac5970d2610920b0c15702c202ac0d380d9038202bc017815702c244528adc597084145663ec881d90ea20728abc8b7104d45563cd8814a2a706fc0e75151902a22dc4484835914620d2449c8b70fb9215608681a68f431e8442a479f8f3e224a40bc79f102d1f5645c87d484b30cc412c47df8faa22e43ef514f916e1f4a3f0c8a90fc1453643e87af91461eba08ac111022a00ba8a5c113021e00ba8a4c109020e00ba8a3c725026e14da8a2c5f30d4d450e03681eca2831fec46488baa27f0374140513d8eca1d84113825ca27744ec57482d714e144ee16c82dd14b544e64f089dd09f6276a82fd13920a20f9c82f513987d20fc48245137826604dc1ed5135a26a44dc806829320d144de14f8287206544d680a903f051a4272899c18f032e05d2898c3a5210944be0db81c8a25307042e9827703dd447688f912922393a3e7478e7d052e3ab2894d1291f420a2480e512d8eca1d74115830ea23f447c14f828705363e1a895c7650eba04d41865129851a0a8c7bc51279282449646d82671231447688f911ca247037401785df0505447e88f829305523dda88fcf93051e404288ecf8920160a5c8225119a23a446488f912196f2113c4d8511f889210cc5d6511da23a2f3c4e5844b16f5447688d89bd973a11144de511b887a110421489d2a23310fc221842d1705445e032911580d2069a889c04701fd444619a84b906a1) (ReplayFast.packedGroup 6 0x4928c6c151231a169a914c67d06ce101a8e8c04323a1489e0d985b2a44b0d9c1d3522380be01ea910c68922b9487e349915ca43b011490dc06300f5486630791cea42f1c6439f52158bea0d6a909c7af0f71482e3d0880ea4130f9c7d352058e7e48064538878a3f302fc0d351e18fca1f1a8e8c5f722a5470e07a8124a373222c43b51ab8f4621da02fc05d00be069a8d1c189111d46862f991e2a33b0ddc27748818e2e22028cac68904b5220e4018882a30f03a435d8282a303010c8a9517b802a008407f51238662482a0b0c04702c110861988420a2230cc490048d3865e465212ec1c104b9234619791c2919f0cc48dc48cd83824742464c34123451e960df87a4917f070490248bd9e6a478245cc787235522de0e2912291630cb4904482d8b2247e2391c723105922a6134919c914719648d048818b1645ea43ac34123011e6e36a879a90e31e2c3a748078bd6461a110c1bb04410f3619c83cc8b4f16242d3436f866e0dba1b9c33706e50ae619482b883a706e40e941d5837207521e4c33907910aee19482ba856b0ca415a42f3864e0bca127c32b049d087e0dd821e86a70cd41a94477807644421a7c335069d0d5e19a835686770cec23b4371866e0dc21bac33706e911ce19d847288f70cec23d4475867611d228fc58b0a3d10162c784048a37162c28d47c3900e1f0a401c80710051fe640387f8831322040c447bb91021eea41bc881106d21064408840904b220443847b191021ec2402c88110491fc640287f08fa320143e847ad900a1eb2009c875002521a643a88688f5721d43d548a19146228241fc8a3107d208e451882290b322c442c485d91622172410c8b11041229e45f88bc90db22fc4364857917e215a419c8bf10651ff645f87fc9117232444547a391921e8a435c8c910d5216e464885a9073232441c47fb91921fea3f9c8c90fe5226e44d88a690cf226c4334873915221ca424c8a9109120ae454882a8fdb22a43f6486591722192423c8b9108d1fae45c87ea910b22dc4424799916e1e62427c8b7109d1d6e467875a9197234c3ad48c791961d6a447c8d10eb52236466875a9117231c3ad45c591161712444c8890b89221e44385c4910b22142e247c7911e17123e2c88d0b8906263e281888f871f1c0c447bf8f8606223d1c7bf0311004e3d180128f3b1e7400947998f32004a3dbc1ad0b12169c43c88bf0f6e04a40a788bd0e321cf443b88c90ff60a6417a5211809a133c1b142f1864e0bc217ac32705e90bde19382f68a3b162c28e44e18b1a1382271c58d09c5100e2c784028813163c20444078b1e101a1e3c339078d0f2e19c83ca878b0ce41e24479867611e22d2c5890b4916862c485a08b4716242d15203867a480a8fac32d23e945962c991648b6f16442db51d58b2247528e7c1c1239d46c62ca91b0a38f0cb48e351d38686474a8cbc619232d46a60d791a88447196411151938682464a8cdc6bb233545e61a09178904f06cc4135005864e40128c2c34123091c3e19b870e8fbb0cf43ee5169867a45a28b3c33122cd451e2b9914684b70cc412d426186620982212c59708490d8619e836086bf0cf41af45338b2614ca1aec33d06b90d8e19e836286b70cf41ad43dd86820f721ebc34107ad0f561a083d4a27f071489f441f8b2e107a20ec5970839108e2cb8422859b0cbc16642d1865e0b42169c32f05a512461a1849086230cb4188430b865a0c2a184c32d061107b60e081ec83df07040f7427d838a09f2140c1c5050112661a1849889270d0c24941e78382079a1c6c33f071913c62ca84f089df165427744ed8b2a13b2165c32f05950b3e19782cea27b02f489e4285838a0a1213fc1c504fd0a0e0e282828463070c118438f867e0e3a1c5c33f07150e1e19f838687130cfc1c443d986820f621edc34107b5125e1a1849689d3165427444eb8b2a13aa2d9c5910b6514ee2c9853a8a6f164c29b45358b2614d229cc5930a7144de1a091368b6316442d845af8b2216ba2dac5910b6947fe19f91fea3f70b8c8fd41cf837e073a8b5c59522d505e60e28178a2e70cbc8b9520f8d121a9a906c06503d509760f381ed0c260972905c0df01b246c48cc47db91621f6a430c88110c11fd645887f4a41308941845207826a05ba902c06523fa07aa901c5f906c548063bd8257034d47fe0368619071d47f606080bd005d0d5619a8354a3f70cbc36c810b059d47e62ba85b2a31f110c8c7512d827a44b279ad1f9094212ec25b8f34a3f347e425784ab1e6d47e67a584c3218d12561a18494a3b704348ed51f78be6193a8f2c7870a02155c8f281ad1106053c3dec8070f7947d6393830aa3e7140427b8b548b5316242d451f18a0213dc55251ef8c1e193a8f6d0cf1ea612fc88551eb8d0a1a0c2f151e9865e042c16551e790f622be45888aea3cb16240d685570b49478e307864aa3c33cf486884a32195125635d8494a3bf0d0c19e84d4a3bb04cc055816ea3b7165436f837d09dd47660da8124892b03a424a51d78b2206d43c785b2861b0cb418651d5836a16ca3f2c8050fc9474e06f8496a3a347348e7c06103d9473630b86130ef5472e1338ad2a3930d0c06f8494a38f1c9c186482d8f1a20b28e2c3430929470e08582d083d3070430781e8861f0cb418751c1865a1c9c18751bf826a05d28dec77f0d86)) (q (ReplayFast.packedGroup 6 0x37414253af84ce2b229d5c65f2309350e9d58d4319a6352414493b11ae5350e9d58d43198a353c9d88cc89a9f0a3467f4d439a86353c14493aea76308349ad53af9b3608349b34d4fa75635a26a1c03d27564e4414b82a31a86353c6b1839726ce07c489787cf0f9620443cf83550d8a4dba9b3c32f26cd4eb614b8d48a7570cb4197833104fe09f42e9802103dd4ea60448230a74f01fc05153a5865a0cc49d1c66b012a08c29cfcc83065e0cc49cf85c700c207ba9d0d2830c514e7e6858c83065e0cc49cf807903cd4e7e0308c82a73b19641e4539b84ce2b129ccc207233d4e5e00c8362a72b0dcc19d93938f42206a4d9c9b322362e0c21789baa7230cbc1988e5d8c3201b40f74d899b124e4473186eb1cb94e4637986ed1ce136266c48d950dd2366a9c7c6410e094e3632f9178a717007c057538981021f3c3d580a6a70f102c8b053858c020dba9c1c52122f14e06031838ca42b0ee490a5363865a0cbc693c0e90d760a12687c65f0cf1342e022835e9a0f17cc9b14cbd8e6a19e2641cd071906342c65e82411a1e0aac6934d079a4e0cbc19692e11a0e342c65e82410526343a9bfc16b26d7022c0574d0ba6d6342a9bec16b22254dee03c9374a6f317e49b053778e9a0c929bac04526e717e41af53718eca1dcc386536f872e18048dd536d8c1a0e329b5c32d065e4b8464182ad1a4d4da6196832f04fe09f42e5801922a54d9e9ae82e6a6cb01149b1c3b906bd4d860228362a6bf1d943b98708a6bb1d943b987049a17341c14482951a160484641535b865e0cc49acc06103cd4a7e22d929ea6af0c9c38c888aa6ab0c5c5795263a4c644ba9a9c5d307164d3a9a8c1c30382096a9a7c48d09e14a1e35c92869e373c6c83482ad1f154b0e01791fd25854d3604f81ab02a14d2e8ae825f0452076c2f15349836a04342d9875f09dd1bd636684fd0de94d1e0c7915aa68b198433c5343832a14ea9a0c5430e2e1e0c0d6927906364b6a42fc1af016a4bac2d4485b816a217c42d883f10ee101c3aa9328a67f0e8c8dd533d82821cc429b533b8f161c2296ec78325b94ce63c98708a66f15dc3c99226a66b04a438c82f4a6670c7c8e053318dc20b4a997c7830a86169a996c541078210ac875532b8f26118c8b15329835e112c2d453278da2041415c47ff8fea1ffa992c5650f794c8e3fe88c6a64317c41aa531fa4021d0a3dec3190f794c7608b84f0a6371c5c92153198d9a1be298bc13102dd4c5607380e3034d4c4e31083a6a62315642ad854114994c3e23e84e8a61b0edc91f4a478ab2156c2a98a46a61706cc2bb85b0a6130cb409a81a6a54b030c34392a4a60f04d418749f593ea4c1c5d1843b17094c1e21a844d17e927d64fa89d7086626fa8a2c75d0e561cbc8a285e293c32f7c21c89e0a60b1a4c0628422a59f041496751c7a5c244724d9c42b088a10f44d94653826a471a328c6510b8e194a94cc13525314c0e08286d103121fdc15b41e18182078412f530181ea03f401752ff88fa13b2976d2ed027609f297ec24524694bee23192d18d264b4297cc25925ef067416952ed82f24bb413f52f581f605ca979c7170e7d4bc6962814ea5df1c5c5b052ed8d7214da975c40525d320fc43e52e7863a46fa972c2cb0dba0a0a971c27320094b6608292d8a5c3037413e52df822e13ba96ec5a525b7480439e52d98b1a0c9c3688273056e1fe446552d7816a02cc56c52438f06490a96ad1fd04bd4b4e1a183410a694b46062825ea59f1b4415b51c380de01cc8a491c3005d49a636380ef1ead210e934883c8f871f0c42152cd820a1b448d152cb8276069a964c75d0ec214e4963c19722b54b163dd88008f7b04a438c87bd02a11ede2ae87b6a587089c8ae52c1821a467295fc1970a714af60eb825b04b21dbc95dc19d05a14ae623e916aa56f089490fc0c5243d4ad605192b38f5a204a958c79f10154abe09880f302e549c60d99270a55b01249015289865a4a22955c04100be00ba954d0a11e56130c84052a7a402169294dc22b25354a961bd8422a5470ddc1de52a190da21e291ec78f24794a7e3ca9162a53b06c40b7529b84ea00ba916c78f24594a6611291c085ef04a417b5297826204cc0175295821a13ba17bc31905ed4a4e436883aa52303ec092528f8f1e16ca946c6db0ef54a2e1e0868108094a26395830d250f1ad43bd5285836205ca941c79f0f954a0689b8424a4eb04d493a527f806e029a93ec47d0a6e1d9c276527b844a492c0cb91c0a4f315743c185a6a4ef08943ae8761061e065c9255275844a49ce9258769061d0bde38c82f6a4e31e542da48558b2a2152411c82310f949be07c80f3005d49b60eb82d1033a459a935c841111d49a642e84e28f8f029c3d687c6a4cf01bc017526588fa46c2902c789240a46a2931c7d1102549862b585b2a4bf1c7c1e0851ea4bb452c168525b8176101a92cc7310a75495e33985e2a4ab14ec29c847d0b09494e27c836724a31b4408284e2a49f042c167524d8e5604e413d8310a49708948ae48c5828214e23dec73f0f7a2312924c12f0a3d491e03081eaa48b1e0c2ac9243a40a169a920c60f03d548fe2fc835aa47b06cc2bc85b4a47706cc8b15239826e14e291bc619071948d60d880fb02e148ce0a087310a7148c63b784eea45f0bdc10e915ca45b15e4913522b8216) (ReplayFast.packedGroup 6 0xdc6f38a4d142a393472d8e070d56136c1ce939480a339bc71094191c9a01440188037006a379c67b85fd06c20edc6e28e5a80a339bca0c8e4d0d5611bc2f38e2101021e647308de709560f9c2ca85930b2e2ed45db8ba706ae11c41e180511011398602692029b8b12846e24799836e06ec67b83c9846e34ea1b6c5950b2e180c3008d2123fe381a028d15706720f243cc888500a20db47304dc59c7216542cb8a151b8a381a73ac4db142a381a735c79f0c4939862ff91a51c0d394606e82829c7f0e8c72d4e2784264602705c5930b2e464a6f6d155109e0cec23a85bf07820dba6e2c4db07f62f5a6ccc05b0c0e0dc26b2d1e70df933f610493f098eb018c8d24b3b8b964e5a50ac5950b2e2852237c46f18ea16442c98e75167639ac6b2816b0b02090c3a68cfd055237126b2d42b1ce92cee2378c752816389c2c88597167637b42fc91691cc20edc1d68e3f1c1632d61f0859b07f62eb259dc53d167611bc63a8345048633f473a82971aca50942684b3b8b2a164c59d8e510686466ca0c8d65196a0a6473a4b3b88de31d42c885931cea2cec735857f280e05ac6e282ab19692cee73a940b1c4e2cec28984a72865285603183ad071111bea058e27010216442c98e75142a39aca1494312832394423794371bda12ac01b85ed286a20247308d9901f215faa1bc5f9242150d61f3835688df50647288b3b08de11c4a19c5910b2630043b187711cc21c1427d8c02a86350a473a940b1c4e020459d87630ee2164c24d80fd099e132c6f68e511cc21c141f380370bda0d5c4048d9908e22f2c2c8859309f62f1a6ccc5970b2a2cec26d8e0b23fe34940dc940b1c4e0ce43cc8051234a0e242e380790242454c6cc82a319f950a673a942f28620d0ca145431a85e394426a8b3b0bf2398426d8d0b075a382aa17c099285b16440c9819b0b2615fca03816ea7cb17e469fc3b71a15285673a8a151a7e4f94a15d42d19694f96a15940b1c4e0fa473a808127ca37b42f684bd2842204c3d680a7029a08ec6e2542b806600dc65a8ded27cb502c71383e91676293472885130ec616443b885931cc21c145e3859309f62f2a526c4cd28312856a058e271cea2854a058e2704824f9401a8cfc942b087429e8e7501321dac3b185910326066c2c98dc5061e05d43a7814d0e6e285452682eb0a263594a128e50a7cb0fa4a1582411ca233f428985ef27c950b615682ab19fa09046e2542b8b2a164c1a1919b1aca090414b8cfc8cd7164c2cb80950cd60f72a14c5950b26466c2658d65053232d2a00c5950b2e500205cc7550b4d02de05b80b90f31509e44d86c8a84b16542c99414a84700f49318356a8430fc41ab541f8d2e1192a08c1a10326133c092540f8a122d4e432880a9677165c2ca8b3b0b2a2cb42ca85932816389c1e08b52a6471c7c99192e2a81b05f42d4540584960752624d40d18d231d463d84b70dd23122a01c0df09313126a0285e92822500c44b881106aa00f4a078c3b189a504c14f8213189150460f89411189a0aa461d941d8bf6467aa06cc3518f60aac156940d1899506e0f89412a83316542c9941781be124aa0ac3432335504e2fd9180a82309041008c3a98af315c8ff8c3ea81f00f4a06c2411875502e2c985972813197c1ea54078b22164c3a6857ca80b16542cb8391072e4ffc62b54038bd216542cb936f18ae47fc61f86030c5650061c893ff80c60e229fec7830e854fee3988141061d4fe60e081bf043548de0369236a7ef116421148b98b12155436088b927eb479c37c53f38f221c329f8c2df05a14fbe9588628a7db0e8c2f486f303fa18aa9f5c05b03a932f634b8cbca78b02041f493c4a7d318341c553e7867600360068372a7cb196403f83cb105e1f943d687d10442028c131912ea7c71ba428353e18cbe0f629efc5d103d54f7633583daa7b74a0c89753d98afa04dc2c253d78afa161409b853a8fab0af40f6479d8faa1e729eac2bd05014f4608684eaa63b1b8c98e53cb8b92171c205838b26d3007c1ec4d4f80c60e3a67fc22b027a0c22667c1f3225d331629091d299170ac46224c8784320492358cd310496320a23ccb13186211e464582ad1ad111e614b8295196d035e06b86b108f12c561478c42962730c46628cff190e31f41488cce942b2c4c58a85451429321e6188c870242332267fc245186d321e6a78cc49863321c6188cff186d4d8e0fc93d099ff0cb419792e1048a33fc63e82ab199d30c6643936327a6090c6188c4504264da29d4d14f03a930c61528c30a6c733fc1218c76994317bc6f74c87a7a64f2c6438c7727964f4c64382ad1861321e64382ad054e09146e34c87865a0cbc13f9363194232dc2558c83066217649d48c8709aa092c56453d3865a0cbc97053d1849609aa9d4c32d06624ea29e7c7d1100d4f3600c8025015d4f2e196832f25c237bc9e4c2ad19254f1e20583b108c54f1628983caa78718041cd93c18d3218a29dfc6010c5147863538699019a27526a1c32d06624ee2641cc8323c2350a9dec16b015d4eee03f80811a624e946e853b9848e198411853b78d464e7e3a68d0ea3c30cbc198821103d1350e641939f1a85088e32c91e104454e7e104935a9a874e7c6a193b5a76a17ac2f48cd2a76b37a42f88cf89a874e7c6a18c82a767174433c53b18bb219e2142c32d065e))) (q (q (ReplayFast.packedGroup 6 0x378c10086e9225e1f2c3cf862b07220e9422f8dda800f00141d48b9b08de0d5c0038009006e50dc6ea8ddf19ae0db41208da51112137c24d8df31bc6179c35586e9046e34d432c82230b8a226c18b86c8911350dc6618df289bf2e6ca1b8ddf08de16442cb84651bb61a6406685950b26277a1abc005075250dc2378bd10bce2e6c04c876b034a066c26f83571baa377c66b836d06721aac02582410bf6369411b8097061e34d40dd86590446222417587e11a9a228c06e88b704fa092c8a981dd1a290d5e2c8859706ae0fb41f384651c290d5e696846f0bce2e6c6758ce1095602044f38357190a339a696c46f0bce1dac0cd8241046e0c3c69b8d5506ae34b440987ad13ce028c0668db29aab2e6c25584b71c91351e1fd8d989a5b11bc2f3835710261eb46964d37810201fc69b4d2d8f8e029a688caff04ce2afa3e3c31515e9137e002869717a20ea423787c719860f9c67085fb00962e6c70b84ab09be179c70d91530dd20e8c0f8862725620d52661c697286e11bc2f38b9b1baa377c66b836d06721aac02585fb046e34d40dd8659110a378c8a988910dd207c431347c7800a0ea4a1b846f17a2179c5cd8cc31baa377c66b836d0d56020419c85910b2608dc33a8d350b0206ec32c81450f8d330e002846f17a2179c6888ce1046e19d469b807f19853446002846f17a2179c0408d1097a30ea4002846f17a250dc7158df3010217a41f38d118cea330e2c885930afa160424d814506ae4acc0534bd1800a0ea47158cc307ce2f42661d4371be52f46040846f0bd2279c7228bd1190b033495a4c2b9cd6202a4f3c5910b2e11924efc9df13de11b44f34c038bd644ba5e8c35317970e8c1d08e329737132ca0c4af18cb222124bcc97908dd28f63018601146b32fc8ff8cdc92f31e943e1c3e707460d4a3d2cde31c36399c72484ab2869167e95983528753001464e83a90b3e327c1fd8c9f08de1dd43b1859723c1167e655859f192e11bc1f383970f4a1ba465d47a5992e00dc23785e906a6202c3cf859d0b22165ca0f86248b3f167c1db85bf8b22165c230459f993e0f8c1fd85910b2a165c5d48bad1956136c65284f309922e9a1d4cc9b07520014a17846f1936500464e83e7006e17a42cb859523fe32142ce849b06ae202c3cf81fb197618ac3748caa8753285464b40058132064c0cd8005195e32740b883a88b3b16542cb86030c0232148ff8c9a87530fa465d846f0ec616443b88cab0e0a1ba42df8a350a8a2f420deca2d0a8a2e7a002c005037a0ea42ce83e9149a1d8c3b885930e0a167c3d287c30a26127460147c39cae12cc5dd47a58b2216fc5e880fb0a8a28d22dfc5931795167e1f485931c92144c5e5459d88de048428ac5150dd61ba46c645159cce1bcc6cf43a988de38ac28a83a90dd2386a28ac7630ee21c121d4ce2b149a385c253846f1c36293470b85150752145c1ce8a151bed145e2c8859317362e7c5c6854501f628b21d4c5910b2a164c1d48df709b6304c60b85411785145670d85911c2a0fbc2cd8bd089bf16542cb86030c0234648ff8df689bb1f0c20243c38b8216f49f3436d8b2a165c30186011a2a47fc6e741bd800a11bc3b185950ee2165c382836d1baa37cc6f184b30dd206f468a84dd0a260f0c6ef8391073a1e646e785d3070d137668a81a10b2a1dc42c98c0312f213448cd8d4d05a6048457882b11aed0f0e30181b90dd2179c19c85131bbe50643cc83c30d52172c443879f0c5607c40fb84de837b37cc6f186e90966179c19c8c2b0b2a164c2cb91ff1b9e18041ce840109ba144c6ef8343233650643cc8d4d07861aa42e581bd110e1e7c31581f1052e137e8c08cd689bb06842ca87710b26300c4bc84d123361e642e9812100f20b3c8e744018b2216542c385930b2e2e145cf8b9b172a10041ff859f0b3a145c28a84df09ba468a1b6c7710ec61c14002846f147a0db437586e9024236321b6c0370bd21e94a10880b0f3e16fc1b64c0d8b2a165c68f91ff1c0528f62378a3d0c0618043384a3d88de399c01b85e90f4a5084405879f0ee21d8c382836d0de604846cf47a5897a12c473345bf806e17a42c885930b7e180c30086710f4a12f426894211806301c4078543284d1e9601b85950b26165c1a1919b2832126ca10880f11361b2439b87a523fe369c6a98241052e33723d2cd111a12090414b8cbe8ce316542cb8d2b23fe383a1b6c3f1006e17a419a85950b260db47158e670962508440491570ce21e941a1919b283235b40de888517960f0e2c8859707862fcc2a280fb14791e962c984d11cae144c60147998b2a164ca0146718b2a164c2e086a9278a500c72b436d806e17a43b587630b22164c25e94211012203c44d805109a2300c60385430a8a1b246068a450d521ab4355874f064239446ad4051897a17a419a85950b260d0c8cd80df09321aa42e586c90e6e0db402881b7052e22146aa8d470cb208ec696436d8096454c0f8933f048236ea028c5e9066a33846638cd1037a221432c823b1985001623785950b26388473785e706da014424d80050f32379c1f3835710161e7c3388e4d0686466c06f8d611cb61264374933f0b9607c414b87a519ed19c671080510ce21e662378e6f0ec61dc45268e4d0e0a396c3748e7508e316542c9859718262f9c1e08bc2800b126c1b68001000a) (ReplayFast.packedGroup 6 0x2e52007c20900f5003668f83dd0c3a0e74006800f1a2a06f42ca85930b2e00140048c3f149a382c68e8d1909b62e045c883c116e9003e00683dd073a28f43b187710c3a17a400780510752002465f81b700aa3474a0c8b9b093634843828c490a2d015619b84db093e0d544049155109e0f0c44286ab1a55014630e800f0bd200341ee839d18520cdc51e85910b2a161c2cb8af106aa2024409880f22aa213c3d9886700a201540698d1d09b60cec23a895117022e4c1b986af0e3602dc02c839d01e246dc377812b035a06243d1888f10ee0ff42d340d38b2a164c62b40558b2a164c06a80d31a3a5054684405187ba0e7400685910b2a164c0288b91172615045ba40518a7a0f74076834509b6347426b8c68801b0f741ce85950b261874a0584011a2a17a4514849b001a0d0c8cd8d09001e0d54404880f1016226c3cf8c4d147a2e6c6908d2b18920142007c03b007a0ea465f400d9452126c2008d150bd20f741ce8a3d1a3a136c00688510f42205c407837300020d52006cd1d07ba136c514849b080234542f483650c3a0ef4a058d19073a28f42c88597001e119434b800d112211c2007c3dd06ca187420083bd09b628a424d8d150bd2502c68c839d18520cdc51e85910b2a161c2cb834f1012202c8aa91570f3e0dcc1b783c3001e002c02c805507fe22141e586af0e36146423289c517821a5c0d7862503121bbc4474a2988023454a058d1907ba16542c98a2b187e28a469084b118d2347426d851317f131a62ca85930c3a0d0c8cd94191a12313662680089457100468a83dd0c3a502c68c85950b2600141f38af11456347462bc34323363424626c2991a5528ae26d8bb49453100468a85e907ba0d9430e83bd073a28f42c885930b2e11942bf869702d60024578803b06aa202c3cf847198921892200d40b1a320f743b187710c3a11c461f8a291a421c146248401255928a6a058d19189a0f72238d40b1a320f742388c4d1a4111c630e800501da0264a058d1907ba1d8c3b8942d0e0a3124200c4c918ae11c20dec3dd073a2bc407687630b2216540c9819b0ee2164c30e8c691a42100468c8e0b187e05c40a58a27145628a427d8705037931a61ee839d0ec616543b8861d0e0a31245c68b950992315e26d8d1c88030f746148d211a560e743b187710c3a1ba43828400989b16442cb83b7196a346a624cd2b0dd2347a61ac061041a0be615e87d50ba60be2612c225266530362168a9495e32bc46068df30976378a606c4c30972399a578c49b26f128d621b934093c316542cb8a348bab037407f42f984fe0be412e43dd984a175c2ea85d1147a1d8c2ca87710b2e187433885e7189a31248ff8a1500c6302c60687051a2a0e441d886e9096e346c4f08af101da0ea41ee8cbf052e315a578c6710b2a164c00484d523360a6462b49e18b22165c4f08c0687bb0cd400283a9001230d465f804101ba0f740db803d005e34641aa808910122bc46824c4d8b2a164c35586ad189a466c62b4c4998d2337433882ad1a2e30942e9861d00120a5c1518c5718920af489f4c699a2e30942e382092301309630e8c75184a315c6348c49190a33741d482a50ce132166128c5718d231241518670984b31d468b806103421dc41388c2518920b3c0f6820905123372612cc25053219c2612c61d184928f630e85ff0c06180463a8a3d0012321462b8c8902423122642c5ff0c0618046348c49192e19c2634cc75190928f630186010bfe345c6348a3d041246042e58671054a0aac14c8c49193a315a634c2950542315c6348c4899131874144828b191132763ba81a51a2e369c15e828104fe008417c915d03dd315e2ca859718ad325e30e82a3054a32261d48a3c990b345c634c20d18cb01843ea4c579aa647fc6844c4d8b2a165c68e91ff1bfd31262ca85971afa47fc6864c358b2a165c62b4c258242002251ec5950b2e28f2609c1bb0496228a006cded22aa0032605c5950b2e4ffa5e8c4db182525e66248c528b3b08042374009800a11bc61a80090b3922de15e827e80130e440048c97111317e48b4459d800a30d423783a9116e325c640803d197622242c9938d193a17ac2ce835306aa0f9424d8caf280e0aa4648459d8b264e3464e83390bd606dc2ce8978916f4f9465d88890b26001461a938d193a0ce423783a9190217ac0db859d193e22dc443879f13bf17ac10093c0916f164c0028c35271a22dc64e49799012221445bc659047a32221eec5930b2e022c1ee48898b2a164c35586ad194a505464643a984860ea239bc39d072e378a1d4c3a9000a30d4624943718a51b261408310875300141d4824318690ea61d482410ed61d8c3a787a50d92164c1218c4918a6313463d8a4d0e6e31942898bcc8d931b243d2c24318dd1b261d483e5048211bc3b587630ee2164c3a7824318a6313463d8a4d0e6e319463487050a261ba461243a9a816090c62d436d82da16021abc6c518150026a0083971935001e9d0912e800b502c00283a9000e11bc26f87cf10220024a1b80350bd62e6ca03835712f238ac1548dac86af37cc1548da4801350dc01a846f0bd62e6c24d80090d2e080426f87cf0f9620443cf87a506ae0db46f986e90c4d0026a1b80350bd62e6c0048357102618ae3e884df806a201a1abc35507461e92004c0350bd616442cb836d1be6)) (q (ReplayFast.packedGroup 6 0x1bfc086944109de47ac011838aa69702ec2188842911f223c9a554578ba6176434a545583e63bfa23fc47f09d91d4e3c286c30ea5514e0e081c50599513e18d944ea8a3461c8b5544f8aba1b0c5d2cba50b494bc6304864a9a3b347418c812925e151363048648a8970ddca1743fd8d1e0ff2a24c4fb0b5250cc43d54478efe1b0437c4c578906315aa22c0ef013e39e2a21c5e328830d0c19f84e8a87f045c169916b287b07141a186bb0bc550ce36881050ed21dbc42e87f5286550ee1558fce9f030a647c054398e3e04bc28e54359dfa07cc77a4ffb8a7a135a7b6cf6d04023feaa19c4e1259e50c623593f784e21af27fdc1f31ff522869fb910e8ea7228437b46ff88fe46c237dc6ff0ea61beaa17c47f09d150b60da85b6a857140c5a5542985ca4fcaa13c69f22c51cf6360873ca8434a54534541f818e069aa00c6c30f0e5002a0cc1ad12fd4fc63c386c50aa64fc2a03c6cf015209cc37e88ab02fa1fcc15b4aa38d8a1b0c5515403821a37b427754018b422e9643d8879115e229c37c875923792e3e5d286c5171d2f563628bd4a1af43f485f839721ad4ff66a69293a52635529fac0bb108704141b386d1108542ce37590fc911f223c86a839b21654fc69fa85a09fef4fc47e181f31fed4fde1008fcea7e308040fd8f68a5971dfc36092caa1bb0d9c86e4c698aba15542a1897f134631a44d353ed8ae648e28a6d14d0b4d4fae3c385a8a7cf009401080c6a78b05b438d42f384960bca9e0c11705a54ea62cc844519cd4a9e95393fca7431e1c361931ea72f156c04f8ecea63f157468c831b263d382e22485051c154e569ab9278a6470ca4991536583ae086a98dc71b0d321abe357931b26ca3f5238dc71b1f8a3bbc14c8f7ea6fb3b443758ed29c17187c7054e038d36380c37f536585320ab47c24dff889237fa8a2d14518094d6e3c185550b494d4e0c58536a69f1a4c912c76121c9210e4218406900b10cc3c2861f09fa1a6c4029224a697223c86253358f1216a298dc6af1de93bb638f92d88ddf1bbc7764dff8c3e37fa981c56b0a7137fe2828dfea5bf2d6430f8b1c9bff1e246ff85a8a597157c3a152c381ca069a95ac891229e3012959c11705a122969d487c8900b201445252b188961e1c9524155807a0552952c1af0a0a16a48a6d14d019d301630393ea8fd70394602417b8fd61f2c8974155a4c607720a9c15302f6055294cc039225d4a2e2139162a4f322ec39d47b78f061eda93ac4cb26f949a68ff919904b1497e1c580c104b148be73a806d0d262bc2914c2d91331480e10181f91ee1479654b91e515613ed603481ec9efb04740d34eed9f6a3bb414c8f7ca3cf050418851e588562a3273ac06d03d527c605e8e7493ab27544f8842b1395474636191d0a3c31b148e8d3f50b510d5e3618356984f1b3c45c4c0585f60a0a527ca4f180a35f4613519b81de04ac8f2470d8ec21dbc38651478efe1b0c37c4f6d9f9a07ec7b647df8fbe07528a2c7d9103a1c3a7d7c3951f5d446e08e84eea1cb118c7e0c1b522c5208e41185a89c171e147054f0b88ae458a73ac08904b122ce1b384e2914322844594e6b8ec235963b787048dfb14146b285a881531b3c37e40a58152000c0524e49828214ea715c3b300c64fa270bd1e70b51382e367869b0dfa380e457889e9bff21f4450c8a10d3537de20691849bdb018c1c54de381ca0a026e2d3ef06a536ee09880ea82c307040b04421a3321082111c339044536ce9a892c29b5b1a349a54da78b1a4c0a6d2c7692289234e2ef88d286ff1b6c1bf47c3806e1f0a45cc77f117136362a1931a90b710d442d485f8872217a6bec56324d11ede18b87b6919b4d6c46648c9866223225c0c60917011466072851881a715140694d77806e50d26adc60327d9355605d928a9aa70c7493a4d4d825e497a682c433245107762f88d048227044c0ee4d3782164fc2696c68727ed349636d934e9a3f01246834d1d86324cd268dc31f253134660d692789a2f1e3c41648a38376228a68ac0ed0751343622c92a49a13164c8a3400d801a3492682c03d06a5339e54184391515330e29083da86ff17842ef8115005e0dfc2774cbf81b203fa65ac0bf083d327e37192de993b1824305877a992f17d49b248b98a0222e2634c57118d10ade36782b699130224042915c990b169c974840698d311f462bc1370a6d31360d985b0989301ac1c44c3f832a06340b84c29804204449a94b818cb617cc2f14af18c220e2a54cc067034d28ae88d8a2b139210d45d64a2b889610c44e04a299452112c224843d139528a651489f1087e2722514c44d08822f3a0eec1dd05a1271659f84351641254605a84390805102605d86810811226e44d8f11051e3bca44dc2a705223e02447c88f072e0e4c881488fa1ca0e8486e471b8e360a5415690328e373d2414b8f0c8ddf1bbc14b82951e7d1bbe78582ad20551abe357903b055a3c4a357c297052a3d62345c21723a107d664181f703ea36522fbd19f0bee4d9a28cc19b0332145e943828288e3070419f86190e4102de27d80b6880316242c68c1687ff3d147e082ad22010ff634585e287bb024c29483da87971e2c38243c38b264b2a0dec127032e48ba069c12b01a506260d78439265d034e0d68150816f1e1c98c4059855a0a646634055953213ec54e405180f2) (q (ReplayFast.packedGroup 6 0x2b121d3c7af16ae0e9c91687af0ec22d5ca6381b5074e20b48e587770ed219ec44e807301160224043808528fa4ccc9818855021652a434d8ae705b2227c56684f716992b360da876122c601e4a53835d08c6104408e949e913f0b643c28267159a3bb455f489d80e602ba34dd1cb298206d43bb87690cf6022c0448087010a51f4981933310aa042ca5492291332269c776899a874f531c3b087af16ae472c44e80ad074e01e4a53869b23962db436194a70ec248ec413846308220d74871910f072e434234dd4b908c648ea1d3c7af16ae472ca8589ab135e22748e586c329d2472ca6080ab015a531c893867b0ede187c701869b05aa48a444f93f9249e044c41088af005e1bd41d380e9134a0d9498e489d8f5e2d5c0da889d23961ddc03980af010e0214a3e8855021652a457382d92a1a13f403c94a6aa1b472c5b686c329f241caa85c079296b1d840da91630ede267423184fd296922764d591cb135e530433d899f29d21b0c30f869b113a25fc453831b0aca1d0aa80c2a71e9153668ce8694a75f4ebc5a650b3a0ce1ba48344ac7a0c626de85990fe90ff196c33c47af90fe5364a80887f0d0e26dca8281af29b21e1c04c85a910fa1ebc56380ceaa130b6457555078e2e2bea563c687016a02cc5635505888a540e21c8b28aa0301e4a58c673296153fe0ae94fd8d0e1ddc3ba806f023a507aa7dcb510dfe2d6aa7cc03f29e3048c08e94f0a9ef2cdc5a28d5516c553ce56a8317157d53c6a3e80ae936f21fc3438599136e01e4a6649b790fe5364a78850509f601e434386850ede500c4db54f190fe531ca785441821a5102a78c6870d0a01e42cc84610ce645a44ce8ded21ad513ea0c8787135e513c4bf487f90fe52fc43f94f129ee06bca6c87870b5221f43d7809929e553c62cc94f0a9ef01e443f859929b2529c30f94c729eb11a487e487fa98e21fc9fc912729ea02b405581b1229201bc9378124a9eb26ac03c867b283253646ff899ca9df2674234861f20cd21fea6c859905aa0b7c43f8ae729e252fc0d78787013216a443d887d115e1ebc05494ef29e72b4405980cea9df099c30f8079158521fe43f8599145253a243fd4d90b3253bca78887f135553b611e930690ff0b7c4cc82d50f0e1da4a7688b5115621fc3f9933502fa0adc1388273133604d418e830ca9db0b7c4cc82d529d953bea6c859929de53c603c94aaa9df506416f899905aa1e1c2d489ab10f622bca76c0a929d7187ca74c0791339539e18b8afea9cb196ca71c6770bc5538610d806128d1537e4538738a9bb1e1ca65944f16d9536e3b78113249e031c961d2c3005d53668e5867523961a1c04c89ad035e4b5ca698b6f166a1e0c2ac914ca9af086ca6ac06f03dd534e222843917615346195888b15d21b445ac5213a426033aa63c079299d22ce0748496886326b44ce8997134226a44d280bb08621e1c4594ae7a98e2b9aa67c69d25bd48a691489aca99b26cc51589b0a9972884a64c267141d2db65b6826715a9531e1338abca98b1e0c64246fd835e1e1c22586fca987062c2da54c18f0a26aaa5fc445089e2ccaa5ec93f04ce245aa5dc4571f81529ea538b22a9731d843b784fd159606d4a5bd2950822458aa5ac41129674a544d254a9959626925abd4a913512b2e565826716ad52a6a548b64a9631414280948328b22c6aa57d4af1376140c27e89dd28b22792a57c4fb0a0a14044db9459136952b6a558b67164a13fc27c8b4f28b22d62a55d1cb295652b45b28505164552b61338acf0a0a2b0aa55c9a90a0a26728e5c9ad23962daaa54c267159d512e3b7944b07f9529e1338ac2a94b006c01380aea9231dbc46982cf292247aa9c5c01527154efe1cb93bea9470e5c37754a18efe2da2a4fd05720e20e5c827549d862a2bca961c7770eea0384961549b8456025aa4cc2cf041a0b4aa42c0912909208e41183a6a8831dbca2084ed23d612341bf5497943e2bf418c8b68a92b15145975493a0660a3c7e250919f32405414b909c9c07187c3c28e029d533aa484883e7210152460168282a91f18441c7548ba91614eaa40d29b29025212a46caff062a2882a45c539090a1612a44c13d012d121e3b4876f090e1af2a43c48109d952163328230a9030094141546f8c220e1a5a0c5c72901210e5a08ad10176210a805d0451e2e0a6480548d38226234aa36d46d28de13f427b8b1aa907141427d8b1ca7e32b9c5998b6527e22d3296fc5f328991bee37d931925be2d5aa40c5c90d2915462b28551178d1ee641f87b8a7e31b3c9f8547f96962da46be8a1ea8d31ddc3b487750ec251a2a06c66307b1210e5a08b5715ce210c59148b38d9a20f61b38407107a20e442e8877281a22caa3ec7770eea51ee0438085034d4ea69d4898d0856262aa3cc015002e031aa3bc0e505f609f2a3ac067071551ce2ad8a84a8e32acc27c8aa6a23737b488d546f964a13d45a7546d96b22c742818b46a8d718446f65469a39a07ba9f8c50127e150063b4867b0a0a10c49a5940118d22692a33c28305a55196a1e84d4a8c7121c0755461927a24a4215892c9c930d0c1a089391c9224828a0d141242d0bc63ff82f0974b1b0c3c38ba498af15c462b52f9838607040e292f89a9f353c1de545f8ede044c8b9811715e250f4278545d8ab23212a2dc6090c99516634286870ede) (ReplayFast.packedGroup 6 0x1dbc69b8687021619cc32d8685249e50f48b591ff28a610c433a869f074e19ec3c395050fce4df40c494911c2e1b0c03c8d0b111e4314a588b19162e0f9c42f418985d209dc0c485e28fcf419c83486e920c51006127868705e61dbc339865b0d0a0b7c927943d22d6514c21886750cf625145b38b43166a2dbca6992d723d606bc2ac878304ee4ccc92180790eb21c64a568b07107a2c42179c431049e0e9c17984010fce1ff616c8ae48fcf19d420095090efe1a1c0d7950505b24e8456f8a110ab21f9c2d38adb10f20c5ca6344018cea1a1c33d87fd29422da457286c3167e163c421840115f9210e3438b3f166210bc34f87e7143e027c76947fd8ce619d434386850cb619ec3b785890f0e06bca8287fd0d864e8405b88430fce2b9c463807928b1210e4768a11143a309c5748a1a8ffb06bc5758949128e47ac9778ae285e7093c3438b4308622cd496b867b16ce534c33a8b6f0f0615640d785a710ee20e420283c1077e250c339894523d61da45b0884305e61f9c0a088c50ffa120c2c24843821a3922218c079049e19cc34386850cb619ec4d694af10860b7ca2f8430908726b41279229135219cca5786870cea513c4ce87e7132e266c4cc89af13420c5ca0047e783621a743b4831d026a4c1c11b822b29fa5382127c07915960b7c3b78d370cf60e9c42189a51c162d5ca5f81af03a2472c3c394ab25be529c23485a91bfe21dc3f3905b049e4df282dd4bf03a23a74127cad116660324127809f043a532c1048323048d382e5b6807923961b0c5ab81af0f0e52aca5393291bfe21e4a7388a70e761c646884acd87ce416a4d2cacb05be210c4d289af00f22d5c8e5867b25be26742348a29159a26ac30f8dff2206506414f832321352b364ce8a2929de26aa565c84316ae472c32d876f0d064504a5f8e0b159a0b640d787870ede16a4688887b04e61fd415b92cf02022b2c8ed94d89c172d5ca5f868323960b640d786cf06521e1c2c4867b0ede52aca5385a91c16344443d887727e209cc3fa888b056e4b3c38f810115964bfc5af4acd89f64784565861125821a52421cb57224e472c32d83a70ede210c16f8d37249e044c13b945303be09d4a7285e317021a542fc807900e652ac234802f290204f405f8097082e2b345b694bf0d8643fa421d1cb16ae196c341914123a21a5430894bf00f20b643b791e10cf6529c70592951085478627d9295159547461d3912716ae4bac34191cb22820b640d7865b0ede1a3c8e892d9063e19dca3e94bf0bc64784977c78728914b6616c92d8a5d71da451a831d03864c1a96cc1af29ba13ec8f0d2c11595474634191cb22822d5c16c81af0d9e1e1c893865b074e1dbca5594a708964ca4446887b16da22bc18f86770df251f42f186c528662b2c57493aea2831a0c91480792281378e1878de3061545065ab91cb0cf6267470589aa95f31da433d87fb107240142028af916b93926244914095f30efc57c4e178f0e06bc34387690cf62d6c56a8b4509f616a442f8877077e20e4a7b8af9827e14ea574c6ff28852b9e3618ae715b62b8418b871929fd2b9e3c38589184e100457b4ae38f0e06bc343876f15d62b9ca8489490d9e47aca7d850123c1231e57c840115c50bce1798b59020a2ba20c4c7690cf616243c38935125a39244a489190d9a1c5c0c4832b237122363c391d08ffb2b4c5b38b6f0f06162434394d30ed219ec51192d91a320efc43b853b25de5342200c31725d502de3c384fb1c2e02da179cb6716de4ccc200878316022b4c5ac8ae9064e1c6413986d1111a231c3fa87fd05e60aea975c7190ff1227644e89aea5b32d9ca698b6714462dbc5a192d725d63462634c195033a025c8a448cb8cc610341ea480396da0c6ca6546658eee1dd43328231290a02340d347f9864e1b3c16c827311961fe44018183856e060c17a4a358ed21dd43b781b1026a0c74983816f061a08ac07c80f324de4524a869308934b266c5ab91cb074e1dbc51a83170e32269445d91bd0a7a15542a189a3134e04dc91a49a5933631a43c385890cf61dbc9ab86cd0d9e26943419451249d31a638c83170f0e16243b4867b05aa0b7c34186cf25b24d5c4d288bb18d246f2a86c065018634dca2b8280946b472c3618b570f0e50644bf855d06364a9c8e58b5713561b0c27d8501295626944d1810d25824bfc4d08a35134d46360d7918caa171b04a7fc5010aaa4b72a7cc56d244d536e18b8af4a98f229c90b518d813e156c8c654b987823b12a3ec1c3037e091a933c31b135d45063b784ec95cf111421c8bb2913b25fc18c899a8f5f450417b468395ce26621d3c7750ede531c1d386870d0602b405581b10f5e0b7c08593f90226536c06385cd261252423d7c7af0d0606c405583a7298e1a7c121927129fe53823d7c683036202ac05683a70d0e1ebca63893d127651f412194e129fa04c49334683a972042c34181b511391a0ea6394b90ede0b7c03993f9249e0e9c34386850d061ebc3b4893d28fa062c33a8673230a50f403c811f0a7645a4a32858128fd51f608582df28fa536aa5cd4c7048652e2a74c315062e2892a5cd4f929c14cce18b8b0095af02d40598ad69ddb11742d74bf18eee1dd4a3e941e874f1ebc3b083a7084e3f045ab4acd935e2674361888e913b51f444e489f885e2fc234dc267088e))))) (q (q (q (ReplayFast.packedGroup 6 0x5ee0bd826ca893183c0f6480d90922032a21c20f23dd50ce38b85490e714b6e3c185550d8e1c6496d85a0a86306d43c7917322d616cc2b586f8a85f17cc32454278daa1b4c2f154198cde538aa00c1d7257a08dc10d506ba0d641cc255904ea7e31b641719338a7db0b8c46853af8aea16ba9cec6d70e094e5636b8377233a0674211537d8c824fca9abc2e504354cce22d86870f2a1a9a993c4270d4d4c0e3c481af089e16a2977c6d709dd123e247853aa4b7496c53752eba75e268a8c8c33f00c601cc8c852df8c2a1dea8f0cc9d0c912a8e55191e0a5b3084c0e752d7836616440b891710eca16ca961c2d90d054b069aa8b26a567529c4ce528b8bfa0d8292dca5704ce261a917c7930b6547e607c80f3066247f40d3813324dd47969a8802f23fa018412f51e195421b1c55c4fe383e607fc7f151d1838209828a0c01b004601ea033c067071143ce18b8af6a1b71b2c69b48058cfa2012855c5d328e9416e03d805d00c6108a7e4c38d00ce456a7cbc04d06b93d3e33383d49e9b1d743b387049e3b18ec31887209e33042c1694f0b836a3bc63c991629da7190c3c886a69d77011403d4e838c1a0ecc3264e7d8be6174432e87030c9539d62fc867896c30cfc5b04e4993f229cc18c8a5c9c2f412c1d190668f8717a43e14e0b8f0e528223fc6db08fd380e39293029bff1b6ca17482d836a20b26fbc68124b530a636d8c2898af1ca462b4d258e4a4fb237fc6db0dfd346637192b2972b186473a4b418cc637da329c1111a490c86190865289bb163c26e478596821e145cf84f3172934465318b3505b62b7a606ca61164a0b6c56e46138c2648ba3a9c7150ea52e1e2088af090671a744194b618c22178a5afd0cd1db20f9c8794785968214043c246098c1217d43264b4197162e3427d8b8696230efc04b4a7d8cc60f5253dca7d14f6110c53a4b07960e42ac1ce90c2960f0e8c1ca90da95f342fc573c3f11d992b8e84f83a121012b6e1ca83a3073e436a56bcecd21d20f9c85f4acb917a3cd425c849f1e9d09965308b2304ca2b0a552c39307424232541c611082e37b253fc06110bd29e60ca853694ef0f947624a358a9e156c6004a1d9d0a0f7c74148b3916639f241eca1d107a3bda50ec4ab09863bc24ccd1e51332110c60647a9908e1ea24e2c9f914c6158453349a589723bda4ccca8b086e2a0a469c0832739231e25184b52211231625d84b309423d32459cf9507ce3e5a456cf351f9e223e45e8f35093e3f22441c5ed1fa9218678c8f2109563c7242fc61303d5210e42184c3095a41b2421d055095e413241ec4ad1f9120ce30487f78be619323f3cb6504ca2b3a3c2c4f717251d4e53f8a7b09f629e238ad47109fa1414552471394fe29dc2808a7a8df7071496146f98d7622ca2e2c545176d13863bb877509274c5424944318be2055215ac6cf0569106e20d83eb07c241ea20dd09307be420a200c0e909a90e9e1128135063a0c3a1b5c0df0d790bd6419887885e7346444182f6849f4bfc2c041898276522a0c3c761031206d4a13824f0ede34dc0ef82df28a6493c0858189036a196c3b087770eea449c34a8073030e20b4a72827911a602fc0d3813301fe04920c3d1cb0312196c127876f1a6e077c34a82f529521b342c68187036a042c16f924f28a6449c0898073080219ec5b6877f0d86344438c83172729093e0c481b50ec2509c0c38189036a196c3b083a723961a0c12782f30cee20b49d786c506d61a543088079294e0d6c231888e86d71d848e58187031206d41d3868305e620b49d786c505b21b3c3b494bb05ea529ca54810509fa0dac6888273259e1fdc3f988611156138437d846b08da1e145af856b0a6610342da436b8ec2472c0c381892976529c17a94a909fa0e9c34182f30cee06d4416835b275e1b1416c912725d60c7ca3e83fd29960dac37d87851666027c1a38eba86d7041436787690ede22d445588610fe61384a1882b685e710c43b08b6d0d861dfc16c86cf224e19eca5d94a705ea52a42c684fd263222aca5e82f326ae28d468842f396da1b0c16c867b1006532c17985e510fd0bd60da87610ede52da179c77f0d9e0ca42c6810509fa4c6445a88ab115a21843f9888b114e138c2709327056e1c5c38987150e860cdc1b581b90b8a158c3d080d6830f06240da8761284e0bcc16f876f249e09c469b81df28a6044c0858189036a196c3b091cb224e093c34a807329762674200899b030e26bc416899f06ba268c1a386c521aa187c4d54187864e53040da87770eea19ec3b786c30e320c5c39d88bb0ff60bd40c381271116069c366841b296510063bb877504ea00bc09e91f885e706240da8761284e06240da865b0ec21da43b791cb29821a0c367922908021a54308929529520414179882d13461b1427b86f9116a22ac43087f309c24b3c236827104e6266c18f830d0282269a218cb4110fd10063b081892452472c0da82f3105a268c36294bb135626744cf843f0cf62674a5a8e0285e71d840c481b5251626bc91491cb0d061b3c33d89ab29d61d4a127c1b50cb61d8430492df1e161a520c4c65b0ede093c34286870cea19cc21882f305be493ca298271287a10040398189127a52845b48ad723d609dc46987e700f227123f3c6c3167e2bf438c831715f249e20c4c24f0d3a0bcc16f80730802) (ReplayFast.packedGroup 6 0xf1a001c5e70b1e16241ef8003078f0d4c3d3880a80070f7c2c7858b0b12000c1e388290f4f1a64423845088ab00dc3d3917f06a50f362f3845518b20fb401b83cd101a0d4a22ac5e70486337c01e8cef1c310f362c785890d32033422a40838b1e162c041865907991ea62c7858b0b1a1624607837717d509be6da920b04de090c628426f84de3254019858f0b1208dc1208d331b461a64066807f029211543d480a084df11ec2c7858900961a640668455109a1fc48a981f104dd482e1e28cd524160a8c6ba520b855a048464a4db588f60e441d083a51a16378223dc5f908f5341e3c8939c97f31e4c9ce489590ce2252424c58d0b124f8a284c41928e911ee1e2850908f617cc6f585fb19aa2fe4628858f0b121a6426f80cd10912fe65fc82451b452fe62fd82a919a917063748de08a130f1428485c108f617942fd8bf907d633d401e8e5919df16342c484b70dd2341c1aa4cb983ba0d3c25e8cf497f3179423d8d0d0bf632e467745c18a120f1423d85e50b822fe41f68d0d0bf633ba5fcc5c1078a11ec2f28bf91b6a12ac425847300761e84407834f07be17ec63f8cdf20b705ac23a4db5878a11ec28485c117f217242f285fb19d24e0c66f83df19de34362c68589096e1ba41a78d0796a6141a5fcc5fb1871170628483c508f6172c2e485e5007a212c5fc8cb907be0aa415685c1198b09146d593831b6932e634c945097f311ec1f680cd296d1e9e2c7858b0f4d17066318c330b8231625ecc4b7097a3962284c3c508f614225c4c58f0b1616345c48bd925462fe2429c4cb23a517062658cc48a131794429803d109617042f988531cbe077440788670b1a162425b85088b830fac2e0484b8956212a429c5f30bf633ea2e0c3ed07be1702425c355241611ca2e0c5c90be631cc7348e252706393a239c58b0b1a1aac239447b8be611ec1d0839f1cbd11ee2f98deb074a378223ac03f26d5114e045802e878b170423d83c51972162c2c684531be200ec1f683eb07be31e47368e290cbe4e0c72a80d5095a11d43d0880f06aa17c41218d0088a7325c1e28cb910a639942298e550bf245a44258c7890a70f1465c88531caa3994229c58d0b12128c2848453189b213c43148538bf239cc19e847b0d32212c63c804906c6132473683e11c52197c9c691850116121423e850c909711ec1f183ef1c5239b432f84c91986005c1b1450d8b1a162421380af189a30544b88d0c88f7143423d8e728a1b214c64b8df088f711ec6ce88531be217042c6858910960eb47328e0d0de61824286887390ce206a425c85326ea37c2422c5fd06bd11ee4298df1008a11ec6838e7288f7170423d884522aa212c43388531be216342c486091c1a0eb47328509093648fa304c58f0b1a4e1223dc8531be201142e0858f0b1a162421384510d2e11ec73985f50772086432686510c123a0c08e8f0b258a416c5f148539cca17041e28cb90b1a162425c940f08ed1e9e04083c68b831704a5e8df08b8339941d2887288a7162c2c680d508e90f169bf8df1009a531c4298e29078a1e9c2e08e730bea39942298391073222241b08e0d18f21334a658081042e340406680350145114e9bf8df10b8239cca6388531c520f14422858f0b12114c68f80cd18f117069bf8df1298e214c71483c5108a11ee2c785891cca0e9434c8450878b163c2c5858d22ae213c1e283c70b820044040847b18f2395426692ac90a74dfc6f8943710a5534e06f802ea9a3163c2c5858d0b122f1c5d58bbf0fba16c41bb818d09d553363ca85aea99718349c0864f197b1b5c8d84873992e39ca429ce6d298e4dfc6f8804d067a162c2c685f90cbe1f741b183910936133472a856708e6035c3548d6b038a178c439933d10a521ce2c5858d07aa2efc1c086df09d1214e24d94cb1ca9159e2c7858b0b122144429884710e6114465e8566a997162c2c6847508e6035c06886a9050635aa686cd0d005d531ea6594c71c51532e9bf8df107c2532aa63d4cd18f24dfc6f894c7075a2222a66d37f1be20fbca65d4371cd9531e9bf8df1009a0cf42c68589084e022ca63816b02ae17e4730938d0cbe22249f080f7099a342429b930b0cf21d9c68684e912e200baa63d37f1be2013405754b78b1e1624a63537fa96e34042c7858926fe31e41f680cd297a531e0ee880d08a54dfea5e94b71a0217c42c7858926fe0774a28880b108e114c1348154a6ff01041f583df1cda4dfc714484988aa21243e654518b1e1624a2854b7a96e53061218c78a96f52dca5ec39f1cc952de066803707da163c2c48453109a1eb411b93a71a81333e2f88ccea96b1e4c8ea54b38f12169a007c04300c2003a5b8d4cd13662de421c8b70a9630cbc36c877aa4af19b492b54af8d123b4a9eec09527b9528603694a0a68f4d1c2d854ad8c7618c42f15117831e108a775d11703dd3b6e77582ad052e3c2275fceb51d7e0e5c76d4e939d0e0a5c74954ab8e9a16caa50c61907154d36357839d0ddd4b1636f84ee9ef70d0c24091fc9dd73bac14c8f7a971f4a1c13f42f782520bdc962934c971b2e3c36386c31719524606081eca9174584a2c83d8a90b04ac9a654818d6e1acc3bd54718db61dec35b84f097772ef43618bbaa8bf4f848b09459817a4572136c4df04021f343f6826ca8a307744068450a89f2dcc5d383671769)) (q (ReplayFast.packedGroup 6 0x2ecc60a49759cbe12ec6594969893625a21e3c58d0b1223944f2837709122e42137c3c508f610fc1e9804d084e25d49088b88809b126c1b1804d04de0f1c290897592ea12ec2578e4692eb32a42508ca292d301341b1413b827600ba406c80d096e12cc2508de50a423772406cde1095612f472385211cb11c8e37f85e287a7163c2c4896912ce16345f18383087e000c23d8723101a11f426a8041175a0f4c1d98deb10c60fb49d58c72901b0f1423d8003087e0e0c391858f0b122f6c4aa8e2b1019255660f8e5e901b163c2c48bdb0b1a2f8c08683c50b1a16242c78be325de1b145f947238b1e16244b489670b1a2f8c1d6804506c60f4e23e8dff261e13ac3b386df032a04542f183d30a750e0e23d858f0b120e0c5c187231a16278a391c5890b1e0e0c5c1872308f626e2391cded070710fc23d83c50b0e162421389750686203423e8489070625545c583fd172213941c087290bc60f3c8ad81a30ef626ec3918b9d088e2de2391c5870b121c8c3c88ba10d822e7a5c8c3fd083a108c1e7819d258a178a1c1c975087e203423e847b07060d6c4f1c9e31bc20e4c70049e387320e7c6e6438392ea10fc406848908fa0d0c23d83c50b120e041c183cf0a420d6c2f1896112da0d1c018c0311bc10e0e4068975087e11f423d835b084e457c4068383070225d4272843f09160d0c23d858913de2e441cf89e322b602fc5ab8c2d0b0e16245e44b9193de109c8af880d07060e044ba84e5087e122c1a1847b0b0e162461789e322b602fc5c88bc99756193c49d8073005d2eae3c886430ef645043944b918b122d5a4f1c7610d0e516ca2682190e11276e306938092eb25d440649b98c1a342c4f74975887e109c27489750ede1da420b934309d925d6086842709d20e0419f843f08f6162427687670db61ea48ad83cf0bc6006c1af895513de109c274847b09da10fc1e7833f0b12276c28647a9832e106429d443f8b1e162c2c68589084e10fc4ba8c0f17d613a43d48bfd172d13a627584e9033a1dbc211497592ea2f242c5858d1756278c5c88441177d25d621f91b1084e1d7c7e0443f937225d421f8bab179316342c5879518222efc22389e2975716342c5858f29762f825ccc78f1f812dde3c793ae9373163c21f842712ea26e41bb858b167926e62c7858b036a458c3af876109de06742118b3c887f25d42c589b90f2a10fa4f7c003189926e64ba8b77084e0d0c23d858b0b0e16348b1843f032227bc4dc86872902456c2118bab08822efc4ae8b989757161ca4083430b16163447189e3173313941c091770ef527be2c58b1e938f1a1c78e877a9373163c2c58bab0882274221fc43f13722e6221fcbc913de10fc4e34bc9888211345e44c4d9cbe0e7c6f54b77884e063c8b187950b16313463189b996ee111c4dc4c638b1610fc22689c6989b162c5cc8bc9088227ba60fc4b71bd525d62c4858b12ea2e5c2c4858b17f925d62c4858b12ea163c5f5858d181e0d0c23d84270f52307c600944b083a30ce211808f1843197c1ed4c1f8b12162c21383c5178e308460f844713d930862c7858b0b122fac2c68c0f0d0e4e543628c2097fb27b42208bc697cf16342c48c150b1a16244f28bb3888e2f025d8c41d083e1da495f4b898a6614d43b492c693d7050492c49db91ca11044b048298b1e1634414472d8f1e1cb2431ce2507be37aa425c9db088e2ff2424cbc3178a1b045da472d8ad6530c70147298e521cb42f1484793ca111c60a482997ae2f9c3608be8903717b4425480d8b1a16245e08b93088227923d0c9eb0d8227a22b3c09307b5143630586db0bc513365d986c1176111461c88d0a806312cc6f2400388f636d4001845126c20f1423d849b099a132401885671092218c42784730a1a318a2b3c49b0062319c286c3ad22d1133624d833d08f60f140228d0b075a20342668c671c02182440d88190f4220ac2398e470ace08f469c80831c324e34045848508fa1a642864567884e159c1f093ab1c31159e2c7858b0ace2eaa266c3c5093611ec68583ad101a011419e858f0b16109c374884910c645544148609099a315464c82991aa2071407486bb1712211c23e938d17560f846fa4b8987fa1074211808b109b030c01748478b1e16342c48be717c61e9e3c985ae88a336d4001833d08f60f140228d0b06c60eb424d84510f4e203426480319052218c4248e010062391a414d155109e18242398dfc901b38144068e588f4f11ec2c7858b0b1a1624213853d07de134c2b3895d17562efc5e3944b222e16c22b3c58f0b1a1624241847d12b62f045d485b107fa445a228c47b008a0d8c24d8d0b075a0f142139211099a11441f794d10f4e159c2398dfd1c8e2036304887310911e9e32e865f0a65114672c8e4b1092313423943cd8dd22f7a1e3ccad09763962137c4b3098232a2018c609272611ca001cdb504de0f1400183cd078e0fb41f584510486022c018824504861e9c67a82a91b791e9e121865f270633141548ce88063179c4258031007a00ec67a93bd18fd114600183cd084e31b42288c63095611cc42888651092319a228c5e70c3a148463384b719de2e2401d84cb18650f1e1e28003079a197c2f38d0d078e00f401b84510486319a228c5e70b1e162461c869908a2211c405834f197212ac9c18ce8878f0f142f3858f0b12) (ReplayFast.packedGroup 6 0x139c0d34849893e12dc76b48478be619e4422c5d10b92192a3e6c5dd0b9e19e22edc5db0b9a19e23d2c5c707191e760e191d08d6345ac8a1466b86621e54344877a8cab4a5c0b741d58f3a07522fec40b1c55029e0198149014d16ee2dd85fd046e090c69886b10caa35249e98def0556324a32acc4f0626320c196819103320cbc19882eb15760ac46b982130bee324c0b78149141916fe30186288b7736842dd823b0d6234c464182450482313c66985bf006a07cc6e888a311261f24650912e8b77368411d86b11a62320c6f481fb048a09046278cd3277600d426f85bb0f921f3c3e6805b11261eac3f68dcb114608846e886550cd619d413580cd278e375a335cc4f27760cb40d18199064a051405080cd1bae0ec4205846107aa15b496b43d988160f622feccd31bde4f24196832f25c24eb22dfd3a519a600d49dd8c8306621ac40f985bb00b6372c71585bf081635cc6eb8219019a260a2ddcd3119061ac40f985ba8b7f4e943588e2b0816375c641832f06622af44cb82b1019a30c46a44519808232fc0ad9170860b042c197877b05a60c1428c459d8d024fd219aca2f177a15745dc415582aa33dc2df8d15075211bc19a84270eea1d8c0c9819b0d4e1a64121824118de05c46df80cd029226021e4c04f10890cd671c859d1bce16fc2378e3f1c7216746f3833510c6055467b83e70f490cd671c859d1bce16fc23785e902aa33dc1d4803b06a62024a058e21079216746f385bf08de28f42f483350376196444288471cdd16fe0aa868b19ed16760aa8cf706e717f469f41558cd611bc2f5859d0b7e0e441b981550d3238e20aac155076e379a2dfc5bf02aa22246f3437382aa379c51e8629112222648aa87d1225e000401c8caf142a29347038e4d06e6136c72d466b82aa379c68f85be82ab17c401e85bf0b26165c0aa846f0b3a28f489787cf0f9620443cf8e3f06a618a434b89e7232638e41ef8e2082ab16442cb8155077611820aac5970b7e164c0aa91931c4105564258e390b2e38ac70385f1007a0f7c1fd835302aa20240f891551b323484030860f03fe364c09087d5109232ba2dfcc6f006a21942ce85bf077638e44528de707da17c4426839106aa204c3d680cd01464e9c0408d3b0cd638822dfc8a50b7e379c2c885971c72212c5b848a590ca325c2ce486598de21946f388a5055a39ba452cc970009219663780350be244bc3e78811109a35dc431d40b1c41213673784b71cb5212e2cb8e3917960e4c2378e2b1c0d212614a8d60908f1ab43558d61284a3932414c783254d20364068f1509563c3a406c4c3095a40d23efc5f91a1d16f603f85bb8b7a16ec2dc87a98fbe08822ded12f0f421f242de889304411e86452912e83070b6413987190efe1b0c93c87f30ff6060a2c3cb95018a5282274c137036615b40b944cda3d61a9a23dc60d070d114e02080fe827704fc09d443f807e114a1e9c137036205c21e7c2110ca10f1e2e593b0878b2304457944687070504398830c86f71b5c8ce436fa6c20ef21adc991088e2ac2137c1b5253d013624484ec800709bc2138fc1084e10fc137836f0ebe013400187950b1e0d6c5ee8ba7088e27321adc58f078a09bc3c9878f000613343ca837b088e0d6a1bdcbf70d822fd21adc9d90d82275a026c56925fe06342d8400388f609bc3ca878f1a1e109c1e2847b000610fc1b7876104de1e4c3ca804d268e10742b4837707020d6c32489ef10c62dca026c49b009a10741bb838106b619244aa436f84de16341b7837b0f261e5460d8bc3088e27a21bdc4271f8209ba1b7c26f087e11ec1e2858f0b1a109c1bd83830d820dbc2d791630ad6063c5f4804d22b50dbe1e283830d8209bc2c687950f1e0dbc5e2404d809a20321c1c42704de10fc2c7858d07062f5c2b485af0f2a2f944e7844717510e0e137843f08f6109c1c1856916ee16bc96487951a1d0e0e13784270b1a2ed47e0879510950dee373826f087e0f142c684270ec216bc2b58569109220a4343884b06df1b9c36087a1088e3072137c38306de0dec1e2800304de0ecc4aa437b884e0f4c1e2843f04de0dbc4068383083a107c3b78687033a46745f3436f84de0f4c1c1843f08f616342c4842706de0f1c19f837706f60de44b88bfb0e52134426a87a90a7a15bc2b880ed183229241e783d10b1216344b89300879f16342c48971030227ac8ad8b0f0ede0ff49fb8d1c878f0dbc1e9843f0b1a162421384e917f60f1c1e88cb4878f109c1c183d304de16242c684e909aa2f041e38d2d108d0f1e2c6858912e225cc061930086df09bc1e9843f08f6161c2c68589084e0d0c1b783c712e22fec242848307fa107421183d10a5e14840c781a32556135a1b7c34304de0f4c1c1843f000611ec2c6858906ee0de44b88bfb0906178c1e78bc10766218a137c3d3070610fc23d858d0b12109c19e826f06de21341bb837b12e22fec242848306b200bc1fe83d1017e456a426c33d0b1a16241e3897117f61214241835909920ff45d8842307a221321e3c48908fa25b45c8436f84de0f4c1c18003078a109c1c8858f0b1a16241d683b9260a397c7048e4f08e6214440b886506de1c3c28385ff1a461bb4923820d1b2d09be13783c508f610fc1e9804d067a0e0c001842712d225d41d5841d083e1dbc1e3819d233a0f4c343858d0b12))) (q (q (ReplayFast.packedGroup 6 0x18645e280bd234a4e441d883b30ede1d843b4868904a61a4c35891ff0b4a1a34a7287051096354c09e8b6b034e45c41878123036a091404b8d051722293c0e48be5133226da527ca4f28fe140454fca6704d2268a527cb4d0a02293a425c017067e461c9278123109651ec19282468b4b2e5434991ff0d620cfc1d981c10c321dbc12986890ec2018c8a1801728262f1405e91a527220ec41d686bb08fe39ac244924f0242048c5b591631096069ca3d813d048e0c943a685a526362d342808b648b4b4c6c5a685a5153d275e36e80bd045e025404889d71765347634685e30cc24572686c65f13c5341697f940899ef1d1426b4cef8e92135a2d2d1ed040216947794ced87864c545d8915f0d61334e968940d19a530566778c15218643f46768f46982b30547f68f330c0600e40034c15807a32cc89787cb0f3e305431484b90c063bea677cfbf1dde3da47d38fc3097200ec30193ef06a931b64cf8c6d14c533b625c8cb299d32f0c074916a99a7458412d4c2d80c60cfc017843f185933163c9923a97b712040888bda99732e5403e925a996b1b5ca434cb3807a498c1aa4caf889e1eda5b5cb6b14e132b60d891f902492dae5b5826913592ade0c78124955b4aa45568f23096e3cc2556c4b90976421a54fd48d156e281c5568a9f23362ac2651c331017a024c0d34b0386362c0a568c50109e62a9a424d04d094241523d6cf3d09663ce2294c8491daa12ac76e44778c2a1b5c1c7435187da00dc1a9407d875a0ecc03e941b1eda328425b835103f607cc7ea43519ee608047ff407d83e2504c03e434f867e096c90f825917761dbca478c1f23f9052656482631345035e2c28581014b148426a40a38312160203ec34f15a207ec1d98f6d03f2306c03e823d1eea092c29483ad19420e44562921f02424eac77a8c9308ee45f4609407d869e07ec568852907660eb465083b11fee0e44744803706a22024409884f0f5a01f47cf8c9904763dd203ec0cd006e018c19f80a31932029403e80811eea05340a48c93038619847e88ef5198601049ee8fc7005e144406e80d71f090d3e56883b31ee2080c60d834f1ec23dcc1558ca299530094063434f87662b447b8823b1eb60e441d68ca10a5217a41a788130f5a0ec47fb82451cf6326601b8c98994704847714c99819a4e9a568c3b3182207cc10081211dfa0ab47ff452987660eb465083b11fee0e44031833f07da0fac1ef8c991926165c20c865f15a217c401e820103e630441aa8ffd19063a344049383007e022c8bc884f1ff2144429480d71fb2071401780e10246069a568c3b307623fdc1d68ca107be324c32f8c9908320fac1f68ad11626022c8bc8ca91ee23dbc1018529183600fc65180ae99530ecc1d88ff7075a32841ef8c930cbe2b448bc8c9908320fb458983eb03f207ec60d8fd10a52328c23a4ca785223e12651c59702ca3df2650cca11ec607ec7d54ca1840207cc7f74c999fee0fb41ef8c9327562b4410081f31d19324e649820103e63fca649cfbb03f63d9a63fc42f167d2eee2ec8bba95a33fdc1f68e7b135707ec74448a9915226ac5684723867e0df43914c6f927e09a446c4c6d84d22cca631cb310a022caa627cb3109f62cb24d5c26313552a562178a94989b0fb4066898a985f462c7f04c1f867e0df40888c1e985b02148ad4c1f89da12342f14c1d8bd2180c6e24c1b98223d7c0fd8f90982308047f14bfd98222ff2573c3eb15cd30663448186982b43f42df8ff498230f7c1f38ecc97fb43a41f68ec697ef1d7c3b786a697eb018c19f81b10ca92fae5ca9143243e45cc8ff4be7a0c61a648384be5840607fc7e64be380f2504a5f0c687291d2f7601781b124de4c5a5edc6d709d92f5e05a84f91a0a4ba49814bd5a0ea08047c7451d8e3e14724e3c78b138d2086224933510f620842249312979706bc9f54bc9866206d442a85b10a52024c5d04bc582163ed25e1c6e327812f064318fac90af187c42b4bbb8452233a3ffc31704e64b8c3ff92ce8d631ac48ff4bb3834e048c1674bb187b62e849ef4ba98cce149c1ed4ba78816528231dc63b284d2e869ee921f07ad2e762938f4e83d307b40f4806522b918ae31588989723148424b4b89852e0aa41568f0697072e0c14a82a720392e0e798828f1e292dde36c93ec961f52b49f94acd86361b0c3a1415182520c640a8451d835a1514a5992a10a392af65398269135d284ea748a1293df2af465389ef048236dc1558e62957b27bc12093d31b6e35741498e6293df27bc7314abb8be61a8c33c49ef99da27bc14b8d5c941b05b49bb49ef9cc60cb419792e1055a329a11ac23508f126e62e985cb0c9d05fe2ca928c825f0f0438f812f1a9a26e4437817f107e10124f1c4d7198613524ecc04129a5275e012801f050609f48c385d322d60e341c783b122bd215e28287890892501a2d2c5a5098212d47e745a59fa612ec7e544c78b4a131c42b8878939f15041e089b98b4e4a8428f4997888a4632430c3170305210e421886093032eec3638bd492eb25d49048fb692eb0f8c1f68fa492e31dbc53f82d092db421483e839b20f125a631c863f0bc525561f683e71c2122963b384f09107220c74c8e9d07be3a6a441c88320960f8c824488387da2b32432c2e70249218e0e38edb204a0a5479e484d8bd2220a425c063252e) (ReplayFast.packedGroup 6 0x1cac1808983a95a2c3c3538123023a293c0d34305860a29c2420d481092d0c1603e898f060a29b44c38a6314c211143c38a5713f202cc04f92a48f5f19cc1ab833f2702495c394817e881329043534305931e01f492d835700c601ec0218045008200fc00b8b9518160d940da87951562183430a86a70cea116c53993ff28f21dfc08685b3024a14f41828855065a320c2dd84791a860c4c204898312fa261412587ae881329745318a65242e027c1f388c313ee21042044305860a0b9a4c7d25b00c601f403d8043008200fc00b81b1150a4ee4189832314e62b9c0b88137131e29ae3ca9226931f29ac4c8898f0a862a6a535ca6d1526150c5354ae7a4b6018c03e807b003214f454d8a6d157b06c41ab85770ada1e5455885d30c1a125c353845b27fe18548d84ab1a53e37b254dc987152706bc52e871914c2141436192dc950b0c7490349f193e205ba52cc9d705a1293e2099478948318348fb49f1826a4ee24ebc6150dc64e024d5cfd503e63ffa4ccc75f11a1263609e949a90471e2430f8505104524568d89380922715042ad85531481244630a86d72701243e4f783a30b75243660892031835241e29187328d632a145488d7d13f9123e6508c9307ce11de23b81f3135511de74682011cf50e3e1f883e71c390d5e343946a810f3b6c5e0407d80fa0ec404383b30f223594353407d86ae01f492d838f0766021c031835725a211dc1e5438f86ae01f40438cb912120ecc031833f00ea123c11d823d044e2f741c7448fa5a211dc247825a871f0d5c0438cb916ee01d403192d107620eb41d9833f038608dc1139149005e0e3c09085c2871f089411d86610d620e3c65e8cb502f24c6c4cc46b18b8e19e2247c7610e090df632d865d0ef50dde5738af907de3ad2043c6b106ae01f4537808706ae01f4538898706ae01f41d883ad091e0ddc968868926a2517c9d4837d14c62b5c271c4fb14d10dde336867506ae01f41d883ad0766018c1b2837717c21a9c3b1876514e6298c2228559120e299452b8787035e11142d3887b10ba0d940598a69229a1b3427d809f15ae138c4fc9137083204048ba4907835e02d43c385590b4e531443b86811072296420184fb077e2b5a1bbc787035e19d41b2837727520df4487890d120e245405a868128b90df61bb837d0cda19cc33a942d067e1c8c92b86db23621224a04857d12222a14549932d153524462808ad721f61554548448fa85a29b21a7c991131a293c4c5408786ae00fc03e8063067e24241a79297010e02ba1a7c35700fa0d3c11e83b30762244448489d70d4e1d943b1875d048a018c01f8243067e0c3c24789f1004a51ec085811d122527c6057926f02e5123e1ab807d047a46541d983b112121a9c3b287630eba1d7c33686730cea018c01f942d075a0cfc4f88379156202bc0b5802f2292495c0d38419091e15f4a329462956300fc0128027185927c611e8245061e018c01f8243067e4eac54b8107023a04344f8838f0a76175c2c080ab005d2a5ea3d941e93e30d5c4688d272239275e1a783b307622444353875d0ebe0d5c11e82450486062c0d88123061e4f34468891384fa4472488c357069e08f48ca866d0ce60914031803f048601f41d8876f0d0a2f8434391b1275650f448881232239244608686870eee1dd4a168bf128f602bca20815d026e24ec487890d265a24421a7c35700fa1ac41d88063007e275c558899304860eb41d9823d24b6244c1c8833f25a227c412c825b069e2a5c017818f034a1dbc30885e50872448c60a49d7836a496c8b1823d0ec2096a450c5c727651ac634b835700fa0ec41d980630d622e445b58abd1212275c4508be5044a08f411d807502422fd43618e49213a1a648534be580c64b4419f825904b602f4a478ce900ea00ba4ebc2e713ad293e996898e93af0d5c5c892d100fa0eb41d98391149e504c34c89d72276414c2188f9097231a5c65c49c58be232ca358c69706ae01f492d86b106ae01f496889c513ae0b9c527c69716d60ec41d9913b21662f9a4ebc447085a26324e2c69718d91ac634b835700fa496ca09835700fa0ec41d683b300c6228403a810b0242048c33b866f0d6226de1be86e3287d1ac633792d1065e0cfca47838f04be096c6d9948b0c2a4cc40d2823d01d226dc8b1877b0e8a1c9467b86b0936f1d743c78cef0e9214cc358c6b115362a4c542932d153922869688d19291e0e3c12f86152575212e7aa8ef3052e3c42358cacb117a3cd476e90ff11423132210c2a3053642821abc42100c618648d28b95272207041d8833f00ea2f14017884b02460d5c1288cec86af0cfc0e0861900c6108403a802f172a487c35891ff091a50648a1884b05c6495c5b58123234a4e4498a8f7b0242465ca0983b1075a0ecc98d83570d5e2d345e08a6f134b08044d288a09097212c5f5941304764472425c33f00c6070430c91a5172a2f14656842100ea00bc8a1939107620eb41d982c901ba09e4074827523b20494358818f0d26457c90f8d1d0476495c33b85c309aa1e5c06b877b0e22212c4ccd48d155a2d32425cabd28fe212c18d8a1290972ab44d18269138a48122d2ca6b14ba353453244218c32018c5e28b95017a00948d2914327220ec42d2915d045e025404889d7050610840d3812322e5169619f806303822e548a180252826)) (q (ReplayFast.packedGroup 6 0x4bc05a88d5066614441e080b907ea0fcc04d809d0cea25242be8783265e1c5c24d887710f2273c41c886b114e04b44a884050a361ce4302867f0d5617b43e2881100260da41aa40b9906220d441c887d01721012136c8db11ee24b4494812f049200a419e801d0682240413680af104624e42a083c121761a5c351824321ea3ee42f48201007a05ea136c8f7125a10bc34b824906821a8c17989390a820f0476490f5013e09b44778fb9048208dc899922085e70d041a189eb10464b4c299892111de065c392922112920874179490191b624a42178029003a0d049968939104623bc057939681a724e418d80d2825f250446d8901121623dc496867d087624a44bb893d0f12271c2ed88f7125a0d0c6848d1b127224842a0812e938f1e2446d81af125210ec05a88ef0ab625ee04f914c92ef01e446d892d128210ec23185db0e5b24a446d8029003a0d0491e872d11de02bc49c809f297125ce2b688229203250413488da91ef1a4c47b48fd92421c5c4f5893890b70d9c92984f910b523de19f8341018a1092479c8f3126223dc48088fd067a0d0c4af4963867e0d04343842492bf441486684ab221924061a184ff0a0613d44bd8cbd12e523f641188fd12ee151c4b148fd9046154c29f895e91f71a1c20e48f791e624c448088fb0aa623da47dc90109fe0cf4866834711ed23ce498833f14d623cc9a488fc91e7271c479879500520cf400e833f068206d42da845b11ee02bc47d834706ce3abc85783e92151271e3ca8eec904704dc96946b1818a4452309c6411a0d161e171922a869f450c968430583624c220d4cee91ef20a647d0407d9e5e0a5480d404d835201f4182834f0b0e488430c835726a20cfc92b88650452450c4eb8613022e492ca50833100c61ac48ad804d17611ebe2228b168d63018c03d8041003208f422d86a50d61158e2b18a328d63275c60586730cea08ec3d78ae90afa1ac40bb81428e271c4c4118ab30a062a72411c50509fe2a82204d0691f8a0a6c84e434f835201f4605830506ae219441192d11c56018c1c586c5031e06748ca8225081201ec0218045008200fc30a80bd032e0d3a4d9c50509fe2d3a4c2d42b16cd0d3e3c687950eba465496886a50476334c0b79255049e2614538834f1366298c5308a6d0a0a2b5a4d9c9b319cd26166508477130a3db2204c615066210243bd867508c246bc2d9852309d9219691b92d127fd208e1ab89110f22208c0628e2b0e09208e8b3924b13c6450a0d4c30500fa06a4328860d1c564e0496880c50d26486492589e28c27005c90d41a980fa0c1441083311816018c0d492d10d8a4ffc1c58af1032e063c0ce85d30c2a096c9118019008208941418bc30c261c14432461390ca1e4c23391190e3506a603e88210352184a358c1171766461c276461380c601f403d8045008200fc00c8017246e450c08b89d7060a528490f86130b0e20841988c0b06ca208c0da8855024a13b48cb924b138e457c358814313ee16ac2bb884093ef08ec0bb46b1a57204dc29285b30f1e1ac24e3c40b1791208e92589c71046278e65e918723f5271e5148a7a904729b45b58a6f130e06bc4118a608d63021c72483250d623a3c1f383f12125269e4d382a91705269e4d38ef705263b924d3c29105563e1a4d2c3e721292086021921a8d8b4b44578825e8a3b1d243a2877a849f093c2c244498a56050a0d4c449035201f44e392372286045c4eb83052942487c309861903820cc46058063067e01ec5a680170082011411282290dfe4bfc4f184d72832457c39984690b561dea224c07d138e48dc8a1811713ae13b418294a1243e184c2c381c10662302c031833f0892069c98a809123ca27640228125232e0b8c5b586c50d5e26945e044498246493c1129186835301f41b28269089227dc0d481b51352267427f8820889309a403e89c7246e450c08b89d7060a528490f89f709da11ac0da81b1135225fc4ce89a30892089497f899b134e04a428e49f784d201f44e392372286045c4eb84ed060a528490f858703820cc46058063067e069c04889d9133a049431091970d5d271e182833100fa302c03192d115e2097c0cb818f244600fc0228f6d08ee3284231898487b33e7c0fd8f60860b0c141ec88a89307102c9f043d980fa260c1ec89110f221c121ecc07d172a018c03d803f00860c144c1804519423db423b8019002e0f644c2c9851fed0f6648681231eda19b435289c707b2324c1f3899e938f098c5698ac51586141404f8acf141e2af42d9498f958a098c4cf4985873e03341f689b09307260c03e8e2b0c1a0d5c8a08c0b067e47dc35185f30d4224444e3916d17560df46d289f693070c14031807d00f6010c022804122820cfc64185bb115207ec0f98cf918fa18344f793810972052437f9256860b01f4182925b06ae1e44488806300f6010c01f80172282302c19f866d130a350c9dc82470ef61cac1838982930b01f492d867514e6018c03d8043008a010401f8313130a06640c8832d0b7611e452e8c4d0e320c944c78170930b01f4182925b06ae1e4460589110ef61c4418986750cda018c03d8041007e45044c28325036227dc09b87af02e21834993898e93ef46bc39993810d6e32f24c7c07d24b619d4539806300f6006429e8abd14da490c0d78986930b1e443bd866d067e) (q (ReplayFast.packedGroup 6 0x1dbc97c891b123e51f418b831504e64eac4a388ed205a349449b83c1124d060e4908909122e4d443b792f91236245c9a881c103864654494893f038a1da412c81970622247c3c489211262216c13990151fae400416a8329033a02c433d876f035e162417289430d9e215c3fc818326460bbc4a389371b4e0c8c499914511da32142ab92ff125d216e0e181c104b206749a887690eea1d848ca87cd0662173c9fc8e2b00f2248c8f0885b25de24ca498c7cd125524b63e681c1038646544b549298af224ea492c1c103864652490c9170382070c8ca8c6e923b14049ad44378af2245c3e6891d086e239248ec579122e1f34227843b12cd10de21b88e08f3b07140e183090616065c3b4879c9233238404f88f892171c642a683c124912406216844711c11f3606286930f3915e60e181c1122e09649a8818f0ec246542d985790aea1f322bcc9170382070c8ca93510ec209640c785b30af215ac3e64579922e07040e1919526a21d8412c818f0af216cca528583037e070c3a682468af31d8491385790f9923f6a16807a91ef42947ce8297203123ce0e281c3063e47d241ac7250e9d0e9e0e281c3063a0e9a3a8c14110691d0e3c987048e831d0c3a8874091df09d418848db8d26503246ac60f0422473a45ec3ad009a0f2410d4055a3e20152458c68912e102ee79a88bd159602ea440c18f032e02b40b8487d962e112c4cf486f80261cac39794ac909312dc25090c8893b12cc258849d219520d60e281c30e620c420d6c1ad0ab611144bd48319152496a29ac53b0a6a1c942c2482d8026067405f80c313b20492411ca9f16991f162f986788bdb17b41aa47bd810e528c35747b58c864d5a3aad24b032e22c239fc68126951ce63c8938e8e5b1da43a746c18d9e0b64a2346bfa0be3a821e2c3c5259519fe31182db0df918163c7882c8bbf537c43c45db909212dc24f906c8b9b06c40b785bd832a04922b7c6430b8514ce1d290b08a230d9c6fb44ad87ce425a236c1b10b0d10161e0888088071b6499c43f583361dea166c6d905990e9e09a830886d3422c1cb909e869b435c1c983a121c10d0e0a981ab24250d062f89422867f0ab4850433d97fa2b5c85c83e31d690cce15482a71ea90c9e1938580837b2d7c0de90b907d23ad2193c9eb06490bcea1d8ef284db00d42de41bd87ca0fc476341b38be244ba0a8c7670eba1c2205dcf55095a441a009c013224e02ec0de412f82da1352069c1af229902ee1368941025e02ec21382f328c102ee097893d1252156413689410f0602ec47780d3002624640d9882312720c9c0a8887710f220e44538d550e7e24b4189845912c624940cb818f25ea23ca193c34105e64cb449642f3867e0d0447d41b38e6a04bc0d985110afa02ec47780fb23bd0546097893d0ab21e0c0a885a6836704bc49e89290ab2034c1a08343127227ac49081b3062e490a0d9c12f127a05460d788da825f02ec4778973127206cc49481510aee24c419382f3125a0f042db812e864f1cd42ed4151817623bc39a8a6b0bb5034e1a083430e3223f205dc8db06860d0406987350bb60bcc496832713d624840098919017624a42b281ab013e10bc0a840d3925215941a08343127a1e0c0d688db013e11143de85a7124221e44f5918901a50c9e49c89290aca004c48c83c1110221bc41f8d55085e236a179c33f06821a1c22d841c84db004c892412f925224b419e833f06820d0c1798924825b2e245c140b98776119a016c76f04b500a67e98295207100767498ee08027004c344812e802723dc49688db0bbe00b42e6801d06820d0c0978929085e004c49e80b9124227ac49c83c1005209b404f88ef03660e9c18e8135044a2a143b3830904b6091c9cc915324da0a02014c8f7125a04bc009893d01722484096892906860d044f589390782236c2178029067a007419f80af249615dc1d3819d12621d9c278893508da42dc873834708ba2492136c33d067e0d047628ebd1d62117449283951d8d04b64948343068227ac49c83c111b610bc13683271d8a11740968924864f00a400e8a6b015d09b604c809f11de06cc97340b9825e02e40dec675129104b619e833f06823af475886a3072e3b2a05cc0b9002624f446d88f7125a24a40978029003a0d0438c8a6b11de02bc0d5809f0aca0c640968ec90f6a0f043fd81bd25a624e205cc013127a236c47b892d125204bc19e833f06820d0c1368949017206ac47789730aee50b449c8931124a0f04179c34721520d9c9e8893484db236c494842f00520cf400e83410e5a15e42b5857508ba23bc05789391262249404f83c1068e3ac205cc53d11ee24b421780b5017223bc04f8151a42604b205cc7190a7a23dc496842f016a23544b98577127224c41e08d4d10de21ac41a883f1176100c2028755017104b604f8150802709b429e88db11ee24b4494842f035e04b44a487830b4e21e445383430682004c49c89eb12421c6418b873e825b0d0c1a08013127227ac49083270b2609b429e88db035e23dc4968929085e04bc05a858f06621e3468487250ade23bc3bd8931013e04a409689450f0e4532096d4b10dae247449a84f3020a46ac2d140b98c0a19fc34b833306820d0c1f98739068e0d3425586c10d7e221487388910d461894877401384da14f446d81af0b3223dc4968929085e) (ReplayFast.packedGroup 6 0x3752003c1b70b2e164c21483d5080e16441f88c5b08c211bc2f485970b260f5451e86970722090c6708201007a001a203c1b70b2e164c21483d5192e37541f586a31c290ce619c8dda836f06dc1f283e907c216442cb833908c2376a19cc5910b2e22242308c60836f0e441f283e906721a5c21786a308de28f421b85d3076e314c1218cd7047a101c6f981b7040234d431486591122221435582ad1bbe1e640044437885e1a8c1f4843727ca25e221bc42f0d4611bc51e801b07220f9419c869704860edc66b823d036e17ac1008d350c5219643cf88870d522a7a217c3e507c21dd43b18ddb07721a9a214c5d10bb2177454f44078bce17ac68144058daa1b4c54f41fd8ce6133431a8a9e83eb07d40fe412b8256162c05a87c108090d9e3468b0e868702440918f7c859b2e5464f401d817e030c527401b8cf623f400d801d00f2250c46c843712361b3c47e82cd00360d0c137893a868706bc491844b0a0a223433a8946859b23f40e281c105aa4fe432191e912360b644a141bf855a3c120a7c6d70e11007634386431da6116400e411b836248d407d85bc8037053c08d801b037e053c00d82cd029e006c1a18959088250b44a64343885e10d4a16894a859b0b344ac843912c10b36217844512cd06fe4b5842f12c9053e470811b11ce006c46f842b08522394a1688dc8237006c48088df08762562013c47d09d5006e00d802711b224ec0d783a70626247c3a888f3126e36344a34027804e006c476893b11fa19d43db8946804f23f400d83a7030606fc0e088d9004e24ac49d858f0d020c74191891f128e1c643c1811b123621843da89428237060c19581c503822f0c1668933128613ec36691b91795006e47e801b0f2a0e9c3a691d4803715e400d40278306098c4844023872a3b0200ec1bf03824d5c8a0401b838a008c0df85cf0bae006c013871b08ba52941af838b010e1bbc08d814f0d5e0e5c46e894b12ae23c42b2809f0039053e2ee8aba823706fc0e280270046175c38d845d07161bbc00d85cf06be021ca5285dd02362aec357839711ba253c4a5895711e21b1ca22411b838a06fc38d85ad0046175c1c586ef0036173c1af80870bc200ac26a8569093207140df810d2282049410c86af072e248a013c7950b220e9c18981830056008c2eb801b01da03fc0da942d294a0e2c2d9853d0ad2132c3de80b327a2009c4ad895911ea252c4ae83670d0204ac0d584070f72053a013c1830166008c2eb838b01da009c12480c7074e0c4c08d88f912320d0a08dc3a70626060c46b8d5527fa20ec8c4886d114e046ca42890482370f041d38313038a070c38b84050a3e46f4475812712060cb4188811b02a1235e0e281bf12a623fc4b7809f06ce3a4474082971d851ef60c188df11ae238447488e3252610122bcc8fd074e0c8c0e28023037e173c2ee81c10bae006c2bc8a9908ba2aec1af838b1246086c09087bc95330e9c0e281bf278a49c2035c06b15312f2631e86370bc52f0656b81709777030c0174bb3835e542a5d5c311034e0944906479d8ae21e725d0c0ad015604525c8d33b07962a4c38144178cbe17e430683ab06be005400b838b071a0f6c20b850d0e5245b43bd86490f161f7a180c30106492e263c092f29707132c8e44b818ad216cc0c692fe8c5f0c8c0bb462d8c1e08441dd864c8b7318bc2dc862c96e3184496f4b5f8c0e016c125837522b23012009c01319592d360098d1c961f004c96a463b802618ea57cc0131775276600989d892d3004c4b4443f802610fa578c01328311ca600987288a1b004c286413b802604ea32ac0130ca9133600984cc95cf004c8f24ad780264a5a569c013284d2b2e00991f8957b004c92e4ab1802652b254fc01324ad1bee00986fa953b004c6344a9b80264a6a1fec01307f92a4e0098b8094fb004c6d94a7b802636b252bc01324dd293e00993008d1b004c3464a4180264aaa51ac013238522fe00988be9457004c8f548cf8026233a0b0c01302c1283e00991a68e43004c39049f78026452a4f1c013229104560098114805f004c01745e38026178a4e7d161174229f4a2c49c78d6e148c24c49a78ebe458a0fecc8319f207f466448498ed21a9a1fac19907e912ce2598848880b1534202467f8d9e19fa4bdc31f24f525de18989a692e70fb464c445587ce11524b8c03d199d258e5158b7092a31814a18473f89f21cfa477c13911dd06ce01e81b2909b17c4426466b8b2219aa4a4c04f251525160018dd89283000c71e493f800638da49ec0031b0924e60018ce4926b000c62f49318006384a497c0031c5924b60018e429253000c7184927802609240c191fc84471e0c98f41bb8376088a492c5611469231e25d88c69243190ca144917a43e49a21d3c3a70cea23f60c188d904ce24fa21bc2df086d216e3ca8fc090af1e5441343a78cf60e9c42b82e510b5215e42b885a859b07140e082e10599216e4a381830382070c4a186c31fd2092c80448578b9e17749fc86430cf11fe60018db0874f251c1d38317123d0e9ea3e83a729491f3609b8571246919ee0c1867b12111e7609b81b125e919ee13188d88af3008c00d88fc886f07140e091e885df043497741838306245c3e68579124a11920c1c9171252060c21b892d08722494473418391b2245c3e681c503060c4c3ce93511262)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x472ca5484fd256523b615082a51f8923ae08a84ea91d3024c04785e091cf0ab479448e58b2e0a0229cc7290a71238e196886f067123868c392332829237e42582ad052a40da46ec2950542403a46ccf431f7e0a5481848d7827a233609c802e8da71c24369828090cf011c08c811f0e06219c057815700bd22562f98d0e910f2c1c86b410f821e03aa0d4c32f0216069a096c12d03512216117813d24e521ce35185f31d05219e00d8703008e295c05748418f1e4982407c4e50a46149419c806b170d1f060da87bd821a04923dcc92704c101a60348065034d1ed607486bb27a91e666e382971a891dee32393e88ef302440d34005800a2eaa035c00500d51dd60028b70868700141a14771800a2e4220bc005082d1dae0028b8e8ec700146514751800a2a5a1bec00506f91cf60028840860b0014182451d800a1472009c005002514660028518892700142494737800a51c228bc0050a2d1c3e0028aca8e070014a3d46d7800a5202354c0051dd519ee00292228ce3001473e4659800a52c2325c005197d178600291708bbb001464e4597800a4a1a2cac0052611164e00293148b2300145204515800a4a2202fc00500bd144e0029110899f00148e644cd800a23320b0c00502c1128e002870288df00145074429800a45b21d4c0051e3d036600280d8867300143bd41a7800a069a028c05115410be63bf873c836f06c461f8124834b2b4c38441a1800a01ac1c54193a62210a20aac5d30d660b4ca4c924680b301841089240801b174c2e5864c801313e45ff40078b96192a002c3a9000a003400381211955001e0c9800d000e05540db8cbb0942002426a80588013325c0044193800a04840068cab0b2e06dc00484db1c56326a006c0070b2e03b419c82f9001a38ac64b84d50326136c70782ad19b9064e0038339094601662ca8b46801b0be40768007001a4dec3b187710e0a11bc2c8859509aa133403c8784801b01643b187710e0a06840d2877504be003417c80ed000e16442ca81930ea613541db86a710610be673382ad19e106860d080050ef2069461a400d80b206840028779034a07c4289800d00c20be2266c391074617720d0c3a90342340c6e482a702aa32ea0d0c4cd0752334415681a0899b0ea415482ab02aa3202107c20f0c1e31920aac1210009001e003815508d62e6c0db43a9800a0db61099412800b00146cf836d1ae20aa415583a886db00141b6824119990db626680051b3e164c00381550b220ab41b68c8e899b001c3a681548753333434583a88343324400281211ae1064e2c88595099a0154028cad115650016002868b05aa06840028d15032500162f082d5000a0b743b88763000e055438486a9173607c40d0859522762d6416881d103fe33ac26d89e0800b178400381550a2a340c14f8cd102da00144f08b9b19d6196406e82d50ec616543b886a90e12136c3768453154e133c66b839500a114562f0865901ba001c0aa8b9b000a0b542ca82a30536395c69586711b9205b435484db08a6126c2678df30be200f41ca8355101e219c285851508de084453446598cb219ec6b64005800a0b540d08193832604922f0c5e11a060a9464045e185420a8c65d40058d5219640038155173600142f08ceb1a06331c250829f0dda0374668816d0dae010466b84cf01fd1b5e2cb8e2b19ba0e542e28873236d1786003815505460a6c6b68dc901ba05b4229800702aa126c2678df3138a0e441ca85e11c1d001616a8771034207441688659000e05545cd80ed08de0014379870f054631ec72b8d6d02d603748898281093650442e98df318ea0e8c6ad86d71c1d1c3e23786f301da0014003815517360b543b881a103a20b446758d031876331c250816b01ba444c14094110ba6335c63a83a31ab6337436bc895236d1aa673382a319e119ee1518cc68cb30a341448d028c43183c32645e18b2a165c23d45dd8e6e16542cb93ff1b9d171626d870e836f164c2ca81b7282a0ce46524579804a12622a2c6e7267d147e30f86211411144e0fd846e899b16442ca8055154110be5218a3f09f629120cdc4fd17f5001e29e876b0ec613343a784cd0a26001c29e81930336164c21492f5085d133628980070b261334191842f0a7a066c97e45138b22001c59844cda92a286222eca910a862a2221bc01f00f510be00385910b2610bc5e38bd30a922ee2217c42f0aaa14fc5e6442f977a150c5db4429880e28dc2a18a30880f15142ae8bcc8673395c1568cea836f016465d8c81052e323202cc0591ada0a5468140b98172155c2e240b9946214fc51740078b22165c003940b036e0ce42038dd507d602e470a4407992e06da19cc0070b22165c1f083e907ca101c22f8338880f0f941f081b7192e0eec6ed41b7a816001c0db83e107ca101c4f38dda880f502c0db83e1000e101c2148a151bf510a62c885970851101ea0581b7000e16442cb840708530edc22f440787c211bc3b187711c66391438286e9080e38bc526942500120a646ac44078b2a164c2898bd0836f001c0db8dd507d6279c70a41b7800e16442cb81b708be385444483ef18b506de00381a50b2206dc2e885c90bb217741db8e151c36166c5a68b56836f001c29e876b0ec60edc70a85f907de19e462d82450e9d001e20387750ec61a9c0db85970b2610a41ea800727ca) (ReplayFast.packedGroup 6 0x26de4db8c9e959b1dfc5664cb3862e4b6a17bc31905ed19c632d86709537071454d4cad933e540c5984caba7522a2a515c67300362a7c515861a9813155c6048a42931f263c5314ca5a2e6078ca1e4c9d854e0aa47904be5818e069a116c02f027304e411647ad89622f9225acc9d096a1eb2651c1b123ba205264ed0cd21a2130479b4c9ba7f65052627cc4f1669326604680910bc12f9625b8be4829305245334c9389aa135c2b8849891db23b478d4c91933a098c5614437802e10da50fca1f16d1323e15482931f05289e513831b29062dba646cb691662157c5a54c85966e157450c4c819c161e0c5b743f3874e295c94e42cf859e070416542f587e60bd42d34b4587c243ac76783e721810f861f08b4498fb298c16e8b3498f72b2c58f8a1726822c9a63ac4c909292ac63c881c50d3a2ac2637cf8b138a412a634c20120cd287e18d8a1e970716142c0852509a92b465688b688a7314ec5c18538957b514c55e4c6585b22b7a630cc0914a6157c521422d874e08b41874c3592ea069a5d9c0e5034d271e59a86c3166d0e661cc89c71f7e0a2481849c797660a24814839320450e661cc89c7051240841ca902687332ecc1cf83990512407a603c1f91905066e0cd8c0694bb30d464146c9804a04f43644a1194460b6c5084a5b94e2296c52e886114e52dfe0869290960b043494a87730e6d2bb65be8b0516fe21845764c098ac215946044c2984fa30a413f489b91363cac7cd8295202d2c0e9a6884a86ef0ddc76c90fb07da43324d9c77f0d861bda13dc9b3164a140458d422d845a09ec186452b8a561602516d4e91605289e51385051445289e51384fb1459317e08a84ec98b7155459b4c1f812208c2523c02b183d155e2cc8a470aad28de1818246801313fc28280089297252c26b459d95be2b145968b170b3a2ca22c9c5930e79155e19a85550aae28da5b1c5590ab628921c7c5bb071e11e22efc7830bbe169a5a2cb45236a2d8a629c5590aa62d42626ce2b05dd05fe0bf83388ddf1bbc1ca8086987f07043b386dd099930ee56983ca986b07cc6644bc785fa145a5adc4890af901563ba8054859b0b345e14b45a18246d475b4afb832a025c4fb4aeb8a82156c50145338ab214ca56ac4950175287609f813d0e6527fe19789f7005e069c07282d292eb04ec2b3491392ea287473f473f87be3b2a1f7cb27168a2bac5ad873f15a90f861f783e107d63ac22a5c0b9178e2ee42a58a328173244c05c49fd95f627f42a989fe95f7155ca394a059556153c5024887a5e62bea299c56514090d364438533069a42b41cd90ce8a672b6c1cc853298230fc41f68e3496eb2dd46088b7c985b0e7c1d18e3a8e6f1cdc96285e298370e7c8b746538dbe186a088c1110ca504be2c0812f0af928764ba8a1c982b1a2453f4c1189f62de2605c32d034d036606c859309a92ffe4f1802f01b204925d9cbb307320e7c7d149c79f5e3e9a4a5c9c709a923b64a588ed05463d225fec91108492ac62cb8ab0859f1b741674bfb8dba493a5fac19d156d2fc601f807a97d71b741694bc989ca0ce2329c48109d50dfe1bf8c1f0ca51cbe397872b17912f9e526831097cb12d47ab4bdd811610925e8c6d709a92f363b787610e11291630692c487530cb419c83a914892f2e3b9819f09dd2ece7d483931f612eae82586eb21892e6e569870497230b942e14b8fa0e20e848274b6387be3b2257dcb63242e2bea5b8c0e111c92d6639891e68e732b4c39c4b47a2e648da583c6d723892b463618b6695972c9c553c6c3164921263ae884880ab01ac1c6405180aa0142354c06903cd133e26786a8954b1b7419c4a918662096c8ae806515212a8603281ec92a7007c4a94a999f263ddc14c8ee6952f01341de4a91899e07b2526c65d148b1cac2f14953802a254a0bfc17f0dbe178a0c2c18503591ff63fe8b6694831b3c16c888c91bf1abc04383a31097212c46f8f811f9d28fe357808707421c6a011c0231d5e0e7475c40238746008a45cc8b91f460e747d548b987460e547d94759835e2ecc3ac88b88a9315245ae453f8a7e15545b14a3da49a0c4439785e294630cc43ba9198945f3a7c3748ea2942b130c26090cc896b12e425d84b521a51b863ba838a8dbb1b8436e85e2941f463c50746678cce0ce2507c44513a9279e0bc93d093c33f347d483971f6125e633085e292df03ac493496d86720c442cb86e492d71d1c3a5833892cf4b44230496595ba0b645924961811a031a4acc95912c2429c376909e92c31bac37990a092bb2574842839d20f125761ca83a32119256e4b68aa521360e5c844470795a61c1a4acd04520861ba4820465583621952480c9011d55255e0e88c830b2e0b241be85e2926f14d42bf441b883624dc83e495380422b9a4a7c197031e05ca271c4e314e125360b2815d034d252e4768eee8d8b018ca5086c490fb2674590844510f9251e82282ad1e2d24de20d893692870374472493b8662094c307893284f709ec2f148e791ce427249bd09907ca423a499c64912572b4c2374923884a119248fc0790099246e091811d0e052466091811d034d0d462f493ef06a10d0e046834292130af472e4905a8ae2a4a481c2a51f4124063758eac91ff1e4438686a691fb2b5c0d348f981ba00ba47ac197033a03aa40ac9e3102923ce04981a691e3)) (q (ReplayFast.packedGroup 6 0x1cb63b0872c940b2bac5024c35986a1e1260bcf1905cd13d628184f5182d194e1c086529aef0f746bb4d23985a13b2294c529093e12dc1f390f0916712b46d882ad11652f2681783e71d2912b62568eac9693348c8484b39a232227a0b1c16302b6069a483c7450d6e241a57bc60b0a3912ce4298523179212ca564cb4915922bdc9fe8b389b6f2284687853a9b6b12dc24f8e529b5b36b474543e3a17a0f8c75c437b878e11941bd91c89b674b8489f86b9260d323e83e89c51f31249642685ef0bd64352473cfa10862421a259c6d72391127624e84b2894b43cc5a8449d893a129425e88e6894b127425290d08a9702e4492854a98b732f48b582e698130434276875f191d257e0e89143190613bc3af87368967257c25990d3093e44222a3c54b0a8e158452545538aa6316a2a4c54916d11d8e6a2876308ca0f8219acc090669323e3b3876f02fd066e0cd878491ef323c47b4db19cee0f9c7934dad87ce3ef2338c6710f89369e0bc812c9b4b00dc7424d239a46524a647cc8f1fa60a3c81c4c35a36230b63b3876f0ee605fa605c5bb185a27ba2b3c65f0acd29466058280833700240cd48db8662119446d86b091cf129c86348db8cbe103c61a47638cbe23243b188da8aff30842bf83e0913f227c4738fc505563bba4f9c9f3013e29420b2c16502ba1d426d0c5c70ba2174c7288bfa9b3f0d1c4c7453b8e5214ea5b7d50916dd364e57082d9169d284650889f89b1b27e404f89868ac7155c2b18bd29b0b4f3488942a59b0a0a941468f069b0b3cc4145901c834301ac0d381a1017e00ba3bcc6dd11a1023604687789afb037428b4387870e0e242e8936888f711ec1c6801f018630848ad4d77881e069a334c3030cd135ce1c1857c97bb02145ee4cdd812a33726b8d26712fd35b62ac85de95f7067457d4d65811e069a655d30727f63d3a4c8c9911955358638180ae992332445304d5d835244ea513c5db20d5124636b8490943f289c50f44f3a27213cc4f284f713e533463448cd0995b0fa46564d5987d2263a54ac689161d27a67e4847a89e7140427989e893234ea454a89908cd319a43994c49a94231226a9c8b9050135462108d309317043464f92c503d9248e306842486b70d6c4c543af875e248a6a6c6dd05a1312668c8387189218541684d458d2635126a4c6dd07513516062826083d3183c0f44d438be647ba69dc3390eea1b92517ca2f1d4934e6154903e8e8348043a04d3582b201a2072c0e5061d10862108f9b053e3f3a4a3c9471f1134c67c69041055241ca696c8b9050532fe20e841f0ede4bda153c2a705223dfa63fc3fd083914be29784d29603536c59b431994462c0418c8b6e968b2c9c18d8a1695c70a5480947ad8f5a12d253bccbf0719150e5938b210a862c7a4d0cae3073e44c218bcafd062e2da2473c2a92a01227e4738f988857111c44f43e987d2111421589a087d331fc4d443e187c22d1453b83e89487267c21d8b28924b24945214ce9931a00ba15fc2bf05f6069a4bbc66f19d1128684384b7094241fa096c977025934ae59b831b14311cfe1f6873e9a3f41ec83e83e31d4d3456346851c997f46bc3ba47978d26523a1bec79706f929de1f88a769767065465f416782ce057c0d3449989ae126426a49e18cbe0f7229bc7290a6d04c609884d2917303845d946858d0a186a3f6c8b913c11b6636c870484d71fb41354ca783e63fc2377c6ef10951afe82f86bf1a2a0f9474d49f784022712098c32f13ee0f0c0d381310b01302e07280e1181609fa24cc5250931198e33183da975f347c7df49cb83fe10c24e4cbcd25e1199e11d88ce814b029426b46638cc6199a4c9cad5109510e621c89c885a709e416943e99d660fa485a4439a31e272c21c8bae86b70d6c2228443132501f603e8ca71f3d349e06684769a4b080c0ff8fc29a470a4c1548f7e9a4317ac9ed4ceba18633ac8764c6998d23e2a68fc431217d100606e84009a3b2b544114665883e1074982818f033a199268dc32f0db20df239bd2310e6d345682f8e989a13527c682cd0520a60e5482c4d078cee1c1a682c39d0746411a681cbcf0f890f661ec820103e63f9a67bc78b0e0d33c61be867899df2f2c0bf4aa5865e2a92676c78b034933766698cdc99d70f9c7684ce98cee30ea1a7c34f2609339e8e280ba99cb160ca0a84d4999f08a46674bcf8ba2172432644c3a19e3d4c261910e975b09a44d449c993922eb421d8bce99c323548a183bc99bb4f741c193a2800f174c00344a5894a441a546c19102dd29568a8936e940f442c866839721bd147e28f8a550c46281a4c5ca8d1316113c5454cd78ece1da430d4cd183c229f2667c1e30bc52af636e8abc8d5b135c26a8569093106ee35681ba999b198473a4cc7972a186448b4ad589362b5203ec07d054e0a3c7894c2b857a165c51543558bd20d520bdc5eb040205ea1aacc2b06a932fe0c6816e86a30e841a848e38f22238a61fc10b28cd20b60c7882c969b006c5a6470f83621c3a1f0c42707c1301e3af8c3e942b12ec50a4b71833e2dc2482c69d1209055635d8154880f156c2034b898a9a2e22587d351161d2be62e48af885ef159417b4a7b803629ea467c01b119d29766038a5c910b02f44424cbb807a4c8265cc3ad2439276e1d989da996b06c48c841d58b1a4b320dcc1b903a9) (ReplayFast.packedGroup 6 0x4a5403a807900e2048c08e812100ee21fc2fd83c71142006c46d80d904ae13542b49415182d095e03b81eb11420f1c43f85fb02420474091807100f201d41bf876f252a0ef400d88db01b24a544118ad5182d03663bb87690ec21dbc00d82570faa144c096813b02be160c06c86ac8e430cc441841eb83d601dc3a3824104762284390807105c607b446c4a3f84b6097c11e82d28e8f04840f5837f0e8e504c4bbc2ef05c6247e096817915aa135441147478e8e07aa466cbbb084522ce4598d1e83d70db403b8391114204840388079119a08ec12281eb11b3096c41841eb83d61f5490f945f16d631b442586af010e2dec37489f71b59233603b807500f201c4090837f11420b9c64f812d0faa2b544188823161e1e5e200812c8ec7337412346fb866a16141ff46bd865a09f2308c13b0a75151e113855c8923018c1d88b8688bf1d7c691437f86da0dfc48f807700c622841c5845f09220484026820d05be4b4497584e19ba228fa248c1210176013416f848782f2237a22fc04d041a4b44959437f8762018c03b88a1078e0e3402683b108c6102c2098123023a048400d80630426083416f807325f60dfc04c847910aa1c0c56b870a86ff006c1bf827f11be4aca1bfc32d131a233442a4265a71a091a03bc0770cde19dc00d837f04ca30ec22f42658ec20e447e0846304ca1a4c418445f872211a41a6946b009a1a4c0c3437f803625dc0918121003601dc1c8866f0cee0dfc1a6846908c61e3c30288411bb22c145b0849125d50dfe0918121003601dc337867706fe1e3c3028fc10b66323c19885bb13de0e8c6588e7109764baa1bfc04d0cee19bc03b839108d2302c1bf812109ae28a410982df147e227c1ff817928ee0c8c8b280b8854f18449c042658722118c349854680ef006c4bb8077007e1e5c132922d29e1099603b82a70f2e4acc234824504861a4c0908b3880ef1e5c1538077269e4aca03bc2a70f2e01dc22f818704c9117e134820d042607c4349845f00361ddc3b0866f0cee110c243823b0e9a09640c7819d0ec61cdc5ba8bae890f084c349845f00361a343bb8761048e09541138121023a048c0378073034e1bec01780e711b2121c61a42a796fa48b43cb8777023a048c03a8d6100f220c45be91d71bb61e5c091884100ee1dbc94a807100ea181403c83bd054e1a4400d8777068609543b786770b5a138437d86bc96fb1e5c03b83bd08ca1a4c5bcc07910611e5e5bc879700ee1e3c7e08463024621046ec92b296f3006c3cb878f0cde19dc03c91d70e8a2a941734491892202ea5b0c01b06621db44f78cef1ae11e5e3cb844308d2048413492b30426083412d823b113d28c612393b90e4e375c186479780ee0ef400d8079023a048c03a807111b620c23a3c2130e4308349ab407780ee006c4bb45b5a5f64aca1bfc74d074e308a153d413048d08b633786770e8e1d2c552807905cd01de3378677009a084c10682a700ee245c3c7801b0a024acc61192fb0b6a097a03bc78f009a018c337867700ee48b41d891630b5e006c0c78191045a0dfc3cb422d8e9a0ec4031866f0cee28c4116847522b50a9e48f804d041a245c153823b0e41245e026946b25a2061a153c9170a020a9a48bc23d0e4310e4959450186624aca153c04d0426091c221801b1bd208340f8866f0cee048416f92b310ca089c11292d10e4230a45bc8b7d175e1404153472184be334c39083e08f2f184448b818686ff1dbc0c38b61044e0dfc3cb4a318e8a1d240bf87751a9d1c863a2874902fe28c2116c24706f24b44390822d22b602fc5dd8139277137a61d88468991f018c1d88b8718471d143a4817f0eea4e025e9c4391cb92db61728830935f2db44d74439a43e10e2523c8cf249a157221cc4392942171c92f491784b6157448b876f148d2dee25b84b91e820f9c73c4ab98f1e210439281910bb916d60c785b48a1b143494a4ab3948a4bbca174a0997a6153c6114863938a218a4ded3a30cc908b61d393a3012a08b24ddc71b07fe4bb405c442d96ae472c28092ea854f10b41538c8e8abb249c12c429385263ca484e82992029111e55c8ab30aba2822221cb7b137a111c22189ba812302441234de7a2c2091a6efce871dbe27dc75b49959412027c4ca4ddb836a1e3ca5549a59d5212b43748eab134a4212654d17b0c9632a407f4d71a39652a427b92ea89671b5c2594cf196664e6c4cf44ad895a421a401c8031ae1307e3c98b9a82eb05d48df8c1e8a5316ac67844a19d5214a4250426994c209a44ce4dd9a43e4f743584dd795360b9a6eac1c303b6094c495454b815602b401745479cd6061a05cc0b90a8e152a642c2bd02592d8e5b18c8497cb1b7460b485f883e1074061885e941f01a41618be484d309a45914439a43e528446790ab04b10a4e1498f0d055640ca149c29105263d22215c439141e10aa35ecaf10e421af2317c57b0c5d25be0ce896e85a7065c0c7816e805b00b41694dd182f213521b5c25b119e09643b78769124e03741b54d3583a2079c6418d3522f5373e7358dcd924e45726e5d1b10ee630226e4c08f27c10b4e4678259033a0b4c4934dc5865a284a516c4cb2361284e5168a1293ab2eec212442d9e662714777442b8856274c21689d4977702fc5dd4dbf8f8e28626dec0fb0c5d2dee514912116f52d2644f8e511691))) (q (q (ReplayFast.packedGroup 6 0x240416e8d8c827701e441880fd050601c403a8079066219dc33780490036013488e8551243e1a4c9688dd9044a301c09d91870a3a4592257c4091a723e2a199c6ed0de6440a07ec079106212bc02480fd06664f348c18047010a1842199c3c7048e0ccc1128e5081fb0cbc00d866f0cee2fec06e862f01fa024649380908c5f01d407f44af80f220c402484af238d1846197809089ef13ec27b94a88bb72934187455188ca10ac476445f98be045422f44f7a3b61bfc578429b85420a6c1518f3089672eac86142a5854a402a257c885044a460c123433380924472165cafb05950a1626584b2850701241998079036a0f1c038807528260a0c092819d033e042c6a9911c8507108407a911d05020a0c1428a9b10ce091a210c0ff01ba44721e5cd0f1539024600d807110ce1784048802e8667012433b866f0f1e006c8eb860529763f042b583d5066601e41db83cb048608dc8cf83b48797447469888230df2176a1dad1d900ea2a72199c0490cee0ccc03c913b233e042c8ec43338c0a108403c913b16d6208c4a882dd09ee29a2179c8b904f90b364db8c9f12120b32162c2c506660bca1d5c55114110de65218b3286b317e43ee862e867f068c3bb915a85c30de4347841c858b3cac19f8f9a84af456c20f868f0719013e9ba81ea809307ac9ba802d03d601249f28f0a805300a47ab404983d600b402482410476013c09093e5058a095c2fc86790cba0f1c450887f0fbe0b841ac84d307560c748c3871a8757006c192832d2466128c1d58b5719e24c441ff43ab919e45746e787b5032e28f2170c3c70fbe09042fc836300320b8418e82830e350b8619286fb246602e424b84ae858b17e41d6874684af013c1e381eb0bf221fc090802d009208ec3ef937906b21324193831d02be2db4467915d116e25ba027c049005a006c0f585f90cde1d34569804f0f4e0ed41e5404f809200b43c5866f0476006c0f585f9009e10ac90f88310c8e2e6a027c1eb005a19bc3c5804f0bf201243a6824102424de4269879b287a1c6a024c1eb0bf20df433c8661009200b409082c5255a090c269837d005a048412b82e11b4d02be644915d129e02ba162c24705ca073a027c01b0bf211a41da8b9a8093217c0168f0b03d617e41be86790cc219741e388a110fe1f7c42f802d0242013c95682430092132416293070756095e0f585f90cf219841e38121003620c412b8c85119d0eae170827f02590b1600d938b0c221602027c247009e073c17082c505a64c1c8ad827f08560a4a162c0a3058a0a04149437d90be00b478581eb10be04841be83c90886227a1bec1eb0bf200b400d866f15a6217c09083cb0756191c0e78831260a10ac44f42c58036028c1be842a84af19e445083c715f252445a6422d80c23aea016c8b3024207ac2fc9375008a4f941b182e7005a0b14418402d83d617e4022836326ea22cc65c93e5005a0904090801b0cde08b45cc831f0e9a134c8c3836904ae4c14215871a805b22cc0f581cf0059121601280eb090a0f6a016c1eb0bf201141b1937500e2048c08e88b319724f941dc88db00360b9c9b3884d048e00b46b087030f3a2b5c017938d0ea232fc13c8c7e909b22cc0f59375077217e4022812306c64d9c173807111b6048400d823d0cc20d0c33c83690dba27fc017819701d209e44268a3091cf358412348db916604840f581cf190a0b9a459d37b03d5217e9f281ea87fb457c5ca885e86fb2eec1fe915a858b0d642fc86790cc2228443f832f04b6457415e82c50586065c0c788bf06fa03ac26485b086fb0df433c484d9a2a134a221ca29088512be42690f7095e3d12426cf4921f212a488048459ea2443425791048ce349341924667803a108a310c1d914f907be53e81ee8a27037c47541eb80ee1a2c10c811d024217cc74181eb07221944006862115660b8c4188667123d07ae03b821904d201dc1dd821900ea01c42898f0b05c623542f9884504761a2c090883106624b440f588cf249a19c43a683230856135c4dd484580ee1a2c10c81210be63a0c4bb85128e8f006c1e38d0f18fe10aa289c01b00ee086409085f31d061944173884523424bc403a8c9f06d22b54418882308022c3a1bfc46906990da65f282e681b325741b4908080ef144c06c837f00ee22cc11d88a1109a491c90f87469167144c06c941306fe01dc45088b3109b213441848b3824201843ea812c909b4b443a3c463069a09a234aca13044a200a289c51304260dfc3a381210d291d1e28980d925651a5616f8b031ba205e432dc0bb25d5144e28980d9041a196c11d82590242063c12d86910ec21dbc968837f069a084c16f911b22c6446438d8ad51ba22c6a32dc20d25a2084c06c865b047a096c3b0846302423f0459c465b841a084c06c837f00ee091c11382250a261a543a38e6b0cb51d1e0908a3e8cb70834968821303e20d34960865b078e334c5a489a513e91a56106821326ae048410692d1042607c4509895b0cb64584459465b9596239a289c20d25a203642314415924a21347d685e71f55095e1068a7e83d7006c01783430ab903665bc80d903d61d8400d837f023a048c038807523aa236c1de40d983d639ac03b81eb0cb6228400d837f02420474091807100ea0ef412b80d90d29095e3bb8457082a069c56b8b8281b30dfc1de81eb0ede) (ReplayFast.packedGroup 6 0x6c4868c150d4e1df416683ad06a22fec08588ef05f6373401788cd01ee043c63e83e91a49043e098810f286e3a840669064821f0494087818f162103de07b89ac86a30cb412e81ed032e063c0ce85d3062244fc09242cd877a33845ca88ef19a10af633a8047005250b43368673048a08ec120839100361a9434f84590d2a0edc15e82cd0ece1b7489d8a9105fb263c5388d8d145d0b36192832d06721f8c17e8f4f0b0205945fd913b0d7d0af6192832d121a301c19c87e305fa16040b28bfb22762f52087c345131e098c65682f5159d03de6ac82828053012402380f7005217cc1a88245003619b4a1686330c821a8434e8a9f05ce0cbc55286d70e5204840d8801b077201c403a812f178103de02480290d3a1a8433685f3008e0d44320863300360c946a482e680530124090810f0ce600a4026836e8053011c1a880290362006c39c82e70216090411d8245063a19cc336810f00ea01c45e0853d065e2b5c0d3942d0ae219546688bbb059a32b415e898714da138c07b42bd85ce3fdc15e871a86c7263c2228a6c821f048400d86730cda011c1a880290e720b9c36e86a5065e1a7c19c81b1063a091411d807100ea0edc1d88ad7178230ac45b84d50176043c6e6814886a319d402440298092011c11d801b0e7200a45fb8849064a0b9c477807100ea00bc09e8311057a09dc0268a2a85bb3f440f98ffc80531a7c352942d0cda19cc02382450482006c19282e70dba2a941d487e305fa476c090858107220edc26b884b0b0a1eb42798335085e377c014809f130108c60128139046109e638c87171615064e821903d207e3a5c7ee860306a105ce5ae854d166105961d581931466294c2a68a4a81cf46146f34047808e039c33a80908263098c5b18ace81ef06bc2d1887710d6169453140e786c60dec339804700f2059403a8071230250b40b9811d02460b9c19788e705ce0cbc091811d0ce6460407b801b068600bc16e93e51972039c64b801b0ce619b417386dd109204c4515827906d104c619782bd0841039e0cb80e7026110860d38485061a199448342dd89ae135468685810a46028a0b9c04706f60d8c03c816500e219cc8c0890901ef006c090817310ce03dc1234173865e371489d8d6e82cb01e41b1837b008e006c210823d015a02ac03880fb0f3a0b740d889e315ae00bc1738173065e059432a8633192e1a8434e8bd1153d195600d86730cda0b9c36e8655197213240758279057a28aa32ac3bd08021c8c663836882cb006c339866d0dba0cbc11e86a50d3e1a8c22c83b707620ce4615816517a246b4526873288430d8c00d807500e203ec32a42f5835e0bd21b1c363123e10841bd867300f24604336804700362494173832f0dba01341de863308522a7c35c812c924b19cc484491f88420dec03c8047003619b4339869f0d4a0ec4351918105360b9c9b386dd185604b2210c37b0ce601e48c0807100ea006c0908925152e0ecc34e842114ae02ac03a801b01e6233448f492582420dec3398079230201c403a801b08b2108452b80ab123f091c8b0811f0232048403880750036004c52b8ad712c226340d4840691f31f7c5fd437d81e605821bdc091008f006c39c80470cde19dc3c58c3b034a0ee40f540f79932293a023c37d0c8e504c1be86470be618dc1e3888510fe0dec1dc824703d60a6c02388f901ee4f3247ccdcd10610df602485c286f70dec47c867506f923e600d88f90e7319cc336873891f323e41bd81eb255a073c666824691f30dec00d8647009219cc336879117350dee00d837b0cde19dc676437b86f623e42e185f31213460414d437b86f6006c34a88f90b8605442f98637283a0f1c7308d0f110a091c6c2923923a61274411437b80361a541bd490784a2258234ac6730cda19041d7cad327e50dee1bd85c307763c2a1bdc37b0d2a16121bdd3d90afa22841e3801b120e170c2f98a931b6e14e41bd939518990dee1e383af033a0dea483c8950b850d8e2fc807506c52276337892a8e7f525c222889c87c71cfc1f148f584c223d43dc4903a0de3a7c1f8904e920336c479148f98c8e170a35fc6bf1f1e10c482848eb8cde1d2468348db8aa22ba2203d1c705350eae20383aa917b458465547698eba1da2329c68f0ca522de32e89069167006c57c41c5838a23e2442c1c312f12136196896c8a731ca429c4835838224ea002c32d00091f7e0e28956825706ac09547b5992e22f20eac32903a91e9e1d38af08f37329468c47698ed22f1a346cafb1a99039614080e504fd0ebe00d8a93075d18be3c7856b1069159e2b38d65184112be0eb8d1881fb1a348ae4091809203f400d8091048612bc317474784ce266a048c091078e03f40d8911d0536394406e913f01f204d403c81a90df7249c418416183a2320c0b04409a3ba27c214dc40905361bec4818ee88df70a7c14e8ef68813251c64e8f9305563b9a048c04917c6102407e8695066203cc07c80908d2b06c400d91dd00ea2052317c1b123ba184698b807500e200ba2a8c75f185913de2bd8dbc881303f420482430b9a12be03c941c881303f4916801b1aa22d5c8e584f708590cce2578409053e0a8c7cc42dd80ea328a07ec079282603f2141cac7066642ca09dd1e3000e233a07ec0790506012407e813b0aa2211c4188b6b18da487c11e8695128e)) (q (ReplayFast.packedGroup 6 0x301402d9145066e06e43ec87d70206195c40e87e106e2087c17684dc80a710e4561400b8002504c066903304123f6c0e681f10d1640ec0058d3f0f51002e06690330d1640ec0058d3f2049002e3018847202200dc2f48353183a20244058267229e1e7c0e982d923750006345903b108e4044101868b207600044c382091fb6180c135823720050006345903b00020e441e487a8800308dc000800b0d1640ec80e8847202235ac6b39003282608247ed805b26c6092c301805700a640ac3f487ef0fe21ed4449914f0f5622648128221043e074c05091bb0e3a195c17682b3028e1bc48d148a59d2a40e482d902e90eb12e481b486ba0560e741ca903b10bf325c812484786da18a60908f15206e01447c38629009a01dc815903b0be6325c8128395097227140f98fdb11aa0b8ca2140778bd6048478a820100ed18a60908f1503e2086481d85eb00ef01dc941929880ef08042f5861d108e3f6c106804d20564f0c300903720660e749f286290d2e01da423c603108e40cc4ef884d874a40da423c603040217ac42386290d2e217a423d3e50f5340943d2c3a3206d0c6e18d89f887eb05fc1fa403b807600dc73c479d874e2e845d9435980a20d623c2d31916a919760798dba890b278c4a640478cba19d4191922d008e11a4221848503960d642d2833286b30d6491f4485a45a19d41918047088611a432e84850b4a085c199465d992e19d42d280510cb914c629885ba85af0b5c533419983322a323bec04707d10d6644483588e97270c2258bb88e73283c35447238b1a162c5df471b806a4e242fa46bf824204b235ec0410249127624d91c509391ae63b789d708491ace08c870e8d63009440a469b8086085c90d469582f24cf497646698382473c68d825c8ccf0ec491b45b18b6216cc3ca84628b3f00dc2cf927e8ccb31141f88d8e866f181c19b42318cc208ec0e18a4d04611976328864d8cee1934305933a8cab17cc49946338ad211f45c085b30ece4d4a27ac41d084606742b340e3a38a472407181248337191432180090d46216a004c19b0f0a002427a45f5806a44ba2edcc831a7a304c7114531866214c464845cf8032008403d45a58cea07aa2d1c05d018d154e3bf8b368a730e0427745319b3e052217bca7514be27ec4c482f71501133e3588425032e063c0ce88a5099d14360cb80ea89e70ca456e44f18ca61ca2272c38111b5138e23e816484d75014125826b0fad12162fa835e89031e941af44658bf207aa22bc5970cd20ce219bc24b00b61ea20dcc3370496016c0dc444789ca185435986e4885f295c09243e98ca22f3c1f485f31066340c569851c86430c846b944218a72160a200cad326710fd63ba838c877b1094049c093077a0fd216bc2d715c10a1e14f828720490fa62eb85cf0c990f8e1d385da877b14c41ed43b98aa213c21dac8651bb10eb6a4e8a1687572b8c7ca437b809a0d32130d23704c23514a37436f93c6293c09242dd85ba08040fd8f6e81d706740758bba86d300fc6b04363804a120462f435b993e279a1a8c79103090c9e20082cc85fb304463583eb18b90bee6468c531656154c64642cd8d7a239215ed2211542096a0c2cbe10d4d02463a68090827b197c8b083d527c21cc436440db81b6267a09dc3e319d503de89e8a3481b71a6c599405180f200a6023823b003600a406d85f300a219d4337874b034a17cc09d883080a3036c014804700e201d402886410be6091411d801b0f8a343c43f865d153a03dc459883081ef061402c405181b60144a16884680a3036c1d983bb008e01c41dc85f3005208ec12083910036211c33686330d421a742f1850d027a097446a913b01ee4654028898706c6418a12ec8f90ef103de24d801b227603dc63781a30846264209ec01b0a1a178c52e85970dae2fec46a91952276289c0a480f78dae2f4407d866709a2293c1938325027a21d442640db8052011c11d801b01ee036c337874d0cee475c61d8831243e1194215828316d5036e01485c301b506160098dcd064a23bc1a840db81b6011c0c28fc10ec21d7c01480f70476228415e88d8830b061406d80f700520d6c1418a70830b036c02380f7005208ec120801b14ba24340c28fc10ebe1d8415e85c70ba239d412e42bd80ea01c492381ed178a373492780dd23b1061602382410052036c098890d01ee08ec0c2425d877a33845ca8cc70f3630220c2c8a10856487c92341319a4a31a206dc04700e203dc014823b0036228406d8831002606745e2825881b7011c01480f70262115c0da83b700ea091411d801b064a20c40c2825d16b2160ca0485b3076a1d7407f80db062109762ea87c11a390616196807500e2061432f8dc907aa25d42f080a4830b0ed407a8a4f124e5222098c04701ee08ec232921f1061043e0c2899681ef03dc02381b100e20c7433686730052006c087810b02621de2087c67501ee011c00d80290d2a0c7452d80f7008e06c4038831d005208ec120801b14ba2434087810b026304940098da1248d043e9ac825d033a004a07bc07500e200a402382bd17ee4df44248675064a50b4122823b0482006c07b8a97075a043c08588b111de23344c8828311da111c5478995286e3b3a087c84922760d448ca82fc81ef011c11d8245005219d4a168325057a2fdc9be807500e2212433686730482) (q (ReplayFast.packedGroup 6 0x3cc0d8801b03362eec2ca89e319fe05b419682811b662f342e985cb0d6a025409f419b803604d40b681dd065a22f40cd82811b662f342e985cb0d6a04fe237813e83bb1e440ee86d30619077643791b2833704d400d8321061a33148d9872f08c504fe0bc828106061ad499c93d6825f070445c812f19d234b2097c1c111720b1c479802e81d7235c8e040cd809a0bba04dc18f033a1af2049cded069901de4da8b73088a2e2a02bc0570432015c03b86a30d421a742f9801b0cda07f436b8c090d421a8c02b801b03fa1a7404d809300ee1b5c2cb94cd0c8a258c64b84d10336418c87f828d2061024e04d80770d3a1a843518057003607f436b866d0c6a19142f989db00e601bc47d89750a6e024a04dc69d00ee1a843518057003607f42cb86d70cda19d431a864501360f74066809310b604bc1e889db00e6108c46689e301d6197407a8584825f015c351885b0c8a026c03b821727c2258c47488ec819b19b434e86a100ee1a8c02b801b03fa1b5c2f98c088137325c35180570c6a1a742f9867500ee1a8400d81fd0dae165c10b809b048a447204dc01b10b6026c394853b27ae062c09f8a34813716042be812f01f61732049c47b1866502202bc05100ee1a8c350869d0be6006c33680c90ece015c3068a9f0e521b5c8d8847a80af1a7402b80930d46216c21b85cf0cea17cc6488ae712a64c140218963019a026c8ca821d0476089451f92c105ee3f940f98f98819b1a8434e80cd17ea459a066c5f30c1e19a48f74093886e173c0208ae71921015e03b866d01921d9c33a8c970d461a8434e801b00ae173c21b804110ce216c08c811f0b222b9c0cb8093131e0f840b1852a80af013403b866d019219d464b86a30d421a742f9801b0b9e10dc42d8b05019a2c1c02b870b0b0a07744dc80cb093a0ddc19a874b21f507762c286a30e161d9c03b86a10be6006c31887290cc615fc0b280bb11f6513c3a590d880af1a8c42d84370b9e01dc33680c90cea325c34e85f3003607743188ab100ae1ca42be80bb02922b9c440916683bb17cc8f789b9017605244678103847628fa066c6a1003617cc34e866d192e2c142e7807712960322065c85b0011032635085f3003610a42ee863b0c9d026e30787d5289247eca214077992e014404d86a30d4206448b189ef03460cc434e85bb00ee108c4b18df9072a324203bc9db00a2026c351819f0d3a006c5e58a45153e11fc03b853081371a8c04d8219042e360c67182a31c81026e33a801b0c6a2a7c32186450d461a840c8916313de067c19681a3065e1dcc34e896308460cfc03b85bb073e276c03184ed08fe1234244843f0afa0bf457640778c1a17cc1af923f002a4fa41c6847f033a067c20b915a80734b0c8e54001819640ec0649033109a01dc0008f87006a3a5401c809b1e2901de03b8fdb019640ec30180011f0e07dc06490331a42277a065c85f019601dc7ed80011f0e033408181dd1026051e3e8897082070324819839f206d0336064903307d60f7c1f688a481973c54065849b242a21d481240cb8196032481980771fb600047c38d6903e6325c812834107be0fb48178e9513b638ac0268419011611d400d8cb4819700047c380c9206640ac03b8fdb03e6217c1c989c48193032c0008f8700ee3f6c9f2902512e21f248a78893019207cc11e900304963014451902b0bfa40ba065c0011f0e01dc7ed93e5204a25c43e4914f019207cc423823d0436400c026824b180a40aa064c0cd206e032474a80771fb600047c3897117920fc43e590390f3e040c81d8d5b0195040e32f8abb0e9a1d8a066d3e52049032603b8fdb00023e1c0f98d6927ca211c812901112e210c41a087cb0f3e40dc6ad84b1072a12e424f903b207240ac78a90350d4612446f485ab050901de11080c92076033434c9033043e3a549f2902500023e1c03b90110206018426f87cb0f3e1a5c1008469028e099c8158619270e0e345e48bf90862187c59a4267872e4dbc13486e703ae25920a3c0c9207603340008f87028e087c03b869920664f94812901102061a5c13394a7158a0e5c5e48ba720550886064903b019a1a648198147043e3a549f2902500023e1c03b90110206137c3e4889304ce1a5c80188a3205e2e9c231902b243e0e5c959421f819a1a5c0008051048a222480e81eb223d03360a380011f0e032481d82010bd6087c812803d03661f3c4088221206603341d08e9513ee0d4c1f583df207240bc82d865f27062032110c0c9207600047c385eb0402087c81281b30f961e7c9df902b0f9e204403b83b10cce45cc5d38bd3205e08f474a87c3206d087e9f281472066033474a81d380a222220a3c0c9207600047c3807700a24dd481280c92076404402890370b861bcc1d189be820700047c380c9207608040d987cb0f3e0ec481b902b0de64dba064c211009a032443590368193040c64b902511aa03240e080011f0e10c45e485f3108e197c5fd41038002040c7c340c980023e1c64b80a1204a0e4481b80c9020707fc065c629202103260008f871ad2271425c88671e290286108809d80c22fc204dcd6910cd015e8fd88d4801701443fb4001848200041218e94800340746b3868b20760004a0981f1039a08247ed80cd0196032430190330016027404d8d3f204a08dc02883e72006092c3d280532056) (ReplayFast.packedGroup 6 0x3244959801b18ae07f421380b725722c721b8c68708c10ca6194877f0d9e1d6a1b4c0fb10290d86335896686a704341b4431b863629ca1a8d1290bc6077c140434380a22c5a1a0c0570d4d0b8627684eb0c2a0e2a107c1b117810616590844f164503c679183a11e5d034601f82e500f5032e24d8ce6814700fc10d807a80ff1a3c20e804d0d1e456c05f8197083a0e041c2860d0c320b842eb807f030a19d442487950196086c0e583c9046e0904121802f061e0fcc50981890146106c0b290a321062c5c1d09098819718341a885c70ba606143ca88490c2a186410981211a1634dc0658245047a039409640cb81a2032c19e8b171302264c3a590fe81a307c424d8dd104ca2c5c431891280ff1a3c20e807f0c1a2e44016407fa2be0b84347915b083a18643068381017e2e440ce818f0bae17442e3821b1a9a072c51a836111e24acc8e58039171e0a0a029d2d10c324c1201dc8c710890046019835310261ecc2cf801101e100a619f8f3d00523d6403f833f1e7a00ec77b803d0be2083c897805100a63d240148f5901a207ac79087cb0f3e3d5437991bb26de17fc79f83432701014e0148f5901a20cfc0f58f211e7a00ec77b803d0be2083c89787cb0f3e014c34c83410b710d5e2058dec867f17e40e340d180a2034419f93751e790cfe107803b1dee00a47ac8f55074610c2107c0291eb200ec1008ef681a34dd479e833f06e23cfc0f8806306ae486c068820e86e300a47ac803b1dee17ac1a2833f1e7e018c1ab80d11cf200fc90d807f06e1034600d83ed1e921a94068437180763bdc01e80291eb21a5c60187cb0f3e16fc2dc8eff041a3c841a0c6f31ea90cfe01d8ef71e7a00a47ac8697037300f42f5820118064a0c9df408b8116006c01f848508e9034665b83f107ce3d5c7a093cb0cbe03262058b9d07e9014e1d080291eb100ee0148f590076014c79e807f87463d52029c05300760e440148f5907420f2479e405380a607340644053807600a47ac804d1e7e0e6c1cb833e8077504c0f882091dfe08dc781824b048639e403f80291eb2180c021805107923cf4029803b1e7e06e4068855d15850cfe7a483731e79071e0288d0a819334fc7a4405999222a54134402980521a2c77b4029992e3cf419f8f49196e0d0402c83ed07d60f7c73c8f571e82197c9c682450a4e00a4064877c80b3071c1a08c971e7a0cfc7a4804d1e7e4c141c9805928aa10c2107c03f1cf1071e64b8f3d0be200f40e3833f1e9238ac79f839306e23d041ef83fb06a620248aa91571a8e234c77f8f0313963c84107823b02590dc619f8f49192e3cf47158f3f07260d041b881f31dfe183c02880570fed0dc621883ed275639e21a0cc971e7a084477f89710f92453c44981f1003632dc02b83711cf208f4781824b180a228c79f8f4107662a0c306865f06810dc61088c971e7a3bfc4b887cf0f5608640e3833f1e9225cc781823b05350cfe19f8c971e790d062f986550cf10cfe1a082190d460eec7aa833f1e7e276c1a1c7c108d10cfe1a082171dee084477f89710f9245543518395067d0d0635183bb009a3cfc13483951ea90cfe1dd846908c60fe46cc8eff11aa4fc41e7433785120002190c65317f21182181c65f0a42330c4658025092e1cf42e587490d4a343a176c4f102fd0a3e2f994cf0c922bdc450426580ae4dd4090821305be1382130cb29086a167211fc197031e05c211cd3dd04c9019e91b8d4500ce098208ac11507710856a2689230c9107d60c88866833f2884a64897e83230264181819104862c4a0c8c191038e0a3a0c8c9ef033e0c0c2dd8765032216cc0fa83371b6907d60c88765033e16cc8b183030b76071c18281b30f92224c11c816903ea1ddc0d18773066227141c883a320b6118c9c585db084a4bac516936c833f27bc04c8303042a08fc5898c8303e60c842dd81f5033e1dcc19f935d066e36d427689c507220e7c1ca82ec867f0c840fa819f0ee60cc419f84ed099610b210ac32103ea067c3b98331051e0cdc4f784ed042a0cfe5ab94a909f6472a10ad35f26ba08542fb433781be49d2147c30301322c4c618833700020a3c6e3433785521e62190c2450642090c1818099186223da190c3030b760cc40fa83210132090c58987650eda1d3c5ab89af0aaa15641a0432183e207d4390430582422972181c1f5066220c403c888883eb015c0fa812119060744121821a83eb015c121936703ea1d943b987051b1229c217ec08b13050bb64ed84691bf10b662f182b383be1de2146c35b09290a163ca920e84d70b9410b85c284cf06c499541dd977a2edc5848aef0ffe2ed20b3c1b1003601d4038811d02ce2f0209cc1b100361842042c1b100360cb409a80850b0e07741338305024a321c02f870104d60a1431e872f0c6e01d42518139124e00bc5dd834328ae1b2209cc31d02710a160d88135065a19ec01f8a8484d7006c32088e30d0e1a2421b80c684cf021410f4221911e0a841448f09093e3c3a10fc1b100360c7454291dd015a278a0eec31d0362021409a816f1e9a53b204ac095156a153454540958a821172042c12101e604d419681b1012a04fc2f08085063a44ca09fc01b0b2102560b6813f0129066e09a8db3061104fe07c80f3026a0cb40d8801b16ee06a403489271776258402c91b3260d02560b680fb01f2))))) (q (q (q (ReplayFast.packedGroup 6 0x8f432f82fd168202bc55d8f251e5e0e5c05b408b81163ba4121808101163ba40508f2f0bf601449ba8f23074e39dc48083ed0cbe343c79486970d3e1a9411b800f1e023be40fd824b05d63c9403180c885d74ad41b140a18102010c0289375074e085c121831107d220cc21b85cf12021a8c46693e0811701449ba8f2305d6022c73b890107da197c55d8f288117020402893751e46028411e8ef91e0207cc4b8824b0f92224c8a788a3180a3c9c79293ab0832022a175cf2f00a24dd47918f2b07462ab44fb42b187463caa148c243053509d613a835084db0894523423595261c320b2c1651a5642620d1c05108d106461b88468814f17ac2fa4081867e020404c8191048611e2040c081046e02041968331047601449dc80a7086d02060d18081190607ec1488cc1049608d4448914f180a3364053804c846b320c11a808103f609b2148c2350102320c0fd85bb12e21f2c3cf826d814e320c04086030b760cbc173854513dd08d613681a30102320c0fd861d03a2086c6978c4519920134125823484db068c0408c830c3a16ec0e8833105aa0f4410d804d00a202dc1cb83c10c56336211ac26d00b635e20d1d413014f0cc4053819980f202da053c90f010316ec1968331056202040538199034631c41f38e232746091c69e85fb1c4e320c125832d066253cc33a83f8834706640538099032230c465882911ac506660cc8331083d06660cc82eb01020ac42dd832d03461dcc198824707f64e8c2f9805100ae25542348463267208520ccc2eb014e30c43458b15186d029e1588dc105d60ac46e080810b760cb41988c4b07ce0fb46d48daf27461a8c20d824681030ac40cc84051a7a08d46388331065a4e8c7118dc10102029c1828cf9276a1f1c38d40a78332101411b8d3c81030ac40cc840506620cb469e93a31c4608d463880811b8216ec6418cb1014e1eac3e78971046e33e211ac099032208d2175c09903221a2c23c419987be105c175832d048606621efc41705620f7a20fc0570837085c418441785d6087415884790132091a175c21d0562064412382b105d60f7e3458dc085d7320c12593d3065a0cc42028d6305d62b02158c3df05621016198805719e10e3e0378073005d0ac620283df082e11e404c85bb07ce320c19783310be60fec1c780570d060ac4332939f1afd0fee02b81ea871f11e402885bb07da0fc43b983fb071e25543a686a3114211a499c942e87f717cc1fd8d5f276e355a1fdc5f30eee1d9419782cd004a308434a874d07f5101620283de882f1a2c1ef44058d16015c202819127a616ec19783310d06106c1f881eb082d106e1988cf0882f320c6458c42880b015c641832f06621a0c20b82b108360a5c2028cf2883707ac6cd4417a7a6357c202c32d14190fee02b8d0e87bf0f7c1208cf887f30cbc1988d9526e200e21efce7107be4f4c14b8d6287bf39c41208cf9055a32c21e8c47903222c4c1518c768783320c2dd8d5b13dd066618981991b7d0ee65dd841e840f081c8a1403b8076231c26084a9220d0ece4118a9502910e8625a8a150f5a12fc886439f80924dd433783430be60e7c11e80b7044e20d466992d108c6220a1cfc5f3016e14041cf85d30c1e233a1cfc66f0be60e9c3248bcd0ca90e6e4a9807a8717015c2e14385a7a6250a075c3a701d50d8e2f493be803300641b1435787620d5a1c1c6df0a710196032890686e71db43b4431187661a6a0f6c67308c903f60f685d30382171c07e81e685830b04615430d8382257a15cc3311ba909365e5873683fb015c55941ad8a7e152209ec5d71b41049e30689e88203070c66740b783fa4acc05b8b2106e619d459340b7964a4acc561899d016616643c38b170cea2c9c08080b7035a285a080c99d06e62c843d781fd12ca26741b98b21035e2c9456e8c271636049c0828b1d0dfe04044308af30d9e1cd4565878325662c5c2ac85a710f622bc4d9861d027a2c7c38b8d6c827b11f401392ff13d62fdc205813c824f07f45928add10c22bcc4b2899d06e62c840d786cf0f061624561832b016621f458b85590b4e21ec43b87f50f460adc15c812704e209344458711061a08ec188437399224acc00d80d3164a054e3bf92b3162e054c58f854d0e2e162c3ca8ac306563f04137842716321a046aa83c1107620fc43683290eb6146c56e86cd08d645ac58e415399224acc00d80d325661e54a7c8b250e6a4acc4ce8b170f2a2d1450b8565013e09dc58d80ef02a61eec4618acc84ef15a48ea41fd99224acc0efc01b01a7101449040b78e6a3244959801b133a2c8455380d3062602dc960875d225604d418782770d4a015c11b8a9f162e077c222821b0242227a069cc91164a2c84069899d035e20a42ac8b1681a7520c1c2827a816f0cbc39a8b252566324460c801b133a2c8456581af01a60dcc18992c1026a14540fe8427016e2c7437187e30672150c38885de81a7267459081af0e6a2b2c592877f01a62c6c13d8555123a21e44539433163e20a409b81b1065e0c4c960829d07064fec0148275045604fa069c1b1133a2b0c05981af164a1dfc39a8c91003603ec037807315ae2c5c22285590b4e034c43c8099114e48d494e8a850ae20c4c4434373933a2c840d78735164a32443ac8b1b06e6150c5d29483070b06c416f8b7e86e7267459081af164a) (ReplayFast.packedGroup 6 0x10402b8011239e133460385d3235e4a5413b91c501b502a600282e914c603f4373801b0ce619b436e85cf015226e48f78c3e815302cc344839b008619cc020879501fa2c5c311801103c61f7c357400594c602cc3ca868900362bd4112924b04b6044c0cb818f033a273c00280a881b702ec59540a981661a2457a822504b603f43738d1101520af413881e90bfe1d541208b1705ce188c83b80db1f22401c2f781ba815302cc07e86e71a221a244bd822504b610e415e81d10c2e2c5c2a9862315be0ad43f9929511562cb427e80a8800b078c002872b153d00160f1866b05920012089c25b0e622d643f182c9152103f659a80f118d902ce0598cf081df1e5413b40b381de07ec50c88571662267c059844b03e502ce130878d166e1d7c4cf80ef03f6286442b8b31158a02cc0a9801b0296263c4e38199035e03ec0d8850514822b7c16f811300e62b5c95881a901320b4c1078a85062614f42b880fc84c302044cf80ef03f6286442b8b31035e054c3c380fb131e052c0c38341084e098413a8675252a0ce459b8c4f165a1c442d486cd10f2229c4e3888d00520a7439d427583f628640778857131e014433a8b371662054c05b85050296061c1a08427133e06bc00d866d0ce61b745208ade84c3263c0a581870682109c4cf80ef03f6286442b8b31035e054c00d82610cda19d433986dd0aa22cdc56f8c4f148109864c7814b030e006c33a8b370682109c4cf80ef03f6286442b8b31035e054c028866d0ce602dc23084e50a0a2cb491b86cd1a6e319444641fb958a0cac0778153131e052c0c381fb04ea0d9402b826116621e5413b860526660d045978b3716525284213858b0efe1c5c3408df7107e0ca43ad90db15bd098613a836503f602dc4cf8ac501de054c00d87870a0a4ca42258877107237dc59482610dfe0e0454f426182a61e1c0fd80b70a0a267c994887b10ba09d41b2898f165a48dc13092511a6e2b7a13ac0ef003609d41308b2d0dfe1b7c54f4261931e052c0c3875f0682109c0fd80b7133e054c00d84d909fa015c33686750ce61b7459b826126664e84598427580ae02040a9898f0296061c33a8b370efe07ec05b8ac5065603bc13a8b310f2a09dc94a933306820ce43918b2d1652109c38886cd0d0249ac2884275933e112c9d041fb80f2263a077c67501de0484040898f0296061c13a8b310f2a19cc3368981165607ec0a9801b20e6319436e924f0b2e0b6213ac1f30296260459b8b2b03f6054c00d898f0aaa19b4339899f035e112c520882915be2c0416f86dd249e2344089827483f7054c28181f380a202da0a9c14b166903be0a58981166e2cac01480ef143206c459a81f30a06318c2db815283e7267c0a58b351656260401480ef143206c459b898f03e62cc40d7935b10f622bc3608adf02160b7c09241f38102052c59a8b2b130200a40778a190036263c0c38795285a19b4339923f017607cc36b82d505b231920f9c0bb20e653e410986f91095052e678801b01a6263a07ec27925b903c6339866d0f22015c00d8b9a81d3102c1c340dba0c207fc7dd40d58102070455280c90671023e0d480fc80b3020402283b71a7e4c3421b867b0b920f6c1ee852e8067006c65140118022036c019836d194100ce06d92d9006604843578081006607c406d81210022016496c8f6d0bf201144d5814b01aa048c026801b06b60aac1ec86bb230e05e4074828d282a0d9c3f582bf099248cc02f808f1776031a06ac1f3135612ec0f8804d01e23f1c06a86ab09b60cec428881708a217120a5c2ad1ee101660f88f3b039e50d2008c0db024200cc1a28011098612dc25c8028802307c406d812100660044a0994348023004401f803303e2013412180511eda03c41ca80588023020406d8345029607c408e812300660134a0d8f6d01e211dc1ca801105ba014421b81fb1fee2c5c247865f1aee4f820fdc3ed1a4e26c20a5c5e51c4e1052078cca71f6500ce01980dba836243202cc5cf00b100ce04081f103f600cc100941b1cf6246c01f804d040603c406d80510b9e08f400d802f0aba01c405b40f1a8363db206dc39d07463d947ef92d91fd500cea0d81fb0402080c7af81211dc600cc7b9820103f607c41018f5f02423b8c0268f650c023db41ce84bb0dd2036c65083550d2e07aa06dc1f11eda1ba410081fb04063d7c0908ee30976179c0268f650c020e749f28f690d32189444b88690a1e46dc28582990b363dac26c8f5d18ea0b72064cad305cd00461f8814b002102be040875f0ece1dbc1878d7c814312f4014408b8116028479480c9072202bc79785f30d4618b423192d119e102be06480a11e524f941588f2281430cfc02880c9015e0282064c05101162c5a057c05701e10286791808b01b631b458b80f10726084479292d11c55022e02893751e4602bc0458f2d07e20f941f58e771e4e3ca49c6847509d211a2045c08b00a24dd401485a51e2e032405082a31dd1032602893750116169478b8029015e0e9c79788eb0dd6032479480f10d322e8a064c05126ea022c2d282eb01920a4448042eb81020e9c0289375011616944758f2f054a19bc33b87490e8a02bc791851d154a05fc2cb8d3b0dca3c9430b83970b690326465840d0ad61182057c675011701449ba8f2301163cb41f883e507d639dc7938f29007e)) (q (ReplayFast.packedGroup 6 0x88202ac3df0ada0dbc137805500e60ed4418405584de06c41ef8163033215b42bb836f0556016402a923b04ae1d849ee842300ce196a02ac3df02c6006c916826f0b560154042856d06de0cec11a4221908622b4110828911ba3c4202ac3df0362058c0cc8125020e006c01780ab07be16ac0d88163033204940ca836f0ada48b400d929d079e102c19d805505fe2a721e7c05907be058c0cc856d0aee0dbc0d882ab017609bc092810b1b260fac1e78d0907eb376405b43eb87be058c0cc81b1024a065494e801b07d608ec54e43eb84de01641ef8163033215b42bb836f03620aac05d8125021616ac46593dd16e223d497541638036005400f810902c620521efc1b10b6616c43b083df07d20fac031810900be109409b836287d706c42d883df07d2006c0cc8125036e041c2a54199803603e408c819887d306c400d819d00ba02fc21743df94d6012208dc01b00e601bc0cc4059836248fc02283df0aee4c2c413811b0b621d8408e83e507d201bc061805908490fa60d8923f0aee0f7c2698045261616c408d811d07ca4d2442b93370792006c0cc840f018a2384478884a87cb006c209806303310f7e07d8f9687bb278c0d343b788c64b449754235878e08d42e1889508490dbe2b68577003606c408687c101e603e4158805d17760b8442985d30db6500a08dc01b036215dc985882701f61ef408d8761024a00fc084836f09ae0edc2d8848117b90f6650c857716610f4660c834086a70434275882d084900ee1a9803b118a00a21e1caa5059906fe54c81bf00520a5400041bf852e06fa1a9c03b108a00a42538f4a810302041a943c181022462181c08106050bb604082ec827f020409f41678102059a097c081025d0a3e040828e873b0204474408d810202321ccc08107e90e1e040873886f3020432a4371810213d21b6c081099d0d9e040845685e702041794365810222721b1c0810acd0d86040852882c702040b1435b810232a21aac0811af90d0e040894c834302040d0433b810229da19cc0810b250b0604082c0866302044b5417f810205fa02ac08100a90cbe0408bfe865b02045e8432b81021b82194c0810d510c16040880e85f702044954069810201a2035c08100d50bae040877485d302043b842dd81021daa16cc0810ea10b26040873c857f020428e42b181021462155c08109250a660408516851b0204381427981021b5a13ac0810cf50986040864a84a3020442a41fb810217820f9c0810bb907a6040859080bf020402f41df81020ce20d3c081034d062697f847d14f1028625f80a082cb0a8c01441538082175205cc0511142118c04982688167005c01280da800b02e40598153000a459c060919502961a240b2801b14ae040a002c20d0009052e00b814a82cb03dc0a9c049017103de0598005017203dc112820d232903de02881e90f1a0c940a981df15da02cc00280b903d207cc07b8865021a001405981e9227a1e543c6875d0ebe02e43448073041a036c968836119a6093c0c4896302c903de3ae875f0d12083496883610c3603da0f9c219000907a6040800501661a2405c81530cea076c192876b041a465411b86be83b719b43398689003608949259195032e076c2f183a90d6a2f9a0efc1df0009071603c846282a7001416f80b9800a01cc03780b30036054c35980b90d121ac406d4153817219d404080b3003600140e280b900ae0674039818f1ac2054c10d81db124e094454f8671048d071600280b302a602e402b93652442089411d8406837702040468bfe833302040d888fc82a702e400280b3041208dc8ca414b804a151a05cc14b000a02cc03c8073162e118c05c8025044e37342ae8691042203de9ba8092817302040a5800500f2118c58b80b301ee01bc00d86b3023e04640398a4f13b22ffc0e2923f05c2065c432834d0d16084466980b917323c2c0a940b9888614d449b80b9073241920a5c08101ee0014059801b243e0314968822703b201cc08f8bfe81ef0014059801b029606d403c806f01ee118c90f80c5044e02040398bfe81fb06d451a40f7800a052c03c80b30f82219458b81b501fa006c785815301ee3f020a9c0b3260a2604596837921ba2ca20a5c15308d2052a0a9c0790009052e07e8b37000a02cc58b844302a6267c5998b2b05f62cc48d484ff029621ec65984af115e2bd456f86c1044a2cd421c82ee82a72ccc4cf8443162e00140598153166103f600280b301fa1814599899f166252fc03c8b1708d2054e0a587bd0dfe063c53d81cd11d9052e0598b2d10ca2f5c9828b2881fb00140598079162e2ccc07e846302a606640838ab702950666039806f003600bc113855d041223b20a5c081000a01cc037801b004a052c5ff4153889a10cc4e0414b8166001403c923f01fa1b142318b17036a10ac1a681138d1623b207ec00500f201cc03780b30036487c34992d1044e08a4573820913c603f40da8469088623b207ec081018a1a4c00d81a7078625d41da8dd922b61f046f440db8c422c3a002cc6d14c6267c0028b3101fa036c56f867f0685036e05980fd000a2cc4373804d193e2cb436680db19a201d458b862318fa1bf206dc0510b9d02a60858012800b014407e86e7016600149998d4325a100163398d0b016619b43398675015200141748a630f2a1a2402685cf0736) (ReplayFast.packedGroup 6 0x311c62880a718e6080c375811518aa070c028816c8387197c3308c591882020c41787e50fa2228c0d9824b187230f4104804c82db029c00180d3188e31cc0e1816d0dd6060c2c481dd054630e412086790eba1d24438878f16cd070e2fd82a31871060e0e181c1030631041258c3c83bb05b40018c5118e6034c62380a70dd61c1c6398c470406045462a867908c6472c5b5841125f60764238839882db000c6288c7301a6311c05386eb0ce619b402886a500361c1c0b6858f0b122e1422d8b9e822b0e5c52a860881a700c400180a703da07ac002866d01a6045434f86a30d4a07746288c731c4e30e40b689f683bb006c34b81dd1bd6179c7138cd5006a080460187c90f96213c3cf84731bba09e42f185ff03ed077600283f11cd207744fb8e2719e907761d18e58822b24d449f83f11289034e0f580510cda00140188003014e034c49a894507ce00dc49881150a4224bc40d81dd00ae25020eec3a3125104562c5858927ba0f5490f868706821e5460089ed172e09940a340d383d6014433685a503da00c400180a70b1616342c486a30d4a045462881dd0d46000c63986a50d3e006c053858f01a64ccc60f8569079a319a069c00318e6006c2c6858908c2034c5c9816d8746319a069c17f05da149c394852301a5045601881ed03d619b434f86a30d4a045400285a5013e029c2c5858d0b1205b40eec1dd181e4e7456841dd8036029c2c7858b2666307c5f786c317d905b62c7816d266615a42b68a3882db16245a580a70b1a16242b88a5314921b0c9ce89f2822b006c2c7858d0b1204540b689dd13ca274c23e817f05da149c39480d38c32034a0b6d3330ad2273208ac58f0b1616244f6933313a100c600180a702da2514628803103ba07ac351801b1bd607e4120823b19aa34cc01a88070f92455c0418dd3055a0a5c64a81151a9507e6053800302da07740f68da30552389c66a41f78b82189a0eec0a7000605b40c0cd7503020a7c6d1418184820a8c66a40318006029c0b6803082df17bc0ff85f482db2f6425b8c67095612dc494849b000a0f9c70c83031c8d058e1cb85ed0fa6182208ac6a50d3e07b432f80dd070a0b041e1840b1739000e1228243022a08f4001858d03a607ac19981d303d601442348463243e0574a54415f8f26053a0aec1f50f8104560af805102ba118435286a30d3e16342c486730cda058c5aa801b02fe0bb4394861917ba1c2c0568115091614b44ea41638b1616245ae415d82be163c2c5845b167a19d43368673048a090c0af845b00a20014352823d0132163c0c087570b1a4feca7c815d14762c349928be882bb4e2c352869f003605fc2a8872902ba186494a415d8d4605720afc0a70486091449c82a90ff1051e5368263159d03a62308b9d0b560caa053c15f125a01440a381491ce6029c71493e51be203a4680803d047a350404193cf105d057e63c892d014e38a49f28df107ce00120aec055036a1c2c146811d0145052630686a3017221cca17821912224ce2053c0e91a02051c49693e51be201445d385fd05fa34a47398c7903ee029c3e78e6510220e8c0ae8cba81d3051c031892d092201442c785fb008605241888e2700f638a47398d9d0412197c074938708160d5c69488c91a820c841258ad90de639920a3c0511c1a051c68085fb1c4e3674007858f0b1a34a40fc8b5f046e35020a4c92d27ca37c400283e72981051e706892d27ca37c42c7858d029239cc2f986a30c5a34a402d860706ea051c40f41499c1a24b49f28df1072e182440c91551056202465d815f1c5205240418c79047a35020afc92d27ca37c4732815d893624b4258849f1caa0c0c73641498be21152069d31d06d9031e38c950681730eec23440af871a1064128408984fa2cec13f4067971a4b0425640598036249c11383dc80ab014402a812107be15b42bb8059245a06c403385cf01122a140578015008607ac42d87950d3e0b2414c8c5b01760cec3778b1a815f019ca0983df0362019c13a815f00f60174030808900aa048402c81eb22ce1022044c03f02ba09d2033c05500b2019c13781ea80cf0f7c2bb922d00aa047408d82df041a01bc09082d50ada0164033831d015e031c01281eb10b61e5434f82c901760b8404481dc815f02bc8ca81ea815f0954081406780aa0474037801b00e62b5c1068121036205bc16c823d232a012202ac3df0ada15dc02c922d0362006c1b78055032e067402e83e9024a004c4b080f902d605b452b941700f60e7403380b901a6289c05b814916020d1c05792e1050d02be03d82470036003c67e80af0595052603d930703361d9c67e824681a72c6c9ff922d01a6118c91d912d0949034e00d824700ae19b4339800f1a121a346c940b9a7fe001475484a1095a02e402b80d9171902e62318d1f114250bc56d8b1a80cf006c069826680ab01540d883df02c60664092856d0aee0dbc155805900ce087c002865b011314f442d842701762b22033c3df02c6019c0d88199024a041c00d802f00aa02e40448c892442489205cc05507be15b44e781b102c6066409281070036019c01782271539019e1ef80550362058c0cc8125032a01649168073007e4a740338149198a216c32880b88293118c11d922080cf0f7c0b18199036204942b6804300e60dbc0858577055601640a4821f05e6))) (q (q (ReplayFast.packedGroup 6 0xf401a8eb2838f1b543188684834736947d340c38f2611a203fc0c3083201fc1c6416d8d121a1c9f3415d806202da048c091079105261728cb882070b942e7405d80c60172045c3a70b9a00fc40a407d811601f444d83a30755028e00e8bf4812301e40e7405b8cee016c0f380790122026c10d874d0e92028c3ef911c8147079c04d9365030d026e2f9820c81231d243a28bcd0cb1016e0f385fb0e9a0e9c3a4805b0cde097202dc10b0ede33f2003c05100b61d3433a800708d2118c31780a307e9001e3a6805100b6001c1d388eb0cea2c945cc84430505001e02b809b0122026c3a4874503e61d341d38647000d026e3a68057073e016e3a487450722016c04d85f302d9026e1c886770206342c04d41038722002c05193e51a09028e3a2874d0e920bac3d380a30db64e02051c675057e1044231409b8016385c60d83a520a5016e2e187490e8a17cc0f9874d074e2f341b2404f8ebe1d9c3b793070531011614f829d005100c60288031008a1a24027404580620484028804d0736096c0818045043a089411d81eb0b4a015c00882f71c920362018c05101360144419870d0d120144134883300221dbc02692d116d629bc53288052841002e00281c9038e002c7c6904f04aa3a7c48183e707da417483181f920ae016c34b8057037241c2005c05b00ae0144121823726ea003c74f9195209e001405b890307ce3424005803120b9016e0e481a304ae0e44685904f0016118c002805b1a12018c205905d07ce3a7c12180a302ba48da02dc1a30392095c1c88d0b209e00141a58349068e002c231862d02923f8482b805b0c0e4b441db88a91062085c7c687a1185e08f49a285751205002e831800b1835095e00281c904ae071c8274257834607241a2805104aa3a7c48183ed07ce418c82e84630b5a16ac687840d081e21042ba8339144e2c6a12ac243048a07d47c68c9d2081068e0d1906304970144221400b8016325c827400b80ae002c831824b03e23f8410b8f8d12e21f248a7825500a2095c82b860d13b6110c02b815f285d095e1c980b684ab3f8412492d1180a38ac82b424b809a014441893050ca23c2c88c400b8422183c00540378ad200da11ac5d10b920832110c10d24f905b60f9820c81d3104c0744095812a2a240b68aae843f0a8c19b400795e219dc4e48365000d083602b864884134c144de4127883a456c0938bdb177505be020816e8387015c0e1409b8736026c12f41c38b8608243448791003619cc36c82e5038508263c8801b0ba2171c5cd420380361e443398b9a83f30ec401841f78296334a0f3c01b0b8e174415941dda87a0b3a0e2c9970009070e3c882bd0cc22e6a0ddc05508c106ce0cb83bc831707147854189831616f20a3c1471351060e37780b683030d3c0f3416f81ba29f20b6c559155505ae230843700aa1c2a0b2c3690e15017602e842482c722cc55e414d823e06ea08ac2730001036e4b2922908961ff2023c2a102c9000e00187be80670b4c08d402d800a0c8c0238675006600b41ac801b245a19bc028867719ee110c05b8469239612cc1998347048613dc9754033836200cc08a832300e61cb495780da806715cc08a81b100e600cc0b5815b01e604fc06d892700b21a4c4e780968067045401680730e9a00ca016c675005a0b9408ac3230cea0d649168115029a1694028941d08860cca0a6c675245a068a08ac3230cea48b40288677088611a48c0889e81431eb425a83a101423d4203bc0770e9610f422089dc81d30b841c440d38156020a053cb4717a5020e00d83b1007e278c385805507ca118201bc6330ebe1d740c440318816018c0744003867e000c05380d3127a0a8c14f893904821fe2001c0d3014e05b40a6816f000a0f9c0018d81053e36aa001c003029a05b4053803102de00dc04180d30b1a162432f8163022a370c3758db90746141c5a985ec82c7365c0b18d7b08160f546c585210746206c6c34115853e029a001c14d02da029c0b7800507ce0fc41d3808301a6000c7348d911c3e080c375865f022a38149c3840b048e17ec0c08cf7075e19e20c0c58f168505be120814d0106034c018816f1996365c4fb83a31b1505be0a6816d000a0f9c1f88241010600c405381811cd2389467d865f03fe05bc4e287c9109e11cc727852107aa102c72f83951c1106060a6816d000a0f9c1f882410106034c01880a70b1e162410186eb022a0a8c66f8cf519b6197c20583d50b862f7c2b48bf2829b034c0c080a68107014435185f302da034c05380830306533c324860d0c1e182c0028679051e4bec0238331016e05341f88e59072a38120a6cd751bc237946d186ed029a288a0c1c0830d4617cc06986790f161c2400d8ad281070144351816d01a6029c32f8661179e060c6ba8dd31a66020c41787e50fa2228c0b7824b19aa082c68941838d4601445e780050cbe05b406980a707ce360410b82a319bd05b60018c5102da1a8c02881830cbe19845e78c59188207c4041882f0fa206cc10b8c388307000c0b680510d4617cc0c180d303861834a178bcd06f219e20e1c003006205b402886a30be6060c62880d318aa070c20085f30b1e1634328864903e217fc3078c3d00b62d7c1ba8c41103e08dc3e881b31871070e2f98c550b1616342c48c67072a2e5c5c58b930aa24c3a0b6c00301a6) (ReplayFast.packedGroup 6 0x15345054037807600f42b28a89006e2a1a01eca01006e280a01dcaaf006e2aa200cc5cb0bb2174c7da830c801b00b402a804714da00ec5b3802b16d2003401e82df04262b944308afd063a04b2006c05516d2011c536801b001a00fc055802b04e2006416f8814803301540238a6d0036003401f80ab13c6046c05889a900f22c84598844100de152c01d8b6701322b943fe86cf00d226cc8a3861f09fa07cc5b28b5502ca0864088801901062fda034c8b511561ec43f980cf02fa0ada023c051008e07c402a81470d120034056839a808f0154023403b80aa03c45b2803b175a29b201dc03b00560b9402fc1b100bd011e5d68b64807703c402a8313008e2d740428afd16ca00ec3fd88bb06462da45c48b3080bf47740454047826e00f4028800d0362017c068403d801a00ac0d8801b024a041c084854a80774014971827123f62b92006c05500d201540388b4b0d8e00f402a808500e22d2c006802b036200a401d8047051600042c3918701120904456403b805601540428afd007601c45a5807515ca09cc00081790112210a03ac02b08d900f602a803b001a00ac0d88b67063a00f457e403b80aa01c45a5800d062600ac0d8802d16d21b1c03e817107a604d45ae81ad018e2bf403a82e316ce0be44618825287211ac01d407d80aa00b45b4800d00fa0b9416f8b6715ca2184076407d80aa01c45a5802d16d21b1c0158029001a14f416a831314da2cc403e82e316ce023c000829501e6074418e8afd0e320be446087db040a188c0288b2081e72d9c16a83131786305c8f986cb0789023e006831d00fa00b402a82e316ce382c006853d00e22d2c5b486c705aa0c4c57e91870e320be446088af18b647cc3c2407d80aa01c45a5802d16d21b1c0158ae505ce021457e8273000205e404480ba80eb2b94a3b811480e300b402a87cd16ba023c16a800d06262da40388b2100ea2b9417182df14da0c7403e8afc80eb0154006808f16d21f345ae831300ea03b618e8afc80eb0b54015805510c21ffc9718b6716aa20040868cbd25de209423581491ff650e2038c05516d21f345ae808f05aa003401581b100360c7457e807116ce161c1728ae514da1ffc5aa8cbd0c2601d40b38f7b0fcd01c602a800d063a2bf438c802b00e2023c189801b00ea059c107853d0ae22cc48de8b5d118622ec41287fb2872242c802846b167e09c4286407d82e601f2047c02b036e015401581b10f7a00342bd831d15fa023c09285c3020e325c02b83c71925023e02a8b69005606c45b3803d90c248ac572400d805a01540068b4b005606c49038317067e2ab2006c055036200ac90381770af60c5c0a283d9253a04dc5ae8afd026614f41698bb31352173409c82d502362c84536844100fa161c01e800d052501f65b4871f16ce2b4470591bd0c46230446188af104a1bdc37a94390d962d5423591b0801b00ac1698bb302360cfc2e681b10b0e003400880d9040e01f2034c02d16d101660128512809f04dc110403d8b2a0bca015c051036203e4076815b00b200ac01e8689073500ae0d880f901e603b4027802b024201a40cb8927117e04f4194405981da03cc07c86fb01f200ac0768059011e094c1cd408f805601a61be8161048e03b40d8815900d2023a02cc02b06fa056c0b080ed01f606c401e824702b206a469a403d847605d2015c0ed01f206c4028802b02b209d2015c03d01da03cc07c802b0aba20c2015c03d00a203e4079802b02c2013c07680f9036209d421b8157277100f60ad80f301f603e402a81b1032a01641138157026e014454a92d107ae0d74233803c832b08ec0ad81b102eb08f4330817482b703b407c81b102b6014413a416181da507209fd13b0015013e090813501da03cc0d8941d027e0c74079824703360584027413f845604fa0b4d2e511a103b60908169172203b2027c0f323d2013c46840ed81f600b40b480f301f2015400d807900de04640cc870f177603b40ca801b1776312400d8bbb1f2e11841a6419580f201bc00d81190e1e02da076c11901da0654170846b016e07a400581f384f626120f4d2291b261ff427f8c81265221ec42c8b6f0d8e1554262419580124ffc00589652452364c3fe8c81035e0fbc363855521c6443c1cb84c682d301e400d80f302d201bc2a54169832a03cc0d8813f03d205a40d8819d011a085c12341e9832a07ea0b4c02d032a03ec07c805701e601540d8801b062605a42f9823b03d20f2c0d341e98036249c5dd9119135e4bac05b8b570d8e1e0c2aa84ff0e8216820cac197032a046a015c6890f7100361dd800c803300ac00c41e785be079a0e0c1c106a104be0978a50839f111417a40938722024a0e4c67706c906fe14183188347158c19a4151869a02da071c1f5048a0a42011c0231d7d033606685650ac22d42066ca250abe286a061cd0f07c1021e12f82c3034d003602b80c300ae00342e78c97019a021c09081a31045021e00d81bf019a06d421b85cf02a22f340a78659010e065c0f48bf4810f015c00681b501c652d40da82b10b9e0034140868b192e021a066c1bf04ee015c5e7843707b606d4995801b019a2f3438480a317f903362e78057001a06fc64b8121019a1ab20dfc05708d1068e06580bb01420bbc0a7849702460c12043c087037e011c41e82d6807b0f8400240358346)) (q (ReplayFast.packedGroup 6 0x1e544b18021000a1d8402b80170cda1a5c1a68035016e0924a45813b02f6244a010c01700920194028802d00ba015c34b824303a609141a680c3010602da00fd23b00cd005e028801500ca017400b823d04764ffc090879d0065005e00a804900ca014402e80570872015416f802b26ea1184109811d27fe2fdc2768487016d0056032802b002e019400f801501a6007c00b80150826019402e8bb30235005e028824500d50056032801b002a00840c691dd13c50056024866d00ca1a1c05e8015002e02b41f94021809219b40328687017a4a740f6805100920d7c336801b003e1a9412680650d0e02f402b9333048603c401e801b06862eec3cb80090589007e024805700a2007c0e9823d243e05440328051003e02b4122804900ba015c5fb9333005a006c0318ad7007a014c08e838300422a7a035c049067e0174032801f0d4a08ec120802b243e0c7416f81b100e6047403a83e50305008623f8b5b09d9007e024805d00ae212499980650042007c1c0805380fe047408d402180ca012401081b10d0e015c1b887cd247e054200fc04900362a7c032802b0cda07b400f802d00ba0e3446d810d023608fc284857d09124f5a010c05300d64c1200fc021003e006c1c7805c80cb0484032406788c20f42032c06700ca012433a805100ba099407b807780ae02dca578285133a285c5928b21164e11149d04067867e017403280490d4a19d434f821305be0c9c03381db064a04b2033c06500921a9434f805d04260b7c193805100ae237c05b4065809219d4028923f00ca1a9434f8077010e161403380bb036a4f3404082790195021e028923f0141019e02e806500ee021c16f80490cea1a7c3528051247e19b40f6801b00ae16142c180bb2666149429180f704f20c0c0ef817f0782111c06593e703b60c9450980d900cd021e078804880ef01243368057040601444d18b1b009219d400280cd00ca109c0248675000a01745a78a1b013e0b545a882df159a2b8446088c30d9e22bc41b914713660e8c1fb406580a2012491f867500ba084c42d85850076028403b83fe80bb0124043801b03da019402b80b10d3e01743ca866d015e1d9c999867500a206d402a8301064a10dc1d483870386078c1734087803607b4032805701621a7c02e87950cda02bc999823b0cea01448ca8055060210dc2d183c080cb015c043805d0f2a07b433680b10d3e116c06380d500a20174a09809d086e173c08e8123048e475403281a7060e1122043c0b10cea014402e845b018e004418d816b00ba116c33680512826039c9ba80110d3e19d412380870406001455184ac810f014408e812126ea19b433a81ed00ba1e5400d80ef065a021c54f82e7038e24443a140c780aa0172043c6dd06ce2faa02ec049019201440f6866d019e064423086a50242017400880d50ece4dd4a0985cf0246027407880c705ce237c05b804d018a06cc043405d824207b471380f101a2033c35281ed003619b4028819105ce2a9436e846126ea10dc2e78ba900ba2fc406380e31296139494a40e38e26212a068c05126ea048405084d714cd033e05880c980ae0122058c05126ea0dec530805126ea10dc05886731c4e19b400d8011013a018406493e1000a244c100813a81930dec1fe8181176202dc982921f10ca04042448dca816319cc336805117ee23fc9ba885b06f603240088c15001e0184058813100f6258c0208bf50845032642d937514ea02dc0ae804d0d124c14a2f809d252a1d4c19e40c78eba0dcc51b82988187426c83e8f9903724222057caa50192077a035c1b122be197c89b806b015d02f60cb9280817345ec13080ff01be03a2058cb95228648dc3cd916a8157015c045405f8056017a04cc179230e346464d408b80a2022c10c80990be62f34a264099813201440458219042e17cc00d80ab0cde1e3c1bc81a51572182c04a83310b6616bc11c818f042a118a055c0ab0132014404582190be61f1445083c71a1e08d40da93391222057c00d922f1de2118c212819717ea028c21040ab80aa0266045821901c6022c04c863f0432084400d80ab116633b43e240ab8036022c10c80990c8e18fc05580b10172001464b8b57016e02f443f9345067a13fc27c92eb295201cc0378a9d03fa049c3bd40bd8c7218fc3238219042e006c3c5874d039201cc0a78247054e24141dc8231041102c632f8ced1a1d02ae04580990c7e02e410c80050036325c06183e10f16197c0d240998172022c1088005192e02541f0805103ee472c5ab80b70a0a0dda04ac051051d022e0288c9703d6022a047c02b08a5022e3288bcf0c9a1f1203ac07505b902265e6924b01822fd405e8a4e81070c4c960927703b501f601585d480eb09f40b682f280e34af4113816280d3010408c814c809f170c5384047861e335c1f1403f8c16026a003c0070e9d00ee2ab8c61034500de01b802d007500f60159284807729cc2ac8a6d00aa00de4fc80370aca29ca01bc03b006e29b201dc53d23ad00de4fe8aeb0ab6166429e897d088a00ec538867500a227ec01b851f0ca253d201dc03b09a2134c2fc80510fb900ee241801b0e4a0ba43b786d5039100de01b801b0dce141438a86ff007628142999265156a1b7c578403b806e1b9c38a853d009e00b404a40378a7a52d4302805514e213f401b80050a9e) (q (ReplayFast.packedGroup 6 0x116c351801b002a0d4c1f4882d01461c2c9ba89370b86001400481bc800f0004009845908b61a94343800d003600541df865f000e00641c5867326ea005c002801f160a01bc91487fd16de00d46408559039e0d1c6c98d0d014a13541968578803300040098015000e1164351800d00e64dcc00c40078002004c22c86a3001a00549ba8007003334240014007802a0004009800703120e2c20780190362357200cc0070cbe004c352800d0036000422c86870ce62c1400a838b26ea116c3518017000a00643a9803701ae281a00cc01103fe003c3f640178002004c22c8002800f197c00986a5001a006c00084590d0e19cc582843707b600541c59375081e116c35181fb006a00ac4f0814100c200445388753000e39247058005140e019a003c037000900060068015067e004c3518001002e342400b8051001e03c400a86730cda010c00c86a30022090c11b824108c20cfc33a800d00360154010806f000e0162010c33f001a261c6888a11013e008a00cc01b0ef10006028800300261a8c19f800d002a342400986a3067e00343f680130d460064339866d0d3e1a9400a821b00c20a8c1508289005200041aa816f01ba070200fc01503ce097200cc01500a2004c23086a3067e00340b58055002e34243f6802303fe3634002401780a2000a009c33f00a20034001805706990036006805700361a5c00a86750ce60144336838b009a07c4009884917ee005c10d877910b6017c11b80910486018c00c838d0ba6378c07280210326036c89a401980be216c00d87790d2e04346e5824f007602641858a132132036c0c9401780ae01340098bf70cda0144339801b002a1864036923729422a7c3438073002e372c24681ee802f49b408b815522d5004e352869f0cda0144339801b002618640369237153e0e6435b8dca80271a9434f866d00a219cc00d806307321d9c00985d30d6e2452009c015009a015c10d82370036090c0398051002e2a74336869f0ce61a94031839908721de433a835f001a017c1c58a9f0032004c08f8a4f0171006600d8a9d00c6009450e82cd012e0c240c7841301d22fd439993ff08fa0d6a00bc40b03f20122009c01517ea090c11b805f00a2260c19781b508c2194c0098aad054a0c9c6c980648027284c6958a1f27f616040de400d80ae00340588079001a015c1208019246e004c5fb91b0801b015c006804d002a199c00b400d809a015c1d88019001e004c8b5800c8033005402b80178482086a009c4e700ae186400a8673001a19b40ee400d802a086c11d8bd2800f235c0234003802a000c05b80750036001c8b39195033a030410e8225001a005c008801305ed005e02b8002801b19d40014007800601d400685cf000d003600180b70d1201d402b86750386006c3ca933300aa19b4339800529422c1400684f3181a002c4ce8b271632285c58e8add28da0414077812b163d00360f188f8800f02dc001807500ae02c421386890cea070c00d8a61164a2c9c590800715ba33440f0804101522fd450b924b0f6e2bca003c2af05b6450c0059483131600640f28a9e8007267400681851642000c0388965002a2c9456e80b7001609eca4186ff000e2bcc13f806b04e62c9c806802d08ce285c1d6812900ed001e0018b25001a2c8400a807112ca002ca41810d04f626740c28269016e006c1128007087201bc013801318f50036001807112ca00545928269016e006c02a81b5142e003495b800b003e51b400b87c0803f006c07e913d21c9003602a896515ba2bcc1d6806b04e604a459380770079000e13482e5003e2bcc4ce8003005a01540068b27030a06bc38c800526aa4912001c269172209a431f807f0416007c5798a17025226740d581d100e22b7427980b704e6000c11482b9064a101a001c439243e0bbc58c8b1d016a1b4408280030575007e00a80b704d24adc58c801f00fe076400d808500e6022450b88d71636309459386c70446062c590407f84d20b94134807f04d6086a03fc0b704d218fc968899d164601fc020826d15e600ac50b83ad025202045908789038902060c5826880ff09a417280b71166006c1348969029601fc5798225249a0e3a03fc07f142e02dc459801b04d218fc31c92d1163201c456e899d164602045938bcd05f5020609481ab0cfa02d43c08719195e075459087c1163901fe05b92d11632007c02a84670225001e00a800680e309a405b801b00fe01c40459364800f25ec393831f0ec2001a03fc2df04d1000e3fa800280ef4b4490f81d1043a0bc415a4071839607340eb807080eb02dc00a856f00ae19d4a008075000a02dc0ed92770d4a0c7403b4075964e2bcc035cadd10c22c92033ca17133a043c59040658012002a01dc4e3007500862e18021037d0176509826d100501661928a1301b1014e55f874715fd012623184610d4a4752017c02f011a157201ec463173100d608f80410242006c1ce840f065d00ce04581210082047c08c85cf00f601840158453006a170c18f803302d204fa019cd1700f6018490d831f0066009c0088752806b047c2e7802b08a6345c0909413088611a419940338b9e09d421b814280431cfc6df401f964610ec4ce4017821a01cc047805901be02e44d391b0802b0174172801500ca01440dd805d042601449ba80150092014402e8065003e) (ReplayFast.packedGroup 5 0x156014400480150002447419f80070476000c00e80190009001e000801500a2002419f911d047610e400180058fda087c6844001800a003414086b50b9617642e98179002a001c02893390136000400f8011227629c4005800309fa004c5344001800e0144002800d0502174c35a85cb04fa00040da91cf29aa006c039822f1b9a487c3b0803d0041003606e80e1002a4764003400580a2001c0da800d058e001c00a802300024dd40308125004a07d406e80411a2e22841e3812f032e005c00784630009003600a80271332042c9ba8001000e458c2318015005216cc68c82d10056209c2b48ce506c6003435c402b802a009602a80248053001c00a878f004e16cc68b805b021604942e7808e804f06d4003402582a60492011c0150806000400a809b007e08d430782d1031a1f1404a928e804300042d9836122c50066053801e800f001c00a80ab0b85001e0288001000e19440008469004e000a003c02300a2000400a80190b8e17cc2fc85fb003e535c234806100060d340498bd3018a08ec003829a8033014400a8021004601440008469000602ac039835f069a528491b806d0c3239745e9802503de02cc3308885091a0062012c69328d1008e028800300460144000802508d2009e1bd801d045a00c2012c01500a2008ca008001049611a414191ca80470144000809b03ce1942010c0ab003f002410d401d800220c200dc01b071d006600d845e802f006c5dd40138036372a007c01b0341003600d801c8013002434580150b850026006801500121a2c00780010025003e00a800917ea003c11b82588027000c8e58959008a002c47885050f822d5a006c00d0d16170c00780090086084c71392d90246047408188210b9609d497780cb09320eca006c0150d1600245fa800f000602440008013001a06340da825f16ae472c282800b007229641bf400d8ede004c0c6800f0466003448b84ee801b003c0048bf504b21dbc468800c802700240c48043001e006c092827513c6004c0a581868027010c0048125020e06245fa81a904a2003c587800d807223c4005400984820024090802b0086003c3458675006601bc0e686750b8608dc1b580eb033e014c8e5831512b10026090800d0d16170c007801101ea047c08c80430036004c004895900de000401791ca8027003c34580110056010c18d81cd00020172006c00d1292000c090811f00560464021800f0d1645ec03d8001039a01744d080d9017244d2006c04b00f900264ac804e800f006c0344005869a000a000c67500021a1c0068007084a02fc0cb801308b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33401 : (runProg 6 (evenMask 217) (s33401,get4 s33401 0) p33401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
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
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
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
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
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
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h24 h26 h32 h68 h72 h76 h86 h88 h90 h96 h102 h108 h118 h122
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33401 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3595,Z7416,(R u1 Z3 1)⟩,⟨(R u24 Z983 24),Z5067,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z1990,Z5843,Z1990,Z1990⟩,⟨(R u49 Z2597 49),(R Z6583 u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3763,(R Z7692 u108 108),(R u1 Z201 1)⟩,⟨(R Z1285 u90 90),Z5276,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2113,Z6104,Z2113,Z2113⟩,⟨(R u63 Z2826 63),Z6908,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z512,Z4176,(R Z7829 u122 122),Z512⟩,⟨Z1483,(R (R Z5661 u32 32) u96 96),Z1483,Z1483⟩,⟨Z2254,(R Z6231 u122 122),Z2254,Z2254⟩,⟨Z3106,Z7071,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z730 15),(R Z4765 u72 72),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1808,Z5762,Z1808,Z1808⟩,⟨(R Z2398 u102 102),Z6463,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3266 63),(R Z7222 u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3654,Z7590,(R u65 Z25 65)⟩,⟨(R Z1046 u22 22),(R (R Z5145 u32 32) u96 96),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2027,Z5864,Z2027,Z2027⟩,⟨Z2666,Z6616,Z2666,Z2666⟩⟩,⟨⟨(R Z268 u22 22),Z3829,(R (R Z7726 u108 108) u122 122),(R Z268 u22 22)⟩,⟨(R u26 Z1302 26),Z5296,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2139,Z6146,Z2139,Z2139⟩,⟨(R u118 Z2896 118),Z6978,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),(R (R Z4472 u32 32) u96 96),(R u76 (R u68 Z605 68) 76),(R u76 (R u68 Z605 68) 76)⟩,⟨Z1536,(R (R Z5713 u32 32) u96 96),Z1536,Z1536⟩,⟨Z2326,Z6280,Z2326,Z2326⟩,⟨(R u127 Z3151 127),(R Z7117 u122 122),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z4851 u32 32) u72 72) u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1830,Z5785,Z1830,Z1830⟩,⟨Z2475,Z6494,Z2475,Z2475⟩,⟨Z3324,(R Z7247 u122 122),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3686,(R Z7638 u108 108),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u118 (R u86 Z1120 86) 118),Z5173,(R u118 (R u86 Z1120 86) 118),(R u118 (R u86 Z1120 86) 118)⟩,⟨Z2043,Z6043,Z2043,Z2043⟩,⟨Z2690,(R Z6650 u122 122),Z2690,Z2690⟩⟩,⟨⟨(R u79 Z343 79),Z3876,Z7750,(R u79 Z343 79)⟩,⟨Z1371,(R Z5445 u102 102),Z1371,Z1371⟩,⟨Z2155,Z6174,Z2155,Z2155⟩,⟨Z2977,Z7006,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4544 u32 32) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5729 u32 32) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2350,(R Z6347 u122 122),Z2350,Z2350⟩,⟨(R Z3202 u54 54),(R Z7151 u122 122),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4868 u72 72) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1873,(R Z5803 u102 102),Z1873,Z1873⟩,⟨(R u49 Z2518 49),Z6522,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3462,Z7274,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3722,Z7664,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1181,(R (R Z5258 u32 32) u96 96),Z1181,Z1181⟩,⟨(R (R Z2078 u72 72) u102 102),Z6076,(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z6680 u108 108),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4018 u72 72),(R Z7788 u108 108),(R u65 Z446 65)⟩,⟨Z1429,(R (R Z5601 u32 32) u96 96),Z1429,Z1429⟩,⟨Z2212,Z6204,Z2212,Z2212⟩,⟨(R u127 Z3062 127),(R Z7033 u122 122),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z708,(R Z4606 u102 102),Z708,Z708⟩,⟨Z1762,(R (R Z5745 u32 32) u96 96),Z1762,Z1762⟩,⟨Z2366,Z6436,Z2366,Z2366⟩,⟨(R u127 Z3250 127),Z7177,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z960,(R Z4887 u72 72),Z960,Z960⟩,⟨Z1926,Z5823,Z1926,Z1926⟩,⟨(R u113 Z2538 113),(R Z6551 u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3521,(R Z7338 u108 108),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3632,(R Z7443 u122 122),(R u1 Z7 1)⟩,⟨(R u68 Z999 68),Z5071,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2003,Z5849,Z2003,Z2003⟩,⟨(R u113 Z2621 113),Z6591,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3769,Z7698,(R u65 Z226 65)⟩,⟨(R u26 Z1290 26),(R Z5280 u102 102),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2121,Z6112,Z2121,Z2121⟩,⟨(R u127 Z2841 127),Z6914,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4210 u32 32) u96 96),(R Z7839 u122 122),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1494,(R Z5673 u102 102),Z1494,Z1494⟩,⟨(R Z2264 u12 12),Z6244,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R (R Z3120 u108 108) u122 122),Z7097,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4774 u72 72),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1813,Z5769,Z1813,Z1813⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6474 u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3272 63),Z7227,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3663,(R Z7600 u108 108),(R u65 Z30 65)⟩,⟨(R u86 Z1053 86),Z5152,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2031,Z5890,Z2031,Z2031⟩,⟨Z2670,(R Z6627 u122 122),Z2670,Z2670⟩⟩,⟨⟨(R Z273 u22 22),Z3854,Z7733,(R Z273 u22 22)⟩,⟨(R u26 Z1306 26),Z5302,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2143,(R Z6151 u108 108),Z2143,Z2143⟩,⟨Z2912,(R Z6987 u108 108),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4520 u32 32) u96 96) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5717 u32 32) u96 96) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2330,(R Z6291 u122 122),Z2330,Z2330⟩,⟨(R u127 Z3162 127),Z7121,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z758,(R (R (R Z4855 u32 32) u72 72) u96 96),Z758,Z758⟩,⟨Z1845,(R Z5790 u102 102),Z1845,Z1845⟩,⟨Z2479,Z6502,Z2479,Z2479⟩,⟨Z3373,(R Z7252 u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3691,Z7644,(R u65 Z68 65)⟩,⟨Z1129,Z5179,Z1129,Z1129⟩,⟨Z2047,Z6056,Z2047,Z2047⟩,⟨Z2694,(R Z6656 u108 108),Z2694,Z2694⟩⟩,⟨⟨(R u24 Z356 24),Z3881,Z7755,(R u24 Z356 24)⟩,⟨Z1382,(R (R Z5457 u32 32) u96 96),Z1382,Z1382⟩,⟨Z2167,Z6186,Z2167,Z2167⟩,⟨Z2986,Z7012,Z2986,Z2986⟩⟩,⟨⟨Z688,(R (R Z4552 u32 32) u96 96),Z688,Z688⟩,⟨Z1724,(R (R Z5733 u32 32) u96 96),Z1724,Z1724⟩,⟨Z2354,Z6410,Z2354,Z2354⟩,⟨(R u118 Z3217 118),(R Z7157 u122 122),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R Z887 u22 22),(R (R Z4872 u72 72) u102 102),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1894,(R Z5808 u102 102),Z1894,Z1894⟩,⟨(R u113 Z2526 113),(R Z6532 u122 122),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3488,(R Z7282 u122 122),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3730,(R Z7672 u122 122),(R u65 Z128 65)⟩,⟨(R u24 Z1201 24),(R (R Z5262 u32 32) u96 96),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R (R Z2082 u72 72) u102 102),(R Z6084 u108 108),(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R u113 Z2744 113),Z6691,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4046 u72 72),(R Z7798 u108 108),(R u65 Z452 65)⟩,⟨Z1447,(R (R Z5606 u32 32) u96 96),Z1447,Z1447⟩,⟨(R Z2236 u108 108),Z6211,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3085,Z7042,Z3085,Z3085⟩⟩,⟨⟨Z714,Z4636,Z714,Z714⟩,⟨Z1772,(R (R Z5749 u32 32) u96 96),Z1772,Z1772⟩,⟨Z2375,(R Z6446 u122 122),Z2375,Z2375⟩,⟨(R u127 Z3254 127),Z7181,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z965,(R Z4892 u72 72),Z965,Z965⟩,⟨Z1933,Z5827,Z1933,Z1933⟩,⟨(R u49 Z2544 49),Z6558,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3545,(R Z7352 u122 122),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3639,(R Z7577 u122 122),(R u1 Z12 1)⟩,⟨(R u68 Z1006 68),(R (R Z5116 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2009,Z5854,Z2009,Z2009⟩,⟨(R u113 Z2632 113),Z6602,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3793,(R Z7707 u108 108),(R u65 Z237 65)⟩,⟨(R u26 Z1294 26),(R Z5284 u102 102),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2130,Z6128,Z2130,Z2130⟩,⟨(R u127 Z2850 127),Z6962,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4234,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1499,Z5696,Z1499,Z1499⟩,⟨Z2295,Z6252,Z2295,Z2295⟩,⟨Z3124,(R Z7102 u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z745 79),(R Z4780 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1818,Z5774,Z1818,Z1818⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6479,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3295 127),Z7235,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨Z35,Z3671,(R Z7613 u108 108),Z35⟩,⟨Z1075,(R Z5160 u102 102),Z1075,Z1075⟩,⟨Z2035,Z6030,Z2035,Z2035⟩,⟨Z2678,(R Z6635 u108 108),Z2678,Z2678⟩⟩,⟨⟨Z300,Z3861,Z7738,Z300⟩,⟨Z1343,Z5307,Z1343,Z1343⟩,⟨Z2147,Z6158,Z2147,Z2147⟩,⟨(R u49 Z2932 49),Z6993,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4528 u32 32) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5721 u32 32) u96 96) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2341,Z6310,Z2341,Z2341⟩,⟨(R u127 Z3166 127),(R Z7127 u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z4859 u72 72) u102 102),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u68 Z1851 68),(R Z5794 u102 102),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2502 u108 108),Z6507,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3397,(R Z7260 u108 108),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z88,Z3699,Z7648,Z88⟩,⟨Z1167,Z5188,Z1167,Z1167⟩,⟨Z2051,Z6063,Z2051,Z2051⟩,⟨Z2698,Z6664,Z2698,Z2698⟩⟩,⟨⟨Z406,Z3885,(R (R Z7762 u108 108) u122 122),Z406⟩,⟨Z1392,(R (R Z5461 u32 32) u96 96),Z1392,Z1392⟩,⟨(R (R Z2183 u108 108) u122 122),Z6192,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u63 Z3037 63),Z7019,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z695,Z4565,Z695,Z695⟩,⟨Z1734,(R (R Z5737 u32 32) u96 96),Z1734,Z1734⟩,⟨Z2358,Z6415,Z2358,Z2358⟩,⟨(R u63 Z3232 63),(R Z7163 u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z917,(R Z4878 u72 72),Z917,Z917⟩,⟨Z1912,(R Z5812 u102 102),Z1912,Z1912⟩,⟨(R u113 Z2530 113),Z6538,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3496,Z7287,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),Z3739,(R Z7679 u108 108),(R u76 (R u68 Z176 68) 76)⟩,⟨Z1235,(R (R Z5266 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2096,Z6090,Z2096,Z2096⟩,⟨(R u118 Z2790 118),(R Z6706 u122 122),(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨(R Z481 u12 12),Z4150,(R Z7807 u122 122),(R Z481 u12 12)⟩,⟨Z1468,Z5645,Z1468,Z1468⟩,⟨Z2241,(R Z6216 u108 108),Z2241,Z2241⟩,⟨Z3089,Z7047,Z3089,Z3089⟩⟩,⟨⟨Z719,Z4678,Z719,Z719⟩,⟨Z1788,(R Z5753 u102 102),Z1788,Z1788⟩,⟨Z2381,Z6452,Z2381,Z2381⟩,⟨(R u127 Z3258 127),Z7185,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z970,(R Z4898 u72 72),Z970,Z970⟩,⟨Z1942,Z5832,Z1942,Z1942⟩,⟨(R u49 Z2551 49),(R Z6567 u122 122),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3551,Z7367,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3645,Z7584,(R u65 Z21 65)⟩,⟨(R u68 Z1016 68),(R (R (R Z5139 u32 32) u96 96) u102 102),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2016,Z5859,Z2016,Z2016⟩,⟨(R u113 Z2636 113),(R Z6611 u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z247,Z3800,Z7714,Z247⟩,⟨(R u26 Z1298 26),Z5292,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2135,Z6135,Z2135,Z2135⟩,⟨(R u24 Z2878 24),Z6972,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),(R (R Z4328 u32 32) u96 96),(R u76 (R u68 Z593 68) 76),(R u76 (R u68 Z593 68) 76)⟩,⟨Z1510,(R (R Z5709 u32 32) u96 96),Z1510,Z1510⟩,⟨Z2313,Z6264,Z2313,Z2313⟩,⟨(R u63 Z3128 63),Z7108,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z4827 u32 32) u72 72) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1823,Z5780,Z1823,Z1823⟩,⟨Z2454,Z6484,Z2454,Z2454⟩,⟨Z3317,Z7241,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3680,(R Z7629 u122 122),(R u1 Z43 1)⟩,⟨(R u86 Z1110 86),Z5165,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2039,Z6035,Z2039,Z2039⟩,⟨Z2682,Z6640,Z2682,Z2682⟩⟩,⟨⟨(R u15 Z318 15),Z3868,(R Z7743 u108 108),(R u15 Z318 15)⟩,⟨Z1366,Z5312,Z1366,Z1366⟩,⟨Z2151,(R Z6167 u122 122),Z2151,Z2151⟩,⟨(R u113 Z2956 113),Z6998,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4536 u32 32) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5725 u32 32) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2345,(R Z6331 u108 108),Z2345,Z2345⟩,⟨(R Z3198 u54 54),Z7133,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4863 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u68 Z1860 68),(R Z5798 u102 102),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u49 Z2509 49),(R Z6515 u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3455,Z7268,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3710,Z7657,(R u1 Z103 1)⟩,⟨(R Z1176 u88 88),Z5216,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2062,Z6071,Z2062,Z2062⟩,⟨(R u49 Z2719 49),(R Z6675 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4006 u32 32) u72 72) u96 96),Z7778,(R u65 Z434 65)⟩,⟨(R u26 Z1398 26),Z5486,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2189,Z6198,Z2189,Z2189⟩,⟨(R u127 Z3051 127),(R Z7027 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z703,(R Z4590 u102 102),Z703,Z703⟩,⟨Z1753,(R (R Z5741 u32 32) u96 96),Z1753,Z1753⟩,⟨Z2362,Z6424,Z2362,Z2362⟩,⟨(R u63 Z3237 63),(R Z7171 u122 122),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z949,(R Z4882 u72 72),Z949,Z949⟩,⟨(R Z1920 u102 102),Z5818,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2534 113),Z6543,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3505,Z7329,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z187 68) 76),Z3759,Z7688,(R u76 (R u68 Z187 68) 76)⟩,⟨Z1277,Z5271,Z1277,Z1277⟩,⟨Z2108,(R Z6099 u122 122),Z2108,Z2108⟩,⟨(R u118 (R Z2800 u102 102) 118),(R Z6900 u122 122),(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩⟩,⟨⟨(R u76 Z496 76),Z4158,(R Z7822 u122 122),(R u76 Z496 76)⟩,⟨Z1478,(R (R Z5657 u32 32) u96 96),Z1478,Z1478⟩,⟨Z2247,Z6222,Z2247,Z2247⟩,⟨Z3094,Z7057,Z3094,Z3094⟩⟩,⟨⟨Z723,Z4704,Z723,Z723⟩,⟨Z1797,(R Z5757 u102 102),Z1797,Z1797⟩,⟨Z2390,Z6458,Z2390,Z2390⟩,⟨(R u127 Z3262 127),Z7216,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u24 Z975 24),(R (R Z5062 u32 32) u96 96),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1977,Z5838,Z1977,Z1977⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6574,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3579,Z7385,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3596,(R Z7422 u122 122),(R u1 Z4 1)⟩,⟨(R u24 Z988 24),Z5068,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z1999,Z5845,Z1999,Z1999⟩,⟨(R u49 Z2598 49),(R Z6584 u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3764,Z7693,(R u1 Z213 1)⟩,⟨(R Z1286 u90 90),(R Z5277 u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2115,Z6106,Z2115,Z2115⟩,⟨(R u127 Z2834 127),Z6909,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4182,(R Z7831 u122 122),(R u15 Z525 15)⟩,⟨Z1491,(R (R Z5662 u32 32) u96 96),Z1491,Z1491⟩,⟨Z2256,(R Z6232 u122 122),Z2256,Z2256⟩,⟨Z3115,(R Z7081 u122 122),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z731 15),(R Z4769 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1809,Z5764,Z1809,Z1809⟩,⟨(R Z2399 u102 102),Z6466,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3267 63),Z7223,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3656,(R Z7592 u108 108),(R u65 Z26 65)⟩,⟨(R Z1048 u22 22),(R (R Z5146 u32 32) u96 96),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2028,Z5865,Z2028,Z2028⟩,⟨Z2667,Z6618,Z2667,Z2667⟩⟩,⟨⟨(R Z270 u22 22),Z3830,Z7727,(R Z270 u22 22)⟩,⟨(R u26 Z1303 26),Z5297,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2140,Z6147,Z2140,Z2140⟩,⟨(R u118 Z2897 118),Z6979,(R u118 Z2897 118),(R u118 Z2897 118)⟩⟩,⟨⟨(R u76 (R u68 Z608 68) 76),(R (R Z4514 u32 32) u96 96),(R u76 (R u68 Z608 68) 76),(R u76 (R u68 Z608 68) 76)⟩,⟨(R u86 Z1546 86),(R (R Z5714 u32 32) u96 96),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2327,Z6283,Z2327,Z2327⟩,⟨(R u127 Z3152 127),Z7118,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z4852 u32 32) u72 72) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1832,Z5786,Z1832,Z1832⟩,⟨Z2476,Z6495,Z2476,Z2476⟩,⟨Z3325,Z7248,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3688,Z7640,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u118 (R u86 Z1121 86) 118),Z5174,(R u118 (R u86 Z1121 86) 118),(R u118 (R u86 Z1121 86) 118)⟩,⟨Z2044,Z6050,Z2044,Z2044⟩,⟨Z2691,(R Z6651 u122 122),Z2691,Z2691⟩⟩,⟨⟨(R u79 Z344 79),Z3878,Z7751,(R u79 Z344 79)⟩,⟨Z1375,(R (R Z5454 u32 32) u96 96),Z1375,Z1375⟩,⟨Z2156,Z6176,Z2156,Z2156⟩,⟨(R u26 Z2978 26),(R Z7008 u122 122),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z669,(R (R Z4546 u32 32) u96 96),Z669,Z669⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5730 u32 32) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2351,Z6402,Z2351,Z2351⟩,⟨(R Z3203 u54 54),(R Z7153 u108 108),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4869 u72 72) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1885,(R Z5805 u102 102),Z1885,Z1885⟩,⟨(R u49 Z2521 49),Z6523,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3463,Z7275,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3725,(R Z7668 u108 108),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u24 Z1188 24),(R (R (R Z5259 u32 32) u96 96) u102 102),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R (R Z2079 u72 72) u102 102),Z6079,(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R u113 Z2738 113),(R (R Z6686 u108 108) u122 122),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4030 u72 72),(R (R Z7790 u108 108) u122 122),(R u65 Z447 65)⟩,⟨(R u76 Z1430 76),(R (R Z5602 u32 32) u96 96),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2214,Z6206,Z2214,Z2214⟩,⟨(R u127 Z3063 127),Z7037,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z710,(R Z4608 u102 102),Z710,Z710⟩,⟨(R Z1763 u102 102),(R (R Z5746 u32 32) u96 96),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2367,Z6438,Z2367,Z2367⟩,⟨(R u127 Z3251 127),Z7178,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z961,(R Z4889 u72 72),Z961,Z961⟩,⟨Z1928,Z5824,Z1928,Z1928⟩,⟨(R u113 Z2540 113),(R Z6552 u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3524,Z7340,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3633,Z7567,(R u1 Z8 1)⟩,⟨Z1000,Z5072,Z1000,Z1000⟩,⟨Z2004,Z5851,Z2004,Z2004⟩,⟨(R u113 Z2622 113),Z6592,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3771,(R Z7700 u108 108),(R u65 Z227 65)⟩,⟨(R u26 Z1291 26),(R Z5281 u102 102),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2122,Z6118,Z2122,Z2122⟩,⟨(R u127 Z2846 127),(R Z6916 u122 122),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4212 u32 32) u96 96),(R Z7843 u108 108),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1495,(R Z5675 u102 102),Z1495,Z1495⟩,⟨(R Z2266 u12 12),Z6246,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R (R Z3121 u108 108) u122 122),Z7098,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4775 u72 72) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1814,Z5770,Z1814,Z1814⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6475 u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3291 127),Z7231,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3665,(R Z7604 u122 122),(R u65 Z31 65)⟩,⟨(R u86 Z1057 86),Z5153,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2032,Z5914,Z2032,Z2032⟩,⟨Z2671,(R Z6628 u122 122),Z2671,Z2671⟩⟩,⟨⟨(R u86 Z281 86),Z3858,Z7734,(R u86 Z281 86)⟩,⟨(R u26 Z1307 26),Z5303,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2144,(R Z6152 u108 108),Z2144,Z2144⟩,⟨(R u49 Z2920 49),Z6989,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4522 u32 32) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5718 u32 32) u96 96) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2331,(R Z6292 u122 122),Z2331,Z2331⟩,⟨(R u127 Z3163 127),(R Z7123 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z4856 u32 32) u72 72) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1847,(R Z5791 u102 102),Z1847,Z1847⟩,⟨Z2494,Z6503,Z2494,Z2494⟩,⟨Z3378,Z7254,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3692,Z7645,(R u65 Z69 65)⟩,⟨(R u24 Z1130 24),Z5183,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2048,Z6058,Z2048,Z2048⟩,⟨Z2695,Z6659,Z2695,Z2695⟩⟩,⟨⟨(R u24 Z367 24),Z3882,(R Z7758 u122 122),(R u24 Z367 24)⟩,⟨Z1388,(R (R Z5458 u32 32) u96 96),Z1388,Z1388⟩,⟨Z2169,Z6187,Z2169,Z2169⟩,⟨Z3018,Z7013,Z3018,Z3018⟩⟩,⟨⟨Z689,(R Z4554 u102 102),Z689,Z689⟩,⟨Z1725,(R (R Z5734 u32 32) u96 96),Z1725,Z1725⟩,⟨Z2355,Z6411,Z2355,Z2355⟩,⟨(R u118 Z3218 118),(R Z7158 u108 108),(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u86 Z902 86),(R (R Z4873 u72 72) u102 102),(R u86 Z902 86),(R u86 Z902 86)⟩,⟨Z1896,(R Z5809 u102 102),Z1896,Z1896⟩,⟨(R u113 Z2527 113),Z6534,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3489,(R Z7283 u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3733,(R Z7673 u108 108),(R u65 Z129 65)⟩,⟨(R (R u24 (R Z1203 u22 22) 24) u32 32),(R (R Z5263 u32 32) u96 96),(R (R u24 (R Z1203 u22 22) 24) u32 32),(R (R u24 (R Z1203 u22 22) 24) u32 32)⟩,⟨Z2083,Z6086,Z2083,Z2083⟩,⟨(R u113 Z2745 113),Z6692,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z455,Z4142,Z7799,Z455⟩,⟨Z1452,(R (R Z5607 u32 32) u96 96),Z1452,Z1452⟩,⟨(R Z2237 u108 108),Z6212,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3086,Z7043,Z3086,Z3086⟩⟩,⟨⟨Z715,Z4638,Z715,Z715⟩,⟨Z1773,(R (R Z5750 u32 32) u96 96),Z1773,Z1773⟩,⟨Z2377,(R Z6447 u122 122),Z2377,Z2377⟩,⟨(R u127 Z3255 127),Z7182,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z966,(R Z4893 u72 72),Z966,Z966⟩,⟨Z1935,Z5828,Z1935,Z1935⟩,⟨(R u49 Z2545 49),Z6559,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3546,Z7353,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3641,Z7578,(R u1 Z18 1)⟩,⟨(R u68 Z1010 68),(R (R Z5127 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2010,Z5855,Z2010,Z2010⟩,⟨(R u113 Z2633 113),Z6603,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3794,Z7708,(R u65 Z238 65)⟩,⟨(R u26 Z1295 26),Z5285,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2131,Z6130,Z2131,Z2131⟩,⟨(R u127 Z2852 127),Z6967,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4242,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1500,Z5701,Z1500,Z1500⟩,⟨Z2300,Z6255,Z2300,Z2300⟩,⟨(R u63 Z3125 63),Z7104,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4781 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1819,Z5775,Z1819,Z1819⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6480,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3296 127),(R Z7237 u122 122),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3672,(R Z7617 u122 122),(R u1 Z40 1)⟩,⟨(R u86 Z1107 86),(R Z5161 u102 102),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2036,Z6031,Z2036,Z2036⟩,⟨Z2679,(R Z6636 u108 108),Z2679,Z2679⟩⟩,⟨⟨(R u15 Z308 15),Z3862,(R Z7740 u122 122),(R u15 Z308 15)⟩,⟨Z1350,Z5308,Z1350,Z1350⟩,⟨Z2148,Z6159,Z2148,Z2148⟩,⟨(R u113 Z2952 113),Z6994,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4530 u32 32) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1659,(R (R (R Z5722 u32 32) u96 96) u102 102),Z1659,Z1659⟩,⟨Z2342,Z6311,Z2342,Z2342⟩,⟨Z3175,Z7130,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z788 79),(R Z4860 u72 72),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u68 Z1854 68),(R Z5795 u102 102),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2503 u108 108),Z6508,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3420,Z7262,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3701,Z7649,(R u1 Z100 1)⟩,⟨Z1168,Z5189,Z1168,Z1168⟩,⟨Z2052,Z6064,Z2052,Z2052⟩,⟨Z2699,(R Z6670 u122 122),Z2699,Z2699⟩⟩,⟨⟨(R u1 Z414 1),Z3886,(R Z7765 u122 122),(R u1 Z414 1)⟩,⟨Z1393,(R (R Z5462 u32 32) u96 96),Z1393,Z1393⟩,⟨(R (R Z2185 u108 108) u122 122),Z6194,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u127 Z3045 127),(R Z7021 u122 122),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z696,Z4570,Z696,Z696⟩,⟨Z1735,(R (R Z5738 u32 32) u96 96),Z1735,Z1735⟩,⟨Z2359,Z6416,Z2359,Z2359⟩,⟨(R u63 Z3233 63),(R Z7164 u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z939,(R Z4879 u72 72),Z939,Z939⟩,⟨Z1917,(R Z5813 u102 102),Z1917,Z1917⟩,⟨(R u113 Z2531 113),Z6539,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3498,(R Z7289 u122 122),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),Z3745,(R (R Z7681 u108 108) u122 122),(R u76 (R u68 Z181 68) 76)⟩,⟨(R u26 Z1236 26),(R (R Z5267 u32 32) u96 96),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2104,Z6091,Z2104,Z2104⟩,⟨(R u118 (R u86 Z2792 86) 118),(R Z6707 u122 122),(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩⟩,⟨⟨(R u76 Z486 76),Z4152,(R Z7808 u108 108),(R u76 Z486 76)⟩,⟨Z1469,(R (R Z5653 u32 32) u96 96),Z1469,Z1469⟩,⟨Z2243,Z6218,Z2243,Z2243⟩,⟨Z3091,(R Z7048 u108 108),Z3091,Z3091⟩⟩,⟨⟨Z720,Z4680,Z720,Z720⟩,⟨Z1789,(R Z5754 u102 102),Z1789,Z1789⟩,⟨Z2384,Z6454,Z2384,Z2384⟩,⟨(R u127 Z3259 127),(R Z7187 u122 122),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u24 Z971 24),(R Z4899 u72 72),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R Z1945 u54 54),Z5833,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z6568 u122 122),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3572,Z7374,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3647,Z7585,(R u65 Z22 65)⟩,⟨(R Z1018 u88 88),(R (R Z5141 u32 32) u96 96),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2022,Z5860,Z2022,Z2022⟩,⟨Z2645,(R Z6612 u108 108),Z2645,Z2645⟩⟩,⟨⟨Z251,Z3823,Z7715,Z251⟩,⟨(R u26 Z1299 26),Z5293,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2136,Z6136,Z2136,Z2136⟩,⟨(R Z2880 u54 54),Z6974,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4426 u32 32) u96 96),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u26 Z1519 26),(R (R Z5710 u32 32) u96 96),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2316,Z6268,Z2316,Z2316⟩,⟨(R u63 Z3136 63),Z7111,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z4838 u32 32) u72 72) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1824,Z5781,Z1824,Z1824⟩,⟨Z2465,(R Z6490 u122 122),Z2465,Z2465⟩,⟨Z3318,(R Z7243 u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3682,(R Z7631 u122 122),(R u1 Z44 1)⟩,⟨(R u118 (R u86 Z1111 86) 118),Z5166,(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,⟨Z2040,Z6036,Z2040,Z2040⟩,⟨Z2684,Z6642,Z2684,Z2684⟩⟩,⟨⟨(R u15 Z320 15),Z3873,Z7744,(R u15 Z320 15)⟩,⟨Z1367,Z5431,Z1367,Z1367⟩,⟨Z2152,(R Z6168 u122 122),Z2152,Z2152⟩,⟨(R u113 Z2958 113),(R Z7000 u122 122),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4538 u32 32) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5726 u32 32) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2347,Z6336,Z2347,Z2347⟩,⟨(R Z3199 u54 54),Z7134,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4864 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u68 Z1863 68),(R Z5800 u102 102),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u49 Z2510 49),(R Z6516 u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3456,Z7269,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3716,Z7660,(R u1 Z104 1)⟩,⟨(R Z1177 u88 88),(R (R Z5236 u32 32) u96 96),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2064,Z6072,Z2064,Z2064⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6676 u108 108),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4008 u32 32) u72 72) u96 96),Z7779,(R u65 Z437 65)⟩,⟨Z1403,(R (R Z5587 u32 32) u96 96),Z1403,Z1403⟩,⟨Z2191,Z6199,Z2191,Z2191⟩,⟨(R u127 Z3056 127),(R Z7028 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z704,(R Z4598 u102 102),Z704,Z704⟩,⟨(R Z1759 u102 102),(R (R Z5742 u32 32) u96 96),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2363,Z6428,Z2363,Z2363⟩,⟨(R u63 Z3247 63),Z7173,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z950,(R Z4883 u72 72),Z950,Z950⟩,⟨(R Z1922 u102 102),Z5819,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2535 113),Z6544,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3510,(R Z7331 u122 122),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),Z3760,Z7689,(R (R u68 Z190 68) u72 72)⟩,⟨Z1280,Z5273,Z1280,Z1280⟩,⟨Z2109,(R Z6100 u122 122),Z2109,Z2109⟩,⟨Z2806,Z6901,Z2806,Z2806⟩⟩,⟨⟨(R u76 Z498 76),Z4160,(R Z7823 u108 108),(R u76 Z498 76)⟩,⟨Z1479,(R (R Z5658 u32 32) u96 96),Z1479,Z1479⟩,⟨Z2248,Z6223,Z2248,Z2248⟩,⟨Z3095,Z7061,Z3095,Z3095⟩⟩,⟨⟨(R u15 Z726 15),Z4716,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1798,(R Z5758 u102 102),Z1798,Z1798⟩,⟨Z2393,Z6459,Z2393,Z2393⟩,⟨(R u127 Z3263 127),Z7217,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u24 Z977 24),Z5063,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1978,Z5839,Z1978,Z1978⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6576,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3589,(R Z7389 u108 108),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,(R Z7429 u108 108),(R u1 Z5 1)⟩,⟨(R Z994 u4 4),Z5069,(R Z994 u4 4),(R Z994 u4 4)⟩,⟨Z2001,Z5847,Z2001,Z2001⟩,⟨(R u49 Z2606 49),Z6587,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3765,Z7694,(R u65 Z221 65)⟩,⟨Z1287,(R Z5278 u102 102),Z1287,Z1287⟩,⟨Z2116,Z6108,Z2116,Z2116⟩,⟨(R u127 Z2837 127),Z6910,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4186,(R Z7833 u108 108),(R u15 Z531 15)⟩,⟨Z1492,(R Z5663 u102 102),Z1492,Z1492⟩,⟨Z2259,Z6236,Z2259,Z2259⟩,⟨(R (R Z3118 u108 108) u122 122),Z7095,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4772 u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1810,Z5766,Z1810,Z1810⟩,⟨(R Z2400 u102 102),Z6467,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3269 63),Z7224,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3658,(R Z7596 u122 122),(R u65 Z28 65)⟩,⟨(R u86 Z1051 86),(R (R Z5147 u32 32) u96 96),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2029,Z5868,Z2029,Z2029⟩,⟨Z2668,Z6619,Z2668,Z2668⟩⟩,⟨⟨(R Z271 u22 22),Z3831,(R Z7729 u122 122),(R Z271 u22 22)⟩,⟨(R u26 Z1304 26),Z5299,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2141,Z6148,Z2141,Z2141⟩,⟨(R u118 Z2899 118),(R Z6981 u122 122),(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R (R Z4516 u32 32) u96 96),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5715 u32 32) u96 96),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2328,Z6284,Z2328,Z2328⟩,⟨(R u127 Z3153 127),Z7119,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z4853 u32 32) u72 72) u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1835,Z5788,Z1835,Z1835⟩,⟨Z2477,Z6496,Z2477,Z2477⟩,⟨Z3326,Z7249,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3689,(R Z7642 u122 122),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u118 (R u86 Z1122 86) 118),Z5176,(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,⟨Z2045,Z6054,Z2045,Z2045⟩,⟨Z2692,(R Z6652 u122 122),Z2692,Z2692⟩⟩,⟨⟨(R u79 Z346 79),Z3879,(R Z7753 u122 122),(R u79 Z346 79)⟩,⟨Z1376,(R (R (R Z5455 u32 32) u96 96) u102 102),Z1376,Z1376⟩,⟨Z2159,Z6182,Z2159,Z2159⟩,⟨(R u26 Z2981 26),Z7009,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨Z671,(R (R Z4548 u32 32) u96 96),Z671,Z671⟩,⟨Z1712,(R (R Z5731 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2352,Z6406,Z2352,Z2352⟩,⟨(R u118 Z3211 118),Z7154,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4870 u72 72) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1892,(R Z5806 u102 102),Z1892,Z1892⟩,⟨(R u49 Z2524 49),Z6524,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3465,(R Z7277 u122 122),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3726,Z7669,(R u65 Z126 65)⟩,⟨(R u24 Z1189 24),(R (R Z5260 u32 32) u96 96),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R (R Z2080 u72 72) u102 102),Z6080,(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u113 Z2739 113),(R (R Z6687 u108 108) u122 122),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4034 u72 72),(R Z7795 u122 122),(R u65 Z449 65)⟩,⟨(R u76 Z1440 76),(R (R Z5604 u32 32) u96 96),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2229,Z6207,Z2229,Z2229⟩,⟨Z3068,Z7040,Z3068,Z3068⟩⟩,⟨⟨Z712,(R Z4610 u102 102),Z712,Z712⟩,⟨Z1765,(R (R Z5747 u32 32) u96 96),Z1765,Z1765⟩,⟨Z2368,Z6440,Z2368,Z2368⟩,⟨(R u127 Z3252 127),Z7179,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z962,(R Z4890 u72 72),Z962,Z962⟩,⟨Z1929,Z5825,Z1929,Z1929⟩,⟨Z2541,Z6555,Z2541,Z2541⟩,⟨Z3525,Z7346,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3635,Z7571,(R u1 Z9 1)⟩,⟨(R u68 Z1004 68),Z5090,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2006,Z5852,Z2006,Z2006⟩,⟨(R u113 Z2623 113),(R Z6599 u122 122),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3773,Z7702,(R u65 Z232 65)⟩,⟨(R u26 Z1292 26),(R Z5282 u102 102),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2125,Z6120,Z2125,Z2125⟩,⟨(R u127 Z2847 127),Z6929,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4218 u102 102),(R (R Z7845 u108 108) u122 122),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1496,Z5681,Z1496,Z1496⟩,⟨(R Z2267 u12 12),Z6248,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R Z3122 u108 108),Z7100,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4776 u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1815,Z5772,Z1815,Z1815⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6476 u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3292 127),(R Z7233 u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3668,Z7605,(R u65 Z32 65)⟩,⟨(R u86 Z1058 86),Z5155,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2033,Z5915,Z2033,Z2033⟩,⟨Z2672,Z6631,Z2672,Z2672⟩⟩,⟨⟨(R u86 Z290 86),Z3859,(R Z7736 u108 108),(R u86 Z290 86)⟩,⟨(R u26 Z1308 26),Z5304,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2145,Z6155,Z2145,Z2145⟩,⟨(R u49 Z2921 49),(R Z6991 u122 122),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4524 u32 32) u96 96),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5719 u32 32) u96 96) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2338,Z6300,Z2338,Z2338⟩,⟨(R u127 Z3164 127),Z7124,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R Z4857 u32 32) u72 72) u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u68 Z1848 68),(R Z5792 u102 102),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2495,Z6504,Z2495,Z2495⟩,⟨Z3380,(R Z7256 u122 122),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3696,Z7646,(R u65 Z70 65)⟩,⟨(R u24 Z1136 24),Z5186,(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2049,Z6060,Z2049,Z2049⟩,⟨Z2696,Z6660,Z2696,Z2696⟩⟩,⟨⟨(R u24 Z369 24),Z3883,(R Z7759 u108 108),(R u24 Z369 24)⟩,⟨Z1389,(R (R Z5459 u32 32) u96 96),Z1389,Z1389⟩,⟨Z2171,Z6188,Z2171,Z2171⟩,⟨(R u63 Z3024 63),(R Z7017 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z691,Z4558,Z691,Z691⟩,⟨Z1729,(R (R Z5735 u32 32) u96 96),Z1729,Z1729⟩,⟨Z2356,Z6412,Z2356,Z2356⟩,⟨(R u118 Z3223 118),Z7159,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨(R u86 Z903 86),(R Z4876 u72 72),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1897,(R Z5810 u102 102),Z1897,Z1897⟩,⟨(R u113 Z2528 113),Z6535,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3491,(R Z7284 u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3735,(R Z7677 u122 122),(R u65 Z130 65)⟩,⟨(R (R u24 (R Z1204 u22 22) 24) u32 32),(R (R Z5264 u32 32) u96 96),(R (R u24 (R Z1204 u22 22) 24) u32 32),(R (R u24 (R Z1204 u22 22) 24) u32 32)⟩,⟨Z2084,Z6087,Z2084,Z2084⟩,⟨(R u118 (R u86 Z2783 86) 118),(R Z6699 u122 122),(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩⟩,⟨⟨Z459,(R (R Z4146 u32 32) u96 96),Z7800,Z459⟩,⟨Z1455,(R Z5608 u102 102),Z1455,Z1455⟩,⟨(R Z2238 u108 108),(R Z6214 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3087,Z7044,Z3087,Z3087⟩⟩,⟨⟨Z716,Z4658,Z716,Z716⟩,⟨Z1783,(R (R Z5751 u32 32) u96 96),Z1783,Z1783⟩,⟨Z2378,(R Z6448 u122 122),Z2378,Z2378⟩,⟨(R u127 Z3256 127),(R Z7183 u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z967,(R Z4894 u72 72),Z967,Z967⟩,⟨Z1937,Z5830,Z1937,Z1937⟩,⟨(R u49 Z2549 49),Z6560,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3547,Z7355,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3642,Z7581,(R u65 Z19 65)⟩,⟨Z1011,Z5137,Z1011,Z1011⟩,⟨Z2013,Z5857,Z2013,Z2013⟩,⟨(R u113 Z2634 113),Z6604,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3797,Z7709,(R u65 Z239 65)⟩,⟨(R u26 Z1296 26),Z5288,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2133,Z6131,Z2133,Z2133⟩,⟨Z2855,(R Z6970 u122 122),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z556 79),Z4250,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u26 Z1506 26),Z5704,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2303,Z6256,Z2303,Z2303⟩,⟨(R u63 Z3126 63),(R Z7106 u122 122),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4782 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1820,Z5777,Z1820,Z1820⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6482,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3298 127),Z7238,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3675,(R Z7622 u122 122),(R u1 Z41 1)⟩,⟨(R u86 Z1108 86),(R Z5163 u102 102),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2037,Z6032,Z2037,Z2037⟩,⟨Z2680,Z6638,Z2680,Z2680⟩⟩,⟨⟨(R u15 Z309 15),Z3863,Z7741,(R u15 Z309 15)⟩,⟨Z1363,Z5309,Z1363,Z1363⟩,⟨Z2149,Z6160,Z2149,Z2149⟩,⟨(R u113 Z2953 113),(R Z6996 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4532 u32 32) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5723 u32 32) u96 96) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2343,Z6312,Z2343,Z2343⟩,⟨Z3177,Z7131,Z3177,Z3177⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4861 u72 72),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1856,(R Z5796 u102 102),Z1856,Z1856⟩,⟨Z2504,Z6511,Z2504,Z2504⟩,⟨Z3451,(R Z7264 u122 122),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3703,(R Z7651 u122 122),(R u1 Z101 1)⟩,⟨Z1171,Z5190,Z1171,Z1171⟩,⟨Z2055,Z6067,Z2055,Z2055⟩,⟨Z2700,(R Z6671 u122 122),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z3930 u32 32) u96 96),(R Z7767 u122 122),(R u1 Z415 1)⟩,⟨Z1394,(R (R Z5463 u32 32) u96 96),Z1394,Z1394⟩,⟨(R (R Z2186 u108 108) u122 122),Z6195,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u127 Z3049 127),(R Z7022 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z697,Z4574,Z697,Z697⟩,⟨Z1736,(R (R Z5739 u32 32) u96 96),Z1736,Z1736⟩,⟨Z2360,Z6420,Z2360,Z2360⟩,⟨(R u63 Z3234 63),(R (R Z7166 u108 108) u122 122),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z940,(R Z4880 u72 72),Z940,Z940⟩,⟨(R Z1918 u102 102),(R Z5816 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2532 113),Z6540,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3500,(R Z7291 u122 122),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),Z3756,Z7682,(R u76 (R u68 Z182 68) 76)⟩,⟨Z1273,(R Z5268 u102 102),Z1273,Z1273⟩,⟨Z2105,Z6092,Z2105,Z2105⟩,⟨(R u118 (R u86 Z2794 86) 118),(R Z6708 u122 122),(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4154 u102 102),Z7812,(R u76 Z489 76)⟩,⟨Z1470,(R (R (R Z5654 u32 32) u96 96) u102 102),Z1470,Z1470⟩,⟨Z2244,Z6219,Z2244,Z2244⟩,⟨Z3092,Z7050,Z3092,Z3092⟩⟩,⟨⟨Z721,Z4694,Z721,Z721⟩,⟨Z1791,(R Z5755 u102 102),Z1791,Z1791⟩,⟨Z2386,Z6455,Z2386,Z2386⟩,⟨(R u127 Z3260 127),Z7199,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z972,(R Z4901 u72 72),Z972,Z972⟩,⟨(R Z1948 u54 54),Z5835,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u113 Z2570 113),Z6571,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3575,(R Z7378 u108 108),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3649,(R Z7587 u122 122),(R u65 Z23 65)⟩,⟨Z1023,(R (R Z5142 u32 32) u96 96),Z1023,Z1023⟩,⟨Z2024,Z5861,Z2024,Z2024⟩,⟨Z2647,Z6614,Z2647,Z2647⟩⟩,⟨⟨Z260,Z3827,(R Z7717 u122 122),Z260⟩,⟨(R u26 Z1300 26),Z5294,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2137,Z6140,Z2137,Z2137⟩,⟨(R u118 Z2886 118),Z6975,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),(R (R Z4428 u32 32) u96 96),(R u76 (R u68 Z599 68) 76),(R u76 (R u68 Z599 68) 76)⟩,⟨(R u86 Z1534 86),(R (R Z5711 u32 32) u96 96),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2318,Z6272,Z2318,Z2318⟩,⟨(R u63 Z3139 63),Z7112,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4849 u32 32) u72 72) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1826,Z5783,Z1826,Z1826⟩,⟨Z2466,(R Z6491 u122 122),Z2466,Z2466⟩,⟨Z3319,Z7244,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3683,Z7633,(R u1 Z45 1)⟩,⟨(R u118 (R u86 Z1112 86) 118),Z5170,(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨Z2041,Z6039,Z2041,Z2041⟩,⟨Z2687,Z6643,Z2687,Z2687⟩⟩,⟨⟨(R u79 Z340 79),Z3874,Z7745,(R u79 Z340 79)⟩,⟨Z1369,(R (R Z5432 u32 32) u96 96),Z1369,Z1369⟩,⟨Z2153,Z6170,Z2153,Z2153⟩,⟨(R Z2961 u122 122),Z7001,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4540 u32 32) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5727 u32 32) u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2348,Z6338,Z2348,Z2348⟩,⟨Z3200,(R Z7136 u122 122),Z3200,Z3200⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4865 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1865 u108 108),(R Z5801 u102 102),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2514 49),Z6519,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3458,(R Z7271 u122 122),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3719,(R Z7662 u108 108),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1179 u88 88),(R (R Z5247 u32 32) u96 96),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2073,Z6074,Z2073,Z2073⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6678 u108 108),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4010 u72 72),(R Z7781 u122 122),(R u65 Z440 65)⟩,⟨(R u26 Z1409 26),(R (R Z5598 u32 32) u96 96),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2197,Z6200,Z2197,Z2197⟩,⟨(R u127 Z3057 127),(R (R Z7030 u108 108) u122 122),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z706,(R Z4602 u102 102),Z706,Z706⟩,⟨(R Z1760 u102 102),(R (R Z5743 u32 32) u96 96),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2364,(R Z6430 u108 108),Z2364,Z2364⟩,⟨(R u127 Z3248 127),Z7175,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z951,(R Z4885 u72 72),Z951,Z951⟩,⟨Z1923,Z5820,Z1923,Z1923⟩,⟨(R u113 Z2536 113),Z6547,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3517,Z7332,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z194,Z3761,Z7690,Z194⟩,⟨(R Z1282 u90 90),Z5274,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2110,Z6102,Z2110,Z2110⟩,⟨(R u63 Z2814 63),Z6906,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u76 Z500 76),Z4168,(R Z7824 u108 108),(R u76 Z500 76)⟩,⟨Z1480,(R (R Z5659 u32 32) u96 96),Z1480,Z1480⟩,⟨Z2250,Z6224,Z2250,Z2250⟩,⟨Z3096,Z7065,Z3096,Z3096⟩⟩,⟨⟨(R u15 Z727 15),(R Z4751 u72 72),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1799,(R Z5759 u102 102),Z1799,Z1799⟩,⟨(R Z2395 u102 102),Z6460,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3264,Z7218,Z3264,Z3264⟩⟩,⟨⟨Z979,(R Z5064 u102 102),Z979,Z979⟩,⟨Z1983,Z5840,Z1983,Z1983⟩,⟨(R u113 Z2577 113),Z6579,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3591,Z7392,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3620,Z7431,(R u1 Z6 1)⟩,⟨Z998,Z5070,Z998,Z998⟩,⟨Z2002,Z5848,Z2002,Z2002⟩,⟨(R u49 Z2610 49),Z6588,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3767,(R Z7696 u122 122),(R u65 Z225 65)⟩,⟨(R u26 Z1289 26),(R Z5279 u102 102),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2119,Z6110,Z2119,Z2119⟩,⟨(R u127 Z2840 127),Z6913,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4194,(R (R Z7836 u108 108) u122 122),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1493,Z5670,Z1493,Z1493⟩,⟨Z2263,Z6242,Z2263,Z2263⟩,⟨(R Z3119 u122 122),Z7096,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z4773 u32 32) u72 72) u96 96),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1812,Z5768,Z1812,Z1812⟩,⟨Z2401,Z6471,Z2401,Z2401⟩,⟨(R u63 Z3270 63),(R Z7226 u122 122),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3661,Z7598,(R u65 Z29 65)⟩,⟨(R u86 Z1052 86),Z5151,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2030,Z5870,Z2030,Z2030⟩,⟨Z2669,Z6620,Z2669,Z2669⟩⟩,⟨⟨(R Z272 u22 22),Z3847,(R Z7731 u122 122),(R Z272 u22 22)⟩,⟨(R u26 Z1305 26),Z5301,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2142,(R Z6150 u108 108),Z2142,Z2142⟩,⟨(R Z2910 u88 88),Z6982,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z618,(R (R (R Z4518 u32 32) u96 96) u102 102),Z618,Z618⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5716 u32 32) u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2329,(R Z6290 u122 122),Z2329,Z2329⟩,⟨(R u127 Z3154 127),Z7120,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z4854 u32 32) u72 72) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1843 u4 4),(R Z5789 u102 102),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2478,Z6500,Z2478,Z2478⟩,⟨Z3372,Z7250,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3690,Z7643,(R u65 Z66 65)⟩,⟨(R (R u86 Z1123 86) u88 88),Z5177,(R (R u86 Z1123 86) u88 88),(R (R u86 Z1123 86) u88 88)⟩,⟨Z2046,Z6055,Z2046,Z2046⟩,⟨Z2693,(R Z6655 u108 108),Z2693,Z2693⟩⟩,⟨⟨(R Z349 u72 72),Z3880,(R Z7754 u108 108),(R Z349 u72 72)⟩,⟨Z1381,(R (R Z5456 u32 32) u96 96),Z1381,Z1381⟩,⟨Z2162,Z6184,Z2162,Z2162⟩,⟨(R u26 Z2984 26),(R Z7011 u108 108),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z685,(R (R Z4550 u32 32) u96 96),Z685,Z685⟩,⟨Z1723,(R (R Z5732 u32 32) u96 96),Z1723,Z1723⟩,⟨Z2353,Z6408,Z2353,Z2353⟩,⟨(R u118 Z3212 118),Z7155,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨Z864,(R (R Z4871 u72 72) u102 102),Z864,Z864⟩,⟨Z1893,(R Z5807 u102 102),Z1893,Z1893⟩,⟨(R u113 Z2525 113),(R Z6530 u122 122),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3467,Z7280,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3729,Z7670,(R u65 Z127 65)⟩,⟨(R u24 Z1192 24),(R (R Z5261 u32 32) u96 96),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R Z2081 u72 72),(R Z6083 u108 108),(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨(R u113 Z2743 113),(R (R Z6688 u108 108) u122 122),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4038 u72 72),Z7797,(R u65 Z450 65)⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z5605 u32 32) u96 96),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2230,Z6208,Z2230,Z2230⟩,⟨Z3071,Z7041,Z3071,Z3071⟩⟩,⟨⟨Z713,Z4634,Z713,Z713⟩,⟨Z1770,(R (R Z5748 u32 32) u96 96),Z1770,Z1770⟩,⟨Z2369,(R Z6445 u122 122),Z2369,Z2369⟩,⟨(R u127 Z3253 127),Z7180,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z964,(R Z4891 u72 72),Z964,Z964⟩,⟨Z1931,Z5826,Z1931,Z1931⟩,⟨(R u49 Z2543 49),Z6556,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3536,Z7350,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3637,(R Z7573 u108 108),(R u1 Z10 1)⟩,⟨Z1005,(R (R Z5091 u32 32) u96 96),Z1005,Z1005⟩,⟨Z2007,Z5853,Z2007,Z2007⟩,⟨(R u113 Z2624 113),(R Z6600 u122 122),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3774,Z7705,(R u65 Z233 65)⟩,⟨(R u26 Z1293 26),(R Z5283 u102 102),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2128,Z6124,Z2128,Z2128⟩,⟨(R u127 Z2849 127),Z6960,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4222,(R (R Z7847 u108 108) u122 122),(R u79 Z550 79)⟩,⟨Z1497,Z5694,Z1497,Z1497⟩,⟨(R Z2268 u12 12),Z6250,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R (R Z3123 u108 108) u122 122),Z7101,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4779 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1817,Z5773,Z1817,Z1817⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6478,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3293 127),Z7234,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3670,(R Z7611 u122 122),(R u65 Z34 65)⟩,⟨Z1063,(R Z5158 u102 102),Z1063,Z1063⟩,⟨Z2034,(R Z5935 u108 108),Z2034,Z2034⟩,⟨Z2673,Z6632,Z2673,Z2673⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3860,Z7737,(R (R Z295 u72 72) u102 102)⟩,⟨Z1341,Z5306,Z1341,Z1341⟩,⟨Z2146,Z6156,Z2146,Z2146⟩,⟨(R u49 Z2926 49),Z6992,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4526 u32 32) u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5720 u32 32) u96 96) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2339,Z6302,Z2339,Z2339⟩,⟨(R u127 Z3165 127),Z7125,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z767 15),(R (R (R Z4858 u32 32) u72 72) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1850,(R Z5793 u102 102),Z1850,Z1850⟩,⟨(R Z2501 u108 108),Z6506,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3395,Z7258,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3697,(R Z7647 u108 108),(R u65 Z71 65)⟩,⟨Z1155,Z5187,Z1155,Z1155⟩,⟨Z2050,Z6062,Z2050,Z2050⟩,⟨Z2697,Z6663,Z2697,Z2697⟩⟩,⟨⟨(R Z375 u4 4),Z3884,(R Z7760 u108 108),(R Z375 u4 4)⟩,⟨Z1390,(R (R Z5460 u32 32) u96 96),Z1390,Z1390⟩,⟨Z2180,Z6190,Z2180,Z2180⟩,⟨(R u63 Z3025 63),Z7018,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z694,Z4562,Z694,Z694⟩,⟨Z1733,(R (R Z5736 u32 32) u96 96),Z1733,Z1733⟩,⟨Z2357,Z6414,Z2357,Z2357⟩,⟨(R Z3226 u122 122),(R Z7162 u122 122),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R Z914 u90 90),(R Z4877 u72 72),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1911,(R Z5811 u102 102),Z1911,Z1911⟩,⟨(R u113 Z2529 113),Z6536,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3495,(R (R Z7286 u108 108) u122 122),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),Z3738,(R Z7678 u108 108),(R u76 (R u68 Z175 68) 76)⟩,⟨(R (R u24 (R Z1208 u22 22) 24) u32 32),(R (R Z5265 u32 32) u96 96),(R (R u24 (R Z1208 u22 22) 24) u32 32),(R (R u24 (R Z1208 u22 22) 24) u32 32)⟩,⟨Z2087,Z6088,Z2087,Z2087⟩,⟨(R u118 (R u86 Z2788 86) 118),(R Z6700 u122 122),(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z4148 u32 32) u96 96),Z7805,(R u26 Z478 26)⟩,⟨Z1467,(R Z5618 u102 102),Z1467,Z1467⟩,⟨(R Z2240 u108 108),(R Z6215 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3088,Z7046,Z3088,Z3088⟩⟩,⟨⟨Z718,Z4674,Z718,Z718⟩,⟨Z1786,(R (R Z5752 u32 32) u96 96),Z1786,Z1786⟩,⟨Z2380,Z6450,Z2380,Z2380⟩,⟨(R u127 Z3257 127),Z7184,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z969,(R Z4895 u72 72),Z969,Z969⟩,⟨Z1939,Z5831,Z1939,Z1939⟩,⟨(R u49 Z2550 49),(R Z6566 u122 122),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3550,Z7359,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3644,(R Z7583 u108 108),(R u65 Z20 65)⟩,⟨(R u68 Z1012 68),(R (R Z5138 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2015,Z5858,Z2015,Z2015⟩,⟨(R u113 Z2635 113),Z6608,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z244,Z3799,(R Z7711 u122 122),Z244⟩,⟨(R u26 Z1297 26),Z5289,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2134,Z6132,Z2134,Z2134⟩,⟨Z2859,Z6971,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4326 u32 32) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u26 Z1507 26),(R (R (R Z5708 u32 32) u96 96) u102 102),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2304,Z6260,Z2304,Z2304⟩,⟨(R u63 Z3127 63),Z7107,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4802 u32 32) u72 72) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1821,Z5779,Z1821,Z1821⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6483,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3316 u96 96),Z7240,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3677,(R (R Z7626 u108 108) u122 122),(R u1 Z42 1)⟩,⟨(R u118 (R u86 Z1109 86) 118),(R Z5164 u102 102),(R u118 (R u86 Z1109 86) 118),(R u118 (R u86 Z1109 86) 118)⟩,⟨Z2038,Z6034,Z2038,Z2038⟩,⟨Z2681,Z6639,Z2681,Z2681⟩⟩,⟨⟨(R u15 Z315 15),Z3866,Z7742,(R u15 Z315 15)⟩,⟨Z1364,Z5310,Z1364,Z1364⟩,⟨Z2150,(R Z6166 u122 122),Z2150,Z2150⟩,⟨(R u113 Z2955 113),Z6997,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4534 u32 32) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5724 u32 32) u96 96) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2344,Z6320,Z2344,Z2344⟩,⟨Z3196,(R Z7132 u108 108),Z3196,Z3196⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4862 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u68 Z1857 68),(R Z5797 u102 102),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2505 u108 108),(R Z6514 u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3452,Z7265,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3708,(R Z7655 u108 108),(R u1 Z102 1)⟩,⟨Z1174,(R (R Z5211 u32 32) u96 96),Z1174,Z1174⟩,⟨Z2061,Z6068,Z2061,Z2061⟩,⟨(R u49 Z2713 49),(R Z6672 u122 122),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u1 Z426 1),(R Z3978 u72 72),(R Z7777 u108 108),(R u1 Z426 1)⟩,⟨(R u26 Z1396 26),Z5484,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R (R Z2188 u108 108) u122 122),Z6196,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u127 Z3050 127),(R Z7026 u122 122),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z702,Z4586,Z702,Z702⟩,⟨Z1737,(R (R Z5740 u32 32) u96 96),Z1737,Z1737⟩,⟨Z2361,Z6422,Z2361,Z2361⟩,⟨(R u63 Z3235 63),(R Z7169 u122 122),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z948,(R Z4881 u72 72),Z948,Z948⟩,⟨(R Z1919 u102 102),Z5817,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2533 113),Z6542,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3501,Z7325,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z183 68),Z3758,(R Z7686 u122 122),(R u68 Z183 68)⟩,⟨Z1274,Z5270,Z1274,Z1274⟩,⟨Z2107,(R Z6098 u122 122),Z2107,Z2107⟩,⟨(R u118 (R u86 Z2797 86) 118),Z6890,(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩⟩,⟨⟨Z492,(R Z4156 u102 102),Z7819,Z492⟩,⟨Z1471,(R (R Z5656 u32 32) u96 96),Z1471,Z1471⟩,⟨Z2245,Z6220,Z2245,Z2245⟩,⟨Z3093,(R Z7052 u122 122),Z3093,Z3093⟩⟩,⟨⟨Z722,Z4696,Z722,Z722⟩,⟨Z1796,(R Z5756 u102 102),Z1796,Z1796⟩,⟨Z2387,Z6456,Z2387,Z2387⟩,⟨(R u127 Z3261 127),Z7215,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z974,Z5058,Z974,Z974⟩,⟨(R Z1950 u54 54),Z5836,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u113 Z2571 113),Z6572,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3578,Z7380,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3651,Z7588,(R u65 Z24 65)⟩,⟨(R Z1044 u22 22),(R (R Z5144 u32 32) u96 96),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2025,Z5863,Z2025,Z2025⟩,⟨Z2664,Z6615,Z2664,Z2664⟩⟩,⟨⟨Z262,Z3828,(R Z7724 u108 108),Z262⟩,⟨(R u26 Z1301 26),Z5295,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2138,Z6144,Z2138,Z2138⟩,⟨(R u118 Z2888 118),(R Z6977 u108 108),(R u118 Z2888 118),(R u118 Z2888 118)⟩⟩,⟨⟨(R u76 (R u68 Z602 68) 76),(R (R Z4470 u32 32) u96 96),(R u76 (R u68 Z602 68) 76),(R u76 (R u68 Z602 68) 76)⟩,⟨(R u86 Z1535 86),(R (R Z5712 u32 32) u96 96),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2319,(R Z6276 u108 108),Z2319,Z2319⟩,⟨(R u63 Z3140 63),(R Z7113 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R (R Z4850 u32 32) u72 72) u96 96) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1829,Z5784,Z1829,Z1829⟩,⟨Z2467,(R Z6492 u122 122),Z2467,Z2467⟩,⟨Z3320,Z7245,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3684,Z7636,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1119 86),Z5172,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2042,Z6040,Z2042,Z2042⟩,⟨Z2688,Z6644,Z2688,Z2688⟩⟩,⟨⟨(R u79 Z341 79),Z3875,(R Z7749 u108 108),(R u79 Z341 79)⟩,⟨Z1370,(R (R Z5443 u32 32) u96 96),Z1370,Z1370⟩,⟨Z2154,Z6172,Z2154,Z2154⟩,⟨Z2971,(R Z7004 u108 108),Z2971,Z2971⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4542 u32 32) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5728 u32 32) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2349,Z6340,Z2349,Z2349⟩,⟨(R Z3201 u54 54),(R Z7144 u122 122),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4866 u72 72),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1871,(R Z5802 u102 102),Z1871,Z1871⟩,⟨(R u49 Z2515 49),Z6520,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3460,(R Z7273 u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3721,Z7663,(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1180 u88 88),Z5248,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2077 u102 102),Z6075,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6679 u108 108),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4014 u72 72) u102 102),(R Z7787 u108 108),(R u65 Z441 65)⟩,⟨(R u76 Z1428 76),(R (R (R Z5599 u32 32) u96 96) u102 102),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2198,Z6203,Z2198,Z2198⟩,⟨(R u127 Z3061 127),Z7031,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z707,(R Z4604 u102 102),Z707,Z707⟩,⟨(R Z1761 u102 102),(R (R Z5744 u32 32) u96 96),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2365,Z6434,Z2365,Z2365⟩,⟨(R u127 Z3249 127),Z7176,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z952,(R Z4886 u72 72),Z952,Z952⟩,⟨Z1925,Z5821,Z1925,Z1925⟩,⟨(R u113 Z2537 113),Z6548,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3519,Z7334,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3762,Z7691,(R u1 Z200 1)⟩,⟨(R Z1283 u90 90),Z5275,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2112,Z6103,Z2112,Z2112⟩,⟨(R u63 Z2820 63),Z6907,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z510 u90 90),Z4170,(R (R Z7826 u108 108) u122 122),(R Z510 u90 90)⟩,⟨Z1482,(R (R Z5660 u32 32) u96 96),Z1482,Z1482⟩,⟨Z2253,(R Z6230 u122 122),Z2253,Z2253⟩,⟨Z3097,(R Z7067 u122 122),Z3097,Z3097⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4757 u32 32) u72 72) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1800,(R Z5760 u102 102),Z1800,Z1800⟩,⟨(R Z2396 u102 102),Z6462,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3265 63),Z7220,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u24 Z981 24),Z5066,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1989,Z5841,Z1989,Z1989⟩,⟨Z2594,Z6580,Z2594,Z2594⟩,⟨Z3593,(R Z7396 u122 122),Z3593,Z3593⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33401 ok33401)
