import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s22089 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 927848738507571264) (lf 90117) (lf 90117)) (node (lf 12685041813) (lf 1135030259721961556) (lf 12685041813) (lf 12685041813)) (node (lf 53332555817045) (lf 1098999268176199772) (lf 53332555817045) (lf 53332555817045)) (lf 2023663)) (node (node (lf 14161436819) (lf 7896134290838605381660) (lf 14161436819) (lf 14161436819)) (node (lf 16980123837) (lf 945860935041040404) (lf 16980123837) (lf 16980123837)) (node (lf 7047258181) (lf 891806189405683748) (lf 7047258181) (lf 7047258181)) (lf 3326259)) (node (node (lf 270359) (lf 1135024762163740712) (lf 270359) (lf 270359)) (node (lf 58829979639883) (lf 990896932791222314) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194347) (lf 7748434245155675324458) (lf 16175194347) (lf 16175194347)) (lf 3342691)) (node (node (lf 6862972516324592599178) (lf 8265123225404600696878) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 64327403610195) (lf 1098986069003329604) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577650871) (lf 1098986069003206724) (lf 16577650871) (lf 16577650871)) (lf 107215269134376))) (node (node (node (lf 2483200005) (lf 1117005970372755534) (lf 2483200005) (lf 2483200005)) (node (lf 1107989974220161174) (lf 12818571320) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16980386013) (lf 76973061996556) (lf 16980386013) (lf 16980386013)) (lf 8657838145)) (node (node (lf 5838921751) (lf 864785690750451752) (lf 5838921751) (lf 5838921751)) (node (lf 1581121) (lf 122607492284452) (lf 1581121) (lf 1581121)) (node (lf 7986798663) (lf 909830483788398628) (lf 7986798663) (lf 7986798663)) (lf 3178821)) (node (node (lf 1826967) (lf 8264925065921484406828) (lf 1826967) (lf 1826967)) (node (lf 14832722061) (lf 1044940128856637490) (lf 14832722061) (lf 14832722061)) (node (lf 7584161873) (lf 103361341259832) (lf 7584161873) (lf 7584161873)) (lf 3252619)) (node (node (lf 7315234853) (lf 1116992771199762486) (lf 7315234853) (lf 7315234853)) (node (lf 64327135043605) (lf 1004418179181199434) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445854497302812360920) (lf 1098987168514834502) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 864785690750451747))) (node (node (node (lf 1155085) (lf 1008926176385433690) (lf 1155085) (lf 1155085)) (node (lf 94905178124558541550665754) (lf 909804096918732812) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 106390194929471084095537184) (lf 1098959680723943444) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3285391)) (node (node (lf 6107144219) (lf 1080959575597105192) (lf 6107144219) (lf 6107144219)) (node (lf 1728707) (lf 122610311200804) (lf 1728707) (lf 1728707)) (node (lf 8121032745) (lf 108858899480612) (lf 8121032745) (lf 8121032745)) (lf 3440975)) (node (node (lf 88255274378863047984037892) (lf 8855301941074556616748) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1071978770998051014) (lf 12818677816) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577880275) (lf 1044950569250865208) (lf 16577880275) (lf 16577880275)) (lf 3383707)) (node (node (lf 96218744414351) (lf 1116998268757901376) (lf 96218744414351) (lf 96218744414351)) (node (lf 1777753) (lf 127556167467088) (lf 1777753) (lf 1777753)) (node (lf 68727329366109) (lf 972892974139195472) (lf 68727329366109) (lf 68727329366109)) (lf 837765199141748782))) (node (node (node (lf 13892968591) (lf 864776894657396764) (lf 13892968591) (lf 13892968591)) (node (lf 68723570860061) (lf 122605478903828) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990885) (lf 1044916484390387732) (lf 1990885) (lf 1990885)) (lf 3195173)) (node (node (lf 85837127537679366701088780) (lf 1116998268757737512) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 126457663250626) (lf 122606687223846) (lf 126457663250626) (lf 126457663250626)) (node (lf 16846250187) (lf 7969759143044550311974) (lf 16846250187) (lf 16846250187)) (lf 3359067)) (node (node (lf 31338833174565) (lf 9298167914032467279916) (lf 31338833174565) (lf 31338833174565)) (node (lf 63228026216531) (lf 1004413780731969604) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980582645) (lf 1044938474891575356) (lf 16980582645) (lf 16980582645)) (lf 107212853379100)) (node (node (lf 7583834153) (lf 9150548944137946316878) (lf 7583834153) (lf 7583834153)) (node (lf 51133398278219) (lf 1099000918718709842) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153060609204125884) (lf 9003056058540317540434) (lf 1153060609204125884) (lf 1153060609204125884)) (lf 878307492667850806)))) (node (node (node (node (lf 155659) (lf 1008913531800387648) (lf 155659) (lf 155659)) (node (lf 12617924756) (lf 9150566962934502342742) (lf 12617924756) (lf 12617924756)) (node (lf 51133398294557) (lf 127558314983528) (lf 51133398294557) (lf 51133398294557)) (lf 1958079)) (node (node (lf 46731190509573) (lf 1008892084881096732) (lf 46731190509573) (lf 46731190509573)) (node (lf 16980091053) (lf 972858889748545556) (lf 16980091053) (lf 16980091053)) (node (lf 7315693605) (lf 93465736462372) (lf 7315693605) (lf 7315693605)) (lf 3277113)) (node (node (lf 221207) (lf 1117015860944044072) (lf 221207) (lf 221207)) (node (lf 12175256455500754599946) (lf 1044928579018416170) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040943823) (lf 1044928579018293290) (lf 16040943823) (lf 16040943823)) (lf 3178861)) (node (node (lf 1417261) (lf 7084387493895012302902) (lf 1417261) (lf 1417261)) (node (lf 51132995624981) (lf 945864779774967878) (lf 51132995624981) (lf 51132995624981)) (node (lf 66528305946681) (lf 9002956971651933814852) (lf 66528305946681) (lf 66528305946681)) (lf 117660831105064))) (node (node (node (lf 1138699) (lf 123156241842260) (lf 1138699) (lf 1138699)) (node (lf 66524816023607) (lf 120959097626716) (lf 66524816023607) (lf 66524816023607)) (node (lf 1826911) (lf 76973062357004) (lf 1826911) (lf 1826911)) (lf 17249050817)) (node (node (lf 1761431) (lf 981879282806915112) (lf 1761431) (lf 1761431)) (node (lf 96718788228421268288241696) (lf 107764957872164) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15638257863) (lf 1044938474622779428) (lf 15638257863) (lf 15638257863)) (lf 3342661)) (node (node (lf 4362346525) (lf 7084369473998944649260) (lf 4362346525) (lf 4362346525)) (node (lf 13557596300) (lf 107764957872184) (lf 13557596300) (lf 13557596300)) (node (lf 16175186152) (lf 972885277557686328) (lf 16175186152) (lf 16175186152)) (lf 3449251)) (node (node (lf 59927477723173) (lf 8265123229802647207990) (lf 59927477723173) (lf 59927477723173)) (node (lf 103367511432038939215151126) (lf 1004423676739420234) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056315) (lf 8560262136579375169606) (lf 2056315) (lf 2056315)) (lf 94568939421740))) (node (node (node (lf 11610988683) (lf 1080987066810892384) (lf 11610988683) (lf 11610988683)) (node (lf 103916399583387) (lf 972882532268441612) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709958095064) (lf 882786896194338836) (lf 123709958095064) (lf 123709958095064)) (lf 3227925)) (node (node (lf 12550643867) (lf 100061195714600) (lf 12550643867) (lf 12550643867)) (node (lf 1630279) (lf 7248535588) (lf 1630279) (lf 1630279)) (node (lf 1117024664621465828) (lf 118753162035236) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3260753)) (node (node (lf 30239724216359) (lf 8855364991469339918380) (lf 30239724216359) (lf 30239724216359)) (node (lf 8781650092016033906830) (lf 882808887433527356) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007157) (lf 882808886426894396) (lf 2007157) (lf 2007157)) (lf 3539327)) (node (node (lf 1071961176664260774) (lf 8855446067257749012544) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 66526963769431) (lf 972892981051457618) (lf 66526963769431) (lf 66526963769431)) (node (lf 114852675792889672658419804) (lf 990910671452045392) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 95668451049518))) (node (node (node (lf 1543675923) (lf 1134992876326158364) (lf 1543675923) (lf 1543675923)) (node (lf 68723570745373) (lf 105013293023252) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990887) (lf 8560280123490093989908) (lf 1990887) (lf 1990887)) (lf 3326245)) (node (node (lf 85837127663781805736230924) (lf 1080977167783411752) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 5973270597) (lf 990896932522786854) (lf 5973270597) (lf 5973270597)) (node (lf 13429788193594314408036) (lf 972868784883171366) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3277149)) (node (node (lf 57728185999399) (lf 9297996778346138517550) (lf 57728185999399) (lf 57728185999399)) (node (lf 102158438020455122562727954) (lf 945863680263340100) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2023543) (lf 8117459212916736180292) (lf 2023543) (lf 2023543)) (lf 1080971123422527516)) (node (node (lf 11289668611578869858322) (lf 9298140911126400680014) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 121510733439179) (lf 1044953867785855064) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007711) (lf 1044953868054364248) (lf 1007711) (lf 1007711)) (lf 1008913531129298998)))) (node (node (node (node (lf 1335435) (lf 1135014321366990912) (lf 1335435) (lf 1335435)) (node (lf 1499191) (lf 9298167937122211463254) (lf 1499191) (lf 1499191)) (node (lf 68725987057693) (lf 134148204101727) (lf 68725987057693) (lf 68725987057693)) (lf 8658067569)) (node (node (lf 1243039678052057092) (lf 8265105201110486532124) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 532543) (lf 1044957719029415956) (lf 532543) (lf 532543)) (node (lf 16443580645) (lf 108856349229092) (lf 16443580645) (lf 16443580645)) (lf 3522875)) (node (node (lf 778263) (lf 1135043453861691432) (lf 778263) (lf 778263)) (node (lf 14698537163) (lf 882810542271004722) (lf 14698537163) (lf 14698537163)) (node (lf 16040714415) (lf 1044928579286925354) (lf 16040714415) (lf 16040714415)) (lf 3457393)) (node (node (lf 7315234859) (lf 864791189650931766) (lf 7315234859) (lf 7315234859)) (node (lf 51133264076869) (lf 990900776048754758) (lf 51133264076869) (lf 51133264076869)) (node (lf 113643749955258445950812216) (lf 9002983993249698086980) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 131954482479144))) (node (node (node (lf 9597722763) (lf 138551552344148) (lf 9597722763) (lf 9597722763)) (node (lf 11511308769138242404392) (lf 860280996711710732) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 778319) (lf 1044912086612508684) (lf 778319) (lf 778319)) (lf 17248952545)) (node (node (lf 1237141) (lf 1135001672419213352) (lf 1237141) (lf 1237141)) (node (lf 1597507) (lf 111057050353700) (lf 1597507) (lf 1597507)) (node (lf 16577781959) (lf 107757508788260) (lf 16577781959) (lf 16577781959)) (lf 3490121)) (node (node (lf 319523) (lf 7084387488397454164012) (lf 319523) (lf 319523)) (node (lf 1695823) (lf 12818448440) (lf 1695823) (lf 1695823)) (node (lf 1990771) (lf 945864778902454328) (lf 1990771) (lf 1990771)) (lf 3219847)) (node (node (lf 103365704237196) (lf 8043744288718243676218) (lf 103365704237196) (lf 103365704237196)) (node (lf 119311441649815) (lf 1098989367538212938) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980599003) (lf 9003056051943247773766) (lf 16980599003) (lf 16980599003)) (lf 1008913530458210348))) (node (node (node (lf 11611119757) (lf 1135030262339436640) (lf 11611119757) (lf 11611119757)) (node (lf 9224227824150619963546) (lf 1044912086343999500) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 876645) (lf 891794095449096212) (lf 876645) (lf 876645)) (lf 3277079)) (node (node (lf 12550627467) (lf 1080966172666970152) (lf 12550627467) (lf 12550627467)) (node (lf 6912925767) (lf 134155384815652) (lf 6912925767) (lf 6912925767)) (node (lf 136355549880548) (lf 972892974139195428) (lf 136355549880548) (lf 136355549880548)) (lf 3227987)) (node (node (lf 88859811084653856798556166) (lf 8043744281021662281772) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7584096337) (lf 990895278490615868) (lf 7584096337) (lf 7584096337)) (node (lf 68727597867093) (lf 891816087560699964) (lf 68727597867093) (lf 68727597867093)) (lf 107212853018652)) (node (node (lf 4362461229) (lf 963883575726997582) (lf 4362461229) (lf 4362461229)) (node (lf 8120901717) (lf 1004423677276291154) (lf 8120901717) (lf 8120901717)) (node (lf 139105067049149) (lf 127550597431376) (lf 139105067049149) (lf 139105067049149)) (lf 1008913530592428078))) (node (node (node (lf 10134659219) (lf 8264916049926136627228) (lf 10134659219) (lf 10134659219)) (node (lf 12685107373) (lf 1004410478975811604) (lf 12685107373) (lf 12685107373)) (node (lf 1925315) (lf 846767993437601828) (lf 1925315) (lf 1925315)) (lf 3244331)) (node (node (lf 121506572181645) (lf 119852807913512) (lf 121506572181645) (lf 121506572181645)) (node (lf 7047159879) (lf 105014501408806) (lf 7047159879) (lf 7047159879)) (node (lf 13429788193594314358828) (lf 7748515307749944885286) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3408225)) (node (node (lf 7046897705) (lf 8043645202929371578414) (lf 7046897705) (lf 7046897705)) (node (lf 133605092909203) (lf 990899676537126980) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121147447) (lf 909834882237677636) (lf 8121147447) (lf 8121147447)) (lf 94568939094056)) (node (node (lf 12550856883) (lf 981902372551442516) (lf 12550856883) (lf 12550856883)) (node (lf 138003407855819) (lf 1098997069152944216) (lf 138003407855819) (lf 138003407855819)) (lf 2105591) (lf 927848738104918074)))) (node (node (node (node (lf 106663500726410) (lf 1008919577168183374) (lf 106663500726410) (lf 106663500726410)) (node (lf 93696104730989123407757334) (lf 9150666044325327929434) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101305051) (lf 76969572335628) (lf 15101305051) (lf 15101305051)) (lf 8658034785)) (node (node (lf 1220755) (lf 9298167905236374257692) (lf 1220755) (lf 1220755)) (node (lf 1581247) (lf 1099000914557960212) (lf 1581247) (lf 1581247)) (node (lf 1892455) (lf 7248216100) (lf 1892455) (lf 1892455)) (lf 3440961)) (node (node (lf 1564827) (lf 7600842279266732589100) (lf 1564827) (lf 1564827)) (node (lf 129207314800843) (lf 1004418177570586674) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211049) (lf 891810588123512882) (lf 7584211049) (lf 7584211049)) (lf 3228021)) (node (node (lf 59927477723179) (lf 8265069186607118663734) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327403610133) (lf 108858899685446) (lf 64327403610133) (lf 64327403610133)) (node (lf 136905775456473) (lf 9002920943954426413126) (lf 136905775456473) (lf 136905775456473)) (lf 783720904101576748))) (node (node (node (lf 11476787339) (lf 1080981571400237142) (lf 11476787339) (lf 11476787339)) (node (lf 33539064487979) (lf 882782499154460684) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827023) (lf 7748380189865518874644) (lf 1827023) (lf 1827023)) (lf 3162371)) (node (node (lf 1269787) (lf 927837185984806952) (lf 1269787) (lf 1269787)) (node (lf 680003) (lf 122609640030244) (lf 680003) (lf 680003)) (node (lf 7047274537) (lf 108857020432420) (lf 7047274537) (lf 7047274537)) (lf 3260747)) (node (node (lf 1400995) (lf 864785692092792876) (lf 1400995) (lf 1400995)) (node (lf 100949364644900102929432590) (lf 122610042732600) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577896691) (lf 972888576092618808) (lf 16577896691) (lf 16577896691)) (lf 3441021)) (node (node (lf 103365704237196) (lf 8265069192104676802624) (lf 103365704237196) (lf 103365704237196)) (node (lf 8191327264458147414166) (lf 118753162035263) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846250203) (lf 7969939306820854759498) (lf 16846250203) (lf 16846250203)) (lf 1135001675037114412))) (node (node (node (lf 1433743) (lf 1135043458626453624) (lf 1433743) (lf 1433743)) (node (lf 35738222026781) (lf 1098955282677751820) (lf 35738222026781) (lf 35738222026781)) (node (lf 942187) (lf 7748542319452104507412) (lf 942187) (lf 942187)) (lf 3522845)) (node (node (lf 1286173) (lf 963875879145439272) (lf 1286173) (lf 1286173)) (node (lf 98531217821735768159698950) (lf 882810541465698342) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449960523) (lf 1098997064119549988) (lf 7449960523) (lf 7449960523)) (lf 3424597)) (node (node (lf 126455515504802) (lf 8265123224305089069100) (lf 126455515504802) (lf 126455515504802)) (node (lf 47834460741651) (lf 891820484734795844) (lf 47834460741651) (lf 47834460741651)) (node (lf 13724936101522781798484) (lf 103361341423676) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 878301993364799516)) (node (node (lf 7583834159) (lf 1117005965339295822) (lf 7583834159) (lf 7583834159)) (node (lf 16711885015) (lf 115455969452114) (lf 16711885015) (lf 16711885015)) (node (lf 1153060609606975676) (lf 8560262143176444936274) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 1116999921649516590))) (node (node (node (lf 12013723795) (lf 8855220867485170778140) (lf 12013723795) (lf 12013723795)) (node (lf 139100906021037) (lf 909832138022010900) (lf 139100906021037) (lf 139100906021037)) (node (lf 8929278100447367282850) (lf 91266713174052) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195187)) (node (node (lf 990878240020267148) (lf 138546787287080) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 7047159889) (lf 105014769418282) (lf 7047159889) (lf 7047159889)) (node (lf 7449960527) (lf 1044926379995037734) (lf 7449960527) (lf 7449960527)) (lf 3514795)) (node (node (lf 90068884478223274941366282) (lf 9298023799943902789678) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1089990970752647314) (lf 107764958199876) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130743) (lf 9002920942854914785348) (lf 16712130743) (lf 16712130743)) (lf 107214061027368)) (node (node (lf 16308920467) (lf 1117012562409111636) (lf 16308920467) (lf 16308920467)) (node (lf 9224371956933029675162) (lf 1044957723861254236) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2056439) (lf 1008913531397734458))))) (node (node (node (node (node (lf 155653) (lf 107215269298240) (lf 155653) (lf 155653)) (node (lf 16443220147) (lf 1117024657037197396) (lf 16443220147) (lf 16443220147)) (node (lf 68725987057755) (lf 1098999263142862940) (lf 68725987057755) (lf 68725987057755)) (lf 2023647)) (node (node (lf 7748434236364146507923) (lf 8265069172313467502620) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 139101174472877) (lf 945837291984273428) (lf 139101174472877) (lf 139101174472877)) (node (lf 7047258149) (lf 93463857414180) (lf 7047258149) (lf 7047258149)) (lf 3359031)) (node (node (lf 270351) (lf 1008926169741606952) (lf 270351) (lf 270351)) (node (lf 50033081278475) (lf 990885382885965866) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175194343) (lf 9002812842170206535722) (lf 16175194343) (lf 16175194343)) (lf 3178857)) (node (node (lf 8633859947400709554314) (lf 8855446057362144362542) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933972369429) (lf 1099000917779185732) (lf 48933972369429) (lf 48933972369429)) (node (lf 2039929) (lf 7969939303522319876164) (lf 2039929) (lf 2039929)) (lf 113260637044776))) (node (node (node (lf 4630683653) (lf 1135020368882270286) (lf 4630683653) (lf 4630683653)) (node (lf 1107989974220062870) (lf 107764958093380) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101304989) (lf 765688909715030028) (lf 15101304989) (lf 15101304989)) (lf 17249050873)) (node (node (lf 10256777044238822162438) (lf 927836086473162792) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362575929) (lf 12818251812) (lf 4362575929) (lf 4362575929)) (node (lf 6912794663) (lf 103359462211620) (lf 6912794663) (lf 6912794663)) (lf 3227973)) (node (node (lf 1564815) (lf 8855220876281263800364) (lf 1564815) (lf 1564815)) (node (lf 14832672909) (lf 1044932977064927282) (lf 14832672909) (lf 14832672909)) (node (lf 111225898279995991999184976) (lf 891820483057057848) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3375481)) (node (node (lf 4094009357) (lf 1135007169977679926) (lf 4094009357) (lf 4094009357)) (node (lf 102762974726248130400632900) (lf 972888583004946506) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1153058410315284712) (lf 7969939304621831503942) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 864785697394393132))) (node (node (node (lf 1206988890263601156) (lf 1080983770423492698) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 94905178124558541550600218) (lf 945860934504169484) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106390194929471084095471648) (lf 7969840197942238478356) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3318163)) (node (node (lf 6107389979) (lf 1116988373152940072) (lf 6107389979) (lf 6107389979)) (node (lf 1613893) (lf 127556167467044) (lf 1613893) (lf 1613893)) (node (lf 108807751488355205487820840) (lf 1098987168514752548) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3457359)) (node (node (lf 10773348921001831055364) (lf 9150449846254446313516) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 999912930287337614) (lf 7248535608) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846315731) (lf 1098993765584617528) (lf 16846315731) (lf 16846315731)) (lf 3408255)) (node (node (lf 131403384971431) (lf 8043744292016778559552) (lf 131403384971431) (lf 131403384971431)) (node (lf 53332287348821) (lf 127558314950736) (lf 53332287348821) (lf 53332287348821)) (node (lf 68727329366077) (lf 990907372917112912) (lf 68727329366077) (lf 68727329366077)) (lf 864786796906020910))) (node (node (node (lf 1171597) (lf 981870486713860124) (lf 1171597) (lf 1171597)) (node (lf 35738221912093) (lf 860278798225293332) (lf 35738221912093) (lf 35738221912093)) (node (lf 1876163) (lf 1098959680724140052) (lf 1876163) (lf 1876163)) (lf 3227941)) (node (node (lf 85837127663781805736280084) (lf 1135012667535654952) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 126458200121538) (lf 945860936248999974) (lf 126458200121538) (lf 126458200121538)) (node (lf 16846250155) (lf 882796790993584166) (lf 16846250155) (lf 16846250155)) (lf 3391835)) (node (node (lf 57727112241189) (lf 9150666019036560490540) (lf 57727112241189) (lf 57727112241189)) (node (lf 102158438020456222141603906) (lf 107764957970500) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712114405) (lf 891820483728162884) (lf 16712114405) (lf 16712114405)) (lf 963877533110681628)) (node (node (lf 11216124835161132335144) (lf 9298122896727891165262) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 67626072694859) (lf 990910678095855704) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056887) (lf 8560280160873489334360) (lf 1056887) (lf 1056887)) (lf 927848737836482614)))) (node (node (node (node (lf 286739) (lf 1080969474624847936) (lf 286739) (lf 286739)) (node (lf 16376103090) (lf 9298140915524447191126) (lf 16376103090) (lf 16376103090)) (node (lf 68725718605853) (lf 1099005865245966440) (lf 68725718605853) (lf 68725718605853)) (lf 9445859000902036996286)) (node (node (lf 1243008891726479364) (lf 1116978477548601372) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 16980091037) (lf 990896931314827284) (lf 16980091037) (lf 16980091037)) (node (lf 7852564549) (lf 1098971775351734308) (lf 7852564549) (lf 7852564549)) (lf 3359035)) (node (node (lf 221199) (lf 1135030259721961512) (lf 221199) (lf 221199)) (node (lf 12175328513094792527882) (lf 105014769844266) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040943791) (lf 93465736773674) (lf 16040943791) (lf 16040943791)) (lf 3244397)) (node (node (lf 3020251173) (lf 8855274924974350483510) (lf 3020251173) (lf 3020251173)) (node (lf 64327135158341) (lf 1004418178912763974) (lf 64327135158341) (lf 64327135158341)) (node (lf 66527500640313) (lf 8117540277710028996676) (lf 66527500640313) (lf 66527500640313)) (lf 123156241842216))) (node (node (node (lf 2885787659) (lf 123158389325908) (lf 2885787659) (lf 2885787659)) (node (lf 66524279136297) (lf 860268902083624972) (lf 66524279136297) (lf 66524279136297)) (node (lf 794719) (lf 7969939272735994298380) (lf 794719) (lf 794719)) (lf 17249018097)) (node (node (lf 12282159251) (lf 1008900880973791272) (lf 12282159251) (lf 12282159251)) (node (lf 12953567420) (lf 107758515421220) (lf 12953567420) (lf 12953567420)) (node (lf 15638257831) (lf 103361341259812) (lf 15638257831) (lf 15638257831)) (lf 3162439)) (node (node (lf 6509830173) (lf 819749695819005996) (lf 6509830173) (lf 6509830173)) (node (lf 14765605004) (lf 107758515421240) (lf 14765605004) (lf 14765605004)) (node (lf 17181843694) (lf 1044942872669356088) (lf 17181843694) (lf 17181843694)) (lf 3506553)) (node (node (lf 59926403915789) (lf 9150593966940080570422) (lf 59926403915789) (lf 59926403915789)) (node (lf 103367511432038939215052822) (lf 1044946171204460618) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389615707) (lf 972886378411655238) (lf 8389615707) (lf 8389615707)) (lf 107213927120940))) (node (node (node (lf 1155211) (lf 1080987068958376032) (lf 1155211) (lf 1155211)) (node (lf 102816351084699) (lf 972854491702034444) (lf 102816351084699) (lf 102816351084699)) (node (lf 140752589668572) (lf 7748515297854340235284) (lf 140752589668572) (lf 140752589668572)) (lf 3277077)) (node (node (lf 14698127515) (lf 1008906378532012072) (lf 14698127515) (lf 14698127515)) (node (lf 5839118407) (lf 14966161444) (lf 5839118407) (lf 5839118407)) (node (lf 131957033582820) (lf 127550328799268) (lf 131957033582820) (lf 131957033582820)) (lf 3293521)) (node (node (lf 56628540203047) (lf 1008900880974118956) (lf 56628540203047) (lf 56628540203047)) (node (lf 6510223439) (lf 945860937725395004) (lf 6510223439) (lf 6510223439)) (node (lf 68727597867123) (lf 7969876248729490063420) (lf 68727597867123) (lf 68727597867123)) (lf 13086916643)) (node (node (lf 1071961176664260750) (lf 9150593972437638709312) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8120901719) (lf 972892974609006674) (lf 8120901719) (lf 8120901719)) (node (lf 114852675792889672658419772) (lf 1044953867785797712) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 107214061338670))) (node (node (node (lf 3422724115) (lf 6715389547731715719196) (lf 3422724115) (lf 3422724115)) (node (lf 12953559227) (lf 860290892853379092) (lf 12953559227) (lf 12953559227)) (node (lf 1892547) (lf 9003001981259928535060) (lf 1892547) (lf 1892547)) (lf 3162407)) (node (node (lf 103914386186389) (lf 1117005965339246632) (lf 103914386186389) (lf 103914386186389)) (node (lf 7047012421) (lf 1044940128051331110) (lf 7047012421) (lf 7047012421)) (node (lf 13429734148749317144620) (lf 1044926379994841126) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3293533)) (node (node (lf 3825541157) (lf 7600923345159537033262) (lf 3825541157) (lf 3825541157)) (node (lf 102158438020456222074355730) (lf 1004418178778546244) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147507) (lf 8560181070686570725444) (lf 8121147507) (lf 8121147507)) (lf 1116999920441557020)) (node (node (lf 11289920815357227327522) (lf 9150593980134220103758) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 138003542139091) (lf 1044957723592818776) (lf 138003542139091) (lf 138003542139091)) (lf 974943) (lf 1080971125167358006)))) (node (node (node (node (lf 1597579) (lf 113262784577614) (lf 1597579) (lf 1597579)) (node (lf 31339772796967) (lf 8855446081551400173658) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718556701) (lf 134155384815724) (lf 68725718556701) (lf 68725718556701)) (lf 8658067553)) (node (node (lf 10182981046450943836164) (lf 8265123215508996046876) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 516155) (lf 105013293449236) (lf 516155) (lf 516155)) (node (lf 15638241477) (lf 5369167908) (lf 15638241477) (lf 15638241477)) (lf 3350935)) (node (node (lf 86441664369572614215221262) (lf 6715398563727063498796) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15772278987) (lf 1004411580500721714) (lf 15772278987) (lf 15772278987)) (node (lf 8855513644349823500462) (lf 7969840214434912895026) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3482023)) (node (node (lf 33538124898341) (lf 8855301946572114755638) (lf 33538124898341) (lf 33538124898341)) (node (lf 64327672078421) (lf 1004423676470984774) (lf 64327672078421) (lf 64327672078421)) (node (lf 113643491687329514818043960) (lf 9003002007648207601732) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 136350381572136))) (node (node (node (lf 10403029131) (lf 981902379597906006) (lf 10403029131) (lf 10403029131)) (node (lf 1405189058262908968) (lf 860285394758287372) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 1843423) (lf 891794094777729044) (lf 1843423) (lf 1843423)) (lf 17248952513)) (node (node (lf 1777815) (lf 819750793317302312) (lf 1777815) (lf 1777815)) (node (lf 565315) (lf 12818448420) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 972885277557686308) (lf 16577781927) (lf 16577781927)) (lf 3162443)) (node (node (lf 352291) (lf 8855274919476792344620) (lf 352291) (lf 352291)) (node (lf 44535523139655) (lf 14965932088) (lf 44535523139655) (lf 44535523139655)) (node (lf 7852679251) (lf 972886377069330488) (lf 7852679251) (lf 7852679251)) (lf 3375485)) (node (node (lf 12617883818) (lf 8265105217603160948794) (lf 12617883818) (lf 12617883818)) (node (lf 135804116164807) (lf 1099000918181838922) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980598971) (lf 1098987168515063878) (lf 16980598971) (lf 16980598971)) (lf 1080971124496269356))) (node (node (node (lf 1171471) (lf 1135030264486920288) (lf 1171471) (lf 1171471)) (node (lf 9224227823600260169882) (lf 1044957718492545036) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942181) (lf 7748524305053594992660) (lf 942181) (lf 942181)) (lf 3375389)) (node (node (lf 14698111115) (lf 1135009369000722472) (lf 14698111115) (lf 14698111115)) (node (lf 5839052807) (lf 860280998456541222) (lf 5839052807) (lf 5839052807)) (node (lf 1925227) (lf 990910671452045348) (lf 1925227) (lf 1925227)) (lf 3277139)) (node (node (lf 88859811120682653817520134) (lf 8265105209906579554348) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1513271053890756686) (lf 1044938474623066172) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 66528306045013) (lf 7969903270327254335548) (lf 66528306045013) (lf 66528306045013)) (lf 878296495806578716)) (node (node (lf 7583686701) (lf 981897974504915022) (lf 7583686701) (lf 7583686701)) (node (lf 8120967257) (lf 1044950569250971730) (lf 8120967257) (lf 8120967257)) (node (lf 141304224522429) (lf 1099005860212703312) (lf 141304224522429) (lf 141304224522429)) (lf 1080959579020197934))) (node (node (node (lf 10403094675) (lf 8855211860285916020764) (lf 10403094675) (lf 10403094675)) (node (lf 12685107357) (lf 891817739512496148) (lf 12685107357) (lf 12685107357)) (node (lf 1990851) (lf 91264834125860) (lf 1990851) (lf 1990851)) (lf 3309867)) (node (node (lf 121508719730837) (lf 123151745450024) (lf 121508719730837) (lf 121508719730837)) (node (lf 5973352517) (lf 1098983323579875366) (lf 5973352517) (lf 5973352517)) (node (lf 1957999) (lf 7969876236634862157862) (lf 1957999) (lf 1957999)) (lf 3440993)) (node (node (lf 1400875) (lf 8265006131814288850990) (lf 1400875) (lf 1400875)) (node (lf 1089990970954113218) (lf 1004423676336767044) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7986798647) (lf 7748542345840383574084) (lf 7986798647) (lf 7986798647)) (lf 94562496643112)) (node (node (lf 12282388627) (lf 1008923970718318676) (lf 12282388627) (lf 12282388627)) (node (lf 120410684874907) (lf 1098997064119607384) (lf 120410684874907) (lf 120410684874907)) (lf 2105583) (lf 107214866645050)))) (node (node (node (node (lf 1409392645) (lf 1008919579315667022) (lf 1409392645) (lf 1409392645)) (node (lf 100617327796375) (lf 9298240000213807661152) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980353243) (lf 846753699786424332) (lf 16980353243) (lf 16980353243)) (lf 8658034753)) (node (node (lf 1286293) (lf 783720896249823272) (lf 1286293) (lf 1286293)) (node (lf 1564859) (lf 105014500835364) (lf 1564859) (lf 1564859)) (node (lf 7047274567) (lf 134148203675684) (lf 7047274567) (lf 7047274567)) (lf 3506497)) (node (node (lf 1826971) (lf 783720898799976492) (lf 1826971) (lf 1826971)) (node (lf 8634058124478159274122) (lf 972882534818578482) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129722695761) (lf 7969885250431186681906) (lf 62129722695761) (lf 62129722695761)) (lf 3277173)) (node (node (lf 59926403964941) (lf 981884780365381686) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327672045637) (lf 1098987168514957382) (lf 64327672045637) (lf 64327672045637)) (node (lf 141303956283609) (lf 945864778902536262) (lf 141303956283609) (lf 141303956283609)) (lf 878297596391964716))) (node (node (node (lf 11476885643) (lf 1117010368419266646) (lf 11476885643) (lf 11476885643)) (node (lf 67624059232307) (lf 891817738975625228) (lf 67624059232307) (lf 67624059232307)) (node (lf 1843297) (lf 882786895388934164) (lf 1843297) (lf 1843297)) (lf 3187075)) (node (node (lf 1946378259) (lf 95663149137960) (lf 1946378259) (lf 1946378259)) (node (lf 1614019) (lf 118760074313764) (lf 1614019) (lf 1614019)) (node (lf 8121098345) (lf 945864778902454308) (lf 8121098345) (lf 8121098345)) (lf 3293515)) (node (node (lf 1466531) (lf 7896071249239915102252) (lf 1466531) (lf 1466531)) (node (lf 131405532717255) (lf 120959097602104) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846332147) (lf 118753162035256) (lf 16846332147) (lf 16846332147)) (lf 3506557)) (node (node (lf 12617883788) (lf 8855365002464456196160) (lf 12617883788) (lf 12617883788)) (node (lf 9076798002144061571222) (lf 118760074313808) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846119099) (lf 8117513259410799607882) (lf 16846119099) (lf 16846119099)) (lf 1135014320024813612))) (node (node (node (lf 1695887) (lf 774704900767809564) (lf 1695887) (lf 1695887)) (node (lf 68723839311931) (lf 1099000914021089292) (lf 68723839311931) (lf 68723839311931)) (node (lf 106994141370981130044981282) (lf 7969903248337021779988) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359007)) (node (node (lf 33537050976269) (lf 981890277923356712) (lf 33537050976269) (lf 33537050976269)) (node (lf 127008023109831) (lf 891817740720455718) (lf 127008023109831) (lf 127008023109831)) (node (lf 8255266891) (lf 120953527566372) (lf 8255266891) (lf 8255266891)) (lf 3408215)) (node (node (lf 126456052375714) (lf 8855419034664868462636) (lf 126456052375714) (lf 126456052375714)) (node (lf 63228026200147) (lf 1004411581708681284) (lf 63228026200147) (lf 63228026200147)) (node (lf 16712114419) (lf 7969939299124273365052) (lf 16712114419) (lf 16712114419)) (lf 878304192388087836)) (node (node (lf 4362444841) (lf 8043744299713359953998) (lf 4362444841) (lf 4362444841)) (node (lf 16711950553) (lf 122609640243282) (lf 16711950553) (lf 16711950553)) (node (lf 9445872513900345000124) (lf 972892975481421906) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 1135002774548742190))) (node (node (node (lf 14161207443) (lf 6863008536317934354460) (lf 14161207443) (lf 14161207443)) (node (lf 139100906021021) (lf 909808494965243924) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876069) (lf 93462246801444) (lf 1876069) (lf 1876069)) (lf 3227955)) (node (node (lf 990895282651873420) (lf 1008923970718318632) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1477237858288402502) (lf 882810541734133802) (lf 1477237858288402502) (lf 1477237858288402502)) (node (lf 7449927759) (lf 91266713518118) (lf 7449927759) (lf 7449927759)) (lf 3539297)) (node (node (lf 90068884532266470469812234) (lf 8855364992568851546158) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8929206034056095482002) (lf 107759388057668) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880279) (lf 945863679390908484) (lf 16577880279) (lf 16577880279)) (lf 100066497314856)) (node (node (lf 102816619585683) (lf 1135026961187029076) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956933029609626) (lf 120959097733212) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2056431) (lf 1080971125435793466))))) (node (node (node (node (node (lf 90119) (lf 963877535526600768) (lf 90119) (lf 90119)) (node (lf 16443138197) (lf 8265123247394833252438) (lf 16443138197) (lf 16443138197)) (node (lf 53332555816989) (lf 1099000919389798492) (lf 53332555816989) (lf 53332555816989)) (lf 2023615)) (node (node (lf 1220629) (lf 8855364982673246896156) (lf 1220629) (lf 1220629)) (node (lf 139101174472861) (lf 1004418175557320724) (lf 139101174472861) (lf 139101174472861)) (node (lf 7852630117) (lf 972870983906312228) (lf 7852630117) (lf 7852630117)) (lf 3424567)) (node (node (lf 516129) (lf 1080983764853276712) (lf 516129) (lf 516129)) (node (lf 58829979607051) (lf 1004423674591936554) (lf 58829979607051) (lf 58829979607051)) (node (lf 16175194319) (lf 846770195682263082) (lf 16175194319) (lf 16175194319)) (lf 3211625)) (node (node (lf 8633913990596238000266) (lf 9150666020136072118318) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 51132995625029) (lf 909835982755938374) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528306077785) (lf 8117513256112264724548) (lf 66528306077785) (lf 66528306077785)) (lf 113262784528424))) (node (node (node (lf 4630814725) (lf 117660831105108) (lf 4630814725) (lf 4630814725)) (node (lf 9076653868811560468630) (lf 115461539487826) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980353181) (lf 76973062160396) (lf 16980353181) (lf 16980353181)) (lf 17249050865)) (node (node (lf 1237139) (lf 94563637493800) (lf 1237139) (lf 1237139)) (node (lf 4362543137) (lf 14965735460) (lf 4362543137) (lf 4362543137)) (node (lf 16040927463) (lf 972880879511109668) (lf 16040927463) (lf 16040927463)) (lf 3260741)) (node (node (lf 1826959) (lf 9150368781461153497132) (lf 1826959) (lf 1826959)) (node (lf 14765605060) (lf 105015306715186) (lf 14765605060) (lf 14765605060)) (node (lf 140753663541480) (lf 107757508788280) (lf 140753663541480) (lf 140753663541480)) (lf 3408249)) (node (node (lf 7315365933) (lf 8043744286519220420662) (lf 7315365933) (lf 7315365933)) (node (lf 1761367) (lf 972888576562495562) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284696) (lf 9002956972751445442630) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 864785690951942188))) (node (node (node (lf 9887652997285959254020) (lf 1117012567442522202) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 103916399648939) (lf 945832893937762316) (lf 103916399648939) (lf 103916399648939)) (node (lf 106390194929471083827036192) (lf 7305793440084505690132) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3260685)) (node (node (lf 10537361555) (lf 1135002771930857512) (lf 10537361555) (lf 10537361555)) (node (lf 11953940565910645915652) (lf 127550328922148) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136905372803303) (lf 972888576092618788) (lf 136905372803303) (lf 136905372803303)) (lf 3490127)) (node (node (lf 10773348923200854310916) (lf 9298023798844391161900) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1071978770998050958) (lf 134153237332024) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16309182643) (lf 1044953867785797688) (lf 16309182643) (lf 16309182643)) (lf 3441023)) (node (node (lf 131403384938639) (lf 8265105220901695832128) (lf 131403384938639) (lf 131403384938639)) (node (lf 5973401685) (lf 134148203872319) (lf 5973401685) (lf 5973401685)) (node (lf 68727329235005) (lf 1044950569250865232) (lf 68727329235005) (lf 68727329235005)) (lf 878307492130979886))) (node (node (node (lf 1163404) (lf 1080949679992406044) (lf 1163404) (lf 1163404)) (node (lf 68723839311917) (lf 860280997248581652) (lf 68723839311917) (lf 68723839311917)) (node (lf 1876131) (lf 7969939277134040809492) (lf 1876131) (lf 1876131)) (lf 3260709)) (node (node (lf 85837127663781805736280076) (lf 113255335444520) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1035945575865442498) (lf 972882534013272102) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15772246187) (lf 891803990382542886) (lf 15772246187) (lf 15772246187)) (lf 3490139)) (node (node (lf 3825541159) (lf 9298239971626505338924) (lf 3825541159) (lf 3825541159)) (node (lf 102157552558725185994768402) (lf 122608700489796) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16980549861) (lf 7748524331441874059332) (lf 16980549861) (lf 16980549861)) (lf 981891931620196380)) (node (node (lf 1369155863667114024) (lf 8265123242996786741326) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 104576584825608357357961242) (lf 990910671653404760) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056863) (lf 990910672525819992) (lf 1056863) (lf 1056863)) (lf 107214598209590)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080971125838446656) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16376021140) (lf 8855446079352376918102) (lf 16376021140) (lf 16376021140)) (node (lf 68725987057749) (lf 1099005860212703327) (lf 68725987057749) (lf 68725987057749)) (lf 2105473)) (node (node (lf 10182981046450943836164) (lf 1134992876326518812) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 139100905906333) (lf 1044940126843371540) (lf 139100905906333) (lf 139100905906333)) (node (lf 7852564517) (lf 103358120001572) (lf 7852564517) (lf 7852564517)) (lf 3391803)) (node (node (lf 778267) (lf 1117024657037197352) (lf 778267) (lf 778267)) (node (lf 12175328519691862294538) (lf 1098983323848310826) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040911055) (lf 8117540263416377835562) (lf 16040911055) (lf 16040911055)) (lf 3342701)) (node (node (lf 4094009387) (lf 9150422830154240180278) (lf 4094009387) (lf 4094009387)) (node (lf 46734814781461) (lf 972886377539240006) (lf 46734814781461) (lf 46734814781461)) (node (lf 113643749955258445950943320) (lf 8560262135479863541828) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 123158389325864))) (node (node (node (lf 5033271307) (lf 131954482479188) (lf 5033271307) (lf 5033271307)) (node (lf 66524816023593) (lf 105012755988492) (lf 66524816023593) (lf 66524816023593)) (node (lf 778331) (lf 9002956940865608237068) (lf 778331) (lf 778331)) (lf 17249018081)) (node (node (lf 14429642899) (lf 1080958476085461032) (lf 14429642899) (lf 14429642899)) (node (lf 140750441922748) (lf 122608700391460) (lf 140750441922748) (lf 140750441922748)) (node (lf 16040911047) (lf 1098981670956531748) (lf 16040911047) (lf 16040911047)) (lf 3424585)) (node (node (lf 6510092321) (lf 8855256905078282829868) (lf 6510092321) (lf 6510092321)) (node (lf 120959836651660) (lf 122608700391480) (lf 120959836651660) (lf 120959836651660)) (node (lf 140753663541480) (lf 1098986069003108408) (lf 140753663541480) (lf 140753663541480)) (lf 3539321)) (node (node (lf 59927477723149) (lf 864793388674187322) (lf 59927477723149) (lf 59927477723149)) (node (lf 119311441748167) (lf 1044957722653294666) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389615675) (lf 9002983994349209714758) (lf 8389615675) (lf 8389615675)) (lf 981891932693938220))) (node (node (node (lf 1286285) (lf 1117015863829921888) (lf 1286285) (lf 1286285)) (node (lf 9224227824150620029098) (lf 990896930777956364) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 140752589668568) (lf 7969876226739257507860) (lf 140752589668568) (lf 140752589668568)) (lf 3293461)) (node (node (lf 12550627475) (lf 1080963973643681832) (lf 12550627475) (lf 12550627475)) (node (lf 6912860231) (lf 134153237332004) (lf 6912860231) (lf 6912860231)) (node (lf 136355080093924) (lf 7248412708) (lf 136355080093924) (lf 136355080093924)) (lf 3342673)) (node (node (lf 88858040197222780681601030) (lf 1080958476085788716) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7583965263) (lf 945859282216828988) (lf 7583965263) (lf 7583965263)) (node (lf 66528306159701) (lf 882808888305942588) (lf 66528306159701) (lf 66528306159701)) (lf 136352529055779)) (node (node (lf 1071961176664227982) (lf 9150666030031676768320) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510288981) (lf 990907379560972370) (lf 6510288981) (lf 6510288981)) (node (lf 114852675792889672658288700) (lf 118754504278096) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 963877534318641198))) (node (node (node (lf 5570207763) (lf 7084324429206577840156) (lf 5570207763) (lf 5570207763)) (node (lf 106115557187757) (lf 882810540257738772) (lf 106115557187757) (lf 106115557187757)) (node (lf 1892515) (lf 9003056024455457079316) (lf 1892515) (lf 1892515)) (lf 3211559)) (node (node (lf 121506572230805) (lf 1135020364117164072) (lf 121506572230805) (lf 121506572230805)) (node (lf 5973352519) (lf 1044926379995160614) (lf 5973352519) (lf 5973352519)) (node (lf 13429788193594314407980) (lf 91266713321510) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3318163)) (node (node (lf 7046766629) (lf 864786791604420654) (lf 7046766629) (lf 7046766629)) (node (lf 133605361377491) (lf 972885278027612228) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147495) (lf 891820485607211076) (lf 8121147495) (lf 8121147495)) (lf 1135014318951071772)) (node (node (lf 11289920813158002606098) (lf 9298167932724164952142) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 121510733439131) (lf 118760074477656) (lf 121510733439131) (lf 121510733439131)) (lf 115457138689183988937637950) (lf 1135014320695902262)))) (node (node (node (node (lf 1335443) (lf 963883583041880142) (lf 1335443) (lf 1335443)) (node (lf 93694038668630720082395158) (lf 9150593986731289870426) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12839492374438441861204) (lf 7969660049559096819724) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 8658067521)) (node (node (lf 1243039678521843716) (lf 9298140883638609985564) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 516151) (lf 1098983322371915796) (lf 516151) (lf 516151)) (node (lf 16443547845) (lf 118753161838628) (lf 16443547845) (lf 16443547845)) (lf 3375425)) (node (node (lf 1269911) (lf 6862972516317008347180) (lf 1269911) (lf 1269911)) (node (lf 13893197963) (lf 122607492530226) (lf 13893197963) (lf 13893197963)) (node (lf 1974385) (lf 882803388868755506) (lf 1974385) (lf 1974385)) (lf 3506545)) (node (node (lf 24741897609229) (lf 9150449851752004452406) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327403610181) (lf 1044943972181205062) (lf 64327403610181) (lf 64327403610181)) (node (lf 113643749955258445145505848) (lf 9003056050843736145988) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 136352529055784))) (node (node (node (lf 11476770955) (lf 1008923975214694486) (lf 11476770955) (lf 11476770955)) (node (lf 1405189058732695592) (lf 105012756152332) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 1827035) (lf 972858889278357524) (lf 1827035) (lf 1827035)) (lf 17248821441)) (node (node (lf 1777813) (lf 837765192095219752) (lf 1777813) (lf 1777813)) (node (lf 581699) (lf 115461539381284) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 1044942872669356068) (lf 15503777959) (lf 15503777959)) (lf 3195211)) (node (node (lf 417827) (lf 9297996777246626889772) (lf 417827) (lf 417827)) (node (lf 61028197556295) (lf 115461539381304) (lf 61028197556295) (lf 61028197556295)) (node (lf 7852679219) (lf 1044943972181000248) (lf 7852679219) (lf 7852679219)) (lf 3391869)) (node (node (lf 11611226252) (lf 8265123232001670463546) (lf 11611226252) (lf 11611226252)) (node (lf 118211661586583) (lf 115461539381328) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846315739) (lf 945866977925791818) (lf 16846315739) (lf 16846315739)) (lf 1116987276527599660))) (node (node (node (lf 5301985295) (lf 1117024662070427760) (lf 5301985295) (lf 5301985295)) (node (lf 1548349) (lf 76973062479884) (lf 1548349) (lf 1548349)) (node (lf 876647) (lf 7969885233938512265236) (lf 876647) (lf 876647)) (lf 3391773)) (node (node (lf 14698373275) (lf 927847081589604392) (lf 14698373275) (lf 14698373275)) (node (lf 56630687948871) (lf 860285396503117862) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315742795) (lf 1044953867785797668) (lf 7315742795) (lf 7315742795)) (lf 3293523)) (node (node (lf 100067236438178) (lf 8855401020266358947884) (lf 100067236438178) (lf 100067236438178)) (node (lf 1728595) (lf 1044957721713770556) (lf 1728595) (lf 1728595)) (node (lf 112434676557187077582389332) (lf 909830486070214716) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 783715955829489692)) (node (node (lf 4362461225) (lf 1008919572671791182) (lf 4362461225) (lf 4362461225)) (node (lf 136904298930391) (lf 1044957723190165586) (lf 136904298930391) (lf 136904298930391)) (node (lf 139104664395965) (lf 134148204101712) (lf 139104664395965) (lf 139104664395965)) (lf 1080971124630487086))) (node (node (node (lf 12013707411) (lf 9297933718055750565916) (lf 12013707411) (lf 12013707411)) (node (lf 16980091067) (lf 891794096455729172) (lf 16980091067) (lf 16980091067)) (node (lf 1990819) (lf 972868784883023908) (lf 1990819) (lf 1990819)) (lf 3244337)) (node (node (lf 121508719730829) (lf 131948912214056) (lf 121508719730829) (lf 121508719730829)) (node (lf 7047094341) (lf 1099000915765919782) (lf 7047094341) (lf 7047094341)) (node (lf 7584211023) (lf 8560172046994641551398) (lf 7584211023) (lf 7584211023)) (lf 3473761)) (node (node (lf 32438747504683) (lf 8855301942174068244526) (lf 32438747504683) (lf 32438747504683)) (node (lf 981902380672499858) (lf 1044942872669577284) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986667575) (lf 7969903274725300846660) (lf 7986667575) (lf 7986667575)) (lf 107213926793256)) (node (node (lf 16308953267) (lf 1008926169741606996) (lf 16308953267) (lf 16308953267)) (node (lf 9224371956933029675210) (lf 1044956072647655516) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2105567) (lf 963877535123947578)))) (node (node (node (node (lf 2483134469) (lf 1080977173353726030) (lf 2483134469) (lf 2483134469)) (node (lf 855784546461073558) (lf 105014769737770) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14832853149) (lf 76971182948364) (lf 14832853149) (lf 14832853149)) (lf 8657969249)) (node (node (lf 1237015) (lf 819749693805658152) (lf 1237015) (lf 1237015)) (node (lf 1564855) (lf 105014769303588) (lf 1564855) (lf 1564855)) (node (lf 7047274535) (lf 882808885621522468) (lf 7047274535) (lf 7047274535)) (lf 3522881)) (node (node (lf 1237135) (lf 7895990184446622285868) (lf 1237135) (lf 1237135)) (node (lf 14832722117) (lf 972875382422962226) (lf 14832722117) (lf 14832722117)) (node (lf 7584194665) (lf 945853783786258482) (lf 7584194665) (lf 7584194665)) (lf 3309941)) (node (node (lf 4094009381) (lf 1008906378532257846) (lf 4094009381) (lf 4094009381)) (node (lf 51132995510293) (lf 1099000917913403462) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905641238745) (lf 972886377069412422) (lf 136905641238745) (lf 136905641238745)) (lf 837764099630121004))) (node (node (node (lf 13624369291) (lf 1135024766928781398) (lf 13624369291) (lf 13624369291)) (node (lf 67624059232299) (lf 891789698409218060) (lf 67624059232299) (lf 67624059232299)) (node (lf 106390194929471084095537232) (lf 945837291111645204) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3219847)) (node (node (lf 1946378251) (lf 963865983540641832) (lf 1946378251) (lf 1946378251)) (node (lf 1630403) (lf 118753631862820) (lf 1630403) (lf 1630403)) (node (lf 66528037642281) (lf 972886377069330468) (lf 66528037642281) (lf 66528037642281)) (lf 3342667)) (node (node (lf 10773096719422698307588) (lf 8043645201829859950636) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 113813078204559) (lf 127556167467064) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662547) (lf 127550328799288) (lf 16443662547) (lf 16443662547)) (lf 3539325)) (node (node (lf 1433647) (lf 1008911876090396736) (lf 1433647) (lf 1433647)) (node (lf 9076798002144061472918) (lf 122610042732624) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9298289549712696230074) (lf 9002983996548232970314) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 819750800632234030))) (node (node (node (lf 11745222795) (lf 783712100156768284) (lf 11745222795) (lf 11745222795)) (node (lf 33539064438813) (lf 105013292859412) (lf 33539064438813) (lf 33539064438813)) (node (lf 1892581) (lf 945837291111841812) (lf 1892581) (lf 1892581)) (lf 3522847)) (node (node (lf 51129237020685) (lf 1008911876090232872) (lf 51129237020685) (lf 51129237020685)) (node (lf 1035945575865442498) (lf 909832139229970470) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7181262891) (lf 127550597431332) (lf 7181262891) (lf 7181262891)) (lf 3424599)) (node (node (lf 1035927981531652258) (lf 8855446056262632734764) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 50033483997203) (lf 909834889686761540) (lf 50033483997203) (lf 50033483997203)) (node (lf 16980549875) (lf 972880880853516348) (lf 16980549875) (lf 16980549875)) (lf 878307490923020316)) (node (node (lf 7583670313) (lf 8265105228598277226574) (lf 7583670313) (lf 7583670313)) (node (lf 136354476007638) (lf 1098993770618060882) (lf 136354476007638) (lf 136354476007638)) (node (lf 1153060609606779068) (lf 9002984000946279481426) (lf 1153060609606779068) (lf 1153060609606779068)) (lf 1135014320159031342))) (node (node (node (lf 12013756563) (lf 9150404801462079504412) (lf 12013756563) (lf 12013756563)) (node (lf 12953559213) (lf 105013293219860) (lf 12953559213) (lf 12953559213)) (node (lf 7315726437) (lf 846770192460890148) (lf 7315726437) (lf 7315726437)) (lf 3277107)) (node (node (lf 990895282651824268) (lf 1080981565829988392) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1477237858288402500) (lf 945860936517435434) (lf 1477237858288402500) (lf 1477237858288402500)) (node (lf 7449927727) (lf 1044926380263669798) (lf 7449927727) (lf 7449927727)) (lf 3162467)) (node (node (lf 102816082665643) (lf 1080959575597416494) (lf 102816082665643) (lf 102816082665643)) (node (lf 51133264076883) (lf 122608700719172) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577880247) (lf 972885277557784644) (lf 16577880247) (lf 16577880247)) (lf 107214597963816)) (node (node (lf 133602945163411) (lf 1080987063388209236) (lf 133602945163411) (lf 133602945163411)) (node (lf 9224371956382669815962) (lf 120953527591004) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2056415) (lf 1116999922454822970))))) (node (node (node (node (node (lf 155655) (lf 981891934036115520) (lf 155655) (lf 155655)) (node (lf 16443220117) (lf 8855419057754612645974) (lf 16443220117) (lf 16443220117)) (node (lf 68725718605909) (lf 127550597431391) (lf 68725718605909) (lf 68725718605909)) (lf 1958111)) (node (node (lf 46731190509587) (lf 981870486714220572) (lf 46731190509587) (lf 46731190509587)) (node (lf 12684992669) (lf 972882532805312532) (lf 12684992669) (lf 12684992669)) (node (lf 7315693637) (lf 1044928579017981988) (lf 7315693637) (lf 7315693637)) (lf 3211577)) (node (node (lf 778273) (lf 1080987063388209192) (lf 778273) (lf 778273)) (node (lf 12175328519692063694914) (lf 1044940128319766570) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175194287) (lf 891806190077001770) (lf 16175194287) (lf 16175194287)) (lf 3309929)) (node (node (lf 8633913991695749628042) (lf 9298239972726016966702) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327672045651) (lf 122608834707526) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528306077753) (lf 8560235113882099269700) (lf 66528306077753) (lf 66528306077753)) (lf 13086916648))) (node (node (node (lf 4765048839) (lf 119859854393428) (lf 4765048839) (lf 4765048839)) (node (lf 35737953558569) (lf 118760074371160) (lf 35737953558569) (lf 35737953558569)) (node (lf 1135030266232520860) (lf 846753703007846412) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 17249050849)) (node (node (lf 1499287) (lf 963864884028997672) (lf 1499287) (lf 1499287)) (node (lf 8657575993) (lf 105015977410596) (lf 8657575993) (lf 8657575993)) (node (lf 16577798375) (lf 990895278289027108) (lf 16577798375) (lf 16577798375)) (lf 3293509)) (node (node (lf 999903581216882830) (lf 9297942734051098345516) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 120959836651660) (lf 105015977410616) (lf 120959836651660) (lf 120959836651660)) (node (lf 140753663541480) (lf 945863679390810168) (lf 140753663541480) (lf 140753663541480)) (lf 3424633)) (node (node (lf 7315234829) (lf 8265105215404137693238) (lf 7315234829) (lf 7315234829)) (node (lf 48934106587207) (lf 990902975072010314) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153058410315186392) (lf 8117540278809540624454) (lf 1153058410315186392) (lf 1153058410315186392)) (lf 878307491996762156))) (node (node (node (lf 10537246859) (lf 1135026965952036954) (lf 10537246859) (lf 10537246859)) (node (lf 138001394393267) (lf 1004418175020449804) (lf 138001394393267) (lf 138001394393267)) (node (lf 1153045214564942040) (lf 7453367392674450538516) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3293453)) (node (node (lf 10537361547) (lf 864791188308672552) (lf 10537361547) (lf 10537361547)) (node (lf 15302435010) (lf 12818677796) (lf 15302435010) (lf 15302435010)) (node (lf 136905372803301) (lf 111057922768932) (lf 136905372803301) (lf 136905372803301)) (lf 3211601)) (node (node (lf 1368103) (lf 8265069181109560524844) (lf 1368103) (lf 1368103)) (node (lf 1071978770998018190) (lf 882810542942093372) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 9224480056519836713138) (lf 118754504278072) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3506559)) (node (node (lf 855780147877691534) (lf 8265123235300205346880) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6510288983) (lf 134155384815696) (lf 6510288983) (lf 6510288983)) (node (lf 68726792364093) (lf 1098993765584617552) (lf 68726792364093) (lf 68726792364093)) (lf 927848737299611694))) (node (node (node (lf 1204243) (lf 1116978477548240924) (lf 1204243) (lf 1204243)) (node (lf 68723839311901) (lf 860285395295158292) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925351) (lf 9002983966861419020308) (lf 1925351) (lf 1925351)) (lf 3309861)) (node (node (lf 85837127663780156267462668) (lf 1008919572671741992) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 5436399685) (lf 1004421475300212774) (lf 5436399685) (lf 5436399685)) (node (lf 68727060930605) (lf 91264834273318) (lf 68727060930605) (lf 68727060930605)) (lf 3244381)) (node (node (lf 7046766631) (lf 819750795330633774) (lf 7046766631) (lf 7046766631)) (node (lf 102158438002440724053245970) (lf 945863686705791044) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135043461982863588) (lf 7969885260326791331908) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 1008913529384468508)) (node (node (lf 1466419) (lf 9150566958536455831630) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357895706) (lf 1044953873624399960) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007735) (lf 9003002018643323879512) (lf 1007735) (lf 1007735)) (lf 963877534855512118)))) (node (node (node (node (lf 1204363) (lf 1116999922857476160) (lf 1204363) (lf 1204363)) (node (lf 16376103060) (lf 9150593984532266614870) (lf 16376103060) (lf 16376103060)) (node (lf 53332555767837) (lf 1099005867393450088) (lf 53332555767837) (lf 53332555767837)) (lf 8658067577)) (node (node (lf 1243039678521843730) (lf 8043744272225569259548) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 9298023808194401632412) (lf 1044916484390510612) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 6778560549) (lf 107756703383588) (lf 6778560549) (lf 6778560549)) (lf 3506491)) (node (node (lf 188431) (lf 1135039055815114792) (lf 188431) (lf 188431)) (node (lf 99740291233317385788735498) (lf 105015306289202) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911023) (lf 972870985248866346) (lf 16040911023) (lf 16040911023)) (lf 3285391)) (node (node (lf 3020251149) (lf 9297996782744185028662) (lf 3020251149) (lf 3020251149)) (node (lf 64327135158293) (lf 1004421477447696454) (lf 64327135158293) (lf 64327135158293)) (node (lf 113643749955258445950943288) (lf 972885278900027460) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 131952334995496))) (node (node (node (lf 5033517067) (lf 136352529055828) (lf 5033517067) (lf 5033517067)) (node (lf 1405158271937331240) (lf 860278797688422412) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 778327) (lf 9002983962463372509196) (lf 778327) (lf 778327)) (lf 17249018049)) (node (node (lf 14429905047) (lf 1116987273641295912) (lf 14429905047) (lf 14429905047)) (node (lf 17181450430) (lf 108858027065380) (lf 17181450430) (lf 17181450430)) (node (lf 16040911015) (lf 891820483057057828) (lf 16040911015) (lf 16040911015)) (lf 3457353)) (node (node (lf 303139) (lf 9150404810258172526636) (lf 303139) (lf 303139)) (node (lf 14765555852) (lf 108864469516344) (lf 14765555852) (lf 14765555852)) (node (lf 17181843688) (lf 108857020432440) (lf 17181843688) (lf 17181843688)) (lf 3187075)) (node (node (lf 103915460059277) (lf 8265069188806141919290) (lf 103915460059277) (lf 103915460059277)) (node (lf 135804250415303) (lf 111057922941002) (lf 135804250415303) (lf 135804250415303)) (node (lf 8255135803) (lf 9003002008747719229510) (lf 8255135803) (lf 8255135803)) (lf 1008900885470511148))) (node (node (node (lf 1417357) (lf 1117015865977405536) (lf 1417357) (lf 1417357)) (node (lf 9224227824150620029082) (lf 1004423672578670604) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843877) (lf 8560172037099036901396) (lf 843877) (lf 843877)) (lf 3326229)) (node (node (lf 14698111123) (lf 864793387331960872) (lf 14698111123) (lf 14698111123)) (node (lf 5302181895) (lf 134148203995172) (lf 5302181895) (lf 5302181895)) (node (lf 136355549880550) (lf 134148203872292) (lf 136355549880550) (lf 136355549880550)) (lf 3162451)) (node (node (lf 88859811120685952419553314) (lf 1116987273641623596) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 62128917192783) (lf 972882535489667132) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727597867109) (lf 7969885255928744820796) (lf 68727597867109) (lf 68727597867109)) (lf 138551552344099)) (node (node (lf 3154485289) (lf 9298239982621621616704) (lf 3154485289) (lf 3154485289)) (node (lf 66526963769429) (lf 990907373118521426) (lf 66526963769429) (lf 66526963769429)) (node (lf 114852675792889672121417788) (lf 1098997064119550032) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 1008901984982138926))) (node (node (node (lf 5570453523) (lf 774704903452196892) (lf 5570453523) (lf 5570453523)) (node (lf 139101174472891) (lf 882786897200971796) (lf 139101174472891) (lf 139101174472891)) (node (lf 1990891) (lf 91263223513124) (lf 1990891) (lf 1990891)) (lf 3162411)) (node (node (lf 103914386186381) (lf 117653516222504) (lf 103914386186381) (lf 103914386186381)) (node (lf 7047094343) (lf 1044957720237375526) (lf 7047094343) (lf 7047094343)) (node (lf 13429788191944845590572) (lf 846767996659007526) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3375457)) (node (node (lf 57728185999397) (lf 7896071250339426730030) (lf 57728185999397) (lf 57728185999397)) (node (lf 120410953375891) (lf 1004421477313478724) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121147479) (lf 9002902928456405270596) (lf 8121147479) (lf 8121147479)) (lf 94560953106467)) (node (node (lf 11289920815357025861650) (lf 9298276019115222040654) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 138003542139083) (lf 118754504335448) (lf 138003542139083) (lf 138003542139083)) (lf 2105595) (lf 878307492936286266)))) (node (node (node (node (lf 1597587) (lf 981897981551394894) (lf 1597587) (lf 1597587)) (node (lf 93696104730989123407855638) (lf 9298167939321234718810) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12839492374438441811996) (lf 765688905285795852) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 8658034801)) (node (node (lf 10537312403) (lf 8855446047466539712540) (lf 10537312403) (lf 10537312403)) (node (lf 516143) (lf 1098959680724262932) (lf 516143) (lf 516143)) (node (lf 134155989721284) (lf 127550328602660) (lf 134155989721284) (lf 134155989721284)) (lf 3408193)) (node (node (lf 1269903) (lf 7084333445201925619756) (lf 1269903) (lf 1269903)) (node (lf 15772377291) (lf 945860937054306354) (lf 15772377291) (lf 15772377291)) (node (lf 62129856946281) (lf 7969876243231931924530) (lf 62129856946281) (lf 62129856946281)) (lf 3178869)) (node (node (lf 59926403964965) (lf 7896134305132256542774) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933972254741) (lf 1044957722384859206) (lf 48933972254741) (lf 48933972254741)) (node (lf 113643749955257345633878072) (lf 7748542346939895201862) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 138551552344104))) (node (node (node (lf 13624254603) (lf 1008923977362178134) (lf 13624254603) (lf 13624254603)) (node (lf 1531963) (lf 882810539720867852) (lf 1531963) (lf 1531963)) (node (lf 1827031) (lf 7231871355800711905300) (lf 1827031) (lf 1827031)) (lf 9482761497348356702400)) (node (node (lf 14496743572) (lf 864786790262095912) (lf 14496743572) (lf 14496743572)) (node (lf 614467) (lf 115455096930340) (lf 614467) (lf 614467)) (node (lf 1908841) (lf 107759387836452) (lf 1908841) (lf 1908841)) (lf 3244363)) (node (node (lf 1368227) (lf 7600923344060025405484) (lf 1368227) (lf 1368227)) (node (lf 100949364644900102929465358) (lf 118760074313784) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7718199347) (lf 1098987168514752568) (lf 7718199347) (lf 7718199347)) (lf 3416479)) (node (node (lf 103365704237196) (lf 7896134310629814681664) (lf 103365704237196) (lf 103365704237196)) (node (lf 9076798002144061571270) (lf 122609640030288) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846315707) (lf 1098989367538090058) (lf 16846315707) (lf 16846315707)) (lf 1116999921515298860))) (node (node (node (lf 1171595) (lf 1135039060579942512) (lf 1171595) (lf 1171595)) (node (lf 35738222026797) (lf 1098983321835044876) (lf 35738222026797) (lf 35738222026797)) (node (lf 942183) (lf 9002902902068126203924) (lf 942183) (lf 942183)) (lf 3490077)) (node (node (lf 8043618171440365453450) (lf 105558753935400) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 47834057990151) (lf 860290894061338662) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315742763) (lf 118754504278052) (lf 7315742763) (lf 7315742763)) (lf 3342675)) (node (node (lf 1035927981531652258) (lf 9150548925446248644652) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 50033618231379) (lf 1098983325056270396) (lf 50033618231379) (lf 50033618231379)) (node (lf 13724918087124272316500) (lf 972880879511273532) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 878297595318222876)) (node (node (lf 7583686697) (lf 1080977167783460942) (lf 7583686697) (lf 7583686697)) (node (lf 15101272279) (lf 115461539594322) (lf 15101272279) (lf 15101272279)) (node (lf 1153060609606975708) (lf 8117540285406610391122) (lf 1153060609606975708) (lf 1153060609606975708)) (lf 1116988376039227438))) (node (node (node (lf 14161191059) (lf 7084333436405832597532) (lf 14161191059) (lf 14161191059)) (node (lf 103916399599773) (lf 1004411578487455764) (lf 103916399599773) (lf 103916399599773)) (node (lf 1597603) (lf 1044926379994693668) (lf 1597603) (lf 1597603)) (lf 3162419)) (node (node (lf 846763051944411276) (lf 136347495596072) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 7047159877) (lf 860285396771553322) (lf 7047159877) (lf 7047159877)) (node (lf 7584210991) (lf 8560181054193896308774) (lf 7584210991) (lf 7584210991)) (lf 3490145)) (node (node (lf 32438747488267) (lf 9150449847353957941294) (lf 32438747488267) (lf 32438747488267)) (node (lf 1089988771729391762) (lf 1044957722250641476) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130775) (lf 8117477227315245695044) (lf 16712130775) (lf 16712130775)) (lf 95668450738216)) (node (node (lf 16308986035) (lf 1080983764853276756) (lf 16308986035) (lf 16308986035)) (node (lf 8191345281055680184474) (lf 1044956066809110620) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2105535) (lf 981891933633462330)))) (node (node (node (node (lf 4630618117) (lf 1117005968225271886) (lf 4630618117) (lf 4630618117)) (node (lf 1107989974220161190) (lf 105015306608690) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 139103053766813) (lf 1044912086343516172) (lf 139103053766813) (lf 139103053766813)) (lf 8657969217)) (node (node (lf 5838659603) (lf 837764092583575592) (lf 5838659603) (lf 5838659603)) (node (lf 1564847) (lf 105015306240036) (lf 1564847) (lf 1564847)) (node (lf 7449927751) (lf 891816085010481188) (lf 7449927751) (lf 7449927751)) (lf 3547567)) (node (node (lf 1564823) (lf 8043564137036567134252) (lf 1564823) (lf 1564823)) (node (lf 13624713357) (lf 990896933328093234) (lf 13624713357) (lf 13624713357)) (node (lf 7584194641) (lf 1044932977064804402) (lf 7584194641) (lf 7584194641)) (lf 3342709)) (node (node (lf 3020201997) (lf 1080963973643927606) (lf 3020201997) (lf 3020201997)) (node (lf 64327672045589) (lf 945866978798223434) (lf 64327672045589) (lf 64327672045589)) (node (lf 141303956185305) (lf 1044943972181082182) (lf 141303956185305) (lf 141303956185305)) (lf 878304193461829676))) (node (node (node (lf 13624500363) (lf 1008926174237950042) (lf 13624500363) (lf 13624500363)) (node (lf 94905178124558541550665770) (lf 909832137485139980) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 106389051217826615441096736) (lf 972858889278521364) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3260675)) (node (node (lf 3959660571) (lf 1008901980485435432) (lf 3959660571) (lf 3959660571)) (node (lf 1663171) (lf 120959097602084) (lf 1663171) (lf 1663171)) (node (lf 7584161833) (lf 1044943972181000228) (lf 7584161833) (lf 7584161833)) (lf 3359055)) (node (node (lf 10773348923201055662114) (lf 8265006130714777223212) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 131405532684431) (lf 127550328922168) (lf 131405532684431) (lf 131405532684431)) (node (lf 16443662515) (lf 972892974139195448) (lf 16443662515) (lf 16443662515)) (lf 3359103)) (node (node (lf 3154468903) (lf 1080969471202066496) (lf 3154468903) (lf 3154468903)) (node (lf 9076798001593970114710) (lf 122610311200848) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 9003002010946742485066) (lf 2072701) (lf 2072701)) (lf 878301994572759086))) (node (node (node (lf 13892706443) (lf 837755296490520604) (lf 13892706443) (lf 13892706443)) (node (lf 68723570860077) (lf 81370236092436) (lf 68723570860077) (lf 68723570860077)) (node (lf 1925349) (lf 972858889278717972) (lf 1925349) (lf 1925349)) (lf 3178789)) (node (node (lf 51131384569877) (lf 1080969471201902632) (lf 51131384569877) (lf 51131384569877)) (node (lf 117661570228418) (lf 105014501179430) (lf 117661570228418) (lf 117661570228418)) (node (lf 16040943787) (lf 134148204101668) (lf 16040943787) (lf 16040943787)) (lf 3490135)) (node (node (lf 2751782949) (lf 9150593961442522431532) (lf 2751782949) (lf 2751782949)) (node (lf 63227623530515) (lf 909834883244310596) (lf 63227623530515) (lf 63227623530515)) (node (lf 139104933028069) (lf 9002983988851651575868) (lf 139104933028069) (lf 139104933028069)) (lf 927848736091652124)) (node (node (lf 7583834157) (lf 8855401038958056620110) (lf 7583834157) (lf 7583834157)) (node (lf 1794139) (lf 1098993765584724050) (lf 1794139) (lf 1794139)) (node (lf 1139548161054572732) (lf 9003002015344788996178) (lf 1139548161054572732) (lf 1139548161054572732)) (lf 878304194132918326))) (node (node (node (lf 14161240211) (lf 8855301932278463594524) (lf 14161240211) (lf 14161240211)) (node (lf 12953559197) (lf 122605479264276) (lf 12953559197) (lf 12953559197)) (node (lf 7852597349) (lf 882798990016725028) (lf 7852597349) (lf 7852597349)) (lf 3309875)) (node (node (lf 270363) (lf 1117010363385823272) (lf 270363) (lf 270363)) (node (lf 1663051) (lf 972882534281707562) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 7231925411090868355114) (lf 7449731119) (lf 7449731119)) (lf 3309923)) (node (node (lf 102816082649227) (lf 8265105211006091182126) (lf 102816082649227) (lf 102816082649227)) (node (lf 48933972369477) (lf 1098986074036666436) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577781975) (lf 1044942872669454404) (lf 16577781975) (lf 16577781975)) (lf 105564055535656)) (node (node (lf 8929061901273685835922) (lf 1117015860944044116) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1810525) (lf 122610311331932) (lf 1810525) (lf 1810525)) (lf 2056383) (lf 1135014320964337722))))))
set_option maxRecDepth 524288 in
private def p22089 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x50a09fc12f027d0516097814483df04d40f741eb826a07aa1b3c2911bd50aa614882a8858b0acc16242d985720d9a15ac2b505b10d8e15c836286d70ae41b5436585720d921f3c42d07cd0cde218833682271a7c089469d8d3e1a72348c69f0d21195e37c86568d8b1be436246b18df21b92349c6f90d6119a634986688d031a4c34046eb8dda1baa365c6ed0d95191e37686468dab1bb436a47118e261c42361c7130d851abe38986ae8db31ca436c46dd8e521b72356c7290d591c3e39b87348dc71cdc371468d8e6e1a3232ec7410cb918fe3a0863e8dc31d0437046bf8e821afa345c7410d151a0e3a0868281471c3c051471b8e1e1c6a374c70f0dd11a2638786888dcf1c8437346b78e421ada33ac7210ce91b1e39886c68d0f1cc4343445b8e5e116a31cc72f0c711b3e39786ce8bdb1d242f647018e8617b237fc7470bd91bf63a285ec8cbb1cfc2f6445b8dfa116a32dc70108b5194637f845a82271974089463f8cb6044a051c6510145003631f800c8c7318e40064e2b825e1214715424185260902121c29304850f9621683e4875310bc1d443ab885e0eaa19cc43106710c2615b8308861b0adc1864307856e0c1a1b4c2b906d111062158440887b10ac21e443f885610fa625c12d189514be21a852e9ccb10dc7324e75853639d273fc2c11cfd398626e8e6086f715141bd4e0b8566382a709c4891c2538d61498e349d03124c16341c9853e07221a4c4390691060609c8180830704e40c143f5886a0fd218dc2bf06350d0e21c8342868310e41a0434788720d1a10fc29d043d088e14e8222844b0a74112437385820dca129c29b04a5093614d824c82bb04dc0ae4185827206121bac2c106e9055609b815485c70af417143bf886e0efa1dec43707790eee21b83ba843b0a7410e4221853a08820ffc13b03fd061e09c818685c30af417042dd857a0b7216fc2bd05bd0de61608378876f10dc1db43b9886e0ee273dc5051be50ff621a83fc87f310d41fc43f7886a0fda1fdc43507f511262198448888f10cc223444b8866112a172c2bd05c939ae1608e7a9c2304e4735447788ee3a020e5c29d1c21056e0aa815b095e072a326c6ed0c9a024236fc6f90dbd1a1639486849d3f3a7c2ab4ea1819203da74fc6a70e393a7672c871c838b182c0e2812685cb12d4172405d80ba0062678c46b02b1319614e8579014e0882625c42b0c42110261ccc3907020e641ca8c4a987330e41c7838b189930e663283a11b05176e2d8841f0bb50dde1608376986f30dc61c83a119e130de1c7838b186d380e14f80591c053a6e09482591d3302fc0714d8787420e3c6c34e9781a6015c09346db8c3210bc74983570dc21b8c3a087370dde1b6c728810107513a5609586fb01c6196634f86589d27030c2d7835707c9111621584449d2310dc21983dc9d1f12ac2664e8d8a06140423c4e8b853a029c10e4e89818a0062743c42b0c3239442c68e858de61c9e39487269d0710ac095840f0881377e46b88d906ae236a635cc6b1b260e346ef43778a8a02041bb4e8188d6056a127c29b049d39fe03b83789cfb39e40ad4e7b886a10dc1b94e79896612bc30541ed826a07b273bc2c100ee0dda73ac5b3049d39ce16083769ce3029c1114e6f857a12a41704e6d9ade35e41998d8082af04dc255815684a30a6c1284e6b89ca00fc0c241cd853e0732155c299055539a6287850b08f10abe31a82ae9ccf18442e64e6581520eea731c01f1cbd3986099802f02f5397e24382c48d4f1bb43534e5d80da00841c78e091cb7381c0484e598dda193272bc6a90c9f1a4c3274e5588ce11a42de4e53896a38fa728c3cf08810d16219805b0689393e31a82ac9c9b01640324285850a392e31482ac9c9318541544705890a1c12723c2bd087210dc1724e458c6a1132721c02f02f119de397867686f702041bd4217852a085a0fec0191bee07f41104e418de2195639b865482b304dc0ac4e3f826e056a71ec299055d38ee06083e69bfb10e40308dfc9c731a6c37bc6f90ded38de03880189c6b16bc06182409c6710d414d85bb0c15388622d8e2109dd38c624181429c5f033400c4e2d8a0e14aa715c1a9028938a631285d69c4f1c2c3314e258b8213ba711c4eb08b63886384872f0df9387e2e0839f0ab1384e097801d1c2538760d58e1b8a3613542754e19825e064c0a24e1785d634a270ac6a30e171c843854e1383560512708c581015e088269dcd3305ce34ea707c51d09d5383605881269c17122c01183a10589382624681449c0f1994325c70f0c953816282852a9c07141c0e6452f8b620fe2226c433089913c62cc859f0c1513b6278845109d914a629485f30a5d380626a84ee80e301cc03881269bff124c66e4dfd8a220d122f0c29f0395177e2ef85ef0bc11aee21c83448d6737d4093466f8d7619ba355c72f0d6518ee31d86aa9bf71cbc33747058b8613ba369c0a9024d190632086d28c7b18f4382467d8c8219f2336c66d0e6219e26fcc6b30d771cbc38441c7853e071a321c6430d7519ae397866a858f0aec16346718cf61c843384df7815600626fac0a500310ab614c82ac9be710d418883449be31a2c3a08732984706840cf818b18450df66f8837d0722349a6f8cd29070a34fa6f7c13708d605720a0c12f028137b62fb85ef0192093a6f5c12d0551) (ReplayFast.packedGroup 6 0x2bc47af81191eca17fc18f83fb15ba0004574802f14c60c341f08ae31cfe3d5623082c68e6f2bc456a8ad915361cdc517831f15ba2b5c5798ad39eaa065c5694af3891205147138e0095af3d94574802f14c6170456b47379ebe2a6c2448f6515d200bc53181ab1c26198c38584ef0e6e2b5e2e38ad7040e2bca7b2cf6515362b5456c831d06462bc456e8a2f003a2bae7098ae5805a2b7e333864700852b5656f802f14c60bcc05a8ae4805f2b7c56a802f15e60e8456c8af11ebe3d947b88e8115d6198c3858a9b091a2b6e28d84ea805f2b540178ae9073a3dda017c02f1ef22b5422e8491092a2bac56c838d15c60bac56d8f6d875a0b8a017cf791ee2197c3558ad5010a0a6c14f82c715b20e34571853d1ed208242ea8f6d15d60bac56d83ad06e639cc1ef83e9001e2b741718467030e2b4c01784dd06193de656a8ae5072e3dde7718ad895ab2b5454d80211cb63dc67b28a9b00423dc40a24f758d4e0b127b9ce5b02893d9654d8f651eab062454d8f631ea93dc62448af09edf0a24145886c9edb12441cb838d15ca2b8c7b5c59d0a7a159a56ac06d00d62b8c56a8f6985360a747b3c0810a8a07fa7b2c18b15a53d7e26b8f5f15a519c6000800302f619c40f74f6385360a7c0c0467f8a6a01ac32682291d3919360f6864d0cfd3a760488e9d0aad1916322864b01153d8605a85a49c1f11f47074f5f85360a7c26984d5030e00fc56e4181806a06027aec6610c7a198c385848303421474275845509853d6e0108e078122381c0a14f59875a39da7abc1450aae1c6c3324f5595e206ac5174f538a7a39fa7a8c29d053e05527a7c2930b5a197276cced902810dc623482e106e1072609c813703910dc61b883be9e9b18cc71e4f4b8b5a173a7a4c1f9010614f41064f47804204f27a2c63108953d0e318844c9e833a142cb4f3f822a0ff2779c0551de503ee02680fa9e7b03542dd83f89c77184c71d4f3b8c5a169279cc0570031090605f85ad04813b9e13481751dcd3aa602c8ea91e4e178279bc41101c93cd6334865a9d53016472680351d5204e471e82ab0be209ac13e818508ce11c47968e3e9e6718bc71e4f3182e205ac66e4f2f80f60062796cdf7003207cc1104ea9839a17cc156826b04fa3b7271bc035027238da442c3510696221270bc12b018210146a2cea90881134609584d0983f069c0d08c1e9833069c0d08c18984b30940cf8c98986333740cf8c308e8f15443a34cd582d605c466a4d339a8a385c6994f2b815e0efa03fc56f0b2101ee03f807b024d3ca676a80a7040202da793c5f31c793c961408e4a9e4716ac2038e669e430a6c06481269e07060c2848f029e2f028478b4f0d830600e401a806489a302fc2d7840504863c3407244cf899e11742684f198a223c6278fc5ab0b9d07ee0e3817f1bed01760fd805c8d871b0c37a4f1d81520ef271dc4411c76173278dc2c1057e0fda78cc06103993c5e2ba82169e230c447884eb19d621b0278ac0cf024d3c4e31a844a9e2317bc2f983fb1e1f045c35d4ecd9d9a0392786c6570d1d3b4676880e49e1703041f24f09822e0fea339ce590ce53c1e25a82e29cbb018472e4f059c761102781c4e50d753b062d88ec09e03029c05b4eff80ae019277ec6dd0de53bee37186f09df318c47164ef781520efa772c0bf1dc9031606280c700313b961308ee49deb17c42fc85dc9de713fc19b4ef18c660ab2777c69b0dee1112776c65f02893bae05f825901c913f613084fc9dd3104430984429dcf02fc772c5ad04853b8e24a82c68da710dc36946978e1e1a5a357c6af0de93b8604b80189dbf18947024eb18dba0eaa029c05302163ac2763c6271d8d3b760e381cd0a16061276dc1170a5d3b6633486a89daf015419c47498b760ff2024c049003115ce1e382cb0aea02841d544fd8b5a02fc14984110c2604ac21586ef0de21a2c32a870f0486090407180e50b9e17343a4802b09ae14d403584eb0e1237ec33b845b02f207b42b984fd0cb93b5605382209da701640be85e09da31b843294ecf81aa0fea766c6590e790f9e06183e69d9713cc2954ec989560562763c42108953b1606583fa9d870e3c6bd4ec186220fea75fc1ab1c263af671384ee9d573aac19b4ebb862237f275cc3111d6f03542dd83fa9d6b016c759c04f00c93ac612181730bc13abe02d80649d5b01642f04eab85fe0cb2754ce4101c93a9e06080e49cbf016472f4ea5817e0392751c04f065d3a5e27a82cb06713a4e1ff844a9d0f0b2c17d4e7d818216ac1ab83e49ce301640be8e5f8a0e178272ec5110bc139462558e3e9c9319043524e438b560f9271dc70f0de10abe14c82ae9c63013407c4e258846112a70fc65d0ddd386628283469c13141429246f98b561be26f5c6910df51d262e684850b9d071614f81c483fb0a740fe415b826e056a36dc56f0db51d1e1e78e868e8b0a747384743826e39f23a0c6191ca11cfe2428e1e8e6f12147124735886a3a5a398c42d1d251cbe1488e488e5304bc72e47218566397a389c4dd1c851be62168e3a8ddb008470446e5891a386234fc12f1c6107a609a81e8827b04bc09e417b826605ea0bcc13302f10c3e15b830e888710ac2214219852a08620a9c13102a5053e098814e82a304c40a8414d82620532185c2b70615085614a8214847f0a4c11f4143825e)) (q (ReplayFast.packedGroup 6 0x7b24c6cad506422e8a0a6c02f1516053454a815f072a2a1c1c58a81005e263424c84a31eda29ca0a6c0f5091e0094017829b053217541478189028a29a4549865f0426058426b81bf1bf619ac0a68178931b123c01282b3005e04c429a81430cbe116c26e832114f126260178163091e00940a1865f0cd600bc24e89890c1217dc25b8527005e0a7c5a0898b837e14744604989805e084c0df814e90fb06bc01786090bee0a74532838d073a0e5c57e8b0115fe2b5457c8b071616149c10981610a3a2332340c87d035e2bdc3408af9005e0a7414f82990426259c4c881d112551a0624780250d0106be0d78f6290fb1b9443e848f004a00bc7b58b0e90fb00bc14e829f037e259c1098b408d4701bc351487b891e00940a246e5832e198624780250cc11a8e29b83688d0f01d410446818312198633081448cf7135c27746798d3a1cb2118c1ef0d02196a0ccc1bf005d03c603a8aa901e22a8a0c9c5bf09dd05a6245802302d21aa4162416980d629f2078ca2d032606640788ab5071a0e2c52e8207159903c60cc80f1153e00bc109829b053a0a7c14c823114ba0e741cb8abf157603d456a828f158606bc0b44231840e21ea0ccc199153e00bc109829b053a0a64553820904622ad416080770cf21a8c54e4679827200d400c4231805e084c29b806f03da19e43438165054608c2078c199153e00bc109829b053a0a6433d8aa70412082c3728561156a26344ca838504b22afc078887c8dcb2a7c104820b0ac2262a33dc67b040e1584372467b959a19ec10641998b061b9454f802f0426066443dcacd0cf70e5405a8aba83332b1c4c58ab50a6e01bc1c281ed157e19ec078870b0332081c55384d304722a747b8845f08de159a269c29b053a0a644c4898f04ce21ea0ccc4870b7e175455384d3153a135c0cc84ee89a7121c7b18f710312134c277498b958e17fc2fb811900ee14f41bc898b157e0fec5178a9d133e081c2ee499f85360a741038aa70b8e08e44c7498b8a7a01dc1bc8ac7053618242fb829d040e2a9c20d8ab30ace117c2488f711586149454e851b0472262a372ca5d071a0e841ce8397156a2b3455f8abb0dca175410446e58a7a2a7c0178213053a0a7c2b38ad508be2b0c7b8816982d22a740df88b28d4708e415189888c9b01ac011864c83f3053c22b81ec83272acc54f802f042618242fb829d158e14ac28f899e80eb3da40c986e5155228b455a8075159a08141018a5d15462a9c56b838d03f22a74551802f053e0a640df82a312d907e6011829b05323d8c7b88189158e134c15182c50d521a8c327870b012613bc13089ac80eb064c55486e5145a07e403a8a5d00460a6c14e81ff00ce3da455a838b14d52c363548a7d8c9e02420fcc1f9158d1c660df817883f311bc7b88a9d09ae3da455a838b0a6607e452e8201154e170c0cc85590e321c2c38241f99ed22ad41c58533161a1c742ac85bf03f211cc09d829b0532170c2e08aa7157e03d4024828e94d7024432586a51c151b960c98aa9090e2b1a0c9c193091e12245bc4675804a1a7c0a1463d872e0e345e4859d17b907961628e1509d50536002814c832718f401281931ed200bc3728161164e2a040f28a950716389a0f2c02f02c20094101814314d6198c33a8a93005e05840f28a7c964f00bc37281610c7a00947b481430cce198c35386751c162c9c1c68bdd176a080c5a58bd703cb0a8c0f24b27805e00947b54ad780ce2b5a372c63d03261a7c3724b0d8d4e382a56ec66102811b9653480251ed22cd41c68e268d3f057c017463d83263da40178b6714da008431e869f071e01b472d463d804200bc5bf820316522d1c0b081430cc619d45b182a316f207960d4851f03c9078e28f8b62832718f403a846f0402078c51b8b29168e3dc457d81931ee22bec5a386e51ee206ca372c02f053e0a640df82a3122d078e017802503c61c7c334869f82be050a0f1c025040a3da401781e31486295c51a838b1ed5078e100807508c211bc23482051ed2079c7b2869f0b063dc40f186e515f2162405a8afe8dcb1b945938589016a2d3a372c0250cc21b920f1c025005e302c56e8b57161a05840c981430cc619d42648515054606fc0f14f7185360a7c531469f9ed208147b28025005e1a7c7b5c1611c4d3d967b28bdd06fe02d45f84f65872a0e2c05a8bc89c4f19840a1469f80ea14c40f38add0aae3da40f38add07162cd231ec63d0d3e0bd417b8e269ebf161c2ab4e27816a2eea34fc63d0d3e0bd453e469f8c7a009401781630d3e3da471382f51769389e33386a715370e3416246619eea199a31eca37005e058c31e869f027e00840c48a6d1ec6080454d463d8cc218f45bc851d005e12740b184b70c1217dc14c84c31c4e2dfc1018b471652149c15188de9c4f161c5944b4583560502579c13f1c4e13aa578c16d028100be7a8802e95d301b40484ae38b8e2bca56ecb45040a2c3a56cc59d09912b5e036829b053a3da40ff853f17b92b56104820d092217547b54ad3841e01d41054a9b95f6064c5a3407585360a7403a81fe9343089c4d04a63806a061a517c29b053e1cde272803f030d162e32f813e8b0b16142c58bf10b0e2f9a2c5c58b0b12302a2c2cb37167a16145a2402f95362bc42448f5f15ae00bc355870915a613ba017cad515b22a6c39b801d145e) (q (ReplayFast.packedGroup 6 0x124473443f981960fe2534c46b08c613221b8c4c109761e3a056c0ad06e1299e25682e094cb0e6c1d08c6894bb0bac17a8cb894b7296c17582e71ba5296e6d882f51b41053e0a7813f15f6065c5bc4a578872016c0934a53880a110243ec3c910f91b9e37386d0941f10ac2178a0e85070a0c7254a4d8a1211e2523c41914873c442254a3f8bf61aea51dc53f0acd28de01a81848e6b1cd400c8a35886a3c52519c0c1145528c61e187311df610fa516c12b01c528ae09580e493f304a4775487d8c3201fa1bdc53503d90b9617282f106f621f4172496780da01ac58c438380da3d6a1bdca2b1dc60e0c556848312ce0dec010888716d601b47034967896e02d4446446f91ca23cc1a788f4870728ac1c1816f1dc62ab21c1c16d15490dee17282eb06f6221c4b38021090611bc219843716d60e0c5b78b2d02de050c4fc8f5d16f90dee2378085086e10d45158b83071e2dac160837b041928ae17582e493f3160c1ee496788de259c55683a115a1259e4b388871571259e237838d155911be1638461092a39ac2378ad1071e2ae2237c2e5058e1184735849513f20c8c18e8967071e2ecc52d8c13035611ba4b3c483148e2e845db8bdb0666259c70e49f993f230141c78bd093f30e7c1c48be085cb263c1728b8686c312dc29342e5931e12dc45982f905ca2d6a045c6671cb2022a172c36105c927de483834b11d1277e01a818293af0bc41758b6e8aab17042aa49958cd20074241819f15e10496092806486c33b8c1b049898cee07aa237c47d178e11bc70d833312cf1c24227c6ab089d22ce17582f5131e2e1a446c88d0119222e4fc89ff080a222a446ca7f05de263c53b487d85de2ef2172c43708722b9c1728b8e88df10dc21c8af505ca2e721b0c5f50c0611ba185c98f17250c0e020832c856f163439386fc81bb3a142ca408d932a2ddc30385f51786149443e888d060602345ea8e6b08d2391c4b3408d981226545bb88b306c202343508721004603744ef8a90811b30244ca8b77090e02345d684d5056e10dc21c86ab06160ccc5cb82e515de391c098849908b50c0e43e808d175a10cc21c830313ae275243ec99516ee2624548887d17aa0dfc4efc0b517d526565e1898b17aa22cc4ef8357011a2eb4219843913ee26544ea49f78c0e17d42928bc313162f5445989df06ae02345d689f7132b0ccc4ca49f78872275e1a889d693bf262c5ea8ee3181e17d4301888d070211bc5f5488d887210d44e9843313ea181c2fa8bc30a4a22324c5cf551cd503764c780dc911b0d3c4fb446f8b463a4206ec2e9172d023621b8435011a2f5421c80dd0636003c1ba40dd811a2f542378e6a811b02345298c0906420c7c5fc8b77090e0e1406e8a9100da008c58682c48c9310cc21a888d13f610145004417886a10e41d3c03f09ca0c6a046c08d1522037645980b5074d0236604801b00da021406e898b16ee3b8c607838f011a1924373831d181e010430385f5023610e45fc80f90b82105c5e185251109262e00d806d05720e344c58e6281bb10cc21a80d901ba036c5fc8b5513be303c2ea842693bf03745fc801b00da0e3c4ef43a7874e2faa4efc31d14d62dda4d6c7270b290e9e1d38994933f10dc21a8728932b2e5c4c7c43708720b7a4c6c02515b9259e1738b969167181c2fa8bc30a4a22cc4b3498b9cae02324c4c3a1071a303c4438bd492cf10cc21b843913ba0d3450648b386a210dc21c834b13bd21f621b843510f9221e29e8e6a90fb01dc1ba472985820dea34fc403110d079626a848703c91a1e215840d0aa21d0474285908d0309d473a467d8c5a112a0a8c02702a119d60d586ec8ce31704276c4ed0e1a19a4709466d836a06ec13881868c7b00b4021445781960ff2227c02d09aa0c2a1cbc1ab0e510e462b285d88663160479541ef80de07bc1c8814482f70cc4229813f0cbe37ec33b817a866307ac338867d0cca04f20f4c3e91cfd05ee0f581e908b200240bd41f9891e0b120a7c48f0ce9053615486790b2103c60788075005e1a1c0a68b11146e29b40d7802100d62bec19881f9037e053a1c8c6770cbd07e601781611651053e0fc865f0286114c22781ed0cda053a0fcc66b0cee07e2198c075162200bc1098b288333066457d4177823e02da0a6c68701e201d4017811f004a123c0a68a33145601ac0bb8a31146a084c0b081430cbe19ac33b81ed08ae14c429b81531486009c51d80b705360a7c1d682e31ce6119c007818682ef05dc51a802f053a0a7c10981bf12cd05de035848f004a0e341ce83970742290c5268a4914ae14f451a802f042605840a1865f0cd619dc35581ed03d2116422b814f02a605dc0138a3b075a0b7c1b9833107be0fa41878a3e829b00bc30485f7053e06bc340814d14ce2bdc1c6839d072e2c5c58f8b1b161e2b5459281611642149c4c5414d8d02123c012802f10fa26240a6839d07360e141c88a8d152a2a0454384910a7a16742b385bf14d22a4c0b0819709ae3af40a1414d8d0221f44c4802f053a0a7c0a6838d072e0e8431e8c0117ea2f345f184910a7a16742b3828916762fec1098197037e244a31ec87d091e009434f81430cbe37ec33b820d01ea00bc098829b053a0a7c14c85d5051e06240df87130c7a2cf410988b28c7b0e841cb838d00d600bc248898d0c7a2cd42b382130a62) (ReplayFast.packedGroup 6 0x2fe460086f10caa27e444f8275072103a65a0805908c611740238bc3072209ec05ece3f1db902ee5a08511114622ac1a788a1025a187c3b98041025e118c23d85fb09e622c4026885b15fa104454f8b0b0dde1bc401086bf0caa05045198acd0cbe22a408580b9017602f453683370c720bfc16b83fd114e0dbc025801881cf039c07f80e898030d3c2218bf9881e22925fac44b08320ffc75388a897b714846ac4bc38c12181c6fb8e89024d2eb60d0819f184d2c2e2088a9f1c8203a225ec07d041904ce25e85f3026638f45854b67848a0832585ce4d12e91ace46f8229119904ce25e813308c6182430385f31c7a25d4359806317f2124c4ba851108be2bcc5d68bdb1cde2c2a359c133097a118c304860712ea018c3598b6717f12ed60b8816518ed2d9e22f8af3175a2f0c5b3849505ea2f6a5b3cbc30be618042d18497139a2d9c2c38bb48d67118c30486071932064463d8af317e9071e0e386b297f717ec30385f30c023cb43a14bf995e22fd60e380350d652f3646a834f11b92c2e1738bea939b2c2c0ed81dd13992ece5d98bcc963f117c22e8e4d163e01925edcbdb196d2fae640819119812f7666681a718392f6e0c88c7e97af1864592497592ea077c0e981dd116d2f0e5e18cdc92eb25d446f81d111812f564dd834b13912f4666b819119092f36644818f18412f0e0c88c86976b06446454bb3834e064460b4bad999a2d8c0d381c313be30725b1cccd0322320a5aac2a90cf2165259dc5710d0d071e08b8b55038d07ee1d882e280bb017408e81fa80bb18243038601024e0174112497583b6073c4ba4b2d8bf617cc59d451d9b9614746e64a65989e299463644bd897a17cc71e88ad0be625040ea89230a222d8c4b18b2d12c622b426784c1192d2d8e23085f30c022eb424884930b4a252473783d916c625525d6c5f30c02158c2d14b63929a0b2c6578b6319852e862f9844c96df0ffc2eb4b0196de2c0466e4b9785d232e257bc12d15ed12f62f98e3d09792dde101822096df147c28e8cca96cf37fc2c38cde897b2d042888b7703c224dc5b38af5097a133c5b74b77968214444518b6715ea133c25d8b6f869a332a5b3cb410a22118422e85f30c02158c2d285a309260f6416e8b57198632bc5b188a503c224e25b1c3a1071630cc73b8cba96af2d2c0f08937059624ea5a5cb4b11451abe357844496ab092401d8edc96970b2c4534b479252078444e4b4585960eaa5a0cb4103b2078444d4b419142075c48b4b3b8842175a59ac12d07a62bda596c22d1c7a2502593c4c111592c7e02d8512961f312c71c836695ef1884777836695eb250c0f088ae838b16bc70f41338266071457a81a51952323457b81a5032231f422f81a3006a060c0e18c7102ca14442488cad0bf617cc2ec890f11d2170465383211942328c1998e6f193d2bde0d28af695eb17cc09981c5055a17ec5878941163e0a8c64b84910bb22bd464d4b1f995212444568c8d0be60ab44a08601045a258c7b0820e961f17cc15685fb0a3e2bdc58f84910bb22c3c4a282a319252c961e980dd81ba1112587c4910a3e2c3a590c5710b2926b62b889ac963f147c6654b0f8b86333a57bc51f19451c46064824e838b04cc6558af719320a8c2f982ad0bf617640e2818d19122bcc63c81650e22237a0e2cc9919be0a8c2f982ad0bf6176430386011282251445085c5041e082c0eb816519b6245c63c874303e2086c498826110da03b40e24af789223372578c059038d1c460d185f303ba013458746f58dea1c442914133963e2bc40d2813319452bc628e8b210be62c9464685fb0c0e22b40b38c6f0e86117c2f9856515ee07c45784b2582e222b2590c51d0be60ab44a084b70bf618042ec85a312ca258c59082a30b86326a590ccad0b0e323258fc5f3055a32ac64c817105462c0446f4b0b921a077c4704b018a423332337cb01115904ce22f8133163e068c191831f161504ce290845d115a059c638866f15e6056463e81bd09ae383c3848dfb0266328418f8b1f85ea327258bc51114cd068e58b81a50346308258bcc1b034e32aa579c45d15e52c3e0ef82ad160d2c2e2fd85f30bba329c655851d032231f401a8a370306070c6388167009a243c432840b1d9e2412583c8e304d22182580c4bb115d19be6558c1b02b206f40e18c7d09ae29f43378e0e95fb22c442d826711412be632e87230b212bde4b2893304b60ab44a04af58b862592579c1c302b12bc62fd824d049e070c01d818295df33340d28ca295cf059c63943918bf617cc1c84adb89122bca0f7c53703dd07f623981fc95af11fc7af4a31880228c22aac4891c39121624285549537008c54d46878c1e1a1a23ec47d15b52b5660f8c30959b04ac79b46db87921b6a3a1cf510e85294e0958a52946710145194ac3803a2d1233ac12f0ce92afe2438e00956b11f470d4ab385023dba553c34d1d2d2a8e2048e7c8e8310ac3a04a7d833629f2120c26104812a7e0958ee8953b106c76047138566398a099c1330e251bb609786ec86cf18841b34a9580b63862549c13702722a4668481bf19f12a3608b806495170bbc17a8cae95032a040e881d50ee12a063bf81cf0f4529f601584d702f129e625284a70c151a1e1e7868694e715c410b45e1806a00c42f04a6d88861b0c19c4a6b8c4616c42d385a50c16)))) (q (q (ReplayFast.packedGroup 6 0x3d142308b2d0832249c1b985510ad6073c46a88d91bbe0b2c6d2456b92d625bc4b882cb0ad5179e60281cf03a2235a2b6c46100ba14147938507001a0e8c7a28f4307ae117416e83db124a021c24885e7165a106449383730db207544538b4b114a15b445446d99232247448d891f059615b22f3c937127624e459684190596251449e83730adb15442b5c3571b49131e0ea891a87472f34455408997f62d8a043c52900b90036793805d0a0a141c04383a300ba141479380870112003428384c712ed021e043805d001a3c9c28384c71249028e1648b4b01520f641de400d9e4e01742828507001a028c1d1c2cf03b6074460742cf92422eca051c00d1e4e017428285070112028c0e7834b12d5028e02e85051e4e304c0064089869624da006c00d010f01742838af2801b186402e850708ba180404384c1001a0754116812d164a15c42b78913123a0564057400d810e01742838f270a0a13041e98619085617ec2f984f3122e24dc3d087a5052e015404489450aca0e4455985d704aa09d409583ff1262111453680bf0de61bbc37882cf059618fc39386bf0caa3bcc51680e500d200b400d800d014608ac59040899e4e1e943d0805d0a0a24dc2838917010e145423d893909820f4c30c8551081a10f437986ef0de21c9c35f870f0b1a3bcc2f3856b0ada172426a8e22810f017479388a1025a0a4428286190856141c2fd85f309e6180444d876f0ee6228c02a83d3088a1bcc37786f10db21c9c35f86550e1e3bcc76b82c916960b3c16580a9077e0d5445283a3116215941c885d704aa09d414583ff166a227c42d822913f202fc74d8087005a18fc04480a300190e8e1e986190aa210341d182eb0b2e163415185e70b99248621d89210696075449b4c1386962352579c45f15e63c345fd4c0f869622e2579c45f1e1a2d8a4bccaf3087d00e601c8182924f249c4bc81d1039e238a4bcc97903b62312493c927116207544a24c0b9b9635f41758d9c97eb0ff408a83be97a32fd45e8492192320d2c4904c0980aa29760508a5c980b25b40ed88ba97f330140e78bf8980b25cc0ed88be98033c147a54bfb831606846854bf983a2237252ec2cb0aea29724bbcbf903b6073c4bb4bf9918607444704bf58316068468744c7898e14a2492c8af128607544924bcd9242075449f4bc39a7a34bc1758d2494b7296c6ca82ef1add2d9e5738b6697670d2c4514b679996057c67c4ae782da2b9a5a0cc231765107e20f8ec4963f07c40e54b0b8be618042d144439d2a110a57ece4108812bce7208a2a94d70b9c65a458b86a2162a52eceb1067125964998cca8a4710441338b0e866f0d3430b84bb0796148c19b8e86928f0d444908511069a251a4adca5b1b0124ce52e8cb08d0307c434049238256097475243fb87f60fd40678e7291b718742224873806611942318e888b1712ec2c54741821e0ce205ec0bd12ea2d044a081d512451c561a58af68b170f4c2c546f5804a0b1234dc34d13711a4e12581268b17187437a84448abf01f409344d19522147c67e81bf1a210176232805c815f02bc11143378d261c5217fc3d10aa2165a0a8c4a302a1017602e8b1e85af1a0c10c42158dee1b1421e844507fe040c75541c78252099c397413380f60de2074c1f1113d02f64ba8b41115902ee335858a80bb3c9c099805d034202f405d805d026606840ce85f301d2237c020804d08963b1c43283ff0832243c09489050c2a042e0608ecd1e3d03a602e8133033a068405d85f303be01342258ec710c211341ff841911c6236c30885ab01823c7c39d86b107ca0f5c6ef40bb80ba04cc0d080bb017b05ac0af804b19da118c5fd40bb826601744ba804d017a02ec0c5819d10ca241c02c84630c12181c02581c70096010423186090bf6181c2f987431bee00640938a35019a241426888d0817714440c581a103ba02ec02c84630c12181c02580e9028e071a074cd0b15e633ea05ec9750a22062c0d0819d1a0a2bcc677815f017a27dc6ac40bd9ab202ee0ef8bcc80bb17cc71e8133017605ac02e80bd1282013443980e91d8e2592074c129008217cc30a826705521a6c32b844b07fe106407280c112b502f609980bb02d607845a08511126e0d340af82d680bb04cc05d816d02d6010423184610c12181c30082ff128225740ea812d0c42248c02e810b04aa02f41b388730d36085437b8657189628cc1e0895b14d6258c1e7894c80bb25040ea89230a2225240af816b12ca017412a83670d361bdc02680e885ff078417f893e817b0164231845d008e09ec5e180bc85ff07845a08511126e0d3c0af816b05af118c0258bfb19cd0856207894c821717ec2f985d90bba15242af83ff129a258c1e78f410e8103a6439834b153d01760ea89230c4204b44b2804108c617ec026887304ce104415486990d361a1432b89f9159a24cc08480b9049e09440f38af3042a017449640bb826617cc4568e3d01763b1c09988ad0be638f405d8b411162013442d8afd01d20a3c2f98e3d114204a402c88ad0082118c30486070096112c5fa84190cae22945fd88a90e763c8c5788e370a922d9a074c8ad16821444451834d0be622840948e930082112c5fa83231a9210643298657114a22a4370873b1e4616ac060838b07c902ee5a085111146228430f8041115604b405d80e910b6) (ReplayFast.packedGroup 6 0x180436980ad006600621d5c56f05961d041d541dd80fe003430485fb0c0e17cc30081dd0206141c02c856d1e4e021c7348065089a02cc0938033003207f406687431db90cde26088de820717cc081872e83bb003438885150ee601fc0ee89210a2201642b68f27139a021c46a88dd066e068458043378c1213cc2c583370256236443080c50da51c4603f800d0206247c2b68f27010e39a4300807f139a237c00687730bf6181c2f984c103ea264c3a1822b19d6057c64b46c380b202f2347c909078e23fa343c1a11a09131e1a58800834f104477384c70d1e069c32b8922898f09a477383a39be23d2a0e2c42b038a294a167c2c11e7a211a139c41115fa2b320fbc19118f9028e60c8c24814309cc0fb8710810f021c40681db0f21021e0ee81df0f0101fe03f80871e66131c043807f1e6624fc282850304a20e8c16784f30c020f3434380a301420f641708f1c814713cc30088a11136228c051812d0c421b0a343c5030c02029c0ac822284a30f6c7a140a18d0e09443ce81d5025a18842ba8919088a3bf4050479b86960b2c361c6c308891dd625284ca84a324dc1a582508d871b0c76b46879276229c0ea891c8abb01541a58a5c84a3245c49b893b181224a203fc07f0207140c00684cd0a51032652d895a80ff01fc04382af017901fe793807f010e249203fcf2712820f447938087074624fc7938941010e003403f80c90452021c300879b03ea1e72064c00d010e24fc793894100fe03240818087025a1e742b8868704a1040e2818501010e003430081f50ee90326006808700fe04b430c85fb0be6032443581030f3615743d185fb0be62dba3d1cb0f04aa17623cec91303aa22723cdc5030a02021c00687758eea11e454087988eeb1e6c0ea87748207140c28087b910ea103c587825504b221bc49a40c9801a1804053821f03ea08840818e8d03e21bec3a9879d0d3a09641b3407f8a06140430087a30f4e11e40fa892900fe08ac450407f8c021e8c28185010f4e11e40fa842b09e601fc064886d128a15743d4486d8aa224e203fc6010f46140c28087a708f207d44948571122e141449b8055052e186421584f310da04ac2078e8310d61bcc377894500fe1974496893b126202a42d7893d06da0efc164834b14d9094612889269283021c263493f810e247a397ce3d017919e609482670e5e19e41aa49398c1e245c4988929052e16b42b88af8925b09d443744c7898e2292437c5010bf607dc496479d8f3a1e7c7464251809a10942948e81065d040e281850102063a34741875281930324139825090d721bc34385711252148c43544c7898e24e2437c9390a4621ba496c251049a03440c147bb823a01923dcc7b90f7611e2128c5010bf6093c128813b03ee060c0098e8c9243145448fcf270179236e02d88bd809a01923dac0c904e607c4127421f826e04ec10f47b189be277a3d4c5fb0be60a2c2ec47a59e9e16b413087330b991e862178aa30b561b8e37187008ee71294264476f8a1a2932342c12d0c4208a41e4844500fe1bca1aac60f0aa21642050c0a1168901fe39383550a9201fa30fc4bb0a15179e2f986010d09178e16082bd076d165609d82c10a8a11e210cc7b50f6e11e2087c7af0f6211e2081c7a90f5611e2043c507001a17cc79380871282043c4ae810312c60f6c22641038a22141c04389491e4e00344a0810f12ba040c4aa82cb0a1e0b7445684cb0b2608b469a410f8ada141c3d98e690a22252428784cb0be613cc300834b0c4204b410c8955078e0b2c22286f30dde1b7435f8573067224b40878b450ade1dbc4b14219825a1884288850712920d2c2b687b31cd222b428784cb0c02187c4b18593045a2c942b887731259021e2838f27001a143c2658511010e040c16e821916ae078425f8937069a367a10cc50f0a22141c793808702060b7400684cb04320f6c5d042199696228c1a68af50b26367a081c5f3018f0f5c2264087810e141c006850f09963c9c2f986010bc6078406386851285031e2888f270bc6078449b893f097e06f44a38507001a143c26580c705ba24ec5ab810302d632fa081c56f07a61874592859502061cac3628aa6818f3c9c2f181e1127e0f4c30e84bf037a251c04380590c12181c05486d30bce2d1c115857116422c94391810102561a0c43682191e42031c0a38edc8ee72c5c19885451da9178e79381bd128e021c283800d0a1e132c28885f30c02228445588a3025a178c30f88a7078e236c37986dd0ae62d1c3b7cc650a7e168a30fc5f30c0202a41ec85a10a7a0eea2f1c8ab1e4e2284096861f037a251c0438507001a143c2658af50b260f4c46d86f30e4e142c5a38b170a0e14442f383dd0bc5142e1148b20810f3c9c2b6850b0a1e0034043847903c21e9a36cc41907e91a162ad85a28bcf2c5c198854503950d562ba80a10bf6180436e868506a907d60fa8ed48bc722bc4538b4b0b260f2c6d445978b2e257c1e389568b2f0f4c1e589528b2712ec593456d827204dc578435587523c5c1aa81e70a8d15ae2cb85e30b25021e3b887751cd100362b6800d1e4e0174282850708be11745fc8f431e1a0f5c1ed82dd12ee179c04384910ad6076c0e888bd11720b2c5968beb124e06842a88db28ad7017404384910a0e0034793856d17f23d0c2f383db12ee117428283d705ba)) (q (ReplayFast.packedGroup 6 0xbcc17386cd03d22e345138abd1cde00940fd8bcb0d8e0b14705839b151239fc5f2807707da006402f8e0c8d8f119423186a10d521aac33486b5174a0cf43638a8900ee0c5400c46c7944e119423184290cea292c01b8f2e83f710b421786c683d310b421781fb155e00940f48b890d8f0e2c29986c70e4107a60128461146a28f40d5887b0cc22b941cd83a1170a2e440f48a74946b10b42158a350e421a8435286ab0dd21ad45c28321172229662e08414946b0e8405a8a7483f7117473782e3075a296455b81fb0742297a0fdc02508ba0b8c1d681fb0e421a8435486ab0cd21ad45cf833d146a291433a8a5f816a2a0a51aca2508ca118c216842b006e00641eb8a3513e9296623d842d085e0e2c29983630c821a941628e0b004a273605a8a5e8d9b11ec22e842d085e2e645648bef05c600941d68bd9071614cc16286c79c920d8a35ac431085a1354183447d805a0c22227c6cd152e113c5c0802305ea0bcc1738c0d17e62e6c25482e3075a2f7c1c683650c821a94162848f159d113e2278a59182210c4216842b0a3e0c7c5d884d5060e1ad43638352889f1b3454b8c11086210b42178e81058e303422e8acf05de0be428d81ab17362fcc17183ad17be01b4364864106ca0dac1c48459180611f418e8709089e2ec2364c43108561b241a948f9886210ac5794365885a10bc03683648d9b27345c086cd1d023032366c6cd176210c42168acf1822135418386ab0e1223e257cc07700312bd61eb89da8d9b27345c08c11086210ac18f8a590d9a2bce28f83528d9b1b343348e13159d273617980b517e507b629b81ec851b10941464989870a19820bdc3d9139904f60b08213027a05ec32f845913112bc614e85790c152b66006852a896b12d4170457f8afe0ef2566c46708be1332561c48d1ead15062a185410c15090e6f882429567183c2d68ee51be21732553c53b0a72182a2e4c5ab080e1722536c62b1c592996133892094bb2ce459b81268bb7188c2b085da94b7029c2bc8c65016e081479d4a4d8c6214b2501c6230bad273e02080f0939b15dc1de49c9809a0194211804d022e026c07c41c9839200624aec95d1b0e2992478c15f02d633aa07ec09b01f9050e4788c60811700840458142935f0afc15d832492bb25746ca49ab884611224c9c46d05c125f61e2882e92e715bc1e58b449273101c2a88c6a91eb23dc25d88f4851b0a342ef49258bf617bc29342e585ca0232491c3db123f18b422643838c5614b204ac48f071a0e0a047c0950006023a48bc4a9099523e626a81a11c1d217642e886503b22182252c4a515b1217e12d885e91e331241758c5091c70af44be48e190c2238c13088ce90c7218c47c840311e1237630e8613139d218e20788628db724e446e405d8db621bc02e46db809e01722dbc09b0afb031407b45659786248c69582e71a69151646181d911c1137e20086da883f13fc76b427589122b0a0fac57d03e902862db80a0846316c420f40af8b0202ba0eec4b502b104d609a823080bb01742a280ac80bb247c05980b503ba017428384df12490176252805d0995077625285fb0be6180403181dd12e6141c49f87450aca13342b085d9041a09d448b8473079125ce25284cf0996158423189728acb11842b2820f041a09d448b498399e60584659497d895a11e24bbcd3d19ce058c6494973879208324b8ccf902c2332a466c289119925be41c884306ae20b2178c96f1ac60bc46bf496f85ee0ba46cf495f85d20bdc1798d9e92bb37841c68c6c92b707540f0897c85030a047784957844e08b44d544af895e057249cc93903aa07844c14937910609644d748dd926e23724aac12d025621824a3c4c1097e280a431c40110c525160eb81e10f85250661d8c41071630f2494c22d045624a249fc4af02b10ed61da83fc927b24f41d0838d1a8524f6696838f1a4d1566299855883a3074445c493b845a162a48fc91f01590e461e583d1104901761c8805c927327240eb8972926f241c0ec88be926b24d449b880d03ae1f1249bc1e103aa1f5249ac7910ef207643c0491d9dee0f72359c6b312191a3e34783cb07a623ea3c5c78b06a21e3a2a2c5f30c0224721e4c13b079102062a28080926312240a1492d84121754106492797ba0684614819f17b9125e2b28496924b2d0403f44df89be3c32491cbc305ea0bbc691492181821014516469b97aa0d4434d491f8be618042b085a2923b15842d2491986220d0a3a0c04f0651094e2fd80cd0e82094a48bc74103fd244e0be8271036523fe54f8deb1dc9233602781ba879f15441e7840d1c7521be14481ba90db04b422243c98e82006206ec6190ade0f2406e408181020de2435c27d05591ee604d820e87230a241c847a98bf618045fa47a3857e0aec194479d81020cc23a1c41118011d06304860700f2157a357c6af05f51cbe012802118991c4630d82a88d0b016c1a1458b8c362d5228ec51d0a42147c6f441fd88ba07f2289c139036907f622f851283bb18243038103806600c409340ad80fe003430486070be618040ee82a103b6077c08185110a0e01642b688e914ce27340438e6900ca02b447e82cb0b16113405988f5024e1cd40198905003207f41ab807b0d6634c22c5c50703b6077c28888e90596180448389f70d0a32e4466818b1a0e070c3a240ad8c12) (q (ReplayFast.packedGroup 6 0xca223dc36d0edd10561b2842f085627ca1b2c92307ae113c1b28419085a10bc504842113e21544505436587ae0d9452183d7089e10c421789d1086210bc4f08551082a278a0f4c431085a07a222cc3410d760eb416d811707e20ff222ac7a906810fc62da85b908f10e5e28286ba86a712341c385c50ab107ee218842f06a60e5c18881fb07e2278421589dd089e10544f1855113a10fc6217842b0862248c4ee4353872e0c440fd8005089e10c422a83f107aa10544ec89ef06a60e6c2e082c716f50d4e22a8431072e0c441f883d5103e276422c831703f600142278429145211ec5e783530c62133a1f8c45908aa0e5c188831703f600142278431085210ac40c89eb0b3e27541f88a2906a611f65e7847b87163a045b84353857e0d4a1f8c43108560e5c188845513d6275422c859f10320c5c15f8005089e10a41cd8387058e288c5b4835387e20db41a9445988aa0e5c18881fb00160014227845908620f541c989d888ab0e5c18881fb00160014227845507ae1166218842b0726275222ac397085610c418883d70b0607ec227845513da16c471484ce88ab10ac18884310aa2275220ac6270b62175a1cbc1fb06ca0f5c1cb4399972a0b9c5ba4397885a10ac4fa842b085a113c1cb8a150aa2285c0fd83c100163c941cc89c687df016c1a34399885610b42f581070bbe095449d8902872f07ec1ec836487272fdc1cd8381858e2dd21b2c42f085a113c1b28a0913e210b4215842f140a15447638a0a86cb10b4215842f0cfa28120fdc431085a10bc0fd832106ca3abc4ed4365886210bc2158419062227720fdc32103f60f5c218842d08563abc4f242b98c020cec1df41fb83f6002c002844f06ca0fbc1f482bf086210a4215841908360c4440c89d513da0e841c5855117a62f645128a8313d60ae42e1859f169a29e4100854708f10d961f783e903f60afc0058005089e10c4214842b063a106420d831116ea288c5b48b7b103227544f6838f0b860ae42a88a6f169227ac100859f0a8e0d4e53c84788573129c2bd847883f70c5c0fd42b58c4a14aa0fdc44f086210b4215831313ca0f5421089d303d3279c2a889e88017010c15a81fb089e07a417a851b08fe10c4215800b1656161c0b884c30e0e1b2c1a942b585ea001417782c716b107ee17c82f500862db20f4c04305ea2dea02fc2ef16b1010e00282c6805318b4223400b893207a2002c44f08ba00a42498005180e0bbc17c8b9917de3db45ec8ac90926301c0058bfd06460c7452a8baf0702265435e400b8a660e1c0fd86cf0e2e2b5c5a140058926118422f847b08ba10b4215800b158a00145f482ed172a0b8415c831d06222fdc2e0839313f627d43138446800b124c0058ac508c2117c23d8431085e0ae418f831d14a22fdc0d5801d00be17045e98e130cbe199c331863b0c8e1bac385836509de0e7c22a8a8f00863d6400282b517290ae65d584d50d6a1af435c86ab0cd21904374870907322d4c15c8bd3072e2fdc19585c106ca38041cf8189032e2a3c5848e7f1d6e28da1cbc3231c26294215cc42d085e14cc0fd836b071e01bc54782011645002e23d82ef05f2105422c805f00162e9c5588ba5064629041cb80b514f5002e29982b9085a10bc26a86b50d7a1ae432186690c8207ec1b5838f0016000c32884b91262273455e44598a36117c23d845d09d611f427686b509d21aac2e0870908b215541918a3d1eda292a276cba51eda2e12274c4d50d6a37e4274445997221164171447d8a362e7c5c484d50d6a0b843558dfd0e12155455a84e9148a06240cb85c10646277c581441585f20bbc18f841508ba13ac230831d08f913ae5578abd1eda2ada23ec51b09da0b8418884eb0a6a0b8c22c847d1796020458e44ed947a2e440d5867089d7146c171845908fa2f2c73f86c915121c6c39f447d8b82146c1d68a45035613b222ccbcf075a2f9220ac51b05de1194231845d085a10bc299805f063a2e4417086c9062a190400c806706d50e660d48704805300a42274381886210b423e4365885a10ac52c4363832e21ea0fdc42d085e14cc1b1402988ba00a40fd82f505e60b9c5f48b9505c60eb45e9842f0a6610b41c583630dae193c05a8a8f00462ba20fdc02908ba2dd417782f916b22db40f4c2e3075a2da421580b507b20f5c5378b2b071e161c4ff402983d22dec0148b5905da2db40fd86670d9623e20fdcb7b1556068437680b514dd017e216842f0a660e1c02f86e706c5017e216842b0b820e1c20a402983d22dec555802916d214cc02f8a6f071e0d9436b86d10d9e19a435b87170cea1ad439f8a3903f62d7a02fc1e90052017c5b441fb86422dc202fc53316f62aac511846508c610b4214842f1cde07ec51c805f0032019c039836b0da21adc35a8b5f067a383202fce6f144610a402f8398806f00dc00c41fb8a6610b42178e130cbe1b3c1b18381016a2db2014c1e916f62aac511846508c610a473781fb14de01dc00c802900be0e6451c81ab003a2b7c7094399806638320fdc1e915562dec0fd81a10dd907ee0f48b7b03f62db41cc842d0856199c22c86eb14b22dc222cc1e9155600845bd81fb16da0e6432f86630d561c2c35a8b5f064228e40d5845915861624595445983d22aac5bd81ab08f6116428f84ea83f711747b641e988ca118c230847b0852) (ReplayFast.packedGroup 6 0xecc19e40cf9dc60c9200ac0151be607a400a8919075a00140fd85fb06760ff406780d307ee0af420d8073003107ee1ec81e880e7119423a8566802b07a40fd80150d760d0c1eb8509000a10b4215883f11c612542488329064a013424b8426802b0afc0fd81e9000a3b8c0398379075a00541a3876f0922017a15cc50d05b60d1a02fc39905ea017a039c1e907ae07a40fd8313000a10b42158a151dc601cc14f802f145e28740df898080e700140fd842b085a20fc05482b9068e0b6c0f483af057e10a430584e108f212442928a1309762dd45e98315071a1b4c547807300310c4e15f8005085a10ac1ea883f07da0d1c16d83130ac611e21f6c83f057e158c3b741fb83d207ec002853d0a7e10b4214842b07ae02a415c8aa7053a00bc50f89a9042628820fdc1e90d7614140028461094a10b421583b514260f540028461094a0fb4002853d0a7e14c40fd43ed800a118425283b5085a28642608904876b001429e853f0a6214840fdc42d085e2eac5918bd300de0dac36886b70d6a301a0f4c00503d207ec30083b5077b14f473243b58c02178c0028ee3000a0ef41da876e83f707a400284290d760d1c0fd82db1dc60ef41da82bf04610ef6216842b089a20fa0f4c1e91be507ee553853d0a72047c1dd41e9876e00140fd853d0c02178c284850d03d211e21dbc005092a0ed6248836d86da2db417c8b7486db0bd41798be883f718041b683b683d317ec0f4811506220ed41a141e98a221414304860108560ef41dd833b058e291c42487cf14ae0fb4193804f03a61eba002c1e9000a10640fd84490009113e234846d05b60e021b2c0cf0031002e31185a4800b07ec00283450016001425482c706c9002e00582e087031dbc1a08347063204742bf8478801707ec002800b068b0b1c021c04316da0b9c5c6404385da0bcc5ac400b83d20c4400282c706ca010c00583b303f6001423d85f30a0a16943b9404383d20c44342804306ca12a4171400b83d20c44217842b068a07a40fd844f09da002c1fe81170d7618042f989f30aa21694507400b83d210bc2158345106a20dc0058005089e17ec1f8834109520e044f9447d822a047451f83fc868b07a40fd83b7068a18041b6c5fb06763cfc1dd434583d20d1408e8df2868b07ec1db81e9077617e46f9833d822e0cf41fe41e9886210b421581e913ca0d1402d836c868b07a40fd834508f90db621581e9085a07ec1a2842f140a10c44f283b705b620fc42080050d760db41dd857b04610db6216842b06d90ede1dc83b7023a18041a3447d885a10ac2178a050c0239921b6c42f015228120f4c42d085e07a41b68393924628221b6c42f085a0db40f48a0b089e15444f841e9872607ec1a283bb089a18c42f9891f089204741db836d000a113c0f482db0d76132418e8364872707ec2f8844c86db07ec3138421088d0d960fd800b07250d161b2836d03f6002c002844f085211347a18ec70be617dc316844900f607a41bc834508d20c74264839397d20bcc5ba436d83f6113c48f844d0c4e016c0f4c431085a07a44e94365886210b421589e500b610c4216842b13ca0db435d842f140a0d941d982db107e0b040fd800b000a113c214831308f2150c4fa8393099611f450a862b0c162bc4481829f005e26a40a4898088fb10b421589f5085215441e88a17144e18942a0439387262fa418e839516e90db6216842b085e28141b283b3086227940fd800b000a17cc28289f50eea10b421585a117d20f4450a4365885610b421889e5085e281416081fb06ca0d1c3008f1c86cb10ac216883f086227942178a0503f6001408e857f077a18042bd834104630c4c23c41fb886210b4217842b03f60d941188a0513ca13a40fd8365086210b4215823113ca0db423dc05b0d750e065e9838b07010db6215823106ca10b40fd842f140a10c44f2833f076220fc420860914ae0db4062889286db0d94118836d0016001422780d900ba10b42158893142e109c209847d07250cfe1a083430c0204741df423184620d940fd8005085e10ac25c833f058213ac2778a1110a211ea277c23103f613bc20d849889df07ec118836509720cfc275850d1ed913ae217842b0d760d0408b83ad153a284219fc4b904620d940fd8005085613b422a82bd067e1aec22c811710a216c41fe433f83f608c41b284b909da115419f860907620fdc215841b10a213aa276c3f7085e10ac20d8a10897308c41b281fb097213b41ee84ef0bf614341fe811705c60d0a277c6bb0682045c1fe82e30bf217bc25485a289db07ec25c844f000a0d941b682310aa210ac22a82bd09de13b422c44ef86ca0db4118844f0aa207ec25c8455067e18241d8842b09d613b61ec884c89d70af439a44b9801607ec1b28231097213a61d6868489731a14215842f07ba0ddc63289a71e0e0b8c2548b23167e084c576449986820d0c2fd8f0887ef0fd41fb85fb1e1d08c6218842b06ca10bc4ee844f06da08c44f6855107b227aa249c0d50e9108c61b281fb0016106c2158431046210bc4ee83c10bd6041c75b83d913d63c944dc89370b16105611688e68793106c1fa436d86ca10b421589f506ca10c421589d5000a07ec1b2841508560db41a082bd105211621b6c5fb0c0200140fd8365082a10ac414882b0ede0db41fe854700b6034c1e4447f858e))))) (q (q (q (ReplayFast.packedGroup 6 0x1584005410795820c2c083808d05de2efa083c1e9029a04345b9831f1752041c21c8bbf03ea2e4c1998bff009e147c4a441f5886e10e406341e98c0e17d4295414d8656293c00e8107082e2c145ff8e1300562b7a088c59d1239043621c8bbf11660b9c0468e6f1725041e0d08bfe81ab36b41c58da281a7077403084b4819f10440958e3a80bf10247854043840e02da00ac12b1a890016217842d0862005402f804315ea017c02183d700be10640218015000a248c789842f086226dc4e883c10bd6278476389c90896278c44085f104ce0b6c209899716a2029c5bb40c789520b72021c05f008610642244043800a010c24a805f002a10c4216842f13b6031c210844d123e17c41de8566818f112402f40a181a60d9202fc42f085610c400a89dd00be031c02183b1075a028440d8819085a279400282e108d2033c2fb859b0ace1cd420d8eda819f005402f80c7085610c4170846914ce10bc4ee8043075e0eb4050842d13ca001421480cf0ace16c420d860b023214ba067c015018e10ac2188043085e0f644ee40c781420b1a02fc0a1068a001477184310856005400280c7019e028421789dd07b2159c79289b913d60f0421689e50a9217ac08381110bca017c25b858d0e461a0c086858b04aa24dc06a8e750d02079c10b8998821b0054218842b0829033e29e85390ab62472021c01506da39bc02140c7802a10c4216842b13ca107405082c7009a0cba050c0050922125422e801505c2017a00ac015014217cc18940a1819e10ac21680c7021a02844e3822d12050286215842d002a031c2c180a1000a18a43198a170ace284c0f484910976301a086c0cf002a10b4215810d029a285c312851f1425053608680c703ea1cb434e87230d06033c00a85ef085a041c088842b03d2271c0a6871083d30054216842b0c66284c2738eb512b1043606381f5019e005400285490bd210b408885e5085607a40868a1283d318943198a1703d2271a0fac0050a9217ac2f2859105f2163a0f4c5ef0e461c94341870f0b96053612a826704b6224c4da8ded0f6a079c53989a8821b10b4215842f140a031c2c180050a2a12ec02d8c070572124426440cf802a10b421786310c6a033c4e18a0700b6077c7598950819f005431380c70b060284002856707ae0eda063c0a1002a033c00a80c7014217cc002842d0856210441f8a150b360edc02d82b904621aea067c0c70be20f5c05480b71cfe3992063c42d085e10ac502862d1411028600a80050a9214fc06380a10c5a189c31a80cf07820f5c2f885eb085a041c2f2842f1416270c50481e9029a10bc21681f51385033e00a80a10c6a189c31680c7000a14fc2f885490bd210b408385e5085e033c50589c3141211241ff81e9021a07d61148ed5134907a6216842f04aa099c12d888f1bda26c2086c5cd0d2e1c42067c015014218c431680050a7a118423485f30be20eec264811d08921aec18e836c8143031c002853d002a17c4216842f08562814732842b018e10b400a80050bd6041c2cd80a11dc6033a050c59b0c4a18cc05089c6819f10b42158a15000a14f423084691426132425d8b7517a602d44fa838d151d028650b8a15078227d40fa89a905b608a4449835501421cb44da869d04b61c42063c0050a7a00542f985ef06220d0419e86ba802b00142158015018e07ec06784610a7614f429c810d067e0aa423e833d07761aec28289fd094a0ed2086c0c7002a10b4215831113e9033e0fd80c7002a10ac181831503d220a4067876f06221162067c42b018e005400280cf0606124470489fd0622001424a83ff0a9217a408681070856107420d832911122804020834304ce09a44de886b129507a61db81fb06060c540638015085210ac41481e8862b0b0415f82bd08a907a63b7844f07020fc423c83190d76048c0f4860a8607031c18142a9885a0aa2067c0c7019e0c0e2168015055310ac4fa40cf800a0c4406741fb818e10bc215801513e5031e0638015085a10bc52389f0802b07ec2258015084207ea00ac42f055200540fd842d148e282a154c1fb148e0aa216dc2290cf10aa600282db0b060c0c2b38a3b03f600542148e25055211341e08315154e3ad405643158bd610b42178299053a00bc50f89c3134a084c33c4303802a0014248849508ba0b8c02f42a9885a10bc523888e83f70b6c2c18015000a10b4217842b140a0cec15481fb11220c0c2b3849506220c92181c53b0a7a0fe20fdc42f085628442148413145207ec217842b085a28142f4810d020e2834508854906223ae41fb89b30a7a09842b38343092a0c0a154c015085e10ac19d8a11085a281400285490bd2043408382a9092a12447048a0d07fe0c4420e8329112201041a1825504c226cc06a849306ee0c521a1cecd1ccd0aa61ff82db0b06001419d8015085e10ac508842d140a15242f485670a7614f41888ebb083a0ff4249897f1122045c4d98e7b04c228345598e6702ea1cf44a981f50d3a269c154886b13890cee216842b085e00545028005083610b4215842f140a16c418883fb0a7a0fda18ac5bb049d0b6e00a82db141e10ac2178005106e156c41a85630ede10b45028313862211ea154c1070bca10bc21582a9044e23ea16dca47002a10b4217839283f7141455381fb0acd005602d801483f7124429241e98bf2) (ReplayFast.packedGroup 6 0x7840bb81d5130a1304116861b03d207ec16f83d7089a26ac3138879130e071c34c872705fe059a0fdc2a102ee077475a801083df05dc150803103ba00440f482bd009e3acc75780571e720b7c17083d708ba119c2588e6506de0c6c23f41e9854205dc0ee82c903de08c400886db025a188402781e903f6085c1e984450d5e1bbc25d86bf1182107c75788e883d33abc0f44231806e06fc296421b91ca107c45d42178a8a24320fdc621025a07840ea898507a6130435741ef854205dc0ee813d0022013c0f741b7851206da0f7c2a1027a05dc31b81dd0022019402d805705c2117423382c71d460ca420d831a827b14a401bc177131e0af426784a91cde06fc17184cd00b6036c23284910a5617dc75780370da601c425e413182622ed409e41eb8da6182c0688e5482ef05dc0f5862b037e07bc29641eb9e6607aa0f7c4a907b20b8a0f5c1eb00b63acc05e41eb82ee0f6416f417783d63ccc0bb41eb8c5614ac0dfc50514cd05de15e81bf00ca016c4c982df00ca015c3dd817715f202da0f4c6db06961a6c1a8897b03aa27da0dfc04f017900c63c7877703b21dfa008c1bf0179003e00780110061078e2d681e2837f02b406f41b9884e0cba0d7c21b0d2500c615e8019006e00c20d6c6010be6169a0d5c27518560e2c61741919ba2064468441778aee0eea0b3c95b12da075c4df414b84fa0aaa018c0310d7504f60988c6f02ce325a098c16d11e1047e66c8ca5040e30d206fc0590399036e02d8396812702a42bb83d9077501d625d833680d7029c71f404584aa06740d1402d80fe149a00fce5118ca133200ec5790e89001e017811f024604640038b1b1ed22f2400e8be3003e2d3c0168a87040a2aec52e8bf102c20d4c246871f0cd201ac09f402d9576001c58d8f69179200745f18389003e2d3c06f806d005e047c09181190042024c325866514ba05840358f46803f04640038b1b1ed200745f18bc9005e047c091820304022aec5f88a8714ba12341c3806d02c23d6a00ec01f029e0c8c5248abb063a2fb41188ba2800f2aec0038075005a007400f814f064606e200ec04501b6007452440db800e2d3c0168aff047201d4017811f0bfe048c2fb81190bba29740288318808b001c5a7802d15fe08e403a8189005e047c0918119027a2972016c0750312001c5a7801f029e00bc14d829f0e6e2e8c016801d14922fb4244815f027e198c385832317c6171c700402d853e0a6c39b8ba317da135403a8189000e2d3c2448ae3028a2f8c33386630c8e1c2c016870517e100b6244801f029e0c8c524802d042e0114543407585360a7c03a8aff0e6e3d8c5f68ba30462292203ac007169e01ac017829b053e08e40df891480d706a45f64007803e053c017811f0246046455d8177040e29741098bed000e01ac0d58197149206bc57f4007957600bc08c811f024605dc52e81610426081c5f8848d003e053c0c4813f0cbe19ac33b837b000e054c24e8e8117cd01ae30285f70b4a0a744978e810b09007e5f682c302622fc400f8b1b1ed201d41028abb17922a1c0d5838d0cc1007e55d801f1bf6197c035836315fd007e55d806b15fe065c2438025028a198c385801f00820b0c078813117e219ec0cb8207169e08e42e381ef1cc22f8c5e48ba307d23d4a00fc06b15fe292455d819b003e121c0178eed1bf606fc53e406b80d6009455d406b82962d3c14f829b0e6e2e8c0988bf1090e01ac06d8a491576011601681ad09aa384c75f865f0cce1aac323830d008a0f7c1308f5303de2f2206dc29f05361cdc5d184d5005e3d8c55d818902be2b6c28f8bba80d7052c5a7829f05361cdc5d182c3150e01ac4e78a49035a00b406d81ea82970a7c14d873702622fc416181af029607a42ea832c82970a7c14d8737174606bc524814b150e03640fd81ab157507ee035802d003e07ae322804483d306bc524829f05361cdc5d1802f023e048c08c8299051e062455d8a5d02c207ea0a5c131040e2fc2098c29b053e2aec0128131169e052c57f8737035e2e8c0f48a4882972aec012831507162f247b48b1b090e00bc26b8197028a197c6fd867702960dec0048718829700bc08f81230232084c52e41319576009418a838b17923da458d85350a92121c159802f026217fc14d85f7053e09542e181a91c56176432f86630cee1c2c55f8ba3145e2bfc26b823903d6116c0a589688633084c2694315862a2bfc18c8a490e261aa43348e1315750c667b181890cc22aea18ac6e515750c4e02c88bc86230dbc1df430b8c6214aa181c0591d650b76299806d1d390b6e02089f885af18bc1564157895e055c29641eb8a6a08e40f542b987d60dca154c93d12810206040833083db01bc0f640778bc60eec09380771e7109d61bf8395185908fe6948d3f071a30fa118c01d03d306ac57541e384b60e8c11f40d581aa359a055c29d0156157c0ccc5790441053e1188b79155212240f481e3036609d4078807516222bec26b8199031200bc5948213029e197c1038dfb0cee2dfc0bc800906f509d60f181e9008206d2118c02f02be2aa210bc01b01b601120fdc275003a2b920f1c02f03d22aa40af818916f20a7c14d873716ba13540f18ada83d318242fb829f053214ac05e414d8c5614aa0a4c4ff181104361e98619098208ac0a48b21164a1c8c08082d68017)) (q (ReplayFast.packedGroup 6 0x42c40482bd057e1a14400834b01c21f1402a84ff04da10ac0808811052e0b0410d80b9067a201c3ae8405025610fc37786bf0c7e0ce404e82cb100a0cc41df87e10aee203c02d878081730404408821b100e02e406080c30eba1fbc212827b01f5042e0808ec7102104063d18101009a1d72080c1bf01c21f1414b82bb057e042c407827d0c1e05f40d88809020205cc380868d1dce1d043d34173885a10c44038a47100104060d88809020220140aec0a9065504060b9810102ba042c407860f02fa03843e28297037e09f416082bf0fde124c403842d0dfa1b744b94173837e0b0415f87ef0926201c060810b101e183c13e80e10f8a0a5c0be842d0bda06c44048173022607ac40287a1100507ae04e832a82bb0afc15e815c837f0afc16085ad042d06c60be810b101e183c13e80e10f8a0a5c15f82c1085604ac208826d08821bbc37b86ff1e9e085a0bec0e10f8a0af415f84f309fe0d04400417381c21f1415e82bf00aa057634288008217248c40484110256184c07082bb08d60afc16088030216124c3f780bf04c216b40f588050786110471d86ef0de21a2c32a8241145a079c042838f07423194693815d0fc2084c61b410b9006248c40482c1100e09dc208812b0c260f0c5518efb0881041615e82bf037d038618180e106263aa4408810502fa05cc406806110020af415f87a7051e139c6a88d5506663562082c17d01c20c4c754881102e620343088061100213d4218875d05760afc1608493100e03042d5840b12261e9c2738f1f0e761ccc32b8329008228ac0858809020a197413e823882fb0c4c0708ea910221d7412a826104d21fbc3d3817d009e06c20b9c0e106263aa4408875d02e6098413487ef1ce21e9a0b9c31301c23aa43ae8ef91012397c0b9881105760afc1608275153e23fc37887ef0caa124c4038a33068b010419442759d523be44048061098d03867928ec710061e8c0208809119a0aec15f832506261d7420d88070182103c3d3812b00c2200402c846b069609b413a89790de2097432a87ef01c2017404281cd1c7e07c4496434380ba3b4a19ec2bb057e0134212832c8677052c3a94337857a0b04215842f0862206c40a83d705850cae15e82c107ae0ee218ec2bd058220f471e85f1077d0c6615f82c1018202fc3d684930f3d0c563f48331106d0c3615d82c11bc637641c28d8c85ff0bfc427861d10a90bfe30b861910950bee3ac83310ec50b8e2f782ac85930b24209841110550b263b0840d0ecd0b0e05483b8856715dc2f1427d857a0b042b8856f0fc20cc440242778126201213ac3ff087e09b61e688028473248c40742318aee0f542f1421b857e0b042d883c8832310740c840618a22018210bc7ef0b56124c4034061857a0afc030834883df0aec1608dd71b160e2c6f341eb8582024a0f4c2c1079a0f441e2884f012620da088c6250bba17ec2ef8ef50a4e0af41608110837f14141a041998bf224720c8c0cb1e3505de3f283311049059e0b3890907a223ca0b3c3d3079a23da01bc25b079d003e00782bd02ee3c640308e5d026e3c1c729803702cd05de00784b500b205da0b3c29f02ce1b4a0bbcf1914ce07320b3c03b1e5904f60d78198826707c40cc410d8e6e0ca203bc2771d4101d65d681a2806f12c42c082e2801f003c01b81dd0261016e2b8810c801f01dc02d813d006e05dc0ee806500ea0b8c25686bb001e016c032804f00b601940088f0306423c4c34783dd0a3a2f44456407580ee04f40bb81dd00ea17c475a8e3d002101d6054807700b60194020813d02ce00dc0bb81dd131e0af409981bf08be119403a829903d21b4c0818735017221cc00c807b019a399453183c11c7a0aac306862904aa08c40f7804f09762a440c8889a80eb019400888b7042e012403a8a911782298c06686d28267016c032813300b60a6436980b90152019408181e900821e2c39a80c5003201ec0668e65078238f4155860d0be618a412a86bb0e6e08c410d81ea846321944838e17120907ae1a884d1117d06fe054807700b6019409e803702ee263c15e81bf0532040c0f5807b00321e3c3c9877709762a4a0f5c2990da602e40f48065008239941e080b5058e38f4155860d0c52095407781eb043707bc47a84bb10ca241c0fdc40f002907be484891110ce04ac13941eb9996371463080951afd06fe03b805b00ca04f40bb81dd0267013c0084077827a059c01b817703ba0b24098807711be22dc10b88d5069a01d420f86c10d5a0bec1e888d680ef07740bb8037027a0b7c1708467096204cc0318057057a264c79c81310246045c054898f03d206fc0f58077016a0eb4155808303f6061c0a5808903dd07ee1368245168207be45688af113612ec5484077815201dc05b41eb86a227da0f4c3d71c8906fe48388bf03a6052c4554133806e077409882e1096211a422e82df0152299c4c9813d006e05dc0ee898f05920af40f482990da61cd406281bf02660f0405a83ad058e38f430686290ace109c0f781eb1212240c485893911e507ae43181ea83df27dc237852112b907ae21e86ef0d7e086c154895d18d6161c461841f11d504ce14c80a90e6a11a40998e64837f0a6431a8e4f07ae111c0df85d10c1507a67598010837f02a430586d30e6a39540f58e2e82cf00dc0f48167037e29320b3c1ef0542) (q (ReplayFast.packedGroup 6 0x5041e1843b004d047e0378141078e047c0f4882a825f0f2c4be411f924601bc0a087a300820ffc1e0811f025e10647228421108a015442c882f018204a455182671da103d607a87d083571d9c4fc87f883270be46b5417385220a5c0b7c0e10fa1054e42084930ff1051627a84f7103601843e84141828220dc41283d1124620ea0a0c3cd104904fe212876680ef11cc231847108d61d9c3fc8077021d04be211876a80ef026c03b411f80de0e4207ac1d9109501be1e0806e81771fd4249883280df0af416082c2804f0f1c415400b804e0aec0058d28804f01bc013809582d6059463a402780de009c000406f80de000423582110426025407081df0f2238fc70140958002062400984711bde060c63a818b19c101be0f3879518ca1df2013ccf103b60382012c0e10f95007e00d867e8007089c3df40018002000c005c2bd1a75002660582e705ea36a2001c003001600240138453000200940b581410cce1a9c22980010582007c6ad85330a6e357c68982c5071a0814621401f88a600041628001057a0b0400f8da305ce370200fc2bb057a0b04299838d003e0b9c04a80d4803f373c1038c5e8017000415f8cc51aa6123c012816b0282199c35382c502e6085c1038dbc8013000c0048001003e123c01285bf000201bc55f8e15001501be15e8dab05ce3732005c001157e0b14386800b0cd205ac0a04009801202ec001800103ca0ac415e8027025e123c012816b0282197c33386ab08b6191c353863d00de353c1738d5680df0aec15e82c1058a01bc1738da301aa0e3404ac20718a901be03782eb059a127c16884a105820b1418383df085a025407a84271b822ee4491815d07160f8c15b883a812b0b0461581ab071a081c60a406f857a3672013c001003f0af413b400b858233441c6838b023d002626a8cd709aa00241608dda8013002c0378009000205ac012845102821994344801f0cbe1aac26c84dd09b6135405d800303ca0ffc15f82c10cc20d641ae8309086204fc0a285690bc620cc249821b0fea078c41e400b80020094228816b0282197c3678661071607941ff84d509b613643328689004e04fc1528095003e02ec001847308c605142b485e30016054c11985830ade159c3f38f291abd054e2ba8788801707941ff842102a6110437886550ad2178c32f86cf03ca109410d800b02de0d5c490876282df0dac2b7884482a715a42f188370016086c2b783571089051626c84db09aa0ffc239846308e211ac38086ff0e1e1bdc2e78c4b028a054c210810f051235720a9c44d10a505163cb86270f1904fe00f80bb0006015411a822f0ae238f438086290e1e173c3cb40bb8c1a0a9c71e8054804f10bc216836a803f0a54148822e8007095411c4001803e0b0415d8d8300020d6c05d8cb3025e0afc6ba82b1057a363c058848909aa0ee4694802708b6197c195400181760aec659801f025e0b046c182bf1aea0af46b382b11b1e122426a8003028a000405883b9004e04fc32886d50c860dac165830e827f14cc29b813e828b0aec6598d8f091202ec15882bd057e35d41608d83028a197c05883b9004e0b5c13e8533027f345c1028d9080071354244800900060d7c0a282d70cbe0b34355830e81770aec6c7801f02160aec659872f057e35d42398463091213540a286630e1602ec0c9856681770aec15f8d750582360c659801f0e5e042c15882b3004e0b5c29b8d17040608fc0f58d4a804f0aec15e8d67059a0b44251881519e60184678401f857632cc13a82c10576360c0df806f0a6e32cc09782bf1aea0af46b382b1003e1cbc0a2865f0d9e1a8c16c82d105a60c1422d401f857607b46c882c11b0606fc29b81e7196604bc15f8d75057a359c23182b108d634a4013801f1b1a126c0b7813f02a6197a013ccb319e6260c05d802683db0aec0df81e71966118c235848d1a5207b409f816f1306007c6c641ed85820aec6c1853703ce118c235865f0cca19dc38d81ed15ae084c6c6801f19e506fe15d82b1057a359c15f8d750582360c6598d1705b636441868c4d05820aec6c18533091a080469481bf0aae1c7c334832b82d604fa0dfc2bb0b06161c6c681bf14d10c36299848d025e0084376806d0cbe19a436782d906d20b44169865b060b0c1431c42db857632cc102872f189a0b6c15d82c11b0601b47b942db857609d216bc12f0912135479a814484fb04bc16082bb1b060afc6ba82b10a6e054e22d84d51b1d009e01384a302a6084c1028d1684f7123c4c641e585760af40f28cb304ef32f41738cc884eb12246c741e584ea118c23582bd03ca09dc26584cd152a0acc13e8989057a0b0413d8da284fb0af454a82bb1ace09ee0b581b084ef079415d82bd04ee09ec18682ef181509ee0f282bb04f636340b7878684f7123c01282c502d63b6213bc2bb057a0b046b38da31b52123c012838502de2b720f2c463057611ac15e82bf058234a469c837d1a660094265851503ca351a13ac2bb057a362c6d382e71b9109b6799805484730a8c1558054842f0afc1608db9071a316a0dfc2bb037e352a0f5c25505460b5c02a41bf9de20a8c02a41b18f120b2c3c2419b85b601520bec4f709ea208403087d882e70aec15f82c11aea0e2c6dc410b85760b0461c8d9118ce0e346ee41018fda0cc441e40b9833613f204ecf2500ab) (ReplayFast.packedGroup 6 0x1a7407285a9057e0b042d7884707fa04543788655057a09641b38e9b045202143f680b701cf0cc41ee40e58c3210ac08082930cba01a43ee80e104b20d9c116879680d313fc27b8823020a215a029c0b9002a006c03480530c2e186c42b80919e9a0152034c2bf058216a42d786d9108d014e05c8293002a006c418801f02020af415f82c100a6208c0308105148e1f7442b833f03d2211c27b811f1079014e05c8015003620c400f810100d2215c4d78419108e014c77c87dc80a710c414984ff0dfe1ac40294069886202e41498015003620c400f810109ea1bfc35889af0832211c029c7310057057441e401b8036007e1ff89ae8037039c00d812b02520a14415401b83ca0cdc07388130222098405c860f0b5a02fc14981450f96038400f84f309ea13e401586910036014c089402b81ce20b405c860f004e1bec2208ef91055006e13080bf0cb21a4407281e31dca00ac00d8069031e05e43398090803f098430785ad017e0a4c2f687a50cb21a74348854f01ca078c0e3801f0481051613085ad017e0a4c15d82bf09fe17b432c834501c9039e2398463002a159c05c80e704c2154430785ad0b9a1ccc345824103ce0832073c47308c600542b385ad0172183c13085511566173439d8657010a039c01380b50002065466c40158436005209fc38f0589047e3718730802b00a400a411181720af4160817680530aec15f84210649005605c8029108200543d6805f85760afc3a040158c32009c15d82bf06520cf419280410eca0ffc05f825d002900a601480b900be07b42d7842d0c4a08dc14982bb057e0c9419483ff084a0104140861b0356194c765865c80bf017c19e8111004e02e43b082350de21954377868b080a027412c8e9b1c6a02140f3892c8223009c05c805f067a1d8411a86f10caa101415d82bf065a01044fc809c80bf08dc009847105760afc200805f084a0cb40288185023e0a2c088411f804e00046868cd3032e379202fc4010172137c30c81050b5e10b43128293004e0af4160805f023e1d7c3b183310eb204fc070875709fe1974377834b087904fe30c8c4b0de61bbc393865d0a1613cc1b0405f8802009c05c8199046900a605c8027057a0b0417f8029105a212c42184df080220e419887eb00be10f43798727013a15c40138229161e164412b82590a921ecc146876880bf0af415f82c1067e08fa014c2ff00be209c420802700521d9474186f10caa027420789f903be010443787ac8053109401481df04ee1eb202fc2930b5e05f40f2842d05fe02e4415805f10560bfc05c82bb14d208e425d8201071635fa02fc42d028a07b437f86b100be04fc4d7417d85fe02e401381e502fa13d427b88130f8e137c20080e1037e08a462586f30a3226b20bec2ff01720af4160817d069e066c0e281778ade15c40bb41c58b5e10b414980270cba0714377876110da00a20cdc2ff02fa0d3c2d7842d052602e40138401087a1bbc32e833d023e009c21e81998de2195415d82bf1e4a066c194417d83ca0a4c05c80271026137c0df8571038a0cf43af40c189ea13fc3ea40b984321f6413e884f085607bc37780b905fe21540be8263033219742b48027057a0b040e980c0843302e442a80e103be09f4427842b03de1bbc05c82ff10aa05f413181990cba15a401382bd058203020ccc26f01c2066442285af0ffa16ac42c80b910aa11cc231847108d6077c1a1821884df02e442a87d904de076402a426f833221142d787fd0b5621641378e4a84c70a4414b80e10fb107be13e884f105e0664422840101720bfc42a8027087a0d3c0f28820833306640c8876a833320bc13e884f0436216416082bf09261ff42d68293017221540be82ff0856009c15e812b1d06098437787430cba139c2b480c1923a000205cc27d109e20bc3a6802705620afc16085150182124c10d87fd10b2184c0cc841d0ed604ac7418261017e1bbc3a182730d1602e4772419984fa213c060821b10b220bc206847308c6159c16082bf004e0af41fa819903dd030615d82bf064a211416884250ed6027413e884f105e100406082d30de2195413e884f05760afc3a083290f6e01041318a2a85a709f4427802705a50a26199828885a7312c140c28100a90b4613e8427059b0aec15f804d06510b1615d82c11af60e846e3427d935e108420c884502ba09f441d42c387160b9c631428985760af462b838b188909f613e882f08e6118c2b3810510420aec15e82c106ae0a2415982cb1b4a0e846b242b3857a0afc1608c5918ba0ccc629428984fa18c405a844c84fb09f4142c2af00a909f642a827d03be1eda13ec855060607643ec427785760afc027832c84eb009c2c8856b0ae204ba11fc34b06a2207211cc81b069a212a11ac61914a5040615e82c10ade0402117c22f06a2215a0a9c2bf058219747a785ab02a508ce231846b1e9a1322117c34b020a208a10bc4ff0f3508462b887e6840b0af40308a95126908060f68173004e051425d82b683db0af4160856f0ae20c520f4c42f085a20ca0f2c2bd057e1a120f1c2611d3106fe15e82c10fc60cc440a41418c32009c15e82c10b2221f4080c571020104be25d87ea823f0af4160856f0ae20bea037c02717a20002013c06f004d00a61428054804f009c1e0811f025e00a441583c5028104be0978140804f)))) (q (q (ReplayFast.packedGroup 6 0xab42f8891c818709540618e4f00a9030e0ae8267004a02e42a8802b000a11cc231856705760af41608d811b42371c1c682c30596026c3b140918122042a04fc015017215a42b787f503e23b52048c0b90c3210ec0158431004a001400a802705760af415f82c10aa2154c2a687ff0202124c423840101c61bcc37b86dd01860c0404887ed052a027c1c583e31ac60cd437f409f85820afc00a87ff092600ac012800508e6118c2b38dc3058a109c04d82b281230b0415f87ff0926211c01382b1057a0cc40f8883d06ae366c1d48d1d05aa027c09a402b804a02e4015855101e900ae0f2802a80a7009c00081a919b100ae0158025000a005405c8027057e0b0441187f11036183c249842b081a038c40b86f30dde1bc437b85ab0dba1c9c370870f0b92173412a8053037e15bc1ab83a90212390a029c60f004e0a542b8858d0dfe0d5428b8229103a3bc402a402b804a001423984630ace009c15d82bd0056041453480c9181602d409f814280570094002847308c6159c00a80b9057e0b0441187f10aa2124c6e3881706ae057440a4025804a07944094025800a20c4015802509ea13fc4168ef90f95009601282c1057e00543f98493104e16ac21680b90c1e044401386ff0dbe1b141d5815d104900ae415802b0ec2009c05c800510620b0415f80150fe6124c413840301c610b430786ef0b560444012865d09fe0c4c3e5402b85820afc00a87f30926209c21680b91062183c01380051056100c07186ef0b560444012865d0de21954370847308c6159c06c86f9084e00aa012c291052e0092015c2c1057e00543f98493104e0c04201874b01720ac415d82bd09f60cd427f8d691b5e1f2c2a7854b01c2116c53286a11c15001600a80b9004e0aec15f82c100561fcc41884930c1e209c002882b059a1d8421383270082013c70b82690f5500160158831057a0afc4e48761000a1a144094005800a0b0415f80150fe6124c41385ab0172183c088834d105a3be43e5829709fe197434a80910172014c0e3402b88e6118c2b3802b022603fc173838d004e0aec15e82c101ca035207fc02b057a044c23984630ace03fa089c02b08e6118c2b3802705760af4160838b07420b9c06a80b518a503fe16082e71b49039605a8c56805700ac4d7841d0056039423984630ace02e415d82bd0582042c2a88847022603fc6b241138aa20af415f82c1071e0d5c41e833f01360a24411410b88e6118c2b382bb057a11ac26680c88057039423984630ace02e415d82bd057e0b04015810b0226047c2a8876d059e10246c28d6906ae0ccc41e833f1045047e15d82c11b2636241f0876508260b3a089c47308c6159c00a80b905761ffc3fb8551080e364a085c47308c6159c00a80b905760af415f82c1092612643ff87f10aa239b2015c0e508e6118c2b380b905760af4160802b1b1235942a880ff866603d60f28822805711cc2318567002a0aec15e82bf058200ac73680f5084e124c0f287f081eb0aec23984630ace00ac15f82bd1cda10640ae80f506ae079440b40f585760afc15e8e6d03ca2052015c01501720afc16085510ffe124c423842706ae00aa072c47308c6159c00a80b905760afc16080f51ae635e42a88387071e1ffc0728c470926211c1ab883d0136057421340f5857a0afc16080f507160b9c6cb40f588e6118c2b382bd057e0b9c6cc40e585760afc1608d771b760e2c6df40e38c3210f2061c2bb057e0b046b8838b1b69021615f8db680d30af416087f506621f7a00dc47308c611c423587f90036043c0ef81d302dd006e00d834301e9006e1418054802f01742954015802a27240344015802e11cc23180150ace1d8405c808500aa0aec160801b055208b43a8401b8036021402a825b0172005c3b0855108e6118c00a85670186009c05a8d5e8187021400a8237004e0a3c0c480b50001021600b801b01721d842a8847308c600542b382bb057a08cc0644069859a005c05c801b0ece1d8401b80550aa20b2430785ad00d2052c3a9825f079e173407f824280d3005c05c801b0ece1d8401b80e10eae01540ba833a806f16b4096803680a708b43c3401b802e005405c82bd058220c43b6801b066220f44e4885309be0644423401b802a005c3b680e3010a00543f680170eda006c05c810110620a4c215861901ca211c061840100a61bbc370865d07ce0f94085882300c201a2085c35b09b2100402986f30e4e1d3c15882bb057a13fc27d83350fba038412b82290282154c1c58e211ad9021600a80170eda064404240e5802a005c0c8876c810b005400b876d010a038e4e48852810b0054423842d0fda005c3b6801b0172040441882930c32100402986ef0df61974034869d01c208a41b3406980d21f72029c619004e08bc21e401b857e0b042d485af08ae211a00bc47308c600542b382370172009c00b801308e20afc16080bf003620c400f805310a6186409584410dde1bc437d86550d3a03942d485af108e0ff408a811301c201540c3811f03fe0514071808502160c741d283dc828b0aec160823d047633fc681838b1a01047e0898055023e0954155411f8036005405c8831003e014c429812b004e186422086f10caa0af41608331017e11cc231856701c602141ee810a822702e400a801b00a6214c09580270c32007c22086ef0df6) (q (ReplayFast.packedGroup 6 0x8601080e50242010c04d80e50042080c443828b01b203d4046888d05ca019c047848302c6022a047c1210c060884219843515422ae455283890426268c4cd84031339008604d8433086e10d407d810b0042223454c83dd0b0629841068729150a14cc0478e8114e1023e2458e9f0de9008601080fb0216026c06c85f5086610dc301843507ba160c04785a30c963a04352820d0202382c394853316d5008607d810b0bea10cc21b8603021e192c352802107ba168c740810515a100860108ad0821f042c06c808e8217026c085839f07120e745f0898b1705042e54c838707362a144c58a70821310cc21b83d3079627ca082c1f91705040672c871d0aae12142468aca80cf10dc21a806706ea259a07fc5310a6614d47358b1881f7026c09080b681eb167474840e587fe046c07d40778ac6156c03b4049827604dc02440cb883a032c718403f807e13940c140e3822a03dc023808481c3013407b40d583ba03166fe84b481873cf419084928003000457c40a180020282060c0010af902ee00081c8817300042db40a980021cd204fc001018902760008f3881270004796409180023b82043c0011cd102160008df48033000400c4077800211e2009c3c7002501ce2a182b880df188446e40698256110a030c3c7042d017e30981a680ab2a2c4994031806201544058011037a2512018c011037a00c202ac1d50021009e01381390366014e540801080a3119423684ca80933a2c3bd401b815205ea00ac015026e25dc09b8970802b04dc57340118ada006c3cc801500221f0a019c18b0d0d00ae0fb8caa8037013c2894015827604dc00a8e8b0f790056799814b00921d5400a87c11e4a1f6c2d687d71e9a1f4c30b802b003604dc3cc84e70b961ccc3458241006631e41098c98806700ac3eb8f4d0fa6185c00d80150f823c943ed85ad0f32139c2e587330d1600cc024c13b013609fc10440338f3200543e0875503163b92015c255004f04ec1058f251e6601ca00dc01b1e4a1f6a00dcf330fae15443e44015827604e413582e3049900460ed8776801700cc0324005800200640248efe80071024209840f142d00060138005003600041ed8003002a002c0f0878c80070014136843b0022009c00d80010006001415d82bd15ee09542b2859d003f02d4107401b801600140ef826c80230044005c00b0036007c235800308c60aec15e84cb0ac9007e002862b08d638fc01382bd05822a547018e3d00aa07543df87c7003e1f4409686210696111437986dd012615cc3e6401f84a2001200dc00b08d638fc3c8877d1c061de415e8a950f0a13fc00280270582024c12887890aba1e32009c4ff0ab9002e0028003004e004c2388c65003a029c00a800b003600040c48cf11cbe01640c2824b14b9006e002801d19e201841ed80a7002a0af41608003057602d402c813300360aa42ce8564803722f400180271056204c3b087f304b21c52005c2bd05820cc4001802708c60aec235800b0036132c699401b8006001415d82bd058202d4416896f055234c4693859d05d63502005c005057e0b0424987fb0016212c00d825504b6096442b85db0ed1006e0018027057a0afc57b8b0f047e0ffc24c400b87b6296a001c00504da0a9c15282a1000a009c1608205001624d4049825100061e243c2878d042e1de2001c00b19e2001400e81d50005002e1508205000a118c235801b04623be426583db0015006e02c82a1054e00140f5802708e6118c238846b003e00ac032804d0082013c00d402b80b20a7c002801308e211ac0c480870c56380c72f814708ee01ac0c28579027a0b942d1400b80b20a7c0028583004e004c23882bd0002002c66a81ad031206c475681cd030a2e3c68d81af08ed007e002846308d629b4265401b821e1eac3a9831903f50056136800480230af415f834d06a21a1440d40058056007c0088005002a014c00d884a802301440f2800500be014c11f881d00220a0c1a1805503b21f1a02fc34b0172186400280510b66007c01382bb057a0b04029801103120a0c1a1804f04f2000402a80c107ba247410a83310ad217c439585d90a9209d402f858c8023014c534801f004e0aec23582bd0582302c1ee891d066217c471e8e3f0021017e114812e80a7007c0098471057a0b0402f80530c02141c48e818300dd014e15a800480a30794002821b003e005405c80270ff21d6c3fb87f1046a1bcc37786dd0e4e1afc04e805d00a20ad43fd4051802a007c3fc834b0172186401384f50c3e0eac034402b867a0012014c601004b17c4295401f8052001600f82c1057e00543ff8493108e0094028883d06ae00ac00282bd0596366a028c01f01220574429401f817211cc2318567000a00942a88dd5003e014423984630ace001401280b90aa2014c5e28085005601dc19a860f0862057405d85ab0b9a027c399865d0ade084205dc02b002a0b2c15f82c10175027e029847308c6159c0028025017215445e28085005601dc19a860f08621734399865d02ba027a03bc2bd1b41014e01280b90aa2183c048802b0862005401382bf05821fe40b981ed092621042d585cd0e721ccc393815306aa13fc3e880e1045a1e32028c0250172154423984630ace014c061809104aa0054239846308e211ac06a805504ce09943b3810f00a201da06ac2c1057a) (ReplayFast.packedGroup 6 0x1a2006c00d00b200ac032400d806600347998974806700cc006c035001900e601d8184801b00343158e051e6609445fc803f069600ac493400d801a2b34015818900720192019c4cf001900ae006812f001a00ac0c48033008a0164267811f039a178405d84ab015638fa022c059053e397c7018507095601ac01082b500e900ce0c48053009600cc04c8018806725d4025804d0312014c020800d0056021405b8063003200cc74080f100e2033415a828e807300e45a0403382361ec4129401199660b9c65e400d801a14a44ba82af001a015429489751c7a17c47928011053201140318189005609ac0c0803302b6012c049404580c6027c023804480ab0624006852912ea3ccc0568ad5001e028c157817101ea249a021c05512ca29ac65f4033801a010c0988032802300440e981cf0f1d017606585bc80870224580851f0a42062c68840238ba2008a01ac0351cbd003601a81bd002206240068eac806b3aa4043805900ca01640c4802b00be01740e68ec7037a004414f8035146e119c0078043003238fc0f9806d1e023194073408783120164015805f117a0a3a02fc05900bd010e0de8011053e01ec021809b049200ec05080d68047174c0114075849203bc147405f837a004414f817f04920116042802080030004093403391a22304432890700be243a006c00d015a179c043402b8066031478c813d01c6062402c8e03039a00342878a67099601140718189018a00cc02c81cd001a380c2878075005600d42658b011e3217ec05c8a67027a069409a8cc10666331a062c02b0066070c03a8035031203142948a6d0956036c5668184818b01d4019802b006a070c05d81c1018a394405584ce818b00cc03a813d01c603140d28ca905ea0bbc09c40c599ba0bd41778cb7018a330209ec0e315dd04e664e80c5193d030e2fc85ef0b4502e6272831b01860fcc2728e1101861654127402b81c602e4015413591d2076c75489ba818700d42728e1101860c6a08fc00d0ee9038e07181a1033a047c6ac800f05ce354208fce811a99038e0d0819d006606f40c48d6102da120c0718f1919de127402c81cd015a160c08f866b0e062f6c261411f82a2299c6a840e3833a06846b0818b1a0a067c61380330382070c0718d4d1ab20bbc6a884b5063e1aea071c2f51ab1031618f80c481b7016471f80bb019a03fa05cc18d034a3222022c0b9195100fe08f80da80670624019803f008a038c65082ab027204f43d889df08f6119c65182e1026a327a09ec1a301c706841558189006600fc022813901c61ec44ef8d5508f6119c6ac82e11aa204d619980da81c701145d640db83a2235205cc2ef193d00ce022802b006601160ce818d034a0114644407780ee2c2a038c0b3004101160c4803f034a038c151819d008a2b1c05c87b113be00d422f84e3026a0aac0388975116e036c3158f4311aa008c0458bf90aee231c00988d8826b038c0ce81a501720aac4ba80710c56000c29340b982ca3cc47648c7880e3038c15182ab017225d4583862500e2149a071c135033a069464c40b9804e1ee404d80e3013e3b8c05c804100c603c40104139826a05ac0b2817118e23b246544135991a06846904075808a01d2099cf1d0b2d048e0918064825f3ccc7a684ce824f3d9c106410f821e03d2092cc9102be3392090c6050bee169208fc1db039e25aa08dc05d051d045664a815f19d1044e649815f19cd04460b2816b18e5043e34d86db03aa07841a5897a82170d341a58a1a82130d344414107803a1334253874480e3133456680710536061a082c065151a020c04e41038f7602da068c0d1019a0062080c2f1181503e604f802100ae018c04880f881ff0a74053802081f7016401040f581ea0d441a683ef11cd03d6483834b07de23a2067c5ad04c2033a001c00309e102ae00180aa81b3000c081408d80062a9a045c00315e101ee0018e0c80e3000c53c406d800601ea033c0031cf1010e00180708047000c3054021824e000e001808b0046008400184391cde0b9c17980b5171d008e0018023004210e44468e6f05ce29da011c0030046008421b843508720b9c17a82f305be2e3c04680f5173a0e8470581690d522c4c327872915d22e2a010c0d900ce010c21c843705be000c2fa8603111a023401182eb1d22168c4438b8b071a01b4586802081b3000c0338a7f008603d45e383a10916008c59981210c063a442c182dd176e267c58a822101fe1934728821315c1019e05a8043977a000c1748043011a0bdc001c003020e019c191812480cf181c2fa852b16ca2df428f8b650872263c5ad806716c22df4199874112920684556406780ce0492047c46908c2132a045c8b30119019e0018321020d010e0fa8b868043120454d4003808600840018433086e15841ee4021811e008406c808d00ce022c08489d7131e2e3a010c08b004210cc21a888a81cb08b44d040d98086000c1ff85fd024217d42ee820701ea02da047c0430ac2000a045c0431dc6022c1c283890bfa000c2fa83ff0bba010c1038a70811717f400185f507fe1774021888700ce2dac1ce82071509019e77180438bea17f41ff85d70007008400180430c91000e21984350006019c20084071131019e21a843300062254206889280870084219843500861a7c4444043886610d4208840b13e9))) (q (ReplayFast.packedGroup 6 0x255403784450de61ab400084b70b32167c17e8013015e38ca000c01d078206ec138801f0026050c2a4838f000235ea012c41b1d45003e016800f004a0d343c1400f806600b4006804f0f76005c002800f00820abc06284cf0aca1acc1a688b903b22352020c04f0f76005c1ee80f5007218041884033801a013c0328057005500b600b84cf001a013c0328057001e00ac016813702761e4c02480a106e215941098cf8805b0034027806500ae00ac020802d08320cba016c017001a013c05a806500ae00ac007802d00820f5c2678143000a013c54687bb031206ec0218f491e8e0dcc333805f0d4e080c0648e0b006501060068005009e019405a800f00ae0f7401c836f00be24742fc8079062e019a01cc1b906520e9c0db402d802e133c0c4805b1afe09ec665402b810e0b1a00ec8f311ca235c45d88ef12aa18840304013802600b400f86db00ee00741cd83a100de00aa00fc6db00ee00744aa806f019e02fa00ec07d11a1003600e8017001a016479980bc801b005c006805100ca02cc05a8041001a3a0407880d9003a167402a8018801b0194020801d1e6600341ed83d9016a02cc00b806d00c6007c07880d9015200640558039026222b4455835101a1007e006806d00ca00747998ee30646030c0498a0300e2011c00f401d802e007415786c3002e133c006804b00db04dc036404b803a019405980b50082012c0788ec701b201c41578019008e031a025c01d00ca0abc05a8ee3058e012c763846108ca0064066805580aa083202dc94711e9007600b84cf01660f7401e801d001a029c01d8f251c7a17cc06f805b0262032c457885b11562274458812b0ae21d1a036c1310ee1016e02d894b06a2253201ec137007a016404e80d302aa1e74060403d9ea204dc054803d1c7e394c23484b300da0efa01ecf51026e072c0408055007a0352036c0a900d9034645088a51156229c44f88a9025a28c2040c0810395016e452805b1295032e065840f081a21d2066c29b051e2b4a065c961082621c2057c1fd0ee9016e48d892b00b6253a00ec0af003a0f72009c01311e5031e02a8208810b012c04240c583e6030610e822109660562053c66f0b26029a05fc8ed118a01844804075917e23ec465814911cd00e60aa8e3f00ea01a423380388177042c4764025802e1e3a008c011004902e652b82de815b045c07b402181da0082014c02902cd029e25f89628147028c47d83c511e5028e1e383cd11dd00a601483cd07a2255c4e540a19a3234541758d1e80f302841fe403b802e02f401d80de80ab01e402a40958c0a17dc2d340938c0a17dc2d1408b86a2022a03ec8cf03b222d203bc07d00ee078442e408b91fa23a44838061118100fe2bc803e8113119c22f84ca810f117c336407d80fa21fa03fc8850212225a03ec85d03aa21e203bc85d03ae21da03acf5102aa01640ad406b801e0022013c027018101a614f80fa807f087c049403b801a01fa014c0e5132208ac4e04025807e332200bc017009e14a401287bb00d200a4112829d09562a3401d4067836a019c0c34069804a04ec00b81f30009019e0da82450375015603e8020804b00940278016804b005c01281ba80a7053c1748b2e802723bc47288c9002622ea012c5291d02005c0da85291ca2380c0124045804e027201bc099016d00b601688e104ce0964469403585ce33da016c86910be2182012c2710219005e012800d005a005c458402d801a3d3401288a10522185401b88ab1e863be4318825107ae01141e0889b1c0a22bc45288a7014e228c0168551085e15bc27f84b7056e00d42d680e8806f00340128f4d1142011402988af014e00d40f8889f006e2292029c62b003a38b40334045804a00347a688a1008a227411488af0c5601a40438e031c0a01dc44d4045808a18940068f4d004a228429480751dbe228c02988af096e04b41a58bd715b215c4747810711390116012800d116201d4457804511563d0c452855107ae18c42948e051696031c5978d3700fe2b6402a4045801a00944588075115e3d344508529096e0f4c096806b01ba2bdc02288a704b6227458f889e80eb0034012807504a222ac3158e05114639bc1a5801b169634ba03bc00d1e9a00944508251115604b431088a31cde018400d88a680eb0094006806880d700347a6802511420d2c29188a311b6216a034c62b0a5a1dc40344067828e00bc0ac8ec9124a019a029cec7115501160968b3b114900ee0358044804b009402985291d922b347288e5f00b200ec07f4053804a014c7a8862b070613147648e5100d6397c07d808b09c600ea012c00d00fe0c2c0128529012a028c7378f4d001a022403a812500ee0232044c0b30052088a03bce8105ce323c0af8ce2804b02242948095014639bc006802500ed028e0078a94812b003403f814c811b04440894089812a0452016c00d0059021e3158a6d02ad01b6036837880ef0f04099403d81fe00f400c40759252250c113892e80c70a6c0314047813e011a034c5010a0601da031c0d100e1017e3dd810480bb01741474055811a159a004c10100aa00246b382ef1b1901564af82ed0325014e283893e808f0344147404581f60562008c01105da0bcc657403f972e32c201dc03b030a060c06685070175005e3128016806b00a411040339b023b0c624402b817e) (q (ReplayFast.packedGroup 4 0xa1c02e4005800201340008007016a02c404b800501fa03e4075846d08ca295c17082c70011001e00b8001004e0a1c13f86c300c9001607980450041000600b8001000a17dc0178007089a002c74084cf0242124448b801b0146014c0b080108017000400285f7089a001c14e8299012a00a459e82f9166100160078017000a0144000800d0015003e002801700a2000405b80850002040a006c0a5006d00160068099000a0b1c232800b813a0064005807a801b000405b8005058e119404287ba800b01ac000c00d009e3934091800d009e005c3dd8a8d00ca295c02b8001000a0f641ed8f330172003c00a8013003a02bc087401380ca015c0094015802a3b24046401596ce004e01f8154801f3a0400a40058002003402787bb151a005c267800f00260f5c05c8015003e03040f9813b0009007e00b84cf02aa00762b2817102ca00d467a4015858e04c422e81588027005c267800d009e1eec1ee803d0261003e00b84cf001a013c3dd8015000a0314267815516cd0006006804f0f762a3452b8017001e0f641ed8f330172000407a807f0d3607f409482c70072009405d861501161b6a000c00d009e1eec5468a57001e3ccc00b8031001a013c3dd8a8d14ae019402b800f00560f6c01c802507b202e479980b5002e00fc1e0803900ea) (ReplayFast.packedGroup 2 0x404d8003023200040708003005e051c14c8001050e00ea001c001009a001400b805100060194000811d00ae024405b40038002005c0028051013e133c044808f016602d403883d90b3203e40348a57015a02740578f330006008c0398083048e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22089 : (runProg 6 (evenMask 217) (s22089,get4 s22089 0) p22089).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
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
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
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
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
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
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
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
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h24 h36 h68 h72 h76 h82 h88 h90 h92 h100 h102 h104 h106 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u67 := (R u76 (R u72 (R u68 Z172 68) 72) 76)
  have u66 := (R u76 (R u72 (R u68 Z178 68) 72) 76)
  have u84 := (R u76 (R u72 (R u68 Z184 68) 72) 76)
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u76 (R u72 Z789 72) 76) 79)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s22089 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4524,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u90 Z1320 90),(R Z5849 u106 106),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2349,Z6698,Z2349,Z2349⟩,(R u127 Z3257 127)⟩,⟨⟨(R u65 Z452 65),Z5166,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1539 90),Z6146,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2544 49),(R Z7193 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3561⟩,⟨⟨(R u15 Z727 15),(R Z5302 u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1885,Z6334,Z1885,Z1885⟩,⟨(R u127 Z2834 127),Z7417,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3774⟩,⟨⟨Z1070,Z5499,Z1070,Z1070⟩,⟨Z2139,Z6567,Z2139,Z2139⟩,⟨(R u127 Z3063 127),(R Z7753 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4212 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4644,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1390 u92 92),(R Z5907 u92 92),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u102 Z2388 102),(R (R Z6915 u82 82) u118 118),(R u102 Z2388 102),(R u102 Z2388 102)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u15 Z531 15),(R Z5197 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1606,(R Z6184 u82 82),Z1606,Z1606⟩,⟨(R u49 Z2608 49),(R Z7240 u82 82),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3632⟩,⟨⟨(R u79 Z753 79),Z5323,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1959 102),Z6438,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u24 Z2878 24),(R (R Z7641 u92 92) u118 118),(R u24 Z2878 24),(R u24 Z2878 24)⟩,Z3854⟩,⟨⟨(R u24 Z1089 24),(R Z5636 u106 106),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2156,Z6608,Z2156,Z2156⟩,⟨Z3118,(R Z7781 u104 104),Z3118,Z3118⟩,Z4269⟩⟩,⟨⟨⟨Z247,Z4696,Z247,Z247⟩,⟨Z1470,Z6071,Z1470,Z1470⟩,⟨Z2477,(R Z7117 u92 92),Z2477,Z2477⟩,Z3324⟩,⟨⟨(R u15 Z622 15),(R Z5219 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6220 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u36 Z2667 36),(R (R Z7263 u82 82) u118 118),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3683⟩,⟨⟨Z887,Z5370,Z887,Z887⟩,⟨(R Z2024 u104 104),(R (R Z6486 u92 92) u118 118),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2952 113),(R Z7675 u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3881⟩,⟨⟨Z1167,(R Z5736 u106 106),Z1167,Z1167⟩,⟨Z2242,(R Z6642 u104 104),Z2242,Z2242⟩,⟨Z3194,(R Z7818 u104 104),Z3194,Z3194⟩,Z4322⟩⟩,⟨⟨⟨(R u79 Z346 79),(R Z5062 u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1510,(R Z6104 u82 82),Z1510,Z1510⟩,⟨(R u113 Z2527 113),(R Z7155 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3489⟩,⟨⟨Z693,(R Z5266 u84 84),Z693,Z693⟩,⟨(R (R Z1814 u67 67) u100 100),(R Z6268 u104 104),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨(R u113 Z2743 113),Z7302,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3733⟩,⟨⟨Z972,Z5414,Z972,Z972⟩,⟨Z2095,Z6540,Z2095,Z2095⟩,⟨(R u90 Z3004 90),(R Z7730 u118 118),(R u90 Z3004 90),(R u90 Z3004 90)⟩,(R Z4164 u106 106)⟩,⟨⟨(R u24 Z1200 24),Z5826,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2300,Z6672,Z2300,Z2300⟩,⟨(R Z3229 u118 118),Z7841,(R Z3229 u118 118),(R Z3229 u118 118)⟩,Z4428⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4540,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),Z5855,(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨Z2355,(R Z6704 u118 118),Z2355,Z2355⟩,(R u127 Z3261 127)⟩,⟨⟨Z477,(R Z5174 u106 106),Z477,Z477⟩,⟨(R u90 Z1544 90),Z6151,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u49 Z2548 49),(R (R Z7200 u82 82) u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3585⟩,⟨⟨(R u15 Z731 15),(R Z5308 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1893 u38 38),Z6339,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2846 127),(R Z7471 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3810⟩,⟨⟨Z1076,Z5587,Z1076,Z1076⟩,⟨Z2143,Z6579,Z2143,Z2143⟩,⟨Z3087,Z7758,Z3087,Z3087⟩,(R Z4232 u84 84)⟩⟩,⟨⟨⟨Z194,(R Z4658 u106 106),Z194,Z194⟩,⟨Z1401,Z5939,Z1401,Z1401⟩,⟨Z2401,(R (R Z7020 u104 104) u118 118),Z2401,Z2401⟩,(R u127 Z3294 127)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z5203 u84 84),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1629,(R Z6194 u82 82),Z1629,Z1629⟩,⟨(R u113 Z2623 113),(R Z7245 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3641⟩,⟨⟨(R u15 Z761 15),Z5341,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R Z6454 u92 92),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u118 118),(R Z7647 u92 92),(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118)⟩,Z3861⟩,⟨⟨Z1094,Z5643,Z1094,Z1094⟩,⟨Z2212,Z6616,Z2212,Z2212⟩,⟨Z3124,Z7788,Z3124,Z3124⟩,(R Z4286 u106 106)⟩⟩,⟨⟨⟨(R u72 Z276 72),Z4710,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1481,Z6082,Z1481,Z1481⟩,⟨(R (R Z2502 u80 80) u104 104),(R Z7130 u104 104),(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,Z3415⟩,⟨⟨(R u79 Z647 79),(R (R Z5240 u84 84) u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1765,(R (R Z6227 u82 82) u118 118),Z1765,Z1765⟩,⟨(R Z2694 u100 100),(R (R Z7273 u82 82) u104 104),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3692⟩,⟨⟨Z922,Z5394,Z922,Z922⟩,⟨Z2029,Z6495,Z2029,Z2029⟩,⟨Z2965,(R Z7690 u104 104),Z2965,Z2965⟩,Z3886⟩,⟨⟨(R Z1177 u88 88),Z5747,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2248,Z6654,Z2248,Z2248⟩,⟨Z3198,(R Z7823 u104 104),Z3198,Z3198⟩,(R Z4342 u106 106)⟩⟩,⟨⟨⟨(R u1 Z408 1),(R Z5072 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1520,(R Z6122 u92 92),Z1520,Z1520⟩,⟨(R u113 Z2531 113),Z7167,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3496⟩,⟨⟨Z697,(R Z5289 u84 84),Z697,Z697⟩,⟨(R u36 Z1820 36),Z6278,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R Z2774 u38 38),(R Z7338 u92 92),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3746⟩,⟨⟨Z979,Z5453,Z979,Z979⟩,⟨Z2108,Z6547,Z2108,Z2108⟩,⟨Z3018,Z7737,Z3018,Z3018⟩,Z4180⟩,⟨⟨(R Z1256 u26 26),Z5831,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2326,Z6679,Z2326,Z2326⟩,⟨(R u63 Z3239 63),(R Z7846 u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩,Z4456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4552,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1341,Z5859,Z1341,Z1341⟩,⟨Z2364,(R Z6711 u118 118),Z2364,Z2364⟩,(R u63 Z3266 63)⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z5179,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6160,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2569 113),(R (R Z7229 u82 82) u92 92),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3596⟩,⟨⟨(R u15 Z737 15),(R Z5312 u84 84),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u102 Z1899 102),Z6410,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2852 127),(R Z7486 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3829⟩,⟨⟨(R u24 Z1080 24),(R Z5601 u106 106),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2147,Z6587,Z2147,Z2147⟩,⟨Z3094,Z7762,Z3094,Z3094⟩,(R Z4244 u84 84)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4672 u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1416 u26 26),Z6042,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7034 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u76 (R u68 Z593 68) 76),(R Z5207 u84 84),(R u76 (R u68 Z593 68) 76),(R u76 (R u68 Z593 68) 76)⟩,⟨Z1659,(R Z6203 u82 82),Z1659,Z1659⟩,⟨(R u113 Z2634 113),(R (R Z7250 u82 82) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3658⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5352,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1977,(R (R Z6466 u92 92) u104 104),Z1977,Z1977⟩,⟨Z2912,(R Z7654 u92 92),Z2912,Z2912⟩,Z3868⟩,⟨⟨(R (R Z1123 u82 82) u88 88),Z5693,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2224,Z6627,Z2224,Z2224⟩,⟨(R u127 Z3153 127),Z7795,(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4300⟩⟩,⟨⟨⟨(R u102 Z293 102),Z4718,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1497,Z6091,Z1497,Z1497⟩,⟨(R u49 Z2510 49),(R Z7138 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3427⟩,⟨⟨(R u79 Z658 79),(R Z5255 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u36 Z1773 36),(R Z6232 u82 82),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z7278 u82 82),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,Z3701⟩,⟨⟨Z940,Z5403,Z940,Z940⟩,⟨(R u36 Z2047 36),Z6519,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2977,(R Z7703 u118 118),Z2977,Z2977⟩,(R Z4124 u84 84)⟩,⟨⟨(R u24 Z1184 24),(R Z5817 u106 106),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R u36 Z2256 36),Z6660,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3213,(R (R Z7830 u104 104) u118 118),Z3213,Z3213⟩,Z4356⟩⟩,⟨⟨⟨(R u65 Z434 65),Z5084,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1531 90),Z6132,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u113 Z2535 113),(R Z7177 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3521⟩,⟨⟨Z715,(R (R Z5293 u84 84) u106 106),Z715,Z715⟩,⟨(R u36 Z1826 36),(R Z6286 u118 118),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R Z2779 u38 38),Z7356,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3759⟩,⟨⟨(R u24 Z988 24),Z5459,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2125,Z6555,Z2125,Z2125⟩,⟨(R u63 Z3025 63),(R Z7741 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4190 u84 84)⟩,⟨⟨(R u90 Z1262 90),(R Z5838 u106 106),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2338,Z6686,Z2338,Z2338⟩,(R u127 Z3249 127),Z4484⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z4634,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1366,Z5866,Z1366,Z1366⟩,⟨(R u102 Z2376 102),(R (R Z6905 u82 82) u92 92),(R u102 Z2376 102),(R u102 Z2376 102)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u90 (R u76 Z488 76) 90),Z5189,(R u90 (R u76 Z488 76) 90),(R u90 (R u76 Z488 76) 90)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6168,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2594,(R (R (R Z7236 u82 82) u92 92) u118 118),Z2594,Z2594⟩,Z3616⟩,⟨⟨(R u79 Z749 79),Z5319,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1911,Z6428,Z1911,Z1911⟩,⟨(R u24 Z2866 24),(R Z7598 u104 104),(R u24 Z2866 24),(R u24 Z2866 24)⟩,Z3845⟩,⟨⟨Z1085,Z5628,Z1085,Z1085⟩,⟨Z2152,(R Z6595 u118 118),Z2152,Z2152⟩,⟨Z3105,Z7775,Z3105,Z3105⟩,Z4254⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4684,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1452,Z6063,Z1452,Z1452⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7062,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3317⟩,⟨⟨Z618,(R Z5214 u84 84),Z618,Z618⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6212 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u36 Z2657 36),(R (R Z7258 u82 82) u104 104),(R u36 Z2657 36),(R u36 Z2657 36)⟩,Z3666⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5366 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2002,(R Z6476 u92 92),Z2002,Z2002⟩,⟨(R u113 Z2940 113),(R Z7662 u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3876⟩,⟨⟨(R (R Z1127 u82 82) u118 118),Z5728,(R (R Z1127 u82 82) u118 118),(R (R Z1127 u82 82) u118 118)⟩,⟨Z2237,(R Z6633 u104 104),Z2237,Z2237⟩,⟨(R u127 Z3164 127),Z7803,(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4310⟩⟩,⟨⟨⟨(R u79 (R u72 Z334 72) 79),Z4732,(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨Z1503,Z6099,Z1503,Z1503⟩,⟨(R u49 Z2518 49),Z7146,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3458⟩,⟨⟨Z671,(R Z5262 u84 84),Z671,Z671⟩,⟨Z1791,Z6254,Z1791,Z1791⟩,⟨(R u49 Z2712 49),(R Z7286 u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3710⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5408,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z2087,Z6535,Z2087,Z2087⟩,⟨(R Z2990 u26 26),(R (R Z7716 u104 104) u118 118),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z4140⟩,⟨⟨(R u24 Z1191 24),(R Z5821 u106 106),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u76 Z2278 76),(R Z6667 u118 118),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R Z3225 u118 118),Z7834,(R Z3225 u118 118),(R Z3225 u118 118)⟩,Z4364⟩⟩,⟨⟨⟨(R u65 Z446 65),Z5099,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1535,Z6138,Z1535,Z1535⟩,⟨(R u113 Z2540 113),(R (R Z7186 u82 82) u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3555⟩,⟨⟨(R Z719 u80 80),(R (R Z5297 u84 84) u106 106),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u36 Z1835 36),(R Z6302 u92 92),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u63 Z2820 63),(R Z7380 u104 104),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3763⟩,⟨⟨Z1046,Z5463,Z1046,Z1046⟩,⟨(R Z2134 u106 106),(R Z6562 u118 118),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3051 127),Z7747,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4196 u84 84)⟩,⟨⟨(R u90 Z1271 90),(R Z5845 u106 106),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2344,Z6692,Z2344,Z2344⟩,(R u127 Z3253 127),Z4500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4528 u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 Z1321 90),(R Z5850 u106 106),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2351,Z6699,Z2351,Z2351⟩,(R u127 Z3258 127)⟩,⟨⟨Z455,Z5168,Z455,Z455⟩,⟨Z1541,Z6147,Z1541,Z1541⟩,⟨(R u49 Z2545 49),(R (R Z7195 u82 82) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3572⟩,⟨⟨(R u15 Z728 15),(R Z5303 u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1886,Z6335,Z1886,Z1886⟩,⟨(R u127 Z2837 127),Z7422,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3793⟩,⟨⟨Z1072,Z5503,Z1072,Z1072⟩,⟨Z2140,Z6568,Z2140,Z2140⟩,⟨Z3071,Z7754,Z3071,Z3071⟩,(R Z4222 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4648,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1392 u92 92),Z5915,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u102 Z2389 102),(R Z6944 u118 118),(R u102 Z2389 102),(R u102 Z2389 102)⟩,(R u127 Z3291 127)⟩,⟨⟨(R Z536 u12 12),(R Z5200 u84 84),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u24 Z1617 24),(R (R Z6186 u82 82) u92 92),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2610 49),(R (R Z7241 u82 82) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3635⟩,⟨⟨(R u79 Z754 79),Z5324,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1968 102),Z6439,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2880,(R Z7643 u92 92),Z2880,Z2880⟩,Z3858⟩,⟨⟨(R u24 Z1090 24),(R Z5637 u106 106),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2157,Z6610,Z2157,Z2157⟩,⟨(R Z3119 u92 92),Z7782,(R Z3119 u92 92),(R Z3119 u92 92)⟩,Z4270⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z4700,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1471,Z6078,Z1471,Z1471⟩,⟨Z2478,Z7123,Z2478,Z2478⟩,Z3326⟩,⟨⟨(R u15 Z634 15),(R Z5220 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1712,(R Z6222 u82 82),Z1712,Z1712⟩,⟨Z2669,(R Z7264 u82 82),Z2669,Z2669⟩,Z3684⟩,⟨⟨(R Z888 u26 26),Z5371,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z2025 u104 104),(R (R Z6487 u92 92) u118 118),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2955 113),(R Z7677 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3882⟩,⟨⟨Z1168,Z5738,Z1168,Z1168⟩,⟨Z2243,(R Z6644 u104 104),Z2243,Z2243⟩,⟨Z3195,(R Z7819 u104 104),Z3195,Z3195⟩,Z4326⟩⟩,⟨⟨⟨(R u72 (R u68 Z380 68) 72),(R Z5068 u84 84),(R u72 (R u68 Z380 68) 72),(R u72 (R u68 Z380 68) 72)⟩,⟨Z1514,Z6106,Z1514,Z1514⟩,⟨(R u113 Z2528 113),(R Z7157 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3491⟩,⟨⟨Z694,(R Z5267 u84 84),Z694,Z694⟩,⟨(R (R Z1815 u67 67) u100 100),Z6270,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R u113 Z2744 113),(R Z7333 u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3735⟩,⟨⟨Z974,Z5415,Z974,Z974⟩,⟨Z2104,(R Z6542 u104 104),Z2104,Z2104⟩,⟨(R u90 Z3006 90),(R Z7734 u104 104),(R u90 Z3006 90),(R u90 Z3006 90)⟩,Z4168⟩,⟨⟨(R u24 Z1204 24),Z5827,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2312,Z6674,Z2312,Z2312⟩,⟨(R u63 Z3233 63),Z7843,(R u63 Z3233 63),(R u63 Z3233 63)⟩,Z4440⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4542,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),Z5856,(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨Z2358,Z6706,Z2358,Z2358⟩,(R u127 Z3263 127)⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R Z5176 u106 106),(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨(R u90 Z1545 90),Z6154,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2549 49),(R Z7201 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3589⟩,⟨⟨(R u15 Z732 15),(R Z5309 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1894 u38 38),(R Z6342 u118 118),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2847 127),(R (R Z7472 u104 104) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3813⟩,⟨⟨(R u24 Z1077 24),Z5595,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2144,Z6580,Z2144,Z2144⟩,⟨Z3091,Z7759,Z3091,Z3091⟩,(R Z4238 u84 84)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4660 u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1403,Z6030,Z1403,Z1403⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7022,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z550 79),(R Z5204 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R (R Z1653 u80 80) u88 88) u92 92),(R Z6195 u82 82),(R (R (R Z1653 u80 80) u88 88) u92 92),(R (R (R Z1653 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2624 113),(R (R Z7246 u82 82) u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3642⟩,⟨⟨(R u15 Z762 15),(R Z5345 u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),(R Z6455 u92 92),(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R (R (R Z2909 u88 88) u104 104) u118 118),(R Z7649 u92 92),(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118)⟩,Z3863⟩,⟨⟨Z1095,Z5648,Z1095,Z1095⟩,⟨Z2214,Z6619,Z2214,Z2214⟩,⟨(R u63 Z3127 63),(R Z7789 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4288 u106 106)⟩⟩,⟨⟨⟨(R u102 (R u72 Z277 72) 102),Z4712,(R u102 (R u72 Z277 72) 102),(R u102 (R u72 Z277 72) 102)⟩,⟨Z1490,Z6083,Z1490,Z1490⟩,⟨(R (R Z2504 u80 80) u104 104),Z7131,(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,Z3417⟩,⟨⟨(R u79 Z648 79),(R Z5243 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u36 Z1770 36),(R (R Z6228 u82 82) u118 118),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R (R Z2696 u84 84) u100 100),(R (R Z7275 u82 82) u104 104),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z3694⟩,⟨⟨Z935,(R Z5399 u106 106),Z935,Z935⟩,⟨(R u36 Z2035 36),Z6510,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2966,Z7692,Z2966,Z2966⟩,(R Z3946 u106 106)⟩,⟨⟨(R Z1179 u88 88),Z5748,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u36 Z2250 36),Z6655,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3199,(R Z7824 u104 104),Z3199,Z3199⟩,(R Z4344 u106 106)⟩⟩,⟨⟨⟨(R u1 Z414 1),Z5075,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1527 90),Z6126,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2532 113),Z7169,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3498⟩,⟨⟨Z703,(R Z5290 u84 84),Z703,Z703⟩,⟨(R u36 Z1821 36),Z6282,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R Z2776 u38 38),(R Z7340 u92 92),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3747⟩,⟨⟨(R u24 Z981 24),Z5456,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2109,Z6548,Z2109,Z2109⟩,⟨(R u63 Z3019 63),Z7738,(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z4184⟩,⟨⟨(R Z1257 u26 26),Z5833,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2327,Z6680,Z2327,Z2327⟩,(R u63 Z3242 63),Z4460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4624 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1343,Z5863,Z1343,Z1343⟩,⟨Z2367,(R Z6712 u118 118),Z2367,Z2367⟩,(R u63 Z3267 63)⟩,⟨⟨(R Z484 u26 26),Z5183,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6162 u118 118),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2570 113),(R (R (R Z7231 u82 82) u92 92) u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3613⟩,⟨⟨(R u15 Z741 15),Z5314,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1900 102),Z6416,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2855,Z7583,Z2855,Z2855⟩,Z3830⟩,⟨⟨Z1081,Z5605,Z1081,Z1081⟩,⟨Z2148,Z6588,Z2148,Z2148⟩,⟨Z3095,Z7765,Z3095,Z3095⟩,(R Z4246 u84 84)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4676,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1418 u12 12) u26 26),Z6050,(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7044 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u76 (R u68 Z600 68) 76),(R Z5209 u84 84),(R u76 (R u68 Z600 68) 76),(R u76 (R u68 Z600 68) 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6206 u82 82) u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2635 113),(R Z7252 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3661⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5360,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1978,(R (R Z6468 u92 92) u104 104),Z1978,Z1978⟩,⟨(R u49 Z2920 49),(R Z7655 u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3873⟩,⟨⟨(R (R (R Z1124 u82 82) u88 88) u118 118),Z5694,(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨Z2229,Z6628,Z2229,Z2229⟩,⟨(R u127 Z3154 127),(R Z7796 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4304⟩⟩,⟨⟨⟨Z300,Z4720,Z300,Z300⟩,⟨Z1499,Z6092,Z1499,Z1499⟩,⟨(R u49 Z2511 49),Z7139,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3451⟩,⟨⟨(R u79 Z659 79),(R Z5257 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u36 Z1774 36),Z6234,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨Z2700,(R Z7283 u82 82),Z2700,Z2700⟩,Z3703⟩,⟨⟨Z941,Z5404,Z941,Z941⟩,⟨(R (R Z2054 u8 8) u38 38),Z6523,(R (R Z2054 u8 8) u38 38),(R (R Z2054 u8 8) u38 38)⟩,⟨Z2979,Z7707,Z2979,Z2979⟩,Z4128⟩,⟨⟨(R u24 Z1186 24),(R Z5818 u106 106),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R u36 Z2259 36),Z6663,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3219,(R Z7831 u104 104),Z3219,Z3219⟩,Z4358⟩⟩,⟨⟨⟨(R u65 Z437 65),Z5085,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1532 90),Z6134,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2537 113),(R (R Z7181 u82 82) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3524⟩,⟨⟨Z716,(R (R Z5294 u84 84) u106 106),Z716,Z716⟩,⟨(R u36 Z1829 36),Z6290,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2806,Z7357,Z2806,Z2806⟩,Z3760⟩,⟨⟨Z1023,Z5460,Z1023,Z1023⟩,⟨(R Z2130 u106 106),Z6556,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3036 63),Z7742,(R u63 Z3036 63),(R u63 Z3036 63)⟩,(R Z4191 u84 84)⟩,⟨⟨(R u90 Z1264 90),(R Z5839 u106 106),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2339,Z6687,Z2339,Z2339⟩,(R u127 Z3250 127),(R Z4488 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4636,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1381,Z5870,Z1381,Z1381⟩,⟨(R u102 Z2382 102),(R Z6906 u82 82),(R u102 Z2382 102),(R u102 Z2382 102)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u90 (R u76 Z497 76) 90),(R Z5193 u84 84),(R u90 (R u76 Z497 76) 90),(R u90 (R u76 Z497 76) 90)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6170 u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2597 49),(R (R Z7237 u82 82) u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3618⟩,⟨⟨(R u79 Z750 79),(R Z5320 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1923,Z6430,Z1923,Z1923⟩,⟨Z2871,Z7600,Z2871,Z2871⟩,Z3847⟩,⟨⟨Z1086,(R Z5633 u106 106),Z1086,Z1086⟩,⟨Z2153,Z6599,Z2153,Z2153⟩,⟨Z3109,(R Z7776 u104 104),Z3109,Z3109⟩,Z4256⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4688,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1454,Z6066,Z1454,Z1454⟩,⟨Z2454,(R Z7108 u92 92),Z2454,Z2454⟩,Z3318⟩,⟨⟨(R u15 Z619 15),(R (R Z5215 u84 84) u106 106),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6214 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u36 Z2664 36),(R Z7259 u82 82),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3668⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5367,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2015,(R Z6478 u92 92),Z2015,Z2015⟩,⟨(R u113 Z2943 113),(R (R Z7668 u92 92) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3878⟩,⟨⟨(R (R (R Z1128 u82 82) u88 88) u118 118),Z5729,(R (R (R Z1128 u82 82) u88 88) u118 118),(R (R (R Z1128 u82 82) u88 88) u118 118)⟩,⟨Z2238,(R Z6634 u104 104),Z2238,Z2238⟩,⟨(R u127 Z3166 127),Z7804,(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4312⟩⟩,⟨⟨⟨(R u79 (R u72 Z335 72) 79),(R Z5057 u84 84),(R u79 (R u72 Z335 72) 79),(R u79 (R u72 Z335 72) 79)⟩,⟨Z1504,Z6100,Z1504,Z1504⟩,⟨(R u49 Z2524 49),Z7147,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3460⟩,⟨⟨Z688,(R Z5263 u84 84),Z688,Z688⟩,⟨Z1808,Z6258,Z1808,Z1808⟩,⟨(R u49 Z2717 49),(R (R Z7288 u82 82) u118 118),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3718⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5409,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2089,Z6536,Z2089,Z2089⟩,⟨(R u90 Z2995 90),Z7718,(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z4144⟩,⟨⟨(R u24 Z1193 24),Z5823,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R u76 Z2287 76),(R Z6668 u118 118),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3226,(R Z7835 u118 118),Z3226,Z3226⟩,Z4366⟩⟩,⟨⟨⟨(R u65 Z447 65),Z5115,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1536,Z6139,Z1536,Z1536⟩,⟨Z2541,(R (R Z7190 u82 82) u92 92),Z2541,Z2541⟩,Z3557⟩,⟨⟨(R Z721 u80 80),(R Z5299 u84 84),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u36 (R Z1843 u4 4) 36),Z6310,(R u36 (R Z1843 u4 4) 36),(R u36 (R Z1843 u4 4) 36)⟩,⟨(R u63 Z2823 63),(R (R Z7381 u104 104) u118 118),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3764⟩,⟨⟨Z1048,Z5485,Z1048,Z1048⟩,⟨Z2135,(R Z6563 u118 118),Z2135,Z2135⟩,⟨(R u127 Z3056 127),(R Z7748 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4202 u84 84)⟩,⟨⟨Z1273,(R Z5846 u106 106),Z1273,Z1273⟩,⟨Z2345,(R Z6694 u118 118),Z2345,Z2345⟩,(R u127 Z3254 127),Z4504⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4532,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u90 Z1324 90),Z5853,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2352,Z6700,Z2352,Z2352⟩,(R u127 Z3259 127)⟩,⟨⟨Z459,Z5169,Z459,Z459⟩,⟨Z1542,Z6148,Z1542,Z1542⟩,⟨(R u49 Z2546 49),(R Z7197 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3575⟩,⟨⟨(R u15 Z729 15),(R Z5304 u84 84),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1891,Z6336,Z1891,Z1891⟩,⟨(R u127 Z2840 127),(R Z7442 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3794⟩,⟨⟨Z1074,Z5506,Z1074,Z1074⟩,⟨Z2141,Z6571,Z2141,Z2141⟩,⟨Z3085,Z7755,Z3085,Z3085⟩,(R Z4224 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4652 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1393,Z5931,Z1393,Z1393⟩,⟨(R u102 Z2394 102),(R (R Z6980 u92 92) u118 118),(R u102 Z2394 102),(R u102 Z2394 102)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z5201 u84 84) u106 106),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u24 Z1623 24),(R (R Z6188 u82 82) u92 92),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u113 Z2621 113),(R Z7243 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3637⟩,⟨⟨(R u79 Z755 79),Z5325,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),(R Z6442 u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R Z7645 u92 92) u104 104),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3859⟩,⟨⟨(R u24 Z1091 24),Z5638,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2189,Z6611,Z2189,Z2189⟩,⟨(R Z3120 u92 92),Z7786,(R Z3120 u92 92),(R Z3120 u92 92)⟩,Z4271⟩⟩,⟨⟨⟨(R Z272 u38 38),Z4704,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1478,Z6079,Z1478,Z1478⟩,⟨Z2479,Z7128,Z2479,Z2479⟩,Z3376⟩,⟨⟨(R u79 Z645 79),(R Z5221 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1737 u38 38),(R Z6223 u82 82),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2678,(R Z7267 u82 82),Z2678,Z2678⟩,Z3686⟩,⟨⟨(R Z889 u26 26),Z5372,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z2027 u104 104),(R Z6490 u92 92),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2958 113),(R Z7679 u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3883⟩,⟨⟨Z1174,Z5739,Z1174,Z1174⟩,⟨(R u36 Z2244 36),(R Z6649 u104 104),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3196,(R Z7820 u104 104),Z3196,Z3196⟩,Z4328⟩⟩,⟨⟨⟨(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),(R Z5070 u84 84),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104)⟩,⟨Z1515,Z6110,Z1515,Z1515⟩,⟨(R u113 Z2529 113),Z7158,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3493⟩,⟨⟨Z695,(R (R Z5285 u84 84) u106 106),Z695,Z695⟩,⟨(R Z1817 u67 67),Z6274,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u113 Z2745 113),(R Z7334 u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3739⟩,⟨⟨(R u24 Z975 24),Z5416,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2105,(R Z6544 u104 104),Z2105,Z2105⟩,⟨(R u90 Z3009 90),Z7735,(R u90 Z3009 90),(R u90 Z3009 90)⟩,Z4172⟩,⟨⟨(R u24 (R Z1208 u8 8) 24),Z5828,(R u24 (R Z1208 u8 8) 24),(R u24 (R Z1208 u8 8) 24)⟩,⟨Z2318,Z6675,Z2318,Z2318⟩,⟨(R u63 Z3235 63),(R Z7844 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩,(R Z4444 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4544,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),Z5857,(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨Z2360,Z6707,Z2360,Z2360⟩,Z3264⟩,⟨⟨(R Z481 u12 12),(R Z5177 u106 106),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1546,Z6158,Z1546,Z1546⟩,⟨(R u49 Z2550 49),(R (R Z7227 u82 82) u92 92),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3591⟩,⟨⟨(R u15 Z734 15),(R Z5310 u84 84),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1896 u38 38),Z6346,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2849 127),Z7479,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3817⟩,⟨⟨(R u24 Z1078 24),Z5596,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2145,Z6583,Z2145,Z2145⟩,⟨Z3092,Z7760,Z3092,Z3092⟩,(R Z4240 u84 84)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4664 u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1412,(R Z6034 u82 82),Z1412,Z1412⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7026,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u79 Z551 79),(R Z5205 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6196 u82 82),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2632 113),(R Z7247 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3654⟩,⟨⟨(R u15 Z768 15),Z5349,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z6456 u92 92),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z7651 u92 92),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,Z3864⟩,⟨⟨Z1096,(R Z5656 u106 106),Z1096,Z1096⟩,⟨Z2217,Z6620,Z2217,Z2217⟩,⟨(R u63 Z3128 63),Z7790,(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4296⟩⟩,⟨⟨⟨(R u102 (R u72 Z288 72) 102),Z4714,(R u102 (R u72 Z288 72) 102),(R u102 (R u72 Z288 72) 102)⟩,⟨Z1495,Z6086,Z1495,Z1495⟩,⟨(R (R Z2505 u80 80) u104 104),Z7132,(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,Z3418⟩,⟨⟨(R u79 Z656 79),(R Z5244 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u36 Z1771 36),(R Z6230 u82 82),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R (R Z2697 u84 84) u100 100),(R (R (R Z7276 u82 82) u104 104) u118 118),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,Z3696⟩,⟨⟨Z938,(R Z5400 u106 106),Z938,Z938⟩,⟨(R u36 Z2036 36),Z6511,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2968,(R Z7695 u118 118),Z2968,Z2968⟩,Z3966⟩,⟨⟨(R Z1180 u88 88),Z5750,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u36 Z2253 36),Z6658,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3200,(R (R Z7825 u104 104) u118 118),Z3200,Z3200⟩,Z4348⟩⟩,⟨⟨⟨(R u1 Z415 1),Z5077,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1528,Z6130,Z1528,Z1528⟩,⟨(R u113 Z2533 113),Z7171,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3500⟩,⟨⟨Z704,(R Z5291 u84 84),Z704,Z704⟩,⟨(R u36 Z1823 36),Z6283,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R Z2777 u38 38),(R (R Z7341 u92 92) u118 118),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3756⟩,⟨⟨(R u24 Z983 24),(R Z5457 u106 106),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2121,Z6551,Z2121,Z2121⟩,⟨(R u63 Z3023 63),(R Z7739 u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z4188⟩,⟨⟨(R Z1259 u26 26),Z5834,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2328,(R Z6682 u118 118),Z2328,Z2328⟩,(R u63 Z3247 63),Z4468⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4628,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1362,Z5864,Z1362,Z1362⟩,⟨(R Z2369 u38 38),Z6896,(R Z2369 u38 38),(R Z2369 u38 38)⟩,(R u63 Z3268 63)⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z5186,(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6166,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2575 113),(R (R Z7233 u82 82) u92 92),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3614⟩,⟨⟨(R u79 Z747 79),Z5315,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1901 102),(R Z6424 u104 104),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2859,(R Z7590 u104 104),Z2859,Z2859⟩,Z3831⟩,⟨⟨Z1082,Z5606,Z1082,Z1082⟩,⟨Z2150,Z6591,Z2150,Z2150⟩,⟨Z3096,Z7767,Z3096,Z3096⟩,(R Z4248 u84 84)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4678,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1420 u12 12) u26 26),(R Z6054 u92 92),(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7048 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u76 (R u68 Z606 68) 76),(R Z5210 u84 84),(R u76 (R u68 Z606 68) 76),(R u76 (R u68 Z606 68) 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6210 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2636 113),(R Z7254 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3663⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5362,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1989,(R Z6470 u92 92),Z1989,Z1989⟩,⟨(R u49 Z2921 49),(R Z7657 u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3874⟩,⟨⟨(R (R (R Z1125 u82 82) u88 88) u118 118),Z5698,(R (R (R Z1125 u82 82) u88 88) u118 118),(R (R (R Z1125 u82 82) u88 88) u118 118)⟩,⟨Z2230,(R Z6630 u104 104),Z2230,Z2230⟩,⟨(R u127 Z3162 127),(R Z7797 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4306⟩⟩,⟨⟨⟨(R u15 Z320 15),Z4724,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1500,(R Z6095 u118 118),Z1500,Z1500⟩,⟨(R u49 Z2514 49),Z7140,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3452⟩,⟨⟨(R u79 Z660 79),(R Z5260 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1782,Z6242,Z1782,Z1782⟩,⟨(R u49 Z2706 49),(R Z7284 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3704⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z5405,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z2083,Z6524,Z2083,Z2083⟩,⟨Z2986,(R Z7710 u118 118),Z2986,Z2986⟩,Z4130⟩,⟨⟨(R u24 Z1187 24),(R Z5819 u106 106),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2274,Z6664,Z2274,Z2274⟩,⟨Z3222,(R (R Z7832 u104 104) u118 118),Z3222,Z3222⟩,Z4360⟩⟩,⟨⟨⟨(R u65 Z440 65),Z5087,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1533 90),Z6135,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2538 113),(R Z7183 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3547⟩,⟨⟨Z717,(R (R Z5295 u84 84) u106 106),Z717,Z717⟩,⟨(R u36 Z1830 36),Z6292,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u63 Z2814 63),Z7359,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3761⟩,⟨⟨Z1025,Z5461,Z1025,Z1025⟩,⟨(R Z2131 u106 106),Z6559,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3037 63),Z7743,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4192 u84 84)⟩,⟨⟨(R u90 Z1265 90),(R Z5843 u106 106),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2342,Z6690,Z2342,Z2342⟩,(R u127 Z3251 127),Z4492⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4640,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1388 u92 92),Z5895,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u102 Z2383 102),(R (R Z6910 u82 82) u104 104),(R u102 Z2383 102),(R u102 Z2383 102)⟩,(R u63 Z3272 63)⟩,⟨⟨Z512,(R Z5195 u84 84),Z512,Z512⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6174 u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2598 49),(R Z7238 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3619⟩,⟨⟨(R u79 Z751 79),Z5321,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1955 102),Z6431,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u24 Z2872 24),(R Z7612 u104 104),(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3848⟩,⟨⟨(R u24 Z1087 24),(R Z5634 u106 106),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2154,Z6600,Z2154,Z2154⟩,⟨Z3111,(R Z7777 u104 104),Z3111,Z3111⟩,Z4266⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4692,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1456,Z6067,Z1456,Z1456⟩,⟨Z2475,(R Z7112 u92 92),Z2475,Z2475⟩,Z3320⟩,⟨⟨(R u15 Z620 15),(R Z5216 u84 84),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6215 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2665,(R Z7260 u82 82),Z2665,Z2665⟩,Z3670⟩,⟨⟨(R Z885 u26 26),Z5368,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2016,(R Z6482 u92 92),Z2016,Z2016⟩,⟨(R u113 Z2946 113),(R (R Z7670 u92 92) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3879⟩,⟨⟨Z1129,(R Z5734 u106 106),Z1129,Z1129⟩,⟨Z2240,(R Z6636 u104 104),Z2240,Z2240⟩,⟨Z3175,Z7811,Z3175,Z3175⟩,Z4318⟩⟩,⟨⟨⟨(R u79 Z340 79),(R Z5058 u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1508,(R Z6102 u82 82),Z1508,Z1508⟩,⟨(R u113 Z2525 113),(R Z7152 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3467⟩,⟨⟨Z689,(R Z5264 u84 84),Z689,Z689⟩,⟨(R Z1812 u100 100),Z6262,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2719 49),(R (R Z7290 u82 82) u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3719⟩,⟨⟨(R Z969 u67 67),Z5412,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z2090,Z6538,Z2090,Z2090⟩,⟨(R u90 Z2998 90),(R Z7725 u118 118),(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z4148⟩,⟨⟨(R u24 Z1195 24),Z5824,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R (R Z2289 u100 100) u106 106),Z6670,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R Z3227 u118 118),Z7836,(R Z3227 u118 118),(R Z3227 u118 118)⟩,Z4368⟩⟩,⟨⟨⟨(R u65 Z449 65),Z5125,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1537 90),(R Z6142 u104 104),(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u49 Z2542 49),(R Z7191 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3559⟩,⟨⟨(R Z723 u80 80),(R Z5300 u84 84),(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u36 (R Z1844 u4 4) 36),Z6326,(R u36 (R Z1844 u4 4) 36),(R u36 (R Z1844 u4 4) 36)⟩,⟨(R u63 Z2824 63),(R Z7395 u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3765⟩,⟨⟨Z1051,(R Z5491 u106 106),Z1051,Z1051⟩,⟨Z2137,(R Z6564 u118 118),Z2137,Z2137⟩,⟨(R u127 Z3057 127),(R Z7749 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4204 u84 84)⟩,⟨⟨Z1277,(R Z5847 u106 106),Z1277,Z1277⟩,⟨Z2347,(R Z6695 u118 118),Z2347,Z2347⟩,(R u127 Z3255 127),Z4508⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4536,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u90 Z1333 90),Z5854,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2354,(R Z6703 u118 118),Z2354,Z2354⟩,(R u127 Z3260 127)⟩,⟨⟨Z466,(R Z5173 u106 106),Z466,Z466⟩,⟨(R u90 Z1543 90),Z6150,(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u49 Z2547 49),(R Z7199 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3582⟩,⟨⟨(R u15 Z730 15),(R Z5307 u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1892 u38 38),Z6338,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2841 127),(R Z7454 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3799⟩,⟨⟨Z1075,Z5507,Z1075,Z1075⟩,⟨Z2142,(R Z6576 u104 104),Z2142,Z2142⟩,⟨Z3086,Z7756,Z3086,Z3086⟩,(R (R Z4228 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4656 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1399,Z5935,Z1399,Z1399⟩,⟨(R Z2397 u106 106),(R Z6990 u118 118),(R Z2397 u106 106),(R Z2397 u106 106)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5202 u84 84),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u24 Z1624 24),(R Z6190 u82 82),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u113 Z2622 113),(R Z7244 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3639⟩,⟨⟨(R (R u79 Z757 79) u80 80),Z5326,(R (R u79 Z757 79) u80 80),(R (R u79 Z757 79) u80 80)⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z6450 u92 92),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z7646 u92 92),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,Z3860⟩,⟨⟨(R u24 Z1092 24),Z5639,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2191,Z6615,Z2191,Z2191⟩,⟨(R Z3122 u92 92),Z7787,(R Z3122 u92 92),(R Z3122 u92 92)⟩,Z4272⟩⟩,⟨⟨⟨(R u72 Z275 72),Z4708,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1480,Z6080,Z1480,Z1480⟩,⟨(R Z2501 u104 104),Z7129,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3378⟩,⟨⟨(R u79 Z646 79),(R Z5236 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R (R Z1762 u66 66) u100 100) u106 106),(R (R Z6226 u82 82) u118 118),(R (R (R Z1762 u66 66) u100 100) u106 106),(R (R (R Z1762 u66 66) u100 100) u106 106)⟩,⟨Z2684,(R (R Z7270 u82 82) u118 118),Z2684,Z2684⟩,Z3690⟩,⟨⟨Z917,Z5393,Z917,Z917⟩,⟨(R Z2028 u104 104),Z6494,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2961,(R (R Z7680 u92 92) u118 118),Z2961,Z2961⟩,Z3885⟩,⟨⟨(R Z1176 u88 88),Z5743,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u36 Z2247 36),(R Z6652 u104 104),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3197,(R Z7822 u104 104),Z3197,Z3197⟩,Z4340⟩⟩,⟨⟨⟨Z406,(R Z5071 u84 84),Z406,Z406⟩,⟨Z1516,Z6118,Z1516,Z1516⟩,⟨(R u113 Z2530 113),Z7166,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3495⟩,⟨⟨Z696,(R Z5288 u84 84),Z696,Z696⟩,⟨(R u36 Z1819 36),Z6276,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2768,(R (R Z7336 u92 92) u104 104),Z2768,Z2768⟩,Z3745⟩,⟨⟨(R u24 Z977 24),(R Z5436 u106 106),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2107,Z6546,Z2107,Z2107⟩,⟨(R Z3012 u106 106),Z7736,(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z4176⟩,⟨⟨Z1235,Z5830,Z1235,Z1235⟩,⟨Z2319,Z6678,Z2319,Z2319⟩,⟨(R u63 Z3237 63),Z7845,(R u63 Z3237 63),(R u63 Z3237 63)⟩,Z4448⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4548,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),Z5858,(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨Z2361,Z6708,Z2361,Z2361⟩,(R u63 Z3265 63)⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z5178,(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨Z1550,Z6159,Z1550,Z1550⟩,⟨(R u49 Z2551 49),(R (R Z7228 u82 82) u92 92),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3595⟩,⟨⟨(R u15 Z735 15),(R Z5311 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1897,(R Z6402 u92 92),Z1897,Z1897⟩,⟨(R u127 Z2850 127),(R Z7481 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3823⟩,⟨⟨(R u24 Z1079 24),Z5597,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2146,Z6584,Z2146,Z2146⟩,⟨Z3093,(R Z7761 u118 118),Z3093,Z3093⟩,(R Z4242 u84 84)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4668 u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1415 u12 12) u26 26),Z6038,(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7030,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u79 Z557 79),(R Z5206 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u92 92),(R Z6199 u82 82),(R (R (R Z1657 u80 80) u88 88) u92 92),(R (R (R Z1657 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2633 113),(R Z7248 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3656⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5350,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),(R Z6458 u92 92),(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R Z7653 u92 92) u104 104),(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R (R Z2911 u88 88) u104 104) u118 118)⟩,Z3866⟩,⟨⟨Z1110,Z5683,Z1110,Z1110⟩,⟨Z2223,(R Z6623 u118 118),Z2223,Z2223⟩,⟨(R u63 Z3140 63),Z7793,(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4298⟩⟩,⟨⟨⟨(R u102 (R u72 Z289 72) 102),Z4716,(R u102 (R u72 Z289 72) 102),(R u102 (R u72 Z289 72) 102)⟩,⟨Z1496,Z6088,Z1496,Z1496⟩,⟨(R u49 Z2509 49),Z7134,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3420⟩,⟨⟨(R u79 Z657 79),(R Z5247 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u36 Z1772 36),(R Z6231 u82 82),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R (R Z2698 u84 84) u100 100),(R (R Z7277 u82 82) u104 104),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,Z3697⟩,⟨⟨Z939,(R Z5401 u106 106),Z939,Z939⟩,⟨Z2038,Z6514,Z2038,Z2038⟩,⟨Z2976,Z7700,Z2976,Z2976⟩,Z3970⟩,⟨⟨(R u24 Z1183 24),Z5751,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2254,Z6659,Z2254,Z2254⟩,⟨Z3201,(R Z7826 u104 104),Z3201,Z3201⟩,Z4354⟩⟩,⟨⟨⟨(R u1 Z426 1),(R Z5081 u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1530,Z6131,Z1530,Z1530⟩,⟨(R u113 Z2534 113),(R (R Z7176 u82 82) u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3517⟩,⟨⟨Z705,(R (R Z5292 u84 84) u106 106),Z705,Z705⟩,⟨(R u36 Z1824 36),Z6284,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R Z2778 u38 38),(R Z7351 u118 118),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3758⟩,⟨⟨Z985,Z5458,Z985,Z985⟩,⟨Z2122,Z6552,Z2122,Z2122⟩,⟨(R u63 Z3024 63),Z7740,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4189 u84 84)⟩,⟨⟨(R Z1260 u26 26),Z5837,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2329,(R Z6683 u118 118),Z2329,Z2329⟩,(R u127 Z3248 127),Z4472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4632,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1364,Z5865,Z1364,Z1364⟩,⟨(R Z2374 u38 38),(R Z6902 u82 82),(R Z2374 u38 38),(R Z2374 u38 38)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u76 Z486 76),Z5187,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6167,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z7235 u82 82) u92 92),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3615⟩,⟨⟨(R u79 Z748 79),Z5316,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1905 102),Z6426,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2860,Z7592,Z2860,Z2860⟩,Z3842⟩,⟨⟨Z1083,Z5626,Z1083,Z1083⟩,⟨Z2151,Z6592,Z2151,Z2151⟩,⟨Z3097,Z7770,Z3097,Z3097⟩,(R Z4252 u84 84)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4680,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1447,Z6062,Z1447,Z1447⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7058,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3316⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u92 92),(R Z5211 u84 84),(R (R (R u76 Z614 76) u80 80) u92 92),(R (R (R u76 Z614 76) u80 80) u92 92)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6211 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2647,(R (R Z7255 u82 82) u118 118),Z2647,Z2647⟩,Z3665⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5365,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2001,(R Z6474 u92 92),Z2001,Z2001⟩,⟨(R u49 Z2932 49),(R Z7659 u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3875⟩,⟨⟨(R (R Z1126 u88 88) u118 118),Z5726,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2236,(R Z6632 u104 104),Z2236,Z2236⟩,⟨(R u127 Z3163 127),(R Z7802 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4308⟩⟩,⟨⟨⟨(R u79 (R u72 Z328 72) 79),Z4728,(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨Z1502,Z6098,Z1502,Z1502⟩,⟨(R u49 Z2515 49),Z7144,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3456⟩,⟨⟨Z669,(R (R Z5261 u84 84) u106 106),Z669,Z669⟩,⟨Z1783,Z6250,Z1783,Z1783⟩,⟨(R u49 Z2707 49),(R (R Z7285 u82 82) u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3706⟩,⟨⟨(R Z965 u84 84),Z5406,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2084,Z6530,Z2084,Z2084⟩,⟨(R Z2989 u26 26),(R Z7713 u104 104),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z4132⟩,⟨⟨(R u24 Z1189 24),(R Z5820 u106 106),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u76 Z2275 76),(R Z6666 u118 118),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R Z3224 u118 118),Z7833,(R Z3224 u118 118),(R Z3224 u118 118)⟩,Z4362⟩⟩,⟨⟨⟨(R u65 Z441 65),Z5091,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1534,Z6136,Z1534,Z1534⟩,⟨(R u113 Z2539 113),(R Z7185 u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3553⟩,⟨⟨(R Z718 u80 80),(R (R Z5296 u84 84) u106 106),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u36 Z1832 36),Z6298,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u63 Z2815 63),Z7367,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3762⟩,⟨⟨Z1037,Z5462,Z1037,Z1037⟩,⟨(R Z2133 u106 106),Z6560,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3050 127),Z7744,(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4194 u84 84)⟩,⟨⟨(R u90 Z1268 90),(R Z5844 u106 106),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2343,Z6691,Z2343,Z2343⟩,(R u127 Z3252 127),Z4496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4642,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1389 u92 92),Z5903,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2384,(R Z6914 u82 82),Z2384,Z2384⟩,(R u63 Z3273 63)⟩,⟨⟨(R u15 Z525 15),(R Z5196 u84 84),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6182 u82 82),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2606 49),(R Z7239 u82 82),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3620⟩,⟨⟨(R u79 Z752 79),Z5322,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1957 102),Z6434,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u24 Z2875 24),(R Z7615 u104 104),(R u24 Z2875 24),(R u24 Z2875 24)⟩,Z3849⟩,⟨⟨(R u24 Z1088 24),(R Z5635 u106 106),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2155,Z6607,Z2155,Z2155⟩,⟨Z3114,(R Z7779 u104 104),Z3114,Z3114⟩,Z4268⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4694,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1469,Z6070,Z1469,Z1469⟩,⟨Z2476,(R Z7113 u92 92),Z2476,Z2476⟩,Z3323⟩,⟨⟨(R u15 Z621 15),(R Z5218 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6218 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u36 Z2666 36),(R Z7262 u82 82),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3680⟩,⟨⟨(R Z886 u26 26),Z5369,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z2022,(R Z6483 u92 92),Z2022,Z2022⟩,⟨(R u113 Z2947 113),(R Z7673 u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3880⟩,⟨⟨(R u24 Z1130 24),(R Z5735 u106 106),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2241,(R Z6640 u104 104),Z2241,Z2241⟩,⟨Z3177,Z7814,Z3177,Z3177⟩,Z4320⟩⟩,⟨⟨⟨(R u79 Z341 79),(R Z5061 u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1509,(R Z6103 u82 82),Z1509,Z1509⟩,⟨(R u113 Z2526 113),(R Z7153 u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3488⟩,⟨⟨Z690,(R Z5265 u84 84),Z690,Z690⟩,⟨(R (R Z1813 u67 67) u100 100),(R Z6266 u104 104),(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨(R u113 Z2739 113),(R (R Z7292 u82 82) u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3722⟩,⟨⟨(R u24 Z971 24),Z5413,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2093,Z6539,Z2093,Z2093⟩,⟨Z3002,Z7726,Z3002,Z3002⟩,Z4160⟩,⟨⟨(R u24 Z1197 24),Z5825,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2295,Z6671,Z2295,Z2295⟩,⟨(R Z3228 u118 118),Z7839,(R Z3228 u118 118),(R Z3228 u118 118)⟩,Z4424⟩⟩,⟨⟨⟨(R u65 Z450 65),Z5145,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1538 90),(R Z6144 u104 104),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2543 49),(R Z7192 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3560⟩,⟨⟨(R u15 Z726 15),(R Z5301 u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1871,Z6330,Z1871,Z1871⟩,⟨(R u63 Z2826 63),Z7413,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3773⟩,⟨⟨Z1063,Z5495,Z1063,Z1063⟩,⟨Z2138,Z6566,Z2138,Z2138⟩,⟨(R u127 Z3061 127),(R Z7751 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4210 u84 84)⟩,⟨⟨Z1287,(R Z5848 u106 106),Z1287,Z1287⟩,⟨Z2348,(R Z6696 u118 118),Z2348,Z2348⟩,(R u127 Z3256 127),Z4512⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22089 ok22089)
