import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s35138 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408215) (lf 127550328635428) (lf 90117)) (node (lf 100617059360903) (lf 1135026965952036954) (lf 100617059360903) (lf 100617059360903)) (node (lf 1941725) (lf 98967724081198) (lf 1941725) (lf 1941725)) (node (lf 68727597867093) (lf 6789032397843495747592) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 2885787659) (lf 89620666875920) (lf 972878685990748202) (lf 2885787659)) (node (lf 11142328850567594819598) (lf 100063074762768) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51133398278171) (lf 1116992771199991862) (lf 51133398278171) (lf 51133398278171)) (node (lf 141303956185305) (lf 909801896486076424) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1220629) (lf 107214464581660) (lf 1044953873154637880) (lf 1220629)) (node (lf 66524279136281) (lf 136351522422808) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892515) (lf 1004413776705437704) (lf 1892515) (lf 1892515)) (node (lf 2105535) (lf 8560117989505461846028) (lf 2105535) (lf 2105535))) (node (node (lf 85837127663781805736280084) (lf 13087703152) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 614467) (lf 837755297832845340) (lf 614467) (lf 614467)) (node (lf 16846250187) (lf 1004411580500721714) (lf 16846250187) (lf 16846250187)) (node (lf 3522847) (lf 8117450179329202356244) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1335435) (lf 3514795) (lf 1098993765584617508) (lf 1335435)) (node (lf 7046897701) (lf 119852807421968) (lf 7046897701) (lf 7046897701)) (node (lf 50033483997203) (lf 9150566940944269787182) (lf 50033483997203) (lf 50033483997203)) (node (lf 1135043461982863588) (lf 972858892499451912) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1155085) (lf 13086867472) (lf 990910676686569514) (lf 1155085)) (node (lf 1466419) (lf 136347495546896) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675210) (lf 1116998268757852224) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255135803) (lf 8117513223126915891208) (lf 8255135803) (lf 8255135803))) (node (node (lf 98966046916740) (lf 1116982328255512604) (lf 1098993765584617532) (lf 98966046916740)) (node (lf 33539064422427) (lf 981890277923356696) (lf 33539064422427) (lf 33539064422427)) (node (lf 7852564549) (lf 122605478903828) (lf 7852564549) (lf 7852564549)) (node (lf 8658034801) (lf 1062968268711362572) (lf 8658034801) (lf 8658034801))) (node (node (lf 990879889489035404) (lf 107214866595898) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 47834057990151) (lf 1134992876326469660) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906726061) (lf 122608700391484) (lf 15906726061) (lf 15906726061)) (node (lf 3162419) (lf 8707854076080038838292) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9463472261) (lf 3482023) (lf 801731997163995174) (lf 9463472261)) (node (lf 96218878664843) (lf 98967589584912) (lf 96218878664843) (lf 96218878664843)) (node (lf 51132995624981) (lf 105565196501056) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130791) (lf 1062924286098178056) (lf 16712130791) (lf 16712130791))) (node (node (lf 774704907278172292) (lf 95668450738200) (lf 8560235103986494619698) (lf 774704907278172292)) (node (lf 8929061901273685835922) (lf 837755296490422296) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12839492372788973043740) (lf 7516880974) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 70926889492573) (lf 972858892767887372) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 31337759301641) (lf 1116999921515298860) (lf 8560235113882099269700) (lf 31337759301641)) (node (lf 35738222026781) (lf 1135026961187029016) (lf 35738222026781) (lf 35738222026781)) (node (lf 15638257831) (lf 122606686879780) (lf 15638257831) (lf 15638257831)) (node (lf 3260675) (lf 747678906030800916) (lf 3260675) (lf 3260675))) (node (node (lf 1826971) (lf 107215269298240) (lf 1826971) (lf 1826971)) (node (lf 1777861) (lf 981883686356729900) (lf 1777861) (lf 1777861)) (node (lf 131407344877742) (lf 1099000917779185732) (lf 131407344877742) (lf 131407344877742)) (node (lf 3375425) (lf 93462515236900) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208302727) (lf 3441021) (lf 972885282792177702) (lf 11208302727)) (node (lf 59927477723179) (lf 1116988373152940048) (lf 59927477723179) (lf 59927477723179)) (node (lf 1540295949585793046) (lf 119858847940698) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 13872528070710259515448) (lf 8560054936911655288840) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1224996691971768328) (lf 117658683621400) (lf 972885284000137272) (lf 1224996691971768328)) (node (lf 101717107957911) (lf 1135001672419213336) (lf 101717107957911) (lf 101717107957911)) (node (lf 942181) (lf 1117012562409291866) (lf 942181) (lf 942181)) (node (lf 1153060609606975708) (lf 747674507984289804) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12550643867) (lf 1116988376039227438) (lf 1098997070428012626) (lf 12550643867)) (node (lf 1581247) (lf 783712104586002460) (lf 1581247) (lf 1581247)) (node (lf 16712016101) (lf 1004403883113906214) (lf 16712016101) (lf 16712016101)) (node (lf 3277077) (lf 7231952420594004721684) (lf 3277077) (lf 3277077))) (node (node (lf 12953329821) (lf 138551552344142) (lf 12953329821) (lf 12953329821)) (node (lf 15772377291) (lf 963864884029276204) (lf 15772377291) (lf 15772377291)) (node (lf 8255332403) (lf 1044957723190165586) (lf 8255332403) (lf 8255332403)) (node (lf 3342663) (lf 1062947375842476068) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 155659) (lf 3359067) (lf 909834881834975268) (lf 155659)) (node (lf 819750800901554310) (lf 138551552344176) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14832672909) (lf 9150404811357684154414) (lf 14832672909) (lf 14832672909)) (node (lf 13724936103172250681444) (lf 7748263089678137262088) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 2885902347) (lf 95668450738192) (lf 9002839863767970807850) (lf 2885902347)) (node (lf 16040452267) (lf 102259816349712) (lf 16040452267) (lf 16040452267)) (node (lf 67626072629275) (lf 864793390553235514) (lf 67626072629275) (lf 67626072629275)) (node (lf 9445854497302812360920) (lf 1044909887320457224) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 46731190542357) (lf 878304192388087836) (lf 8707908139066776682552) (lf 46731190542357)) (node (lf 8120639513) (lf 100060793061400) (lf 8120639513) (lf 8120639513)) (node (lf 1990851) (lf 1044957718224109576) (lf 1990851) (lf 1990851)) (node (lf 2056383) (lf 990868890009960460) (lf 2056383) (lf 2056383))) (node (node (lf 86322065875085) (lf 878304194132918326) (lf 86322065875085) (lf 86322065875085)) (node (lf 1663171) (lf 9150422815860589019164) (lf 1663171) (lf 1663171)) (node (lf 1941613) (lf 1044957721042681906) (lf 1941613) (lf 1941613)) (node (lf 3309861) (lf 7748542319452104507412) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7158066364012550996100) (lf 3260771) (lf 134154915053604) (lf 7158066364012550996100)) (node (lf 1333122668064718884) (lf 774704900767711248) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 102158438020456222141603906) (lf 864791196093382710) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1135041812513980596) (lf 747672307484622856) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 80999653353768227677749252) (lf 7516479504) (lf 9003001993354556440618) (lf 80999653353768227677749252)) (node (lf 11289920815357025861650) (lf 136347495596048) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9224371956382669815962) (lf 105560633147456) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599003) (lf 1062968268442927112) (lf 16980599003) (lf 16980599003))) (node (node (lf 1677910035) (lf 98967589584931) (lf 134154915053628) (lf 1677910035)) (node (lf 94905178124558541550665754) (lf 5637783576) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16443580645) (lf 1004403881905946644) (lf 16443580645) (lf 16443580645)) (node (lf 8657969217) (lf 8707908114877520871436) (lf 8657969217) (lf 8657969217))) (node (node (lf 221207) (lf 981891933633462330) (lf 221207) (lf 221207)) (node (lf 98531217821735768159698950) (lf 1116978477548601372) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16980484269) (lf 14967046204) (lf 16980484269) (lf 16980484269)) (node (lf 3326259) (lf 765703198936973348) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13221601413) (lf 3277173) (lf 7231952430489609371686) (lf 13221601413)) (node (lf 102816082649227) (lf 94563234840592) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327672045637) (lf 1135012671294242880) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880247) (lf 747672308961034248) (lf 16577880247) (lf 16577880247))) (node (node (lf 5301739535) (lf 12080144408) (lf 1098997068280528946) (lf 5301739535)) (node (lf 134702591025301) (lf 981870486713761816) (lf 134702591025301) (lf 134702591025301)) (node (lf 16980353181) (lf 1135026961187029070) (lf 16980353181) (lf 16980353181)) (node (lf 68726792364093) (lf 747674506507878412) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10330428900450345598996) (lf 878301994572759086) (lf 1044953873959944260) (lf 10330428900450345598996)) (node (lf 68723570860061) (lf 810742501396021276) (lf 68723570860061) (lf 68723570860061)) (node (lf 16577781927) (lf 14965768228) (lf 16577781927) (lf 16577781927)) (node (lf 3326211) (lf 972868788909555732) (lf 3326211) (lf 3326211))) (node (node (lf 8191210140627507527822) (lf 1116998268757737507) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14564237449) (lf 819749695819005996) (lf 14564237449) (lf 14564237449)) (node (lf 13577380161132323242088) (lf 1004423676470984774) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3506497) (lf 118758664650788) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11208417415) (lf 3441023) (lf 9002893904764476096550) (lf 11208417415)) (node (lf 59926403915789) (lf 105565196386320) (lf 59926403915789) (lf 59926403915789)) (node (lf 135804250415255) (lf 138550545711216) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905775554793) (lf 8560090965708674318344) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3422773267) (lf 7516479512) (lf 972886383511781432) (lf 3422773267)) (node (lf 135801968418983) (lf 981880382318559256) (lf 135801968418983) (lf 135801968418983)) (node (lf 876579) (lf 14967046207) (lf 876579) (lf 876579)) (node (lf 1056891) (lf 8707610877302113878028) (lf 1056891) (lf 1056891))) (node (node (lf 12550627467) (lf 100067639058486) (lf 9003056058540317540434) (lf 12550627467)) (node (lf 1581121) (lf 837768497206870044) (lf 1581121) (lf 1581121)) (node (lf 7315742795) (lf 1004418176765280294) (lf 7315742795) (lf 7315742795)) (node (lf 3424537) (lf 8560117993903508357140) (lf 3424537) (lf 3424537))) (node (node (lf 352291) (lf 119859854393428) (lf 352291) (lf 352291)) (node (lf 1810635) (lf 981879282807242796) (lf 1810635) (lf 1810635)) (node (lf 16443662547) (lf 127558315868264) (lf 16443662547) (lf 16443662547)) (node (lf 3293515) (lf 891813885987192868) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1204357) (lf 3244381) (lf 1044942872669356068) (lf 1204357)) (node (lf 8486322024707295297670) (lf 95660598820880) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 43435743043599) (lf 9150449847353957941294) (lf 43435743043599) (lf 43435743043599)) (node (lf 13724936103172250566740) (lf 8707493781512778776584) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10403029131) (lf 100066497314832) (lf 1044928579018129450) (lf 10403029131)) (node (lf 96218744414351) (lf 105558351282192) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510733439179) (lf 102262098264122) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445854497302006923448) (lf 7748515291257270468616) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10182981044251920580612) (lf 107212853329948) (lf 118760409694268) (lf 10182981044251920580612)) (node (lf 136902151184565) (lf 1135007169977434136) (lf 136902151184565) (lf 136902151184565)) (node (lf 1876069) (lf 122604942032908) (lf 1876069) (lf 1876069)) (node (lf 1958079) (lf 972885281047347212) (lf 1958079) (lf 1958079))) (node (node (lf 121506840682645) (lf 963877534855512118) (lf 121506840682645) (lf 121506840682645)) (node (lf 1459212463387459588) (lf 8043645193033766928412) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 13429788193594314408036) (lf 1004410481391730744) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3162411) (lf 8560235087493820203028) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483101701) (lf 3244397) (lf 1062977062656868388) (lf 2483101701)) (node (lf 32438747504683) (lf 837755296490422288) (lf 32438747504683) (lf 32438747504683)) (node (lf 133605092909203) (lf 1116992775226589238) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121147495) (lf 74770817515528) (lf 8121147495) (lf 8121147495))) (node (node (lf 9887652997286160605188) (lf 136350381572112) (lf 882803388063383602) (lf 9887652997286160605188)) (node (lf 102816485367955) (lf 1135026961187029008) (lf 102816485367955) (lf 102816485367955)) (node (lf 6241869853) (lf 981890279399964736) (lf 6241869853) (lf 6241869853)) (node (lf 16846250203) (lf 8707908112678497615880) (lf 16846250203) (lf 16846250203))) (node (node (lf 5838659603) (lf 878301994438541356) (lf 1062977062656868412) (lf 5838659603)) (node (lf 138001260109979) (lf 117653516222488) (lf 138001260109979) (lf 138001260109979)) (node (lf 16443547845) (lf 1004413777510744084) (lf 16443547845) (lf 16443547845)) (node (lf 17249018049) (lf 81367887282196) (lf 17249018049) (lf 17249018049))) (node (node (lf 10551816850932691550222) (lf 1116999922454822970) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1035945575395639430) (lf 1134992876326748188) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584211047) (lf 129757338239036) (lf 7584211047) (lf 7584211047)) (node (lf 3522871) (lf 882796790993436708) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2617319431) (lf 3408249) (lf 8707691956389057855526) (lf 2617319431)) (node (lf 8633859947400709554314) (lf 94565516541968) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12544308438262509879364) (lf 136351522422862) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9150697582724241866934) (lf 8560036922513145774088) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5301985295) (lf 107214866432024) (lf 882806686598266936) (lf 5301985295)) (node (lf 134152566751380) (lf 98967589584920) (lf 134152566751380) (lf 134152566751380)) (node (lf 8657805345) (lf 1135024762163740756) (lf 8657805345) (lf 8657805345)) (node (lf 114852675792889672121417788) (lf 882782497342259212) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1269787) (lf 95668451049518) (lf 9003002007648207601732) (lf 1269787)) (node (lf 68723570745373) (lf 774704903452196892) (lf 68723570745373) (lf 68723570745373)) (node (lf 66528037642343) (lf 122609640030244) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326221) (lf 765693304540315668) (lf 3326221) (lf 3326221))) (node (node (lf 4362346525) (lf 1135014321366990912) (lf 4362346525) (lf 4362346525)) (node (lf 1908873) (lf 9297978762848117375020) (lf 1908873) (lf 1908873)) (node (lf 1657395039200706664) (lf 1004418179181199434) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3227973) (lf 1098971775351734308) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1122313) (lf 107214061027363) (lf 1044953871946678310) (lf 1122313)) (node (lf 130303739125901) (lf 119858847760400) (lf 130303739125901) (lf 130303739125901)) (node (lf 8191327264458147414166) (lf 864791191529979958) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905775456441) (lf 7453313342881852227592) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10403094675) (lf 136350381572120) (lf 8117477220718175928376) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 100067638165528) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1892581) (lf 122604673597448) (lf 1892581) (lf 1892581)) (node (lf 1007735) (lf 972870987395973132) (lf 1007735) (lf 1007735))) (node (node (lf 1286173) (lf 12080234563) (lf 1062977069904658536) (lf 1286173)) (node (lf 11806492703664705568800) (lf 963869286773473308) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8255266891) (lf 1099000915765919782) (lf 8255266891) (lf 8255266891)) (node (lf 3473693) (lf 118757188403220) (lf 3473693) (lf 3473693))) (node (node (lf 1466531) (lf 136352529055828) (lf 1466531) (lf 1466531)) (node (lf 15906463941) (lf 963864885774172204) (lf 15906463941) (lf 15906463941)) (node (lf 16846315731) (lf 1062972122370768988) (lf 16846315731) (lf 16846315731)) (node (lf 3490127) (lf 990893079265738788) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 990902974870536228) (lf 1204359)) (node (lf 3825524745) (lf 105557411430416) (lf 3825524745) (lf 3825524745)) (node (lf 1728595) (lf 981880382318870574) (lf 1728595) (lf 1728595)) (node (lf 139104933028069) (lf 666607515668217864) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11476885643) (lf 105557411520528) (lf 8707746001783609655338) (lf 11476885643)) (node (lf 12886327468) (lf 105560632983568) (lf 12886327468) (lf 12886327468)) (node (lf 121510733373595) (lf 9298276008120105762874) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615675) (lf 8707745983091911983112) (lf 8389615675) (lf 8389615675))) (node (node (lf 99516339626117) (lf 981874339434151964) (lf 1098986069003108412) (lf 99516339626117)) (node (lf 136352328261814) (lf 1116994970222805016) (lf 136352328261814) (lf 136352328261814)) (node (lf 7047258149) (lf 1004418175020449804) (lf 7047258149) (lf 7047258149)) (node (lf 8658067577) (lf 9002893890470824935436) (lf 8658067577) (lf 8658067577))) (node (node (lf 8117288054694580748428) (lf 107214598438966) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1876165) (lf 85767544750108) (lf 1876165) (lf 1876165)) (node (lf 13429788191944845590572) (lf 122610043519032) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3359023) (lf 1044953870738718740) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630618117) (lf 3285391) (lf 7231889380094826070054) (lf 4630618117)) (node (lf 90068884532267570048622626) (lf 981870486713761808) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1089990970752647314) (lf 981886985428484154) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7986896951) (lf 945830694041714696) (lf 7986896951) (lf 7986896951))) (node (node (lf 95118293049477) (lf 89620666875928) (lf 972885283597484082) (lf 95118293049477)) (node (lf 6863008549520194945170) (lf 774704900767711256) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8389369941) (lf 1135012667536048192) (lf 8389369941) (lf 8389369941)) (node (lf 2072701) (lf 6789068428839538032652) (lf 2072701) (lf 2072701))) (node (node (lf 12282159239) (lf 94568939651116) (lf 7748542345840383574084) (lf 12282159239)) (node (lf 1126004372998078618) (lf 138546787287064) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6912794663) (lf 1044957719029415956) (lf 6912794663) (lf 6912794663)) (node (lf 3195139) (lf 990873288056274964) (lf 3195139) (lf 3195139))) (node (node (lf 1826977) (lf 105558351306816) (lf 1826977) (lf 1826977)) (node (lf 1908935) (lf 864790096044884012) (lf 1908935) (lf 1908935)) (node (lf 7449927727) (lf 1004418178778546244) (lf 7449927727) (lf 7449927727)) (node (lf 3522875) (lf 1044926379994693668) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4764917767) (lf 3187075) (lf 118758396362790) (lf 4764917767)) (node (lf 33538124898341) (lf 837765192095219728) (lf 33538124898341) (lf 33538124898341)) (node (lf 1761367) (lf 12080513108) (lf 1761367) (lf 1761367)) (node (lf 70926621122665) (lf 765686707470549000) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 9346855575561) (lf 13086867480) (lf 990893079265771576) (lf 9346855575561)) (node (lf 65424633258007) (lf 94563234840600) (lf 65424633258007) (lf 65424633258007)) (node (lf 193522637176864) (lf 138546787516500) (lf 193522637176864) (lf 193522637176864)) (node (lf 141304224719069) (lf 990868890009763852) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6107127819) (lf 95665028186147) (lf 8707809067571555745862) (lf 6107127819)) (node (lf 532543) (lf 9297933718055750565916) (lf 532543) (lf 532543)) (node (lf 7584161893) (lf 129757338239012) (lf 7584161893) (lf 7584161893)) (node (lf 3457297) (lf 7231925398996240449556) (lf 3457297) (lf 3457297))) (node (node (lf 270361) (lf 119859854393422) (lf 270361) (lf 270361)) (node (lf 50033081278475) (lf 864785692092792876) (lf 50033081278475) (lf 50033081278475)) (node (lf 7852679219) (lf 1062972121162809418) (lf 7852679219) (lf 7852679219)) (node (lf 3162439) (lf 945853783786012708) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1677795333) (lf 119859854393379) (lf 9003056034351061729318) (lf 1677795333)) (node (lf 61026049810447) (lf 864791188308672528) (lf 61026049810447) (lf 61026049810447)) (node (lf 16711885015) (lf 100063075008566) (lf 16711885015) (lf 16711885015)) (node (lf 141303956283577) (lf 8707691939896383438856) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14161207443) (lf 878296495806578716) (lf 8117513249515194957880) (lf 14161207443)) (node (lf 35737953558553) (lf 12080283672) (lf 35737953558553) (lf 35737953558553)) (node (lf 1876131) (lf 74771019038728) (lf 1876131) (lf 1876131)) (node (lf 2105595) (lf 9002812825677532119052) (lf 2105595) (lf 2105595))) (node (node (lf 51129237020685) (lf 119859855130714) (lf 9003074085033454960744) (lf 51129237020685)) (node (lf 1153027620231119008) (lf 1135006072613863452) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15906726091) (lf 1044957720505810986) (lf 15906726091) (lf 15906726091)) (node (lf 3408159) (lf 7305793440084505690132) (lf 3408159) (lf 3408159))) (node (node (lf 1368103) (lf 1135024766928781398) (lf 1368103) (lf 1368103)) (node (lf 15906463885) (lf 1116987273641852972) (lf 15906463885) (lf 15906463885)) (node (lf 2007157) (lf 5460866824533992112136) (lf 2007157) (lf 2007157)) (node (lf 3293523) (lf 107756703416356) (lf 3293523) (lf 3293523)))))) (node (node (node (node (node (lf 155653) (lf 3424599) (lf 129749620326436) (lf 155653)) (node (lf 127005875364007) (lf 136350381572208) (lf 127005875364007) (lf 127005875364007)) (node (lf 1810573) (lf 98967724130350) (lf 1810573) (lf 1810573)) (node (lf 66528306045013) (lf 630578718649188360) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 5033271307) (lf 107212852920336) (lf 8117396148228301717546) (lf 5033271307)) (node (lf 91277957943849737030778894) (lf 1116992771199516688) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 67626206978123) (lf 1135007169977909302) (lf 67626206978123) (lf 67626206978123)) (node (lf 141303956185273) (lf 945830694041911304) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 15944596496403) (lf 819744752848519196) (lf 1062968271664152632) (lf 15944596496403)) (node (lf 4362543129) (lf 138550545711128) (lf 4362543129) (lf 4362543129)) (node (lf 1990891) (lf 1004418174752014344) (lf 1990891) (lf 1990891)) (node (lf 2056439) (lf 9002839847275296391180) (lf 2056439) (lf 2056439))) (node (node (lf 85837127663781805736280076) (lf 138550546030716) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 680003) (lf 837755298235498524) (lf 680003) (lf 680003)) (node (lf 16846250155) (lf 1004413779524010034) (lf 16846250155) (lf 16846250155)) (node (lf 3178789) (lf 8560172037099036901396) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597579) (lf 3539297) (lf 120960775323684) (lf 1597579)) (node (lf 7046733833) (lf 7516389392) (lf 7046733833) (lf 7046733833)) (node (lf 63228026216531) (lf 1116988373153480750) (lf 63228026216531) (lf 63228026216531)) (node (lf 9298276040563618513076) (lf 8117233999950018412552) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 15944059559947) (lf 13086916624) (lf 1044953872215113770) (lf 15944059559947)) (node (lf 32439284424723) (lf 117653516222480) (lf 32439284424723) (lf 32439284424723)) (node (lf 8191345281055680184474) (lf 1135012667535769664) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114248065300118170422165562) (lf 9002956938666584981512) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 810733704834072708) (lf 1116999920441557020) (lf 120960775323708) (lf 810733704834072708)) (node (lf 67624059232299) (lf 105560632983576) (lf 67624059232299) (lf 67624059232299)) (node (lf 7852564517) (lf 1004393986301149204) (lf 7852564517) (lf 7852564517)) (node (lf 1056889) (lf 8560280119092047478796) (lf 1056889) (lf 1056889))) (node (node (lf 270363) (lf 102265520816186) (lf 270363) (lf 270363)) (node (lf 56630687883271) (lf 963856087936303132) (lf 56630687883271) (lf 56630687883271)) (node (lf 16980484325) (lf 122608834625596) (lf 16980484325) (lf 16980484325)) (node (lf 3227955) (lf 9003001981259928535060) (lf 3227955) (lf 3227955)))) (node (node (node (lf 10000343173) (lf 3506545) (lf 7231925408891845099558) (lf 10000343173)) (node (lf 129204361732267) (lf 819749693805658128) (lf 129204361732267) (lf 129204361732267)) (node (lf 64327135158341) (lf 105565196550208) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130775) (lf 1098953083654012936) (lf 16712130775) (lf 16712130775))) (node (node (lf 1140973579) (lf 107214061027352) (lf 8707809056576439468082) (lf 1140973579)) (node (lf 101716973740181) (lf 864776894657298456) (lf 101716973740181) (lf 101716973740181)) (node (lf 16980353243) (lf 136347495596110) (lf 16980353243) (lf 16980353243)) (node (lf 68727329366109) (lf 8559955859918876213260) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 31337759285257) (lf 1135014320024813612) (lf 8707809066472044118084) (lf 31337759285257)) (node (lf 68723839311931) (lf 136347495825432) (lf 68723839311931) (lf 68723839311931)) (node (lf 16040911047) (lf 122606955348004) (lf 16040911047) (lf 16040911047)) (node (lf 3285391) (lf 7231871355800711905300) (lf 3285391) (lf 3285391))) (node (node (lf 1237135) (lf 981891934036115520) (lf 1237135) (lf 1237135)) (node (lf 1908933) (lf 98967590141996) (lf 1908933) (lf 1908933)) (node (lf 62129856946281) (lf 1004413780866187334) (lf 62129856946281) (lf 62129856946281)) (node (lf 3408193) (lf 882798990016725028) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355786375) (lf 3539325) (lf 8117450189224807006246) (lf 13355786375)) (node (lf 59926403964941) (lf 1135002771930857488) (lf 59926403964941) (lf 59926403964941)) (node (lf 119311441748167) (lf 1117012566435889242) (lf 119311441748167) (lf 119311441748167)) (node (lf 13872496543863466164280) (lf 8707628889501600137224) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1204243) (lf 117660831105048) (lf 8117450199120411656248) (lf 1204243)) (node (lf 135802102669491) (lf 98967723819032) (lf 135802102669491) (lf 135802102669491)) (node (lf 876647) (lf 9298276025712291807322) (lf 876647) (lf 876647)) (node (lf 1153060609606910172) (lf 7231871351402665394188) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14698127515) (lf 1116999921649516590) (lf 8560280157574954451026) (lf 14698127515)) (node (lf 1564859) (lf 9150368772665060474908) (lf 1564859) (lf 1564859)) (node (lf 136355080093924) (lf 1004410480183771174) (lf 136355080093924) (lf 136355080093924)) (node (lf 3293461) (lf 7748461254658811691028) (lf 3293461) (lf 3293461))) (node (node (lf 12886220956) (lf 117660831105108) (lf 12886220956) (lf 12886220956)) (node (lf 14698504331) (lf 94565516820524) (lf 14698504331) (lf 14698504331)) (node (lf 7718199347) (lf 1062972121699680338) (lf 7718199347) (lf 7718199347)) (node (lf 3162443) (lf 1098976173398310948) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 945863679390810148) (lf 77978150488493595035746308)) (node (lf 1035927981531652258) (lf 1135043458626453624) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15906414733) (lf 837765193437495342) (lf 15906414733) (lf 15906414733)) (node (lf 13724936103172250681428) (lf 972854494452875272) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 5033385995) (lf 12079882256) (lf 882798990016872490) (lf 5033385995)) (node (lf 11745419407) (lf 102260219002896) (lf 11745419407) (lf 11745419407)) (node (lf 12765561280206010400794) (lf 9150449853951027707962) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 9445854497302812360888) (lf 1062924286098374664) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 46730922074117) (lf 864776894657355804) (lf 9003074058645175894072) (lf 46730922074117)) (node (lf 106115288719541) (lf 100061195714584) (lf 106115288719541) (lf 106115288719541)) (node (lf 1990819) (lf 1062972116733624328) (lf 1990819) (lf 1990819)) (node (lf 2023663) (lf 1044912086343712780) (lf 2023663) (lf 2023663))) (node (node (lf 121506572230805) (lf 878307492667850806) (lf 121506572230805) (lf 121506572230805)) (node (lf 1728707) (lf 9297996768450533867548) (lf 1728707) (lf 1728707)) (node (lf 68727060930667) (lf 1062972119552196658) (lf 68727060930667) (lf 68727060930667)) (node (lf 3326245) (lf 972888580119150612) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1089541) (lf 3309923) (lf 1044956066809085988) (lf 1089541)) (node (lf 1333122668064718856) (lf 783712100156669968) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 102158438002440724053245970) (lf 100067638362166) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135043461982748852) (lf 765686706262540296) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 9887580933094851559428) (lf 10939662352) (lf 828760191998033970) (lf 9887580933094851559428)) (node (lf 102816619602099) (lf 138546787287056) (lf 102816619602099) (lf 102816619602099)) (node (lf 1810525) (lf 1116998268757901376) (lf 1810525) (lf 1810525)) (node (lf 16980598971) (lf 1098997065461956616) (lf 16980598971) (lf 16980598971))) (node (node (lf 1677910023) (lf 98967590559788) (lf 1044956066809086012) (lf 1677910023)) (node (lf 94905178124558541550600218) (lf 117653516173336) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15638241477) (lf 122605479100436) (lf 15638241477) (lf 15638241477)) (node (lf 1056833) (lf 747678904554389524) (lf 1056833) (lf 1056833))) (node (node (lf 221199) (lf 102265521045562) (lf 221199) (lf 221199)) (node (lf 15503909063) (lf 1134992876326518812) (lf 15503909063) (lf 15503909063)) (node (lf 1135037413930598572) (lf 122610311200828) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3359031) (lf 801731996492808228) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221666949) (lf 3309941) (lf 972878685722312742) (lf 13221666949)) (node (lf 129205167055019) (lf 94563637493776) (lf 129205167055019) (lf 129205167055019)) (node (lf 51132995510293) (lf 12080283726) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781975) (lf 7231871349203642138632) (lf 16577781975) (lf 16577781975))) (node (node (lf 3154239499) (lf 13087703064) (lf 9003001997752602951730) (lf 3154239499)) (node (lf 101167217918100) (lf 85769423388696) (lf 101167217918100) (lf 101167217918100)) (node (lf 138553297944732) (lf 1135043453861691470) (lf 138553297944732) (lf 138553297944732)) (node (lf 114852675792889672658419804) (lf 765688905285795852) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10330428896601853558792) (lf 837765199141748782) (lf 1062968272469459012) (lf 10330428896601853558792)) (node (lf 35738221912093) (lf 6715389547731715719196) (lf 35738221912093) (lf 35738221912093)) (node (lf 15503777959) (lf 122608700391460) (lf 15503777959) (lf 15503777959)) (node (lf 3178765) (lf 8117315071340380995604) (lf 3178765) (lf 3178765))) (node (node (lf 1318945) (lf 1116998271643877440) (lf 1318945) (lf 1318945)) (node (lf 15637979273) (lf 8043600165833586163756) (lf 15637979273) (lf 15637979273)) (node (lf 1657386792662171752) (lf 1044957722384859206) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3522881) (lf 990885382684229668) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13355901063) (lf 3473791) (lf 7748542329347709157414) (lf 13355901063)) (node (lf 59927477723149) (lf 12080234512) (lf 59927477723149) (lf 59927477723149)) (node (lf 135804116164807) (lf 1135043457619820664) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775554777) (lf 9002812823478508863496) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 5570256915) (lf 10939662360) (lf 8560181064089500958776) (lf 5570256915)) (node (lf 7010591510958326464662) (lf 95665028186136) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 942147) (lf 127558314950719) (lf 942147) (lf 942147)) (node (lf 1056887) (lf 765688906493804556) (lf 1056887) (lf 1056887))) (node (node (lf 14698111115) (lf 107214598996022) (lf 1044956074325377116) (lf 14698111115)) (node (lf 11806492703664705601592) (lf 864790094971142172) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315742763) (lf 122610043371558) (lf 7315742763) (lf 7315742763)) (node (lf 3473689) (lf 8707691946493453205524) (lf 3473689) (lf 3473689))) (node (node (lf 417827) (lf 7516880931) (lf 417827) (lf 417827)) (node (lf 1941707) (lf 94565516869676) (lf 1941707) (lf 1941707)) (node (lf 16443662515) (lf 129757339123820) (lf 16443662515) (lf 16443662515)) (node (lf 3342667) (lf 909828284765110308) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1335429) (lf 3277149) (lf 1062957271447273508) (lf 1335429)) (node (lf 3825524773) (lf 12079792144) (lf 3825524773) (lf 3825524773)) (node (lf 1504262753983479878) (lf 95663149400110) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 139104933028083) (lf 666607514057605128) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11476770955) (lf 107214597963792) (lf 1062942977796046890) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 105558753935376) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 138003542139091) (lf 1135009369000935482) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445854496202495295672) (lf 972885280778911752) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10182981046450943836164) (lf 89620667334684) (lf 990899676335603772) (lf 10182981046450943836164)) (node (lf 105565532897460) (lf 864793387331960856) (lf 105565532897460) (lf 105565532897460)) (node (lf 7315726437) (lf 1004393985764278284) (lf 7315726437) (lf 7315726437)) (node (lf 1827007) (lf 8117450174931155845132) (lf 1827007) (lf 1827007))) (node (node (lf 121506840682637) (lf 981884785264377910) (lf 121506840682637) (lf 121506840682637)) (node (lf 1459221259480481796) (lf 864776897878818844) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 110016824881924623630630956) (lf 1004411580903374904) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3244331) (lf 8707809040083765051412) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630585349) (lf 3260781) (lf 1099005860212703268) (lf 4630585349)) (node (lf 32438613270539) (lf 864776894657298448) (lf 32438613270539) (lf 32438613270539)) (node (lf 1089990970954113218) (lf 1135007173736103990) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8121147479) (lf 882780298319003656) (lf 8121147479) (lf 8121147479))) (node (node (lf 95118293049483) (lf 136352529055760) (lf 1044932977064640562) (lf 95118293049483)) (node (lf 133603213615283) (lf 136347495825424) (lf 133603213615283) (lf 133603213615283)) (node (lf 68725718605909) (lf 9150566950839874437184) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846250171) (lf 9003056017858387312648) (lf 16846250171) (lf 16846250171))) (node (node (lf 5838921751) (lf 94568939372588) (lf 1099005860212703292) (lf 5838921751)) (node (lf 138001260044443) (lf 119852807913496) (lf 138001260044443) (lf 138001260044443)) (node (lf 1099008067021611204) (lf 1004418175557320724) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 141304157634752) (lf 882786895388770324) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 1319067) (lf 1135014320964337722) (lf 1319067) (lf 1319067)) (node (lf 1630405) (lf 9298275991627431346204) (lf 1630405) (lf 1630405)) (node (lf 7584211023) (lf 134155384815676) (lf 7584211023) (lf 7584211023)) (node (lf 3359035) (lf 909818389160312868) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4764803079) (lf 3424633) (lf 9002839861568947552294) (lf 4764803079)) (node (lf 8633913990596238000266) (lf 1116987273641295888) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12544200348022960848916) (lf 138550545711182) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2039929) (lf 8707610875103090622472) (lf 2039929) (lf 2039929))) (node (node (lf 11745222795) (lf 105557411520536) (lf 909828284765143096) (lf 11745222795)) (node (lf 134152768102548) (lf 819749693805658136) (lf 134152768102548) (lf 134152768102548)) (node (lf 23623368796) (lf 119854284357716) (lf 23623368796) (lf 23623368796)) (node (lf 139105067245805) (lf 891789696731217932) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 3959660571) (lf 107214061338670) (lf 8707908145663846449220) (lf 3959660571)) (node (lf 11658630518499585654812) (lf 8043555121041219354652) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 7584161895) (lf 14967046180) (lf 7584161895) (lf 7584161895)) (node (lf 3375377) (lf 7231889370199221420052) (lf 3375377) (lf 3375377))) (node (node (lf 270365) (lf 5637783587) (lf 270365) (lf 270365)) (node (lf 1044953874094915720) (lf 837764096207568940) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1990771) (lf 122610043666506) (lf 1990771) (lf 1990771)) (node (lf 3260741) (lf 828760191729549348) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1140924423) (lf 95668450910254) (lf 1098997067475222566) (lf 1140924423)) (node (lf 15906218125) (lf 12080513040) (lf 15906218125) (lf 15906218125)) (node (lf 9076798002144061571222) (lf 9150449851752004452406) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775325369) (lf 972878683709046792) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12013707411) (lf 136352529055768) (lf 8560199078488010473528) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 102266661453848) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925349) (lf 1004393985495842824) (lf 1925349) (lf 1925349)) (node (lf 1007727) (lf 8117333081340843999244) (lf 1007727) (lf 1007727))) (node (node (lf 51129505521677) (lf 13087703118) (lf 1099005866923688040) (lf 51129505521677)) (node (lf 12953526433) (lf 981883685282988060) (lf 12953526433) (lf 12953526433)) (node (lf 7181262891) (lf 1004410480452206634) (lf 7181262891) (lf 7181262891)) (node (lf 3490077) (lf 1044916484390223892) (lf 3490077) (lf 3490077))) (node (node (lf 3020201989) (lf 138551552344148) (lf 3020201989) (lf 3020201989)) (node (lf 13624713357) (lf 981879284283686956) (lf 13624713357) (lf 13624713357)) (node (lf 16846315699) (lf 1099000919389798492) (lf 16846315699) (lf 16846315699)) (node (lf 3162451) (lf 1044936275599491108) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1335431) (lf 3440993) (lf 1044946171204288548) (lf 1335431)) (node (lf 7046897703) (lf 5234688016) (lf 7046897703) (lf 7046897703)) (node (lf 50033618231379) (lf 95665028497454) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028021) (lf 7231790284410349322248) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 13624369291) (lf 105564055535632) (lf 9002893906963499352106) (lf 13624369291)) (node (lf 1425580) (lf 1116998268757737488) (lf 1425580) (lf 1425580)) (node (lf 138003542139035) (lf 105558754050112) (lf 138003542139035) (lf 138003542139035)) (node (lf 8255332443) (lf 9002893888271801679880) (lf 8255332443) (lf 8255332443))) (node (node (lf 810733704834072708) (lf 981891931620196380) (lf 1044946171204288572) (lf 810733704834072708)) (node (lf 136352328261812) (lf 1135009369000722456) (lf 136352328261812) (lf 136352328261812)) (node (lf 7852630117) (lf 122610043158540) (lf 7852630117) (lf 7852630117)) (node (lf 8658067569) (lf 9002956940865608237068) (lf 8658067569) (lf 8658067569))) (node (node (lf 990879889489084564) (lf 1116999922186387510) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1613957) (lf 963856087936253980) (lf 1613957) (lf 1613957)) (node (lf 13429788193594314358828) (lf 1004423675531460664) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3457327) (lf 1062968269248233492) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2483200005) (lf 3375473) (lf 8117333095634495160358) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 85769423388688) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8929206034056095482002) (lf 102266661896250) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986798647) (lf 118756382900232) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537246853) (lf 107212852920344) (lf 8560172053591711318066) (lf 10537246853)) (node (lf 8929061901273753084066) (lf 783712100156669976) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 6241820701) (lf 9298276011418640646208) (lf 6241820701) (lf 6241820701)) (node (lf 68727732084845) (lf 666609714691473420) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14429642887) (lf 107213927350316) (lf 972888583340376132) (lf 14429642887)) (node (lf 1126004372998013082) (lf 981902372551442456) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16040927463) (lf 1062972117538930708) (lf 16040927463) (lf 16040927463)) (node (lf 3219847) (lf 1044916484390027284) (lf 3219847) (lf 3219847))) (node (node (lf 1269911) (lf 107215269249088) (lf 1269911) (lf 1269911)) (node (lf 1630345) (lf 98967589863468) (lf 1630345) (lf 1630345)) (node (lf 7449731119) (lf 122610043617348) (lf 7449731119) (lf 7449731119)) (node (lf 3277117) (lf 1062940778772611108) (lf 3277117) (lf 3277117)))) (node (node (node (lf 4765048839) (lf 3244411) (lf 1044926379994873894) (lf 4765048839)) (node (lf 24741897609229) (lf 95662746484752) (lf 24741897609229) (lf 24741897609229)) (node (lf 65426781003847) (lf 136351522422868) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528306077753) (lf 7231889363602151653384) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1224988445433233416) (lf 5637431320) (lf 1044936275599523896) (lf 1224988445433233416)) (node (lf 93696104730989123407855638) (lf 94563637493784) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 23623368736) (lf 1135043453861691476) (lf 23623368736) (lf 23623368736)) (node (lf 139104664527069) (lf 1044912086343516172) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6107389979) (lf 95668451278894) (lf 990910678565617734) (lf 6107389979)) (node (lf 516155) (lf 810743600907665436) (lf 516155) (lf 516155)) (node (lf 8121032805) (lf 134155384815652) (lf 8121032805) (lf 8121032805)) (node (lf 3490065) (lf 7748434233061047418900) (lf 3490065) (lf 3490065))) (node (node (lf 4362346513) (lf 13087146062) (lf 4362346513) (lf 4362346513)) (node (lf 12175256455500754599946) (lf 864785693971841068) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7986896979) (lf 1099000918181838922) (lf 7986896979) (lf 7986896979)) (node (lf 3211591) (lf 118759201587236) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1677860873) (lf 136352529055779) (lf 801734196187250730) (lf 1677860873)) (node (lf 11142112669538808283150) (lf 100060793061392) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16644776150) (lf 1116992771199762486) (lf 16644776150) (lf 16644776150)) (node (lf 136905641238745) (lf 9002839845076273135624) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12013756563) (lf 783715955829489692) (lf 8560235107285029503032) (lf 12013756563)) (node (lf 66524816023607) (lf 117659824472088) (lf 66524816023607) (lf 66524816023607)) (node (lf 1925351) (lf 122604673794056) (lf 1925351) (lf 1925351)) (node (lf 2105591) (lf 828739301277106188) (lf 2105591) (lf 2105591))) (node (node (lf 51131384569877) (lf 12080513059) (lf 51131384569877) (lf 51131384569877)) (node (lf 1597507) (lf 819740899725983772) (lf 1597507) (lf 1597507)) (node (lf 15906726059) (lf 1062972119015325738) (lf 15906726059) (lf 15906726059)) (node (lf 3440927) (lf 7453367392674450538516) (lf 3440927) (lf 3440927))) (node (node (lf 3691372583) (lf 119857707090010) (lf 3691372583) (lf 3691372583)) (node (lf 1810629) (lf 1135001672419770412) (lf 1810629) (lf 1810629)) (node (lf 68727597867123) (lf 630578717038575624) (lf 68727597867123) (lf 68727597867123)) (node (lf 3391829) (lf 115454224334884) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 286725) (lf 3490135) (lf 134148203708452) (lf 286725)) (node (lf 127005338427527) (lf 136352529055856) (lf 127005338427527) (lf 127005338427527)) (node (lf 1941645) (lf 98967724359726) (lf 1941645) (lf 1941645)) (node (lf 68727329300565) (lf 7231754255613330292744) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 2885804043) (lf 94568939094032) (lf 8560118005998136262698) (lf 2885804043)) (node (lf 11745452199) (lf 1135007169977434128) (lf 11745452199) (lf 11745452199)) (node (lf 51133398212635) (lf 864793388271534138) (lf 51133398212635) (lf 51133398212635)) (node (lf 141303956054201) (lf 118756383096840) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 46730922074131) (lf 878301993364799516) (lf 1098997068683182136) (lf 46730922074131)) (node (lf 8120705081) (lf 837769590141796376) (lf 8120705081) (lf 8120705081)) (node (lf 1925315) (lf 122610043125768) (lf 1925315) (lf 1925315)) (node (lf 2056431) (lf 882782497342455820) (lf 2056431) (lf 2056431))) (node (node (lf 85837127663780156267462668) (lf 138550545711171) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1614019) (lf 8043618171436002656284) (lf 1614019) (lf 1614019)) (node (lf 15772246187) (lf 1004418177570586674) (lf 15772246187) (lf 15772246187)) (node (lf 3227941) (lf 8707745989688981749780) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1335443) (lf 3162467) (lf 127557845188644) (lf 1335443)) (node (lf 7046897673) (lf 136347495104528) (lf 7046897673) (lf 7046897673)) (node (lf 50033618214931) (lf 1135002771931398190) (lf 50033618214931) (lf 50033618214931)) (node (lf 1135043461982863540) (lf 8559955857719852957704) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 15944059559941) (lf 117660831105040) (lf 1062968270724628522) (lf 15944059559941)) (node (lf 63225878470707) (lf 119852807913488) (lf 63225878470707) (lf 63225878470707)) (node (lf 9224371956933029675162) (lf 963875879145603136) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599027) (lf 990910674404868104) (lf 16980599027) (lf 16980599027))) (node (node (lf 98966516703364) (lf 1135014318951071772) (lf 127557845188668) (lf 98966516703364)) (node (lf 32439015923739) (lf 1116998268757737496) (lf 32439015923739) (lf 32439015923739)) (node (lf 6778560549) (lf 1004396185324437524) (lf 6778560549) (lf 6778560549)) (node (lf 8658034753) (lf 8707854071681992327180) (lf 8658034753) (lf 8658034753))) (node (node (lf 270359) (lf 107214866645050) (lf 270359) (lf 270359)) (node (lf 12027736546106338197510) (lf 981870486714220572) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 139104127590573) (lf 122609103093820) (lf 139104127590573) (lf 139104127590573)) (node (lf 3277107) (lf 9003056024455457079316) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13221568645) (lf 3539313) (lf 9002812839971183280166) (lf 13221568645)) (node (lf 102815948431499) (lf 837764092583575568) (lf 102815948431499) (lf 102815948431499)) (node (lf 46734814781461) (lf 105565196779584) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130743) (lf 6272640657369000624136) (lf 16712130743) (lf 16712130743))) (node (node (lf 1140973575) (lf 12079882264) (lf 9002956961756329164850) (lf 1140973575)) (node (lf 134702591025331) (lf 85767141687320) (lf 134702591025331) (lf 134702591025331)) (node (lf 14832853149) (lf 138546787287118) (lf 14832853149) (lf 14832853149)) (node (lf 68727329366077) (lf 8707529812508821061644) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 84626873552489231146975240) (lf 98967724777518) (lf 9002956971651933814852) (lf 84626873552489231146975240)) (node (lf 33539064438813) (lf 138546787516440) (lf 33539064438813) (lf 33539064438813)) (node (lf 16040911015) (lf 122607492284452) (lf 16040911015) (lf 16040911015)) (node (lf 3293443) (lf 7453232284685629177876) (lf 3293443) (lf 3293443))) (node (node (lf 1826967) (lf 105564055928896) (lf 1826967) (lf 1826967)) (node (lf 1613961) (lf 1116991675178090540) (lf 1613961) (lf 1613961)) (node (lf 70926084186217) (lf 1004418178912763974) (lf 70926084186217) (lf 70926084186217)) (node (lf 3440961) (lf 909820588183601188) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11208351879) (lf 3359103) (lf 8560172046994641551398) (lf 11208351879)) (node (lf 33538124849165) (lf 100067638165520) (lf 33538124849165) (lf 33538124849165)) (node (lf 135804250415315) (lf 1135026964945403994) (lf 135804250415315) (lf 135804250415315)) (node (lf 13872528070710259417144) (lf 801715504489578504) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 3422724115) (lf 119857706909720) (lf 8560172056890246201400) (lf 3422724115)) (node (lf 101717107859607) (lf 95662746484760) (lf 101717107859607) (lf 101717107859607)) (node (lf 942183) (lf 1135043453861691504) (lf 942183) (lf 942183)) (node (lf 1139548161054703836) (lf 972868788372684812) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12550627475) (lf 1135002774548742190) (lf 9003002015344788996178) (lf 12550627475)) (node (lf 1564855) (lf 9297942725255005323292) (lf 1564855) (lf 1564855)) (node (lf 1925227) (lf 1004411579695415334) (lf 1925227) (lf 1925227)) (node (lf 3326229) (lf 972878684514353172) (lf 3326229) (lf 3326229))) (node (node (lf 303139) (lf 119852807913507) (lf 303139) (lf 303139)) (node (lf 1053962173196812426) (lf 1116987273641574444) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577896691) (lf 1099000918718709842) (lf 16577896691) (lf 16577896691)) (node (lf 3195211) (lf 101159096746020) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1106053) (lf 3440987) (lf 118760409694244) (lf 1106053)) (node (lf 1035923583015338118) (lf 85763786211344) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15906611341) (lf 837765195719196718) (lf 15906611341) (lf 15906611341)) (node (lf 13724918087124272316500) (lf 8117197971152999383048) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 5033517067) (lf 12080930832) (lf 118758664798250) (lf 5033517067)) (node (lf 16040452263) (lf 102262098051088) (lf 16040452263) (lf 16040452263)) (node (lf 12765696388745191374874) (lf 1135009369000886330) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 9445854497302812229816) (lf 1098953083654209544) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10182728842672787832836) (lf 864780749122306076) (lf 909834881834975292) (lf 10182728842672787832836)) (node (lf 136901614297269) (lf 100063074762776) (lf 136901614297269) (lf 136901614297269)) (node (lf 1597603) (lf 1099000913752653832) (lf 1597603) (lf 1597603)) (node (lf 2023647) (lf 1062926485121630220) (lf 2023647) (lf 2023647))) (node (node (lf 121506572230797) (lf 107214598160438) (lf 121506572230797) (lf 121506572230797)) (node (lf 1613893) (lf 864776895597117468) (lf 1613893) (lf 1613893)) (node (lf 68727060930661) (lf 1098983324385181746) (lf 68727060930661) (lf 68727060930661)) (node (lf 3424553) (lf 972892978165727252) (lf 3424553) (lf 3424553)))) (node (node (node (lf 872488965) (lf 3342691) (lf 1062970465587003428) (lf 872488965)) (node (lf 1333122668064702472) (lf 98966515712016) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 102158438020455122562727954) (lf 100067638411318) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2023543) (lf 801715503818375176) (lf 2023543) (lf 2023543))) (node (node (lf 9887652997286160605194) (lf 7516741648) (lf 972878686527619122) (lf 9887652997286160605194)) (node (lf 100617462112403) (lf 117655261069328) (lf 100617462112403) (lf 100617462112403)) (node (lf 6241869909) (lf 1135012667535818816) (lf 6241869909) (lf 6241869909)) (node (lf 16846315739) (lf 8560280116893024223240) (lf 16846315739) (lf 16846315739))) (node (node (lf 3691192343) (lf 98967589773356) (lf 1062970465587003452) (lf 3691192343)) (node (lf 102816351084699) (lf 7516831768) (lf 102816351084699) (lf 102816351084699)) (node (lf 16443613413) (lf 1004410478975811604) (lf 16443613413) (lf 16443613413)) (node (lf 17249050873) (lf 765693303332306964) (lf 17249050873) (lf 17249050873))) (node (node (lf 188431) (lf 107214866874426) (lf 188431) (lf 188431)) (node (lf 14430036103) (lf 9298140883638609985564) (lf 14430036103) (lf 14430036103)) (node (lf 1957999) (lf 127550328660028) (lf 1957999) (lf 1957999)) (node (lf 3424567) (lf 828753594659684388) (lf 3424567) (lf 3424567)))) (node (node (node (lf 882786900221427845) (lf 3252619) (lf 8117396146029278461990) (lf 882786900221427845)) (node (lf 6862972516324592599178) (lf 963864884028997648) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 64327672045589) (lf 119858847760462) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577781943) (lf 972868788104249352) (lf 16577781943) (lf 16577781943))) (node (node (lf 5301723147) (lf 100066497314840) (lf 9003056040948131495986) (lf 5301723147)) (node (lf 134152768102578) (lf 1116978477548142616) (lf 134152768102578) (lf 134152768102578)) (node (lf 1827035) (lf 981902372551442516) (lf 1827035) (lf 1827035)) (node (lf 114852675792889672658419772) (lf 828739301008506892) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10330428900450345598984) (lf 878304193596047406) (lf 1098997069488488516) (lf 10330428900450345598984)) (node (lf 68723839311917) (lf 6862963500321660567580) (lf 68723839311917) (lf 68723839311917)) (node (lf 9076870068535266164902) (lf 122608834625572) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244301) (lf 8560036929110215540756) (lf 3244301) (lf 3244301))) (node (node (lf 2214830105) (lf 1116998268757762112) (lf 2214830105) (lf 2214830105)) (node (lf 1908953) (lf 819749697698054188) (lf 1908953) (lf 1908953)) (node (lf 1657395039200723052) (lf 1062972120894373958) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3547567) (lf 1044928579017981988) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13356032135) (lf 3506559) (lf 9002956955159259398182) (lf 13356032135)) (node (lf 11611234445) (lf 12080283664) (lf 11611234445) (lf 11611234445)) (node (lf 135804116164759) (lf 7084387493895012302902) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775554745) (lf 828737102253850632) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5570453523) (lf 7516741656) (lf 7748542339243313807416) (lf 5570453523)) (node (lf 9076653869361651925158) (lf 1116988373152940056) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 942115) (lf 1004379691844468744) (lf 942115) (lf 942115)) (node (lf 1056879) (lf 7231889365801174908940) (lf 1056879) (lf 1056879))) (node (node (lf 14698373275) (lf 102266662314042) (lf 1062970472834891868) (lf 14698373275)) (node (lf 96718788228421268288241696) (lf 98966516121628) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449960523) (lf 1004423674323501094) (lf 7449960523) (lf 7449960523)) (node (lf 3490073) (lf 9002839851673342902292) (lf 3490073) (lf 3490073))) (node (node (lf 1368227) (lf 7516880963) (lf 1368227) (lf 1368227)) (node (lf 1663117) (lf 1116987273641623596) (lf 1663117) (lf 1663117)) (node (lf 16577880275) (lf 134155385634932) (lf 16577880275) (lf 16577880275)) (node (lf 3359055) (lf 945857082320945188) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1098986069003108388) (lf 1597573)) (node (lf 2617548809) (lf 100059182202896) (lf 2617548809) (lf 2617548809)) (node (lf 1504262753983479822) (lf 1116988373153202222) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 136905641320629) (lf 6124985639985762959368) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 13624254603) (lf 102265520603152) (lf 972885283060613162) (lf 13624254603)) (node (lf 12953444525) (lf 963875879145439248) (lf 12953444525) (lf 12953444525)) (node (lf 121510733439131) (lf 1116994970223247418) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056315) (lf 8117450172732132589576) (lf 2056315) (lf 2056315))) (node (node (lf 10182981046451145187332) (lf 107212853379100) (lf 1044942872669356092) (lf 10182981046451145187332)) (node (lf 1116998273120780468) (lf 102260219002904) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 7852597349) (lf 1004410478438940684) (lf 7852597349) (lf 7852597349)) (node (lf 9445859000902036996286) (lf 8560172032700990390284) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121506572181645) (lf 981891933365026870) (lf 121506572181645) (lf 121506572181645)) (node (lf 11953940565910645915652) (lf 9150449837458353291292) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13429734148749317144620) (lf 1004418177973239864) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3309867) (lf 9002956945263654748180) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1409392645) (lf 3309933) (lf 1099008059235991588) (lf 1409392645)) (node (lf 58827831877675) (lf 85767141687312) (lf 58827831877675) (lf 58827831877675)) (node (lf 981902380672499858) (lf 864793395116638266) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147447) (lf 891787497707962376) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537246859) (lf 138549404860432) (lf 1062947375842558002) (lf 10537246859)) (node (lf 102816619585683) (lf 138546787516432) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133398294557) (lf 9298140903429819285568) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846119099) (lf 666609713080860684) (lf 16846119099) (lf 16846119099))) (node (node (lf 12282159251) (lf 107213927071788) (lf 7748524331441874059332) (lf 12282159251)) (node (lf 855786745484361882) (lf 7516880920) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7047274567) (lf 122610043224084) (lf 7047274567) (lf 7047274567)) (node (lf 3162371) (lf 945837291111481364) (lf 3162371) (lf 3162371))) (node (node (lf 1319063) (lf 105558351282211) (lf 1319063) (lf 1319063)) (node (lf 14564253893) (lf 819754099771097132) (lf 14564253893) (lf 14564253893)) (node (lf 7584210991) (lf 1004411581708681284) (lf 7584210991) (lf 7584210991)) (node (lf 3391803) (lf 118758396182564) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2617368583) (lf 3449251) (lf 882796790993616934) (lf 2617368583)) (node (lf 8633913991695749628042) (lf 1135001672419213328) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12544308438262509879316) (lf 117659824472148) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 66528440393833) (lf 9002758780282980319240) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 11745222791) (lf 105557613084696) (lf 945857082320977976) (lf 11745222791)) (node (lf 1499191) (lf 837764092583575576) (lf 1499191) (lf 1499191)) (node (lf 23623073824) (lf 1135026961187029076) (lf 23623073824) (lf 23623073824)) (node (lf 139105067245789) (lf 945832893064970252) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 6107144219) (lf 963877534318641198) (lf 9003056050843736145988) (lf 6107144219)) (node (lf 11658900736126696767532) (lf 774704905331245084) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 8121032807) (lf 122610311200804) (lf 8121032807) (lf 8121032807)) (node (lf 3408145) (lf 8707628896098669903892) (lf 3408145) (lf 3408145))) (node (node (lf 2214797329) (lf 13086916686) (lf 2214797329) (lf 2214797329)) (node (lf 1663051) (lf 9150422824656682041388) (lf 1663051) (lf 1663051)) (node (lf 8255348851) (lf 1004423676739420234) (lf 8255348851) (lf 8255348851)) (node (lf 3293509) (lf 97860561813540) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1677795335) (lf 13086916643) (lf 8560280133385698639910) (lf 1677795335)) (node (lf 129753983303820) (lf 136351522422800) (lf 129753983303820) (lf 129753983303820)) (node (lf 9076798002144061472918) (lf 9298023804341949300790) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303956283625) (lf 8117396129536604045320) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14161191059) (lf 138549404860440) (lf 9002920936257845018680) (lf 14161191059)) (node (lf 1515577) (lf 105565196386328) (lf 1515577) (lf 1515577)) (node (lf 1990885) (lf 1004396184519131144) (lf 1990885) (lf 1990885)) (node (lf 974959) (lf 8707628891700623392780) (lf 974959) (lf 974959))) (node (node (lf 51131384602653) (lf 13087703124) (lf 1099008065946943596) (lf 51131384602653)) (node (lf 17248559289) (lf 98966516400156) (lf 17248559289) (lf 17248559289)) (node (lf 16040960235) (lf 1004411579963850794) (lf 16040960235) (lf 16040960235)) (node (lf 3522845) (lf 1062930883168141332) (lf 3522845) (lf 3522845))) (node (node (lf 6778363941) (lf 981902379597906006) (lf 6778363941) (lf 6778363941)) (node (lf 15906611403) (lf 9150566939844758159404) (lf 15906611403) (lf 15906611403)) (node (lf 16309182643) (lf 1062977070374420584) (lf 16309182643) (lf 16309182643)) (node (lf 3227987) (lf 1062950674377408548) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1597575) (lf 3473761) (lf 118761349333028) (lf 1597575)) (node (lf 7046750217) (lf 5637341200) (lf 7046750217) (lf 7046750217)) (node (lf 47834460741651) (lf 1116988373153251374) (lf 47834460741651) (lf 47834460741651)) (node (lf 136905641205941) (lf 7453151213295266594824) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 13624500363) (lf 105557613084688) (lf 972892979642122282) (lf 13624500363)) (node (lf 1573038) (lf 1135012667535654928) (lf 1573038) (lf 1573038)) (node (lf 138003407855819) (lf 981890277923471424) (lf 138003407855819) (lf 138003407855819)) (node (lf 8255332411) (lf 7748542312855034740744) (lf 8255332411) (lf 8255332411))) (node (node (lf 85771907383428) (lf 89620667564060) (lf 118761349333052) (lf 85771907383428)) (node (lf 1531963) (lf 105558351282200) (lf 1531963) (lf 1531963)) (node (lf 7315693637) (lf 1004423672578670604) (lf 7315693637) (lf 7315693637)) (node (lf 1056893) (lf 990910674673303564) (lf 1056893) (lf 1056893))) (node (node (lf 990879889489084556) (lf 1135014320695902262) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1630279) (lf 85769423798300) (lf 1630279) (lf 1630279)) (node (lf 16980484331) (lf 1044957721445335096) (lf 16980484331) (lf 16980484331)) (node (lf 3506479) (lf 1098997066267262996) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4630683653) (lf 3441009) (lf 8560054953404329705510) (lf 4630683653)) (node (lf 90068884532266470469812234) (lf 1116978477548142608) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 51132995625029) (lf 1116994974249844794) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986667575) (lf 990866690986508296) (lf 7986667575) (lf 7986667575))) (node (node (lf 11610988677) (lf 94568939094040) (lf 9002893911361545863218) (lf 11610988677)) (node (lf 8929043885775664726162) (lf 98966515712024) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8389369885) (lf 117653516222542) (lf 8389369885) (lf 8389369885)) (node (lf 68727732084829) (lf 7231790286609372577804) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 14429905047) (lf 1116987273641295907) (lf 972892981386952772) (lf 14429905047)) (node (lf 9224227823600260169882) (lf 117655261069336) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16577798375) (lf 1098983322371915796) (lf 16577798375) (lf 16577798375)) (node (lf 3227907) (lf 1062930883167944724) (lf 3227907) (lf 3227907))) (node (node (lf 1269903) (lf 105558753935395) (lf 1269903) (lf 1269903)) (node (lf 15638143175) (lf 98967589912620) (lf 15638143175) (lf 15638143175)) (node (lf 16040943791) (lf 1004423676336767044) (lf 16040943791) (lf 16040943791)) (node (lf 3309885) (lf 1098969576328445988) (lf 3309885) (lf 3309885)))) (node (node (node (lf 9597689991) (lf 3391869) (lf 1062940778772791334) (lf 9597689991)) (node (lf 59926403964965) (lf 95663149137936) (lf 59926403964965) (lf 59926403964965)) (node (lf 1540295949585891398) (lf 138550545711188) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 13872528070710259515496) (lf 7453250292487068925960) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1224996691971784716) (lf 10939432984) (lf 1062950674377441336) (lf 1224996691971784716)) (node (lf 93696104730989123407757334) (lf 94565516541976) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 843877) (lf 9298140915524447191126) (lf 843877) (lf 843877)) (node (lf 9445872513900345131228) (lf 1062926485121433612) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10537361555) (lf 95665028358190) (lf 990910679370924114) (lf 10537361555)) (node (lf 516151) (lf 783712102304301084) (lf 516151) (lf 516151)) (node (lf 8121098345) (lf 1004396186532397094) (lf 8121098345) (lf 8121098345)) (node (lf 3522833) (lf 9002812830075578630164) (lf 3522833) (lf 3522833))) (node (node (lf 270353) (lf 136352529055822) (lf 270353) (lf 270353)) (node (lf 12175328513094792527882) (lf 9150449846254446313516) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7986896947) (lf 122610043732050) (lf 7986896947) (lf 7986896947)) (node (lf 3227975) (lf 990889780730806308) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9195012228) (lf 10938941456) (lf 9002812842170206535722) (lf 9195012228)) (node (lf 11142328850567594852390) (lf 100061195714576) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1794139) (lf 1135007169977679926) (lf 1794139) (lf 1794139)) (node (lf 136905641238713) (lf 882780298319200264) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14161240211) (lf 878297595318222876) (lf 9002956965054864048184) (lf 14161240211)) (node (lf 3825655833) (lf 119858847760408) (lf 3825655833) (lf 3825655833)) (node (lf 1990887) (lf 1004410478170505224) (lf 1990887) (lf 1990887)) (node (lf 2105583) (lf 7305739392490930634764) (lf 2105583) (lf 2105583))) (node (node (lf 51131384569869) (lf 12080930928) (lf 51131384569869) (lf 51131384569869)) (node (lf 565315) (lf 819740901605031964) (lf 565315) (lf 565315)) (node (lf 16040943819) (lf 122607492366386) (lf 16040943819) (lf 16040943819)) (node (lf 3473695) (lf 7748515297854340235284) (lf 3473695) (lf 3473695))) (node (node (lf 3691307015) (lf 119859854573658) (lf 3691307015) (lf 3691307015)) (node (lf 1941701) (lf 9298276000423524368428) (lf 1941701) (lf 1941701)) (node (lf 66528306159701) (lf 6124949611188743929864) (lf 66528306159701) (lf 66528306159701)) (node (lf 3424597) (lf 14496006180) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 90119) (lf 3539287) (lf 891820483057057828) (lf 90119)) (node (lf 127005875298439) (lf 138549404860528) (lf 127005875298439) (lf 127005875298439)) (node (lf 15906611397) (lf 1116991675312308270) (lf 15906611397) (lf 15906611397)) (node (lf 112434676557187077582389332) (lf 7453115184498247565320) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5033287691) (lf 107213926793232) (lf 8707691958588081111082) (lf 5033287691)) (node (lf 11745452175) (lf 864793387331960848) (lf 11745452175) (lf 11745452175)) (node (lf 50033349713947) (lf 864793388674187322) (lf 50033349713947) (lf 50033349713947)) (node (lf 136904835801273) (lf 990866690986704904) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 15944596496389) (lf 837759151358033948) (lf 8560280143281303289912) (lf 15944596496389)) (node (lf 66524816023577) (lf 864791188308672536) (lf 66524816023577) (lf 66524816023577)) (node (lf 1925283) (lf 1004423672310235144) (lf 1925283) (lf 1925283)) (node (lf 2056415) (lf 118756651532300) (lf 2056415) (lf 2056415))) (node (node (lf 85837127663781805736230924) (lf 138551552802940) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1630403) (lf 837755300114546716) (lf 1630403) (lf 1630403)) (node (lf 9224444023324234301610) (lf 122610043469874) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3260709) (lf 9002893894868871446548) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1597587) (lf 3228003) (lf 129756868476964) (lf 1597587)) (node (lf 1333096278577676296) (lf 138546786795536) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 63227757748243) (lf 9298276001523035996206) (lf 63227757748243) (lf 63227757748243)) (node (lf 1117027414004498612) (lf 9002677715489687502856) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 24740957921293) (lf 119859854393360) (lf 8707854088174666743850) (lf 24740957921293)) (node (lf 11289920813158002606098) (lf 7516880912) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9224371956933029609626) (lf 981890277923520576) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599019) (lf 1044953869933412360) (lf 16980599019) (lf 16980599019))) (node (node (lf 1237015) (lf 783720904101576748) (lf 129756868476988) (lf 1237015)) (node (lf 67623924949035) (lf 1135012667535654936) (lf 67623924949035) (lf 67623924949035)) (node (lf 15906709733) (lf 1004400583371014164) (lf 15906709733) (lf 15906709733)) (node (lf 1056881) (lf 9003001976861882023948) (lf 1056881) (lf 1056881))) (node (node (lf 270351) (lf 963877535123947578) (lf 270351) (lf 270351)) (node (lf 12027736550504384708614) (lf 85769423847452) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906676909) (lf 122609640030268) (lf 15906676909) (lf 15906676909)) (node (lf 3309875) (lf 9003074038853966594068) (lf 3309875) (lf 3309875)))) (node (node (node (lf 10000375941) (lf 3178869) (lf 828753594928267302) (lf 10000375941)) (node (lf 129205167038635) (lf 864785690750451728) (lf 129205167038635) (lf 129205167038635)) (node (lf 64327135158293) (lf 1116998272784728128) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880279) (lf 6789149491433807593480) (lf 16577880279) (lf 16577880279))) (node (node (lf 3154255887) (lf 12080930840) (lf 990910677223440434) (lf 3154255887)) (node (lf 134702322573461) (lf 85767544340504) (lf 134702322573461) (lf 134702322573461)) (node (lf 139103053766813) (lf 1117012562409111630) (lf 139103053766813) (lf 139103053766813)) (node (lf 68727329235005) (lf 9002677717688710758412) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10330320810210796666888) (lf 819750800632234030) (lf 990910678431400004) (lf 10330320810210796666888)) (node (lf 68723570860077) (lf 1135043453861691416) (lf 68723570860077) (lf 68723570860077)) (node (lf 16577781959) (lf 122607894986788) (lf 16577781959) (lf 16577781959)) (node (lf 3318163) (lf 7748380189865518874644) (lf 3318163) (lf 3318163))) (node (node (lf 1826959) (lf 107215269527616) (lf 1826959) (lf 1826959)) (node (lf 15638143173) (lf 1135006073687605292) (lf 15638143173) (lf 15638143173)) (node (lf 13577380161132323242088) (lf 122610043633734) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3473729) (lf 945849385739436068) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13355835527) (lf 3383707) (lf 8707745999584586399782) (lf 13355835527)) (node (lf 59927477723173) (lf 102266661453840) (lf 59927477723173) (lf 59927477723173)) (node (lf 119311441748119) (lf 136351522422896) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872528070710125199416) (lf 7231925392399170682888) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 5570207763) (lf 119859854393368) (lf 9002893914660080746552) (lf 5570207763)) (node (lf 135802102669479) (lf 95663149137944) (lf 135802102669479) (lf 135802102669479)) (node (lf 942187) (lf 122605479125012) (lf 942187) (lf 942187)) (node (lf 1153060609204256988) (lf 8560036924712169029644) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 14698111123) (lf 1135014320159031342) (lf 8707908153360427843666) (lf 14698111123)) (node (lf 1564847) (lf 819754098697355292) (lf 1564847) (lf 1564847)) (node (lf 7449976939) (lf 1004413778718703654) (lf 7449976939) (lf 7449976939)) (node (lf 3375385) (lf 8117396136133673811988) (lf 3375385) (lf 3375385))) (node (node (lf 319523) (lf 119857706909780) (lf 319523) (lf 319523)) (node (lf 1663173) (lf 963864884029325356) (lf 1663173) (lf 1663173)) (node (lf 16846332147) (lf 122610312216668) (lf 16846332147) (lf 16846332147)) (node (lf 3244363) (lf 882806686598234148) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1138821) (lf 3539291) (lf 990899676335603748) (lf 1138821)) (node (lf 1035927981061849222) (lf 94560952975376) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1062970471896088716) (lf 864786791604420654) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 13724936101522781798484) (lf 8559919828922833928200) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 9597722763) (lf 13087703056) (lf 990885382684377130) (lf 9597722763)) (node (lf 16040452239) (lf 1135009369000722448) (lf 16040452239) (lf 16040452239)) (node (lf 12765696388745191309338) (lf 981886979388637242) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 9187586568371679461560) (lf 7453367386077380771848) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10182981046451145187346) (lf 878307490923020316) (lf 945863679390810172) (lf 10182981046451145187346)) (node (lf 136902151184567) (lf 1116992771199516696) (lf 136902151184567) (lf 136902151184567)) (node (lf 8929278100447367282850) (lf 1004384090159480844) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2023615) (lf 7748515293456293724172) (lf 2023615) (lf 2023615))) (node (node (lf 88521223348365) (lf 107214598209590) (lf 88521223348365) (lf 88521223348365)) (node (lf 1459221260487139394) (lf 864776895999770652) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 68727060930605) (lf 1099000916571226162) (lf 68727060930605) (lf 68727060930605)) (node (lf 3506473) (lf 8117513229723985657876) (lf 3506473) (lf 3506473)))) (node (node (node (lf 1409359877) (lf 3178861) (lf 1098999263142838308) (lf 1409359877)) (node (lf 1400875) (lf 819740897712504848) (lf 1400875) (lf 1400875)) (node (lf 133605361377491) (lf 100067638640694) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147507) (lf 828737101985251336) (lf 8121147507) (lf 8121147507))) (node (node (lf 9887652997285959254020) (lf 13087146000) (lf 9002839868166017318962) (lf 9887652997285959254020)) (node (lf 133602945179827) (lf 1117010363385823248) (lf 133602945179827) (lf 133602945179827)) (node (lf 8389369947) (lf 963875880890449984) (lf 8389369947) (lf 8389369947)) (node (lf 16846315707) (lf 9003001974662858768392) (lf 16846315707) (lf 16846315707))) (node (node (lf 5838675991) (lf 107214464712748) (lf 1098999263142838332) (lf 5838675991)) (node (lf 138001260109995) (lf 136347495546904) (lf 138001260109995) (lf 138001260109995)) (node (lf 15906676933) (lf 1004411578487455764) (lf 15906676933) (lf 15906676933)) (node (lf 17249050817) (lf 828743699055018004) (lf 17249050817) (lf 17249050817))) (node (node (lf 516119) (lf 1116994973108994106) (lf 516119) (lf 516119)) (node (lf 15503777927) (lf 1116978477548830748) (lf 15503777927) (lf 15503777927)) (node (lf 7584211051) (lf 127558314950716) (lf 7584211051) (lf 7584211051)) (node (lf 3506487) (lf 91263491948580) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1105927) (lf 3375481) (lf 8560118003799113007142) (lf 1105927)) (node (lf 8633913991695816810658) (lf 981879282806915088) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 64327135043605) (lf 12080513102) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577650871) (lf 8117315064743311228936) (lf 16577650871) (lf 16577650871))) (node (node (lf 5301723143) (lf 107214597963800) (lf 9003074055346641010738) (lf 5301723143)) (node (lf 1098979476296319124) (lf 1134992876326060056) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1827031) (lf 117655261069396) (lf 1827031) (lf 1827031)) (node (lf 114852675792889672658288700) (lf 76969840771084) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10330428900450345582600) (lf 107214061289518) (lf 8560280149878373056580) (lf 10330428900450345582600)) (node (lf 68723839311901) (lf 774704903049543708) (lf 68723839311901) (lf 68723839311901)) (node (lf 1908841) (lf 122609103093796) (lf 1908841) (lf 1908841)) (node (lf 3293453) (lf 9002758786880050085908) (lf 3293453) (lf 3293453))) (node (node (lf 2214830097) (lf 1116999922857476160) (lf 2214830097) (lf 2214830097)) (node (lf 1777801) (lf 9150404810258172526636) (lf 1777801) (lf 1777801)) (node (lf 1657395039200723048) (lf 1099000917913403462) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3178821) (lf 1062942977795899428) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7305658333200028598407) (lf 3539327) (lf 990910676418134054) (lf 7305658333200028598407)) (node (lf 15906218155) (lf 117659824472080) (lf 15906218155) (lf 15906218155)) (node (lf 9076798002144061571270) (lf 864791189650931766) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775456473) (lf 7231952413996934955016) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10134659219) (lf 13087146008) (lf 972888582535069752) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 1135002771930857496) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 106994141370981130044981282) (lf 1004384089891045384) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1056831) (lf 7748398199865981878284) (lf 1056831) (lf 1056831))) (node (node (lf 8043618171440365453450) (lf 107215270084672) (lf 1098999269853921372) (lf 8043618171440365453450)) (node (lf 11806492703664705601568) (lf 98966516170780) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7449960491) (lf 1062972118746890278) (lf 7449960491) (lf 7449960491)) (node (lf 3391773) (lf 882786895388966932) (lf 3391773) (lf 3391773))) (node (node (lf 1400995) (lf 13087146068) (lf 1400995) (lf 1400995)) (node (lf 14832722117) (lf 1135001672419541036) (lf 14832722117) (lf 14832722117)) (node (lf 16577880243) (lf 1044957723861254236) (lf 16577880243) (lf 16577880243)) (node (lf 3457359) (lf 118759604289572) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1138823) (lf 3375457) (lf 118760812396580) (lf 1138823)) (node (lf 7046750245) (lf 102258473893904) (lf 7046750245) (lf 7046750245)) (node (lf 1504262753983447054) (lf 1135002771931119662) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 139104664576181) (lf 6789068426640514777096) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 11476787339) (lf 107214866432016) (lf 8560172049193664806954) (lf 11476787339)) (node (lf 12886327468) (lf 981890277923356688) (lf 12886327468) (lf 12886327468)) (node (lf 138003542139083) (lf 1135009369001164858) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615707) (lf 8560172030501967134728) (lf 8389615707) (lf 8389615707))) (node (node (lf 99516339626131) (lf 963877533110681628) (lf 1062957271447273532) (lf 99516339626131)) (node (lf 136351858475188) (lf 102262098051096) (lf 136351858475188) (lf 136351858475188)) (node (lf 7047258181) (lf 1004411577950584844) (lf 7047258181) (lf 7047258181)) (node (lf 2105473) (lf 8707745985290935238668) (lf 2105473) (lf 2105473))) (node (node (lf 720662262378037388) (lf 100066497790006) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11953940565910645915652) (lf 9298023790048298139676) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13429788193594314407980) (lf 118760075100216) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3326251) (lf 990910675210174484) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2483134469) (lf 3342701) (lf 765703200144965670) (lf 2483134469)) (node (lf 58827831894059) (lf 85767544340496) (lf 58827831894059) (lf 58827831894059)) (node (lf 1089988771729391762) (lf 102266661666874) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986896983) (lf 909801896485879816) (lf 7986896983) (lf 7986896983))) (node (node (lf 11610988683) (lf 138551552344080) (lf 1098976173398392882) (lf 11610988683)) (node (lf 133602945163411) (lf 1135043453861691408) (lf 133602945163411) (lf 133602945163411)) (node (lf 68725718605853) (lf 1116998268758130752) (lf 68725718605853) (lf 68725718605853)) (node (lf 9298289549712696230074) (lf 6124985642184786214924) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14429642899) (lf 981891932693938220) (lf 972886384317087812) (lf 14429642899)) (node (lf 1126004372998078634) (lf 136347495596056) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7047274535) (lf 1004423673115541524) (lf 7047274535) (lf 7047274535)) (node (lf 3187075) (lf 118757188206612) (lf 3187075) (lf 3187075))) (node (node (lf 1319055) (lf 105564055650368) (lf 1319055) (lf 1319055)) (node (lf 1777863) (lf 837768498280611884) (lf 1777863) (lf 1777863)) (node (lf 7449960495) (lf 1004413780731969604) (lf 7449960495) (lf 7449960495)) (node (lf 3506491) (lf 990883183660941348) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4764852231) (lf 3506553) (lf 909818389160493094) (lf 4764852231)) (node (lf 1417261) (lf 98967723819024) (lf 1417261) (lf 1417261)) (node (lf 12544308438262509764628) (lf 119858847760468) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 66528440295481) (lf 6789167505832317108232) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 95667109314694) (lf 107215269134360) (lf 118759604322360) (lf 95667109314694)) (node (lf 31339772796967) (lf 864785690750451736) (lf 31339772796967) (lf 31339772796967)) (node (lf 193522637176864) (lf 136347495825492) (lf 193522637176864) (lf 193522637176864)) (node (lf 141304224719085) (lf 118756651335692) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6107127827) (lf 981891932828155950) (lf 9003074065242245660740) (lf 6107127827)) (node (lf 11658900736126696652828) (lf 9150359765465805717532) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 66528037642341) (lf 127558314950692) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440913) (lf 9002776801278559600660) (lf 3440913) (lf 3440913))) (node (node (lf 4362346521) (lf 117660831105102) (lf 4362346521) (lf 4362346521)) (node (lf 58829979639883) (lf 864785691690139692) (lf 58829979639883) (lf 58829979639883)) (node (lf 7852679251) (lf 1044957722653294666) (lf 7852679251) (lf 7852679251)) (node (lf 3342661) (lf 882803388063301668) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1140924421) (lf 117660831105059) (lf 8707908129171172032550) (lf 1140924421)) (node (lf 1433647) (lf 138550545711120) (lf 1433647) (lf 1433647)) (node (lf 9076798001593970114710) (lf 963870381587464246) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956283609) (lf 8560117987306438590472) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12013723795) (lf 138551552344088) (lf 972892980581646392) (lf 12013723795)) (node (lf 4362543159) (lf 12080234520) (lf 4362543159) (lf 4362543159)) (node (lf 1876163) (lf 1004403881100640264) (lf 1876163) (lf 1876163)) (node (lf 14093889000144529899582) (lf 9002776796880513089548) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 33537050976269) (lf 117660831875158) (lf 9003056064037875679324) (lf 33537050976269)) (node (lf 17248559265) (lf 1116991674104348700) (lf 17248559265) (lf 17248559265)) (node (lf 16846266603) (lf 1004418177033715754) (lf 16846266603) (lf 16846266603)) (node (lf 3359007) (lf 1098959680723976212) (lf 3359007) (lf 3359007))) (node (node (lf 10773348923200854310916) (lf 117660831318102) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14832722061) (lf 9298140892434703007788) (lf 14832722061) (lf 14832722061)) (node (lf 9224480056519836713138) (lf 1099005867393450088) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3277139) (lf 1098979471933243428) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1204363) (lf 3490145) (lf 990907372917112868) (lf 1204363)) (node (lf 3825508361) (lf 117653515730960) (lf 3825508361) (lf 3825508361)) (node (lf 63228026200147) (lf 1135002771931168814) (lf 63228026200147) (lf 63228026200147)) (node (lf 139104664461493) (lf 7748299118475156291592) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7453250302387237781643) (lf 107215269134352) (lf 8707809052178392956970) (lf 7453250302387237781643)) (node (lf 1573036) (lf 7516831760) (lf 1573036) (lf 1573036)) (node (lf 138003407855771) (lf 105560633098304) (lf 138003407855771) (lf 138003407855771)) (node (lf 8255266875) (lf 972892977360420872) (lf 8255266875) (lf 8255266875))) (node (node (lf 98966516703378) (lf 107212853608476) (lf 1044950569250865212) (lf 98966516703378)) (node (lf 33539064487979) (lf 105558753935384) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315693605) (lf 1044957718492545036) (lf 7315693605) (lf 7315693605)) (node (lf 8658067521) (lf 1044953870201847820) (lf 8658067521) (lf 8658067521))) (node (node (lf 990878240020267148) (lf 864793393975787578) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 56630687948871) (lf 1116978477548552220) (lf 56630687948871) (lf 56630687948871)) (node (lf 139104127639725) (lf 1062972119954849848) (lf 139104127639725) (lf 139104127639725)) (node (lf 3522863) (lf 8560280123490093989908) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4630814725) (lf 3457393) (lf 8707628905994274553894) (lf 4630814725)) (node (lf 102816082665643) (lf 1134992876326060048) (lf 102816082665643) (lf 102816082665643)) (node (lf 64327672045651) (lf 1135009372759359546) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130803) (lf 1044909887320260616) (lf 16712130803) (lf 16712130803))) (node (node (lf 11611119757) (lf 107213926793240) (lf 9002920932959310135346) (lf 11611119757)) (node (lf 8929061900174174208146) (lf 819740897712504856) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 68725718556701) (lf 119852807913550) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727732019261) (lf 7748299120674179547148) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 963870385950048390) (lf 1116987273641484332) (lf 8117513256112264724548) (lf 963870385950048390)) (node (lf 35738222026797) (lf 119854284357656) (lf 35738222026797) (lf 35738222026797)) (node (lf 15638257863) (lf 1099000914557960212) (lf 15638257863) (lf 15638257863)) (node (lf 3252619) (lf 1098959680723779604) (lf 3252619) (lf 3252619))) (node (node (lf 1564827) (lf 105564055699520) (lf 1564827) (lf 1564827)) (node (lf 14564253833) (lf 963869287847215148) (lf 14564253833) (lf 14564253833)) (node (lf 16040911023) (lf 1044957722250641476) (lf 16040911023) (lf 16040911023)) (node (lf 3350935) (lf 828755793682972708) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134560903) (lf 3416479) (lf 7748515307749944885286) (lf 10134560903)) (node (lf 33538124898317) (lf 95665028186128) (lf 33538124898317) (lf 33538124898317)) (node (lf 1540295949585891350) (lf 117659824685142) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 113643749955258445950943288) (lf 972870987127537672) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1224996691971784712) (lf 13086916632) (lf 7748515317645549535288) (lf 1224996691971784712)) (node (lf 101717107957927) (lf 1116987273641295896) (lf 101717107957927) (lf 101717107957927)) (node (lf 876645) (lf 1117010363386036310) (lf 876645) (lf 876645)) (node (lf 1153060609606975724) (lf 1098955282677268492) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10537361547) (lf 107214061568046) (lf 1062968273408983122) (lf 10537361547)) (node (lf 516143) (lf 783712102706954268) (lf 516143) (lf 516143)) (node (lf 16712016103) (lf 1004400584578973734) (lf 16712016103) (lf 16712016103)) (node (lf 3178773) (lf 828743699323617300) (lf 3178773) (lf 3178773))) (node (node (lf 532513) (lf 138549404860494) (lf 532513) (lf 532513)) (node (lf 12175328519691862294538) (lf 94563637772332) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8255332435) (lf 1004423677276291154) (lf 8255332435) (lf 8255332435)) (node (lf 3293511) (lf 1044932977064558628) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1138699) (lf 13086425104) (lf 828755793951522858) (lf 1138699)) (node (lf 11142328850567594852366) (lf 963870381587218448) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51133398278219) (lf 981884781841825846) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905641107641) (lf 891787497708158984) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14161436819) (lf 98966986522652) (lf 990910677626093624) (lf 14161436819)) (node (lf 8120639543) (lf 12080513048) (lf 8120639543) (lf 8120639543)) (node (lf 1892547) (lf 1004411577682149384) (lf 1892547) (lf 1892547)) (node (lf 2105567) (lf 972878683977482252) (lf 2105567) (lf 2105567))) (node (node (lf 85837127537679366701088780) (lf 12080513091) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 581699) (lf 9297978754052024352796) (lf 581699) (lf 581699)) (node (lf 16040943787) (lf 1004410480989077554) (lf 16040943787) (lf 16040943787)) (node (lf 3490079) (lf 972885281584218132) (lf 3490079) (lf 3490079))) (node (node (lf 6912663591) (lf 1117012567442522202) (lf 6912663591) (lf 6912663591)) (node (lf 1613965) (lf 819754099905314862) (lf 1613965) (lf 1613965)) (node (lf 68727329415253) (lf 6272523563778688778248) (lf 68727329415253) (lf 68727329415253)) (node (lf 3359063) (lf 120952453562404) (lf 3359063) (lf 3359063)))))))
set_option maxRecDepth 524288 in
private def p35138 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48ce27984f50d6d46262a59188a463149c2a09208a45f1c24382870304060bcc0e18292a45b1c243828205052548ae39786e2a45316d41af80c704fd489e2da858f0b990db638f836c89b31c9c26c519d8a364672912c51f0ad607a404092050476488e8d28782a44348243968714a43f0e1c26783b0a43b19c43418714a437023411d47a190b21e8290cd219043e08647d85219a09208547f35217a42e148c28f9156a42f404c28d9014a42b03fc21d42db86ba0b6a8e7c359239d484e0198392841b07b4036828d0419484616f9188a41f219c3cc520d89b205fc905c8190edf217c3b752098d4e1a94287520783da08328c4c1ed231147fe1b08378a3f714a433e8562a3db1aa426386e2a3cb16d42e751e38b6a07ec14051d983be473c26c91d38f92207e410881ea3a30d7417b91cf83be0dc28e6c35d03f616d414081ad05b943a602391b1005120c6350815b06511e4626683630d6a1c523a3c5f501fe0af20d0c5e50a1e1904313419f833e06cc0d0474389de47b42cc4693889e039408945118a72016c1d344eb8a2213ac8808fef0a4e440c29590e1007e1a4c86b81e50e7f099c0fb4693a1ae1e243a387d50f0a1cfc41884eb220214ac870837d1fde00fc29491050a4e440c28886c504ce0e5c2cc87910ad243ba275c4eb0e8639ca347c6930df61a3a856d1f10f091f8e3ff88670ecd1e46227844908863d9487f90f701ea43a23a1c2231fdd1cde361859889d71d0c27590e10a5e3fbc88191d123a61d0c27591cf21c113ae8f29105215a175c87b84eb09ce1d0c03f801f0a2213dc27a91cd21fe11241c787cf0e6e1f8c3c88eff012a476487751cda39a0fa487751dd84b2435a8e6c74323ca441485685d721ee13ac273807f003e144427b84f5239a1f3c39b87e323b30f7c23e84388f230e348f2854f0f2214ca874c4f709ea110c8ec50ada3ba440c29790e106fa3fbc0f2874300fe007c00b91e5220a144427b84f11b3247343e787370fc620943c88eff012a024c87790810ae613bc1ef853708fa412c29a90e9076213e427b84f509e2083c21c91c28f2314448f291050e8614bc87091cd0faa1d1c3c48fef23f6005c8ff90ef23c61f3c39b87911fde079403f801709f213c412d8573042e08ec856904aa3ff079404e908104b607da8eecfef0b121d0c8f2854f0a66473c8ee51ed905e216441251dd8e8647448e9d0ef012a3bfc01b82172096474c3c887370f0647728e9c74321de0274840856b23a2079403f801709f213c411d90ad84ee08323a1d1ef23ca44148f684f909ee3fbc8ff90e1008a00a485692071eca00ec297910303ca144427891d3041a420413b856b04ba07dc3c187870e6e1d0c3c888490476482c046920921fd42b62eb85d921ee03fc856520b8d861134307520987de43ba903d1ed23cd48160f2803704d207da900c5690b2947fe7f7803f06fa07948f691e5220a47fc02080431dfe3d948e587d50e8e1e248e2825b23c547fe7f7803f23da4794882851109f213dc01491ff0faa1d1c3c491e3007e480486b520382e2044a900c1e504b207da8ffc37d23960e5c7b2844301ea43da8fec56b04c616528fdc52f1fde00fc87051efa3de412a8fcc0c10312063c0e451eda3da3fba8fbc39323eb16648f9c7d123e3213441851ef842e3fba8f6c061042e412a8f5c6c50c1d47a60b8811ca3cb14442988fef21c20df401f91e50f121d1c3ea8392a3cb3fbc29890e1007e079428891e503ed47568ea8790a3cf010c03e51e59fde14b48f0d1e12205478e8e99080a3c3099c86b51d389f213c410b91d2a3bf1d0c424860ea3bb079428881f6a3b7193c09e82eea3b343dc2488438a3af1f8c8eac8590f9d474e82582850419474612e82692102024c77f51cf8a5e440c2b483811fde14c4882851109ea01fc011801f07fe3bfc13483fb21fe1b0c8dc882f0e6e1f8c1ef847d08fe10e487b51cd86fa472c7b2801f001e0e3c1c98449007243fc77f81950239472e290803d089e0e5a8e4c5f30d6a0afa8e3c44701ce044a8e2c52303ed470e327813d08e547060e981b109ae1ddc4338816a37f044c3c3876190721d823bcc48f0362202c42f8778a37b1f8c42c874aa37719a433a871490af04bc319814d0cca04963b6882110ad047e0928011023d166e04980c08b2f19bc340871489bf166c26f8596823746c408d51b98ad216628dbc6b3066d46d628785c10bce1c528d9c093050a09428d8c0f101de0722373c2611f951b9637286f90dcd46160f882c723091f7e40a87dea35f1bdc2e78865235b219c41d51ab90b21f8a3ecc7370fb146a60798120a34f15ac2b48fc4a34b21643c851a384c23fe2002c005000215ac11d47f78e861fda8d0c5350749467e07a811ca33b1b142cc47db803e04723d2c7430f491cee39d87daa3371fa43ca51998b321f8c42c882ea32f1c6c2e747e98e8e1fa23d1c7a30f2721343c9519581c2464e40e875990821d628c8c137027600a28c7c139026a00a28c6c6a902c612928c5c0c701bd4626036820e86df0d641b7462b858603cc15e46258c5613d43125187a1c210f487b518581e617ac15e5183836a06ec0ce51818e021bfc0c58191039145fe0db81bd033945f638086f902c20ce2091c047024545ee8bd917d005a00c475a517da2f6384c01b8df8a2f700bc01a803b1bf5) (ReplayFast.packedGroup 6 0x486a420c37f2341208601d91c4902b1cac8e84693807a1a4a3f8c1ef23650dc61ac837084ff0d7c13f423983d208e211ec1e9047908ee0f4823a8f9b076c8c543a786fe0e9a16ec35d05b90a061af828084f70d7c13d43dd87020f72141c35f050509f61af827c83ef07940fb42a983d60aa21b5c35906d50e4e1be8392871f0df41c7442b870610aa1d2c37f07490ea61bf83a888530e0c214477b8f9a1dea3e5c7cd0f951ee63e687b88f631f343d8479f8f9a1e7a3aec7cd0eb906c641081b08ee720843b947bf90421fc23adc8210eb51db6410876c80171efc005478b8f7e1e2a3a8c7bf0ea11ea63df87a88e8b20543a2474f902a1d3a3fcc8150ff120fe420883e8fdf21043f7479b90821e6a3fec8550ff9200e42a88029093217c42e480b90be202a3fdc85f0ff51ed642f87b49053219c414474990ce1d22404c86710111ffe43387fe8fdb219c3f647b390ce1eca3d5c8670f5520e641c8848902720e440947bb90721eea351c84d0d45204642688108fcf21343f3474d909a1d32412c85910491cd642c87348fe721643f946f790d61bda42dc86f0ded20b643686f6905721a437b482990ca1bda351c85b0d4513be41484ee904f209c2774825904a13ba3c0c82d09dd1dfe41584ee83631dfc0d8477d8efa06c23bdc78103611dde3bd81b08e931ddc0d8400b8e92002a3a2c74500151d063a0800a8e7b1cf400547398e72002a39ac73500151cfe0f2851b0e7d0ca61ad832886570d6c19543db87020f6a1efc38107bd10b61c1842ca59f07bc96752c583be4b12952c36325490de61b08378a4db07b4936526386c6498a93dc38b24f548462a59210a597077426c51cf8e56473a91ec573247948b606a922ca42b17d490a51cb86fa472a902c51f240947260f891c890630d6c418451186fe14428dbc363236d4636263918c85270d9c149424d83de0932128c1ef04a1093e0f7824e8943133425043e587120f92315c1f10c550bb61b282ec85e30d9417842f386ca0bca219c38b08650cf61b1833c866f0d8c19b433586c60cd2107c1ed041d082e0f6820a842307b4108425383de094a15cc1f105710af60f882bc88770e2c21d4435871610d2104c1ed041111de267847688eb133c23a4473899e11ca175c36505d50bbe1b282ee858307c416042bb83e20aea15fc1f1057d09560f7825487630e1c1d84439871610e2237c4cf08dd11c626784708953133425444a5899a1292251c4cd0945129e26684a6a5070e1c965526b871649aa286c50d2505470e26791c28e8f07c43a351db86ca476a96fc14925bb206c3b4c8550ed14afe8c4820f0a820f4a106c54b041941ce95f9072a5b700f41ca52d9822648dc1ca478d90aa1e32402c82110091eb642a87aca5af08fc19a52d582c2065a969c60d072a4b463ea884aa523039493e4f479e8e4a42967c287012e0942966c06100da0f4a965c06d0a960ec2964c1f10d561a9416040d381aa034c014439586fa0e52963c4ff003a481a962c72b09ad4aee39584bb02124a8490592baa57b0d0495e52c3a586111c2218f7ea5873e34227913c957f0c0c17b8abea5831aa426386e0886f0e2c21b52bfa0c2113c7a44f47a57e3d1c227905ea57f111c2218f42a57b12ec95552bb83a20d0495cc15303014ade223913ea56b113c2239140a5671c8c954841b1012202c433885f102e200426b81a508bd4ac639184bb25424abe0e9882303021dd63e68774a55b0604135817ea557077c94352a982b61a84953c41b09194a963558336a4bf497c8058f330882403a951c81b10a7215442952a183a612ec26b4b0786120bfc1828b06a53f0c2418288d6a5334a64654529d9d12383c0bb8e24a53332bc20d8cb09bf34a6494e817b02fa37e294ece2302ee383294dc5410ac54a6670c8e0302f23a1a94bc06123cd45967d19151088a459293ec37d007a044491b8394886f17d421b4c7398e649f294ac15f0166065a949c4cf0c960eac23a52919e9e41b42229068a51f34fc6f284451b8144867bb9121088a446221bc0ff086d4a3659b807b15514a2e1a08b18a513273c18188f2a50f1cac26b91d306dd4a16023826d0b354a0e27f801d041d0ce61b18338a503018403e527f8ad60204277823b105a1e5e3df879698e70c0c17e8c72a4fb2c3c17b8b24a4f703d421c5279802a007403e52778086047493ac01900f949ce267847aa4e30b04014824924df05a419d526d80c2083a935c4cd099e10ca934c5490a8a1c52153c1eb054d499e2228e92a4cb0e2c07a8436a4c71aac19c52619d4a110474f525fa4be3cd421e8f38a4bf112c222901e86f31cbc1bc525d871610da92dc8d9060626ea92cc1ed0a82082a8d6c0c706ba16d439391e30b9e1e668d68798a4af031c140433b86c60cea92ac3630d560cea929c161033949462df85bd0a1d0e461be8390a49f07a4040823ca477098c91d524d87620f4a925cacd144a029c56f52498a2e0e52923d1a50e9530c6923924918520c1c618524985f20c04623524796022bc417d8af4a48b1c0c37c8690a4871c6c367524180720e5a91fc3630bce17ac19b523d83d2023411e43978a3a0e5a91dc51d0ad60df40f48081007208f48ea83968fab20543ea4763902a1d8a91cc37d02f2472c34992378fae1d963df87649d5f3a8475784431d2948d627d84fd0d6d)) (q (ReplayFast.packedGroup 6 0xcea9ecc16307c2129a9ebc04b02411ed63da87c2a7ab15ec128531f83be4c7a9e9c16124c54f462f58626a79f1c6c0ee84b9271d4f360e7872709764e3a9e5c0c9039e489e91393c9a32603729e3c23f06751d0639381dd0e811df63be80dca78b07749e1d35701bd4f0602080c0a5c704bc97184daa77f1ddc3b48144a77b074c91353bb8e06192432792650949105620a87ef8fde20729dcc0bf24a54ede07982b8a76b04f423a53b389724c1a9d8c4d725df4bbc36753af8f62216a60ac0c9018e3052978c71d25e14eb61c5838909454eae0b0819aa7531c6c0e7858f014e4a229d3c2bf05dd4e9603880dea5fb4bf406f47758eea060a431c1530d32218c0c153a38ed21dda983c58f260d4e8611285cea73f011c2cd539d808e03029cdc07b25d51fa620b84150a6a1fa41ef53998ea21f5a9cbc7450f294e5638486e2a7271acc123833aa70b0d8c9c25391a2523dc42279110a6ff010c96bd2d700f94db697784d6978b074c0848bc525414d8e27985030c4d4d6e401881aa68f14a43135341821205fa960c80b1031495699091cea4730754635c07b01bd319e06480dc8fff4d641ca47418b660324944412b8ffe205c26d4129825604a415387a50e81316e0a98c5a98c705740af802898b70d249b14c5182c60672623d2c1033630f62f492648efb1d643be4b77829a4d6c06f4a7582c24952437c86f14ea48e4635829f16ee07843978c3d080a47b462d4c3d895606740b18c5a980f136c5e2d2dd029d29d65e28c67053e29d4965881d107e1d6440b88090e4e07745bb8c070b12163c635872f099247b437186e518c61a5435286ab187a056c24783d5188e02849b64c47881e14c43134c078b9a16cc6284b018b6a031c40b881d241e1d6441f922926fe0372437cc67160231ac6038295188e1c9c53a81dd16ee13249a0837110de1f243df8c5b02c61aa49a34c07980e0a729b9c6fb0e061b8a992c751106d301e6038b0118d6319c3938a7503ba2ddc0f0872f26ce4b2c25592e5817e16a4929819d0dc6057c353825504e92c06633872714ea07745bb80bf25ca0a546239373033e4c941a18c3d02c221b411f80f306762c048e4830318c612bc4375373852a311c2559372a5cb319c53a8c07053a1c9c0ee81e125ca4e3e9b392caa71b1aac371538b81ea04829c4c6470e294e1e2dd8414a70b1abc19c85ef8bde1c529c1c5bb04fd4e060f09252a6ff098c2e6537d8f924dee40f84da8fd31fa43bf5379807202ba9bbc58304a94dd6359833aa5cb12ac25792e503394dae2c486e2a673031c2da9288a65f0d3c99c463b869218ea987c0c701b92dde5bb8a7526d631ac6338727261e311c14f829d265e0d0461e823f24aa05b463184b126e74d04437537184020bc49b7c70b05254c3e6338a75261e1c9c0e784d7103a4d9c3ac8c07052a2f14053936d81ba0324628536b839e12f438e922718ce4d2c9b38c47180e0a545e2835126394da638e84d6a6cf207441f8759102e483c06385b523ca219c10e80dea6970d3c9a5532f94ea073c997536582a64d8e34c832aa6c315ec1274c5b98c612b462d535fa61617329aec4db25ba05329adc7690ead4d663c587d6a6af464c26d5355a41e1d4a9a9c2430b0d4d468c782f0a69f034420b534d897a4c729a5c1d1097a4a1a9a4c6b509514c760e980a725964c7440e81ab0eb2037231dc69902a60d6c25e871d03a6205c40c87b30ede212419583290302060c36886cf241a02042b585d901ca165441791a50f42209411d82a70c7616e44145347894e31441ea93178b664c5a431c6d10eeb1dd4431534582b61a8419553439de209a4852477183061dc406e534186062c0299fc061240d4cf62a09206a67704bc0a653398e3e0dba99bc163094d4cd62d98414a667055425b93318d2e123a997d30f250d4cb606485b301be088c2e7532b8a3e09a490290ad0b314c760e9931ca64b48e494353078e364c949654c738d3231cc2da82311076483c3d9930704fd4ca60b686b5094d174608481808b97174437685caa64b206440e8849107e4c92993c72906dd4c9636886f30b994c8e118827ea6431d6c3e4531f8e560dba98ed2cb2637482c0c15319903e1e7298bc0c908294c563ac80dea62720fc2e7531182a6060a987c4bb18b54c363e58844a6174bfc26d53098eda1f22983c1ab06554c160aa8697254d4c0e2d985cea603135c97fc81f10854bf63f68752a5f716ec14052f98a8249b297bc0df0eba173a3b8c7590ee14bd63fb87d2a5e71a5c24652f189ae1b44977c84910314bb696592eba326037a974c7d50efd4b9e3cb8780a5cb058c63152e38e92205a970c07b014e038296bc05d00be072295fc7450efd4ace2938562a32b4654965529f836220b2944c0dd0b9a1d763ae8844a4ff01040609271802e01f292bc52125a54926293929aa47312e462d52318192037a913c71d244b12f426b521b8f72208a909c0ff0bea0afa906c6cf0a361b428fcc1f124e147de02391f8a3b307a493f51d186fa47da8e2c1ed257d46ce31992b2a343074c906518b8e46135a639c71b244d2c1e29191ea8e6f146c39b486f86b24762436c36325ad21ae019924890d34a7c944486786be495a432cb0718e5217e0f6923086db0d641b6439786fa0e5a42ec269244921661be921290ab00f491c484d8ae6) (q (ReplayFast.packedGroup 6 0x1d9c05d87491a3e032405547f78ad21fd43fb87e70fa60f7c0008396a43f018c90f4591889e110c2c88d38a9c711fca6cc6c319a94e0e10f8d56a3d7477c3e951cb814206e40e084cd020205e40cc847f08822e925a0d4cb1a711cde1318736822304443eb4b2b899a2eac2588cd491b713343b0c09d0b0a0f923afc6b90995043600b80c0819f37a40868dd7019e0edc6e5410d87d24e0a067cb2b019e37840868dbf1682347c9c1875f080237d23afc08300720e0c28e856907261f3c3ea91ab23d60f7c1cf841b0846236c3bf410d87f64e0a067c0cf1682347a067c4cd24d6140c2678435003e0f946eb838109fa006490f8dcb299634e42f48df7086e36240f580e32706033c35c84cb02e237a401a8083021a1d7c3b087350fa6014c8e58d09079236fa5a0c40327051646a658de0819f4e0c06784c9168234e4a748df509560fa420183fb1bae347c6df8569006a020c28e94d9072a2b1c59487d70fa205dc3a891f12372164498e85b329c5033e5a08d3927062ce4a6c83fb1b7d033606680cf0e692d06a748b2b099a532c6f094eb1682106c59c54eba9e64e0c264811f0c361c1c37f86dea9d310049c1d3831bde133425794eaa70737bc266938329d22d02a78c4cd29e153be26784cd29794e0e9c187070dfe53bc37054f58e0e1bfc37154f3a4e637a2564cac9096212f45a054ef899e53baa78cb3309622b1aa77c61b29db11ec6f454eb89722ccaa74c4ad16714e0e6f784cd15fa12b457c4b3b837207040cd4b3181a24e0a595cb3116562cec6f754e7880a1b8a59dc4cf099a12b459d4b2b8956133c5958b3d0b66535450f54e584ca36ba598c4cf1661538e39380ab29c3074ca6fd4d309ad537626784cd095e12e46664cdd899e133466884ad19b9536e01f8d56a9b3113c2228df7298e3782a6bc7290b66076c989d31306e1535639392cb29a74bfc2e7473d8e9a1cf2a68c72906d54c4e98987c6a99f03d421d54cd8af616aaa65c4cf099a5312a64c65324e5531e2f4926aa98b03d421a54c3899e5306969865308f552fe33f847aa97b0e2c90a4d179a2e4a0c68954bb975652e62578ba4a96f1ad40b6833aa96b0d3c1a48b128b2b15a428e8594a967178434c82a8a7db12e4300918b25461982564d3ed159152c62a094a2a8f3020ca3c51bf84ca46fa42bc30910ad1fe63fc87a6a95f09940fb54ad8d5212829eac28527a946fe0bb91bf03ed52ae12894a989f6481aa53c285240d52960b184a8a3d7020c1eec56907b9212e8f5817710961d8c8e3524f8ad6098c92754a385be083aa50c6ab0dbd527e16f82bc82231d94088549d8e061beca4dc61f0dbd4fbe32793eea933020412d823d2446525e01f81f6a333020c2b4919907b952566c8867f1b75524e01b80311c09524612281690669523e07682a903fe07da9e8c2c727a14bd697a8394a91b124493d5401807e50020ffc7a10f0507f60f381fd03fe4afaa45c7d30729522607685e30859515ea2b882ca90f14b4314548580120aa2a41c56b0b31520633f8624906720e441947a985521ea43c0547f8e4a0dc202ac1e7010a0154005547d89e651ee2818620990f0d246434595872a47cc2ca51eb888e175c8f547378ad61cdaa3cc47f07bd51de05784b72371216e18f885aa8eb17a492e54738d92514aa38c50304a951be3ef877ea8db47541c9545586c60d941b3824f28aa0932582cb1305ee2c123bbc7ad0eed51ae07982c0a8d304940a4546785ee31eaa32c52d0db61882a31c0f5001a0482948c44f2521188e2818622a8c30034a2fc019024151761b1836506ce082400c82c109fa082aa2dc585013a0952a2cc57307b94dee9bd87aea8af03440d847398e761ce2a2ac4fb002e0842a29c51f03ee42b48dc545183ee1e24a27c7d507251ffe3ff81f6a89b02342b983dea897020c057544986820d3c64954478f5e1db40a454458f0e20e430454438bd21882a20c0ff0bea0b022c9d1f10b25216e0008003047a1e8c154479f8f3e216aa1ac36306ce50d263acc7505fa2c9aa1fc341187d50f604080aea8770c7c2b5924ea8731d343c2543796d62da41a18b78a86b024c12654338a6a014c1d3446388c64992a18cafd095e2c0a065c0cb050150be26486e2852f0d9c1b08296a85b0d9c1b0829ca85717a493d542986ca0d84189542780c20822a12c35b0d3220a2a11c43108ed17be2f985ee8da31a6436853a58a9e4e941e9538781a24e1a20ac1dd0192105426d5421825e1c8ca0fc1d9283b05243b4881b09b5506e0b686b509494ec638e93b0a8334c841b8541782a6505634c8328a82716a437154118c9a0bcaa07c71d095e135a633c1dd18cd50360ee84daa81718f409982dca81312f40c15407825e18cc22f54058f161e02a01c2a10bf20b42a00c5250729218e1a48862a7ff206c40e8853107e199437a85c6a7fb1ec441153fba31e00a415682eea7f316cc2e650e9812607bc87453f78c6a0c0432f53f583a60554258931ba636135a9f2c30127c94fce180812d0c6a0b72760c17b02fa3b025acd3f117ee12c45ac53f1895e12f45a953038aba4c0a9f7c13d08ed4fb62578acea7d71a5c97853e983b205329f3c6330cc14f9609693de81fb05740cb40f981fa03e40e453e3808604729f0cadb09762ae29efc72326bb07649ae53dd86c605840e453db82c2) (ReplayFast.packedGroup 6 0x51e48eb8394997b532c67444298fce0154a6584291ba215a42b98de31aee32f4674c3cf1a0532fe3b3814c997b532c137821d05360a146b4442980aa10a465e8d010446353a65ec3cf0fcd2d069d18146885302243f380550852356c11183cf1a1910a627381730fce279421e803900aa145c1ca87cf0fe611fc21487d310722d041e78cbd0c0e1b1c1118cfa997b196c26694210aba2cfa5a8c0c927892d063f383cf02e61f9c4f2843d09ce00e402a8517072a1f3c3f992d300aa196c32980cf1a8a351c67882c3043a0c5c16f8d4093cb0f3c4f28d4a9677133c29b85351ac64a0c6da49e580aa274e1118cfc901f018416f880d850a08223f3c0550fce1fae10b8d528fcf133c6b592830d251ee62678d6b2506371a349d29707a510962678d712506373a20ec4cf099a533a206c0f3057d05ce0448173006e35520b9cdf300aa02840b9840f0782379a0b9c17307fa36f20b9c6932996377c2eb81730a2a37540418381099a110c1ca87cf0fae1e2c412840d1aaa109420e8be8884b095c0a0440da996377c1c084cf084a0f5c65e4173899e14dc29a8d6d25063722044c055081a02240b98de7079e341c1118d54884b109439a87b91b92014c6f383cf1a0d1ee626792831ada0eec0288d068d2707946aa441d84ca36aa0b9c41d010605cc349843d1b76352c110949524e51a4ea638db90d26145c01c84bb0f711f7601c87b9815e1de63a887d7072505ce20e8083298e05cc23f8db90a2e00e41ca87d70ea21a4c057817d1b4d1a4e6a882651b4d05ce050840f0a5a107404194c70d2636e428b8039072a1f3c3eb87d323561d4440983df0aca05cc05784c104ae1ae42d54693814206e40e084cd0d2606746d0817d17491a4e26680a1083a06e40e0851700720e543e791ab28f205cc0ce8ba482e710742b684cd0142103c2c4817319a61206393935e88b74bfc2e6441da98e37446ea8db70a2e00e421e83950f9e1fcc20e8dd90a5a1204a448d830bd60b1c314845b02fa3692240cdd5298e374421e8dd91baa02840dc81c1095e12c422d819d1755116e05081b9038216a40ce8da51a9e09945a8441d81421624207408980aa0ff41e083c50766374ca6383810106379c349845b1bd634146e385130ad200b4029853528f202243f587dd074e1074240800a8d27177c68140898fce1d3404445df8446354222dc083099e133423f8cbf13ca33345528cd303ba03242d987271b8e0e0422d8ce91bd6136c2898569102e1fb441485df0fd112060f28d52881b531c05081b90382133469b8d31033234cc23f840d174a10f4696842d878234d2206c40d1a6d056623f84cd02b22fa425d8b5282b311fc0ac8d3b0a2615a4a3c91ab105e46e4211c6c91a5505660ac840d82fa34aa0acc4cd174a12e42d48bac8283146401b81f6819f11fca444089a3e20222066c31f2479022e2f580f3058e0afa044c0830ad251e41ef808904d23542044c08328ed021e16f9184810b1494a4b4057a87a4e641cb40559bd201541e08dbe80ab36bc6ab8525007e01546fa826728a101566ab8525007e0154a638de100ae10f46f7840d1a3e5394a284057810a536c02b40858a4a355a02bc055298e37842678de908f619fc6ce805701c6039c0768d391b120b1c09080432706342202bcde9072a1f3c1db8dcb00aa133ca638de10706133402b8cbf13ca333406683a10e6a0214044808b0859021626684cf199a033c0ec8ceb25c61c9c66940579bd20e543e783b71b960154a638de100ae021c06781d900aa133c23d867f1b3a531c6f08ceb010a11fc20884d5079e205c68481410e91021606781d90fe61f6402a94c71bc20e0c6758dd711b635e40f480cd010a10ac27285d30bc60e9c6c481590bbe01643bc415980aa133c25584af096233445d1861b14ea0afc0798b3a810b0e0c21187b880af37a40678055099e11ec33f8d9d00ae34e40a183cf1a11015e02a94c71bc2133c65e80cf025e37a41db8dcb03b233ac080808500ae014c0a387670e92021e24086931bdd021608080cf099e32f409789d31bd20e543e781d900aa11ec33f94c71bc20e0c675873502b220340a387670e92021c042842d885a375a406d3831b391ee626683a1073e1cd4412807f07b215941f28dd68b2313240cd405580aa36fc1e08de880ab37dc2c894db00a91a4e243815b1bae236c1fa83f71af237d491d8d1e885b236c6bc40aba546199202ad4f31bee01542eb925680ab02ac6fb8521072a1f4c41c87cf0f421f5c0678ceb099e13346f0838b242a36245a085d90eca14841be869301ca183c30681cd02aa52cc15482a7096e12341a4812d101a203c3d687b90ef64fcc02a9364815737dc29083950fa620e43eb8765099e13340558de1071648546c485d9085a37bca658d390d2612f4307442d9bee1f4c41c87d70eca148421686b9099e13341c592151b12532c2658d3902e21a4a216cdf7099e13341c592151b121764303865329d902ae6fb8521072a1f4c41c87cf0fe6175c214842d01ce02aca7594e90c0e53ce32994f2a9d71bfc38682f50d1653caa74c0cf01d704bc0ec871d25be135a055cdf70a420e543e787f30bae10b40738d3901d6038c00480cf085204bca448d890fa620e43eb875119d61bfc38684cd197e37a40ec92730ca61a2c30382f5058612f40a4811f0242)))) (q (q (ReplayFast.packedGroup 6 0x109428a84e509fa13ec0b9854f0a6e203c028856d101a107404a8ba51b860e0c41285730ad235d43038dcc901f35344078d6500c210946a685370f4233d4104851509ca13ec0b982851aea339c3dccdb507921ee2673c03b03ca0df422788250ae6370c04a880d04b60e549ac88208a6f14543e7853700761ee41e48db5089e0e52272d21f1a9a339c26e84e5101f08844074ce9888e1832673d21f1aca01840e2870d0542339c177820e99cf487c6b2926d267e353429b803b0a3209dc6b28cbd101a0a146ba825b010207dc3c191a50f4208ec2738cf4997b359459dc06113cb010403e45379aca153c67344e5a43e33aa26ec4cf197905ce29a8173167614dc1e087b882e714d429b817309ba113c2228ce9084913764f285350a6e1ee426e84250cfe139267ac2d505be360407282a689cb49cc3dc44dd82e600f426e84e519e905ce29a85370f72279426e84e50a9e15b40b994cb0bbe00fc5d28425088633d62aa92d299d7359403094a299d3531c5d24b9b84462e6a673d2970ad932f66c092831abd2e962678d69250637125cdc4cf19fe4a0c67949e58a6e14d4407822102e520ae37f84cf0e1a1a2c23d480f899e364c9418d60901b133c68b4807858646a2402c217044633ca39bc2c301e61966023812082e7133c0b9465581260942303c2710fe1177e33f92728adb0144687856d080a34ea2b6c0511a1e196469081e50caa177c69f856d00aa181c28c83810efe1f5439b8d2d0fcf00fc1c9473780a20ffc68745df8caa177a04ac4cd012a0f9232ac5690ad634c446d8d248bbf177c69080511a1e015432a83ff1a59195632a865987da34c232ac40303ca14643038383007e0e4c3e788250bc6349c8d58d3708fe0f7c0468d250442085c1118d291a46203c677456d899e13342eb85d91a6652f469344e98a6a1d0a211c7d90a2101660ee919480a301441f58058874305f4057405980a201541d0856d0846236c692851307de34b401c80590725108e02a83a10ada014446d8d251a6e13a42b582630a2600e421145dfa98e34ca211c42323a115b61d0808900a2236c02a8d4307d235542b683e71a9515b62b582630102144c1be80390ada356ca658d51087a490491d87cf0fae1f4418e87f30ea247c404580af0b32351425b948880b315ac1318081007201622b6c37d08921cdc8f9924087433564044c05501120e8469d8223042e342c94b8d6e885b028413a43a18742014402a842d09d30f9c696442d806e14641c983bf885a1f5a1d0c3bf00a2236c04483a1006e015428c84e902e215b2274c3bf00a2236c04483a1006e015428c84e90adb50f43a887d70446085c1c983e70ca913a60288089077e236c050827509d2236c1d087070dfe13341f486e31b5615b42588bf68adb13349f844e98ad6236c1d080550a320f9c1f4856d02fa13a46de8599069252622b6c037287a1d3c3c4920489d320dc216c78b24090efe02888db00aa349446d8223042e33d494b8d5c874309a412d8d7a81130fac0284059899a15b2028c05901120e841df80510bbe10b4041856900aa144c40286b90b3220d43ea84e90cb21f9a402c05901120e841df805100aa144c21685df010615a42748659099a132c0b880af0ea21f5c3f3c3fb0726352a274c4cd0f121e143a784e88cb348140284429808610a232accfd252e358a2efc0511a9e481402a85df1a020f3c6e945df8f121f5428983fb10b236da2b6c7d70fa21d44274d1f1015e1664268c1710ebd10b601b803907f6352a028c0511a1601541118d5880a3376402180510853517c8f3405181060e04a658de300aa10a41618d591b16079401b814101da1e0c39a804f00a2479c6854051899e014c0288dcd250635ba214d4cb1bc601540e2870d1b3e10a41638db11ab20bbc6c581e50a3200dc0a080ed0bc6523c3c18735063e1e840278d7b054e0b5c4068d6e88531bfc386868b24e637aa1dfc3a1077e36c41328d58877f09a41df43db85e20af21dfc26b1a910e862008058833315ec12941738a6e14d40accd4125063532074c1df0e560dc48e992c48113016404480591a62015405081b90382133428b80390726100469d80e90d72065c26540e98fa247c428b91b904d634aa044c3fb1a59016602a84cf011205cc698842d1a6a01646979283077e348c10e8cee80b334fc69b8d2d0892145401c83950f9e46ac04180a1037207040cc805907be15c42b684e909ce0f6c30387d9070210440ac80e9074e014c1e78cee81d3112428a8039072a1f3c1d080e90e69056669f8d371a5a112405081b9038206642668ba502b2029c55240e98262112428a8039072a1f4c41c8ce7099e1334699838b242a349c07484d10c6610a2268c45f100e200c3bd84d11055016630384490a2a00e41ca87d310721f3c3ec838119ce133c266847f090634cc1c592151a4e07ac2ec85df0caa1964412856d07ae20b440287e708ba117c02c83a48fcf133c2588b9a8c0f133c29b85351a464a0c69745df8bb210a630386c71a5505ce0b980890852177ca6583c11bda1c1c37f84cd1bba10fc23f83fd0dba53646f545df8782374a214c173011201543f394cb13ca0df428b80390852177c6e88ddb087a175c1ca87cf197a20940f28d4e997b133c29b85351ace4a0c6e145df80aa145ca658ce90bbe32f2674c039087a) (ReplayFast.packedGroup 6 0x6ec23b543b82122d6aa11c1d9025a4faaa0bc1530ede1e929b6d36d0da106160848184a813131c99b473d8e7a02ba9fad4690cc14fc639184daa7db007c00c80d6a7d74b7c26a53d98556476a9dac13d05e54ebe099845ea7472dd40848c58a7332d240848bbca70701ec9f252afa55e135a9bdc30f0d154d9690584d68c0f482c303534d8e4e4b6a997c35d0c7a4ebca0553118e3a12e426b530f85560b42982c41b08bd1f8e3f1814ca5c712f41a78dcea5c304dc21c52db825a4d72969c2ab24c54b160968d28a5530d14988529f894e12840b3925ca50f1c8c8f152418c6611828f1c1d923c548ee39384daa43f04b40a452158e4e134a8f1d37b27e547668d8813ea3af4e8c0a44125824a053235dc6bb105147460b681650871472e39191bf829a04943304ddb827a0bc22c9c031007e396a0d2c5930f09068e0e8834f06d9061e3438dda830b06140d18186829f1c1437e949a8297053c0d2814aa37306a40c05195889e1ffa8c6c309164537de034820e9beb130c36e4def82da0cf26f4c06d240d378e31a8d949bc33e0c68b8fa49bbf18d4096929e9bb719fc2994dd980c2017c1794dd78e4637560ec84da821b0034086402f805e38ca6e8c0f30579373e96291d306d5209e32d91748d471a8c41340b1803e0302056c0f9087502ae05584da800302c400080ac9b9b4a8c26d4dcb82c20ce26e4c12f26b9371e0898009015d102e072840a9b8b005c1284a45945229141a48a549b8713d427882df294636fe00c82c09b6b178ca474c0783b2301a6d7c1d925c536a60e792e09b47098c8ec4d9f8a3a47426a1c6471a851fd621e87f48f4f12b43d34d9d80720e4a6cac71927d9212e28d884a9b2712bc9f54d9183a65022639c34718e5347e29d8d1e91c3074c4704cf583ba33d23ffc5250ffd1ee625887b89b1f145c96d439580720e5266ed4dd19b9362e28e91b89b130984a1d4d8383b64c3a6c0c351269935ee0ee92869af312d49824d7586be478a3f3c5250fcd353e1318d4e9ae300fca494d6f8c8e508a6b4c349282d359e26293d89acb07449974d6386fa4902435c37d10d521360f4884c8fe309b43f8436b8e560daa6afc4cd231935767de8f2b089e3ec26acc51710b1355e292844b0ffd353e0408d4d8ad608ea6a4c5210729350e2858509232200a41d684749a77010c0904d398c9e4ed2698c53b0a7a1c52697c5eb058a189a695c541294d34a631a82da9a4f08fca5b441789ae1fbc20b44a582c61292692c6ad02c610bc26284a49a4715f41f24d1f8aea149c28747118e221c2c267813b08ea019e03381c89a2f11242278f9e9a270b0c0cd4d0f8bde0afa685c1d70291238e0f683870a964822470c4b109ad204647088e30a1d1fd623f80cf098220443fa4d0989763e5a680cb6b1886042457a4cff883612d47c74cf5818e33ae9e492ca99cf163c38d85cc997b03242d98416974b17ac31047ff807e1ffa5cdc09304a5274e3968688904301ec525480f83c247fa406c5b329a91ee60aa86068f4f4aa496084d48f4b074c0c0469383ba503a303c1d30305107639193e688171764153412b8e46076409594068113102c04494c7083a346c6ee83fb0a9e01446f391cb07ce374a20ec3ff0113153c20e856d0816022404a839d0d2514de38381c1067113be16282bc89cb12c4552441d812a139426784cd083a17a421d801125011076272841d02b2102c28b803d012a37740738d531676346c8df8da889cb102c044839d0a9e0f4a20ec40b01120e742a783d3083a531c6dc441d89de05640738d4b0a3200ec272841d25020252277c54f00a234546a580951676274a272d1bf1b4113761e08d4a884b1c8c9fa440b8bbe102c1108225079e33c2205cd4704460f3c67b440981260a1412640958a9e35ac04a80510ada344c6a094cb1ad210242778d71088610fc2128d62881335ac2a780950ada01446898d41299635a428c84e51ae2175c2048d6309ba530a204cd71299635a438386ff099a0fcc204840b1ace35b46b786dd29c513be2ef82211ac1025604a8d7109cb35ac939867f1ac208846a0409582b213bc6b184dd0a2e0e543e9883909ca35a46b585d7012913be1e08d6a89cb35ac27283c11ac5139626781591ad6145c26e94c724d635c42e994c089bb00fc6a04425881235b220ec041008a34520b9c1e51042488c426415982e60564267842509ba36eca5f841c89bb531c26784451bba52fc26e442582e6531c2128445079e3772212c159079e36ea0b9c4250a3207940ac808906fe05cc26784cd09ca358c6e084471b720e2c90a843524d635fc071801f003213f42e9850307ca36dc1118cfd24da0b5490382a70f4a13bc14285731ae51396212803b0a32056408084cf099a113c9478d710716485421a926b1b1e038c00c84fd0ba6139415382d5041d1396a2787a6884b05642128d4b089e356a212c425298e354226ecd95044a340a212c159088a352a20eccfd044a36420acc3fb07820564a638de7089a37b20accde708823772044c089099e0562044c08917350256a64860c81130eec6d183bb1a9a022465e880c81130eec04a84e509fa153c28c8089083a00ec8df94c7174a11143dc441d899e133407180e708762e9204ac4e509fe109420e83bb0129107626784cd0bae17645d2921509b902566a681e51aca)) (q (ReplayFast.packedGroup 6 0x1f12765ceeb04d609841338eca9dd73f04767825d1dd53f061348fc0a0b353e48e14fc781320cb407d816e8a7714ec2e04ef7a24a416410b8ffc9ddf2e3c2588ca69dbf0184aba4ed5aae23bbc7e3825f1daa110c76f4eef84ca096477784431ded562e77181771e853c3e2238f0eaae355c4ac555a3a2d211147d2557184b209947764f359e6a55c479f4f358886113c79a55a1a0aa3fe410b9114ab1f455410b90689e873ccc7a182171f053b8e7718ed1042e3c52831d063201e085c8a75343a686563a94ecdf9253a05f41119584a53b559c94e958902ee3cec10a8f4c88b71c9c22d92149c9f393cac1d5830446085483a559f8a8a082aaced0591d0a08547fe559ba08e39b410a8fe4a5cf15cc973884ca6031c9c98085ccab330aac9525597a7de11eaacac3c10099478e39381fb23c5414625586e29ca7394c7fa95951c81394e82895950426394a828ce79042a4142acac21f04323eeaac9cea71c9a085c71d54f383a60424a794fc184c609ac7e0559190ba397a9a1d3431f92098c76b558fa14a3c8412d9026a0ef563c83b9031042a3ac2ac7d58f1c82085c729558f844655ea9f5c1d927d54c9e838821520494c36986932690ab215471e558d8f1607da986d30d2a8d51660469458969b0c7c5a6558b9f86097c76845c98e4e4c042e44fd19e0e3ff412d908c9bff09646ff4fc79fa23f0c2218fc69d47112421e8ea29c9f393c71e82171d5921567218e331bf6384c42a8e2cab133b6c10a8ee6a0a7087c10a9052ab0f08647de52bfab0e37ec12f8e2a80b7016c95f55879bfa096cab54dfd9bfa085c70755859db608747645583a05608747db558184020c62abfc521206555f680d821d1f6555ee7dd821d20613d8e7b08f6d08863d8a93ec0e7088a49f29acc0851f734d643f34fad85a655041664e7785a60b7c1684e518a3245e2714cfad1c8e38fc714821b1c5d391e723822104263942723ce471ced3eb67d682250432087c7dc4fada09e3eb410e8ff2a09f088c10a904eaaf3147428b9030aaef146428f852522a555d62a29206aae7151414692069c8f085c72350fd8066495a70fce1f089e111487e4e1fa1ce111c86f4e1baae6386c70f84431c4d55ceab9844f088a3a8aab9ce9b088e3a42ab8c445204155be3e791ab07bd55b68088fb1043a38caab5ce61042e3912ab4c5d70c1d559eab38e891c62085c7245567aace400410e8faeaacf0854111905aaacb402c79984472029558e08e82d0aac339cc7f782152095537e39394deaabf412c880821d1ce5557630d89d2a07b40f410e82231f5140f67e6821520794d0e12e9342a133404c84c8259222d556e12c9126aab300f42279256aa3317d4a8c55578076386aaaac51d242d554e30f8532aaa31c1437e86e2aa9f1c9ca69460783a6181aaa6c7ef270d552e78582692001424e786909304b6400a479c0f908691ebe3d788f2aa933e3c2218f808f4b055425887a4aa231ca41b847afaa220c1c3d755478e521732aa2d2152a874bfc2e5537da6fa473aaa0c0f3023934260848d08a68307349a0553f83be1cac26d91d3263d54f630d868aa9d74a94a759262aa7718cc22e5539870e0e141e9551f847e4f6a90dc69702aa12dc2464c9985820b420a7c5bf029e185ca8f414f8e0a1bf436f814f0c2e49424e7d3bd2436316a479c9cf11e52e2664c8343069e2e2264ccbb306823262a9bc5430b8154d625592529b9b1c8c6e6841caa6728c454e55318c0212e49d853e7a4264fba092c12f024a4f9aa97c7050dfa54b626494128ba312fc2e852258e324892518ca3114660d24543552b8c2e0b42a94c3ad08ed549e20d8f8c94630d0c1a78a30aa4b12bc5c8552383be136aa90c5a92455547e2ba951d8b4a143aa8dc8490d9502ae39186330155546607f8438a9f70aaca7d833894ff18cc53f55178ad6367aa8ac1b505e1544e08b81968c0f054c30355118f5e0bec46749cf939e0be44cd536d897a4db2a87c245013d472e0ec91caaa1b00fc01d8f7e991b0d04646550b83be074c0ec8ac2aa1315fc12a550589e25412644ccb917260d246445507972e12c465a5469a92e51a24b7c96f10de0c1c465550589e61702a81c091011e0722024c049018154062bf8250a9ff4bfc90a54fd8556498ca7dc1bb05dd53e609e949505e54fd618093f4a9ef04b4637436d860e0db2a79c4bb27d54d9625881552381364625e93651b214fd638c81cd021218049fa52b185ea0bb26e5d2df0352213a4c5c2b31b95213e08492b08f5f235c180898a8edb34a43d787ab103e1db4427918b02921134330540b83f6502a8dcc4fd0a0617021b6c10903ae0d3c25f836d0f8a1f243b4877323714fd6096863527e92ede5a48341176d53b617782ed0272481aa75c16904a153a640d84d6a9cb0edc23b54e3825a4b7a96ed2dd09ad53760ec8d94a9b715d42d554d982c2533e1558338a99307b40f882ec8cc74a8c33151b9a3720522a61c7050dfa1b7aa60c53b0ac552fe1598338a9672d541a78bfaa94f1c643008660a93712ec08484d525ba051aa4cc0470239525e1c5838708dd52560f8838b0bea143aa49c8bd117e143aa47c2af05dd4b7e0ec810925be4a82a3bd39915a151a68c884748ccf17a431346638cce1bac331545f8986129aa28c1fb1e8d181e30384d4a5c311d4970846ea89f) (q (ReplayFast.packedGroup 6 0x2b6c46e84d90e4e0a549b38ae691bb2ca459b87310cbe2b1c25e941316710f861f087b184ae0a6a1f0ca1d0cbe2b1c1f08d8116710f865948b370e62197c563836111ba237c9b584ab09622ccc26686a90f621b7430c861324a21c5432195e907c24a7a3d8c65f158e287405385890f614dae50e865f158e2ca459b8731263a0d1457c8b150c361aac6e2c6e108021b7a594ca1d166a15746e2880d1651371659a8a1d1b8a2b6c32f8ac71b022ce439780a7095612c459987b10d524daaa5fc219043a19926e2cb35052a3712a09c4ab09622ccc35494129b8b28742ae962115cd366635794be9a531aac9154c73ab6e4aca580c4f109fa18a2422c20b041213ec6e2465f8cbe2cdcaf38af8907b1cc440747b18e822ca232fd631167207846398adb0cbe2c541a38a1d166a163c98384af09562ccc0b1819d165202843a0465f98e62b6cb188b390e32078459a865f15ce2c0450e465f98e62b6cb188b3915f2197c4078b350b1e1be4a6c8b0b22fa0a849ed81e11b320a1c9ee82ff0aba049c2e58d290f62211235ed5432595197e57c8c7315b62cd42ae96311672163c1858b0b0c6a0bd438c8a1d0b9620f4421883f10a6207c32f9631167218d41ae871925961af459485b30ded31ce50e81dd03c22cd4b188b390e320a54573855d0b6a4d9ca6a940f017e12ac6288b32960316d42c780c703ba31cc9448b0109ae2c540509534ac2f1cc4b0b5631ac622be2b1ac1632812131c8f683f9033958ce39792e5053558c60f0837905ea1cbc18595e716162cdc1ae8635143a2cd42ae8b290e4216cc40685cf095620f441d88531052197c34a962f8bf21b82b16c4c90dc958ae264819eac530c148e7562783f6031c2da886726aa037ab12c30b1bb5588e18786450d2158862da961f8e4e534caed561d8e4e2c04aed4f63892610ca70fce1f1ec5571e27d8503057e53b2abfd51927dd50e6161831aa3b3106ca0342a781da0a9a77ad1d903913b7676e82591de94636a8c942b059945e628e85170a4245e2862c5172afd02a601b81f7287202a27aec305231937ce5a18303196d37c627d84f30ac5379e27f84f70ac536f628084f90ac536ae0f795c69b37470c8c44d6d9a7237a46ed4d558c8a0bba69bcc63032d347601a8177015d341e1b1836505860ae20accf9b229611148af4095812a355202dc1e700b502560ac8d1d1a0e0f4404a4d1d9a3a37cc2918159012a0f0c6de88590fae1e2c0424d1d82b2025410a821f1ada366c2a091fa82b336ac13282671a3a10146f8409580aa088c10b8d07012a34dc0ac87ff1bce0f246de4d37a52e34da7add0c51eba110c7ad50c5889e111486251d383c2066a405c4bd03a64ec2400d5db23a65442375c64308dd1ba637586e90836117c246880b1001586e18891feac170d9c2df8714a637074c98d416b82d6582a2bcc6ad0af2129a3bac7750d9d58662988620ac2f0c3c40756158bce17a4252561182da1ac421b9610ac2705b4b08c6b50671583e27c850b0c41583629486208af30e242968578ac17059c01453498086467a358c16d26911ab635686b10a1d5826009802502391f6e00787daac0f0a146f445798af2143ab02c0190239580e13b829aac0303d401442a78bc60a9aad8c4c92b6157fe2b483de822b034408a52e783d24b9aafec3650c8a1c5242bc1d500f6215aafdc5ef057557e64c389750c0221ba2f6c5f10bda1c52afbc6470e2a17c423b55f5887e402a80fc443203d57ce2a0820eabe3179c2f28714abdf073c1a880a703051b2e34b84b30d9557b608b811901a54bbe97784d2a5f7034497d4d998dfe06e48ff4d979b32365c0e4537d8e564df2af5c72926fb077c9be55e98c8218fc28755e38606578aa8ec59f2a39579e3988311101d50660ed9418a20b43dc882844321c157960ed807b2833506406f55e380f657869f49309239d577e09786330e4a0dc43e287691006214c6859407088e1982920c12f248135d62af8d74abbb1aa4352870308f2274c30c92e107564822aedc727281935d62b092088f33157439080c723ca1e646ba55d98e42503440d881d10a620fc32e95d78dea173aaeac307239d574e30989d2aba307ec16e55cf8c8611d2ae6c1190176067aae5c5470e2945a621e844922d15726ad192b51bc1571e0f68292ab8b06740af83e4a6df4dbc17955c388963e7208ac5bb270e0454140479f86be16ec3cf8280ab83506406e55bfa29e11048a0547b8a5a51ec2d555bd8bd210caaddcc43177a0cfc61b55a3ab464552986c5b3261956e62f582c0ab6f13c427d85aaab6b40c4ad9cfcd04c24002ad8c5a90dc956be2bb85aaab5b186c37255ab86d20a7208ac7bf0f39043e044805480070454001810eab53149c27d8577243a158aa70c72729c132165c68c850692328aad3c34317615696393871d197155e625d84ad172149be28e8d9c909700d442551b3895a46ca122c24524dd55562929578aa731624aaa548f8c92523a962c30125894d3e2dd934e93171abc4c554098d5250226edc64f1bb537a62a58de89adf04dc6b74d678d62359a3d4c1eb0f5104a60968128a5cb1324972524daa724932aa7d54f247547be8f79100a9f353e4110821b1f6953e6812821320e1424e1818305166d3ede10d82211f6d41368269107042e3fc27e0cecb212508ae1158eeb8f1a) (ReplayFast.packedGroup 6 0x1c842d9874129a6134a3a0c4bb095a220c9d688a68a1b1a4c28687409d431c8c3938a049c1341dc72786c92acd14362868537052a007427f83870716203c3988de71c12083c9f78385070e49e423d83d29c1305c4b42850909ee18846f393ad24f238226efc161058114de0f083788a1b0a541ba85371d420c3c2868dde9d431424013801d09ee13fc00a8ddf041e0c2c09086272cfe067a6efc1e1004614146ef819f033606f40b0825305261c14202942e9bbf008c2828509251e18ac9e98253004e005409082c90dca1b84202870522fe0a4a29bc1712d0a0a549d681e106ce142401380151d424a3c6ef8161033618ac29b937f0242579c1648de71c1313dc28285ab275238242568a00a7534efc9d495c98b1e41da9d4c9fd095e393a6efc1e10a12009c00a82c12752066c6ef95e70241377e0b896851bce13dc28285ab275a49e46ef93bf20ee163c4d683472acd4efe49b84b31c9d377e50489b313c2280450588f7133a16cc390835b02b6032435081d51bbd4ea627b85050b5614241c283892752579c31082d10312103a9d4c4f702e25a142848027002a18a409083850716497c7a38215042e386c1e895c8a51f078428480270046141400a830b02425a440cd81bd02c2094c15f936e9d4305c4b428375275a07841b38509004e007427b8505070a13fc00a838b051a083c173830f0616048431095f903364a3c0b086b70e291d063498023002a1d0414a80c09c130e141c5927911ee01ec7574e078ede20649de4931920a4fbc48b47418e825a0427b8505052a16aa3a0d6810b1216a4a568ea1039e1d044988935127624dc2d996369263029cb4c4741a4f252b41c4838b0e8227f449d88ef014e01ec7068e0908fe381a3a0d279039e1cbc011850512620c2c8ff81b325a6094cb4b80a70e8237fe7018dff1bf524c693c81cf295a4ea40538935126e22fc49880c902aa01ec1ae812d05fa37e408093bea7534ea43a0c07b0e8223629d4d279004e00549d44ea1ad0252b439785890716244448f891b019216ccb4f890506ba49e445d81d5025a01ec06f87530fda1d2499a8487090a3a82b4fd69f23fe072c240569f870e0e2c9f78917061e22ec491969d8e425a6e2ae8856ad3326043a08972ad2f24d4a4b893aa95b0e241c594aca92f16cc24053a9823a37e24e8c0c90b664ea24e3c4bd097224524e0c4790c86525a4ddc81d0eb2319a46bc2ab0599227e1358c668d2726ec4e3889f1382274446b8692ad2b0d2436849c1913e235c4e049c38aba20324e0c9c713760324b4989c303ba037c3ac881d259612b44e0569387120e2c35484c30941243e26293ac8d2703240ee80df0eb220749658693277a12ac4e193ad121d5a460dd81b50335235e44f807b11ad5a3e0db8292ad1b01ec447568ba2c611147cf50a7a2ba451c221916e8dcf1b9c896908f04ba3ffa373d0a70dce40b2b44c385071645748a384451f2d429e12c8267214d5a1e05f840ea75b058c9d65685922a1df63be88a303ba5a042c489ef0e4e4d7cb41c5b313a95a061c28389081d5076633935516611df6a0e88a32d0627043be967b11bd1df60a881db02c226941ad968101421df2b41d41d2d0202840b089a506b60544b41877d03aa0f82b41d67b07c15a0606489d4acff1014372567da4c61aac16386e0acef1cbc0f09676a83b25d446f81d92cf659f44e095e723a627c408083090e465072b3ec8df2cf6578c451567b870e0e2c096812f2ce559e619d83350df259de689880eaceb0aac6aa5673931e4fbc4f156718242066ab37c121033d55ce187864506ca0bbc17681c5027255cc38a566d82ba045c0cd566b8be210ca9fec1d9244a4ff49625669869e50daa1fd43f286d599e5d98309159d59961a19530acc70c349ec449d8e2a1274b0050fb9ed2439422290faacc31874347550f85560c6a0b4c1692a1d597e25e81d325e1026e04d83e48aef15d42bb8714acbb04b418093e8acb70eac82cc64f20b1596629685e90c51595e2d385a10a1d59569d18afeaca72e9c65492e319b15946164831aac9f1cb43484b2996523cdaad3c61d0a65322664495a7170e0d3c64b55a78682569a311c4f30c45593607f91c2ac97403480e84451e6d592609b963eac8f17a421c55778e161bf43485555aaee555480985132021591630986190a1d590e812865b2051209e4139170ac471cc4b1154a18c86193c18b51758e5e52827cdcf9b089e45d22a3c5470c860ec2b20c0f51a7558fe3218472ac7b00f41c94431870e0eac09b84730862143ab1dc2771bd12c7e1f08b1ea90b0c7ca42823c8fc704bc3f19240ac7308fc149563789624c029f8c4eb0ac64402138c57b04e22e6a9dac1dd27e1109e32793b48707014c1c187d90e6a109ca194d9b9b364a0ab18c6c50c1158062f68438a6434c8406d4777825a1ddc962418382a60d240c153e7a7ce476aa17c72f285d575e27985030c5154d605f819c8743020c1d04d899b1246943c19204a95f043caf85389899e4e22a09c5ef05814dae14592068fe3148ca5743958a4a0e520d3c0432c01038614294a90fe1036e06d81a701c14bf6aeb8664966f0d74096877a9653408c22690288ff706ec19c445789ae115c3fd881891bb032497e8cbc8cbf192417882f3055e0c6a247c4d72582123a1f0cb35143a197c56381cf07c2))))) (q (q (q (ReplayFast.packedGroup 6 0x1fa2b3cc1e102c259e23d7c6930f5e03a2b40c5370d2559fe39188e0929b0d6c1af894cacd3050c06d496f85ea14dc4b7561d839a075444148f9870e0e2c31988f8ac370774b0e4d0b825e342aafcc50909ee141427f8387071618cc31a881127de233aac4c30910dd4bae0ee92eaaadf0aac16541a3860e068a431c3890716218a95cc349257126361c3838b131a4fbc4eb48a5870e0e2c452551b82ae4bca20ec723070e0e2c330841d11f318d447c4955870e0e2c4a493ef12a954560d9833a92630e1c1c586330c6a24c2a69c335066e06cc37c91fea8af16eca2b54adabaa1a4aa49c0bf033d27d64fa93ef132951e6a8d8818a87f1aac37040ed8bc603b22e4c5b30b91501606488a2a793075403d9626a77f16d44ed53a98c8a1a32844cff72112096c781418183a205540c047b58f6a35a297ac1c10e293e2e1348ffc819f00fc29280ce938f0e141c589c72d121104225913c938f0e141c4838b1efe3e2c7c68f9708fe10f44e340cfa5ea033a3d1c64505d90aa622d895281db03b418f82a90f4648f2993c161066926ee4dd95daa5ef079428f8569280a07da960c74b235651e24e3c9e9295a4eb44e389f2a4b744f42208f7ea37f59a4a1f4f9da4f2221a3fdc2ab05da0bac38187fa9dab1c9c05391a09c0f4c9c111821d1f69379e83082152019377e25780ea99d7147442c4b778b6627724d6c7030df21a32443c387070a0f4c44388af135a116c349895f1bce4b1c39888ef00f639340fd8999061e19144e1d51523fd26b6443872b2a46208c3e591cf060623ba49ac1d706065442443c727110e576c26d81d910fd221e1c3838507a6153c4d688870e4e0e1c1c283d30a9e207441f85cf0b6616d441187cb1142253c0ee845b052a496ca8848879276221c49a87272bb616cca6949ad84ae0a7c14d836908b5266e04685732add25ce1c2838b125f4b0c8a68f9d088a4582488c7030dbd23e64ce93ef13f1225e1ae835f1291223e0ee80dc8eab07749e484d68a1b12f40e9871d1af24b0426b445b8d26143422d8755111e225c47c89811222210c14a898112e616cc4978ce70992261a488c4ab138523e622d84ab123e4b2c40e875911f222ea44bc2d5112e116c255899b135a2444492891f0e362dda4d6c45b05aa007427f95e7052a49e41078ceb1bce13dc28285ab03aa12ac83b89ad0b1e4ea2675cde7003a0b5427f820f09ee14142d5812d03aa2824502807b05fa41dcab386350e321b148df499b912e22ecaf388ef11ee142400e84f70a0a13fc14a85ab292649e41078de72b91250e6ef8196912f132445d845b03aa1cbc25584c91222247c44b961b00f6248c4a0c721128123e648888bf819248e2447c7550d26143422d84ab111e23e44a1872f117e0c2c44b91fe92870e1c1c5894327de0c2c4cd891f13ee579c407807b025e281438b830926b9266e4cd8ceb1222275caf3969b13b933ae4cd8b778192075403d80df0eb2207426b499b8e2e1c6c4078924912f07540f08911112e247a4a1c1d5120a26344ce95e713361c6403d8999128303242d9855d25ed23e6349850d0eaa223c4a188cf0d261d54286845b095625044888925123e16cc5bb829511f12dde67388431387207c96549418d260c2c286845b095613dc01185052bce203c14a86fb0df216aca7d825316ee33ac49a8941138624ea675c50909ee0e141c58fc10c423b5458f4b778a1213dc0ca862105a5223e44788ca93a30b9c10749ad93c2270c5054943899222ea45fc4c91209223e22d8387071624044b9896b27de25dc447961710dd223e03d812f019207541848b768eab1a4c286888f052a116c3aa8943126a03240e793bd103a1d6406f807b117d218e47386b111a11d5622d80a7039e12ac1c4838b10c6276c50480c901ba1d543b795ef030605544d686b113f9218e22d80a7039e12ac675886313c226cc0648153068a1dc2431c0a7039e1c6c2c7886313a22682675c38b07121ac422d80a7039e12ac703835113c203246754e0788b6029c255931d13fa282470387b8911f1a4c286845b0956223c9df81cf2752073c05395f913b6319c3ac881d09ae3a841888980ab0b56141119588abf3029cafc807b11b2319c8c992caabf3029c02c53bf82e2008c00a80c10e5e116c25591ff036649e40e793a9014e4efc1a295f92596016440e875918ce01ec46c55f991de26044d6807b25a6380417e8998a77f029c98e8e0300f623ba9d4c50909ee141427f89351276524c44bc0c927364b2a447c2950d25116e457845b1106074c45084ab0b661c9c26b8819103a1dbc41f93a911661cc414a88872bf2225c9df8351116e223c355861b0dbe58de2c485cca77f0e2c1c486b1114e05540e984ab277d57e60e984ab02a60d149dfc1811146042443f46d18b1e1b42452c89327de22929d4c4ab08b6220c45085b30aba5382947c1b323fd116e45084ab07120e2c22d889306ba4ea445987230c6a22bc2d98741102e20a434a94a5114e1a5c26488b68e83375c43f445b83c22284447830b06f222dc45782950b66116c2c788868a1b1a4c28688a100460e1400a8389115e16cc3a0928f11260c3c43f81d9052a120444385890b1e22dc207853701814a3e45787410e4e21fc09682fd251e4ea6af3888ea51f21fc44192df11451d0645988af0aba22bc45088a31166) (ReplayFast.packedGroup 6 0x9c27b850509fe00541c3838b03d106be40d88530822142401384f70a0a13fc00a8387071606bc39181e9902257e408e93ef119e07a417f866083d3237c2fc88cb05a60c64467801d070a13fc1c5836908b6083ca2888c2835f104439181e90346016cb49881b10061044319845f10f227a40d781ad08ba205c3f688530d720dec4fe89d90b664cd41cf88290ae20a0c2ae865c850717f430186a283d307a41418459004e0e1400a838b08f604749614283902e202440d8803082218cc22f81a9091a1a6c245857108ba20743ac805b0d720dec1c2838b10ea228c141913f227a0f3420089ef2282275488791430a6a227c2ab428380b61ae429091eb071d07a646f84110c66206c42987231006117432e8535102e202422f81a9091a1a6c379848b0ae206b441187cb241e1ff41bd845508a200f428b83930f9e20940f381e90506213c438415788021b8202dc8a708220d6420e84b90f4e206c42981a300b615444c4405b88220d6420e84b90f4e206c429855107160e243588359083a12e44ca805b08b60da443480e880b7142427b862106ba1044391841d06b212e43d3881910921b2c34b88170fda206c3fe881f1046181400e837b09fe0e1c1c58897042225242dd80d1270e4d3c41683d907ae18b4319862f0c62264423b88cf024e07643bd848702ae114422a906d0a3a00f402d441d86ba10441ac838b0712068c4d986b1140212b43d3881b10a6107428484f70c420e1c17f899d27de27e420d847b22c10d7620883590c020e2c1c481a313661ac450084ad0f4e205c3f6881b1006208c47c87230c0a0e1c45b8a0903ba03242d9933506ba26749f789f9083621da1aec35d1052122459b88f68c0b0d640d1841107120e2c4f089a10d6212e43d389d91036205c4018853101215444c686330836117c0d492f28aa318d417f94a686b3275420889f307160e240d189a50d6227a425787a70e32205c34b8657055220a42d989ee85530d641af82a8890318d42a842fb8c6a0bec330436f870e0e2c4d393ef13110dae38186e083470dac0d1841106de2454473845b11fa247c9e7888286d70dac0d1968508220dbc38c86990a1213dc2408621063a009c01185050c0212e447388a708b60b0412a90cb21520c7c9774551860253721b5c4ab08220dbc38c869906b6229c2a8865706d6263a2a8c4ab098a2294453841106de1c641ad83870716239c22d85510c5a18d430284771292056c09395f903b2135c40b87491332031c3a045518956243c38c86990aa1243e473845b121e4efc4a748e78d32077cb32436b93aa239c3e4882d0b76254c22d834306d5239e40f84d2914f0e1c1c593ef114b11ec7ce4877a80e23da1b7c481034624941b7841111f227cc1ad8723114a28042568876914b10443918481034624941b788f906b64eb4255887793c2134c40b882310521f2c2dd8967109f58a422d436b85f60daa3d3c72309a50dbe1c4838b0d2a1a84a528a008347068c24087a708b6259c20881d30e4627cc25d84d7102e208c3e5836f241e213c1918b3113c1213e0d18481082227cc0a9884f11ed1e9e20884810346074c39189f30976135c41187cb06820c141b5436f83a61c8c47c835b10521e9c4b3845b06820dba3d3c5bb13c1068e3d388df0f4e195c20887190d32054c1ad81cd2cf6068c4a9945713a9068eb3d81cd0822116c4ea81a30f9250140d847a7869210440b8850909ee12043108027070a00541c58601023a4482240d69309011a7e1c283890b525a1a34ec7032c5e198232bc411070e0e2c43b448188220e1c1c58ea1090227bc4fe91b3095a27dc9f789990cae134c40d88530d3a116c4af85bb13b51a7631a82fb1b9e198419f83410bf224ecad8891e8caf0e1c1c591b313ee4fbc4cc86350d4212b42a8c35b0f4d120675084110cae27a44ec860506b60e1c1c585b3114a483c41486950d3a1a7c240891b03a6054c9508823257a116c4ab80d111ce36bc59b89f4890316cc43c86b9114e548c41187cb103a20fc0ef837b06de12042e7833f0aa2155e2ab8742914f132422d869312ae54840689323126d229640b95db114d228620d93ae8caf3a8432b874090ef18cc31a96728f4f20a440b84d28e831a841ad8411114646cc45286350f4e20a440b87408f4f16cc450465782b61a841ad841103ba576c40b86570c661e9c43b4657abb6205c20883870716195c4f193ef131e18d443bd6831051195eaed88171012077435c84ad091e123420f892310ee195c31a88290b66275a32bd5db103a20fc40b81dd06f6258c41485cd29aa18c42b485570cae1d0c400961b08b62552491d5db1046205c0ee83870716248c4b188290c5a11dc093877b019226324b1c5b31319248eaed881703ba18d441485b30b6a253c22d82fb1001243e2d985bb12bd22ce17d91ce8c0b0e1c1c586330c6a27d2208ca051d42181420889630fd222ca43dc637286510464f88a0516ee10444ff8605103a1d6441187cb08b6277445981df095a544406494d5044a037a3f4c1dd26cd18164f8841113fe12b475084d2882310444878922882327c4b498a0b09720e2c1c486b113621a6423e8a0516ee3a8443d837b070a0e1c0e992a10692054c40b881927624db46c887b30fda1dbc30285ff0b16316c95c8f9d0102111c22783cd228244e489a89dd0822)) (q (ReplayFast.packedGroup 6 0x4c0fa89450622258438c93f700fa153cab341f5918218bc00d8013111201f403d8e6c83e7230434989470c5e14244a5887305fa195c0f98311128907ce31785710c5e006c0f681ef002607cc81b821500fa39620f9c1f303ea21cc284894b0c5e1a4c4a3823504661a6c10b869d054a0a8c0fe469d83e213e4280856321651a6e460862f003607b4009888900fa01ec724465783e207b40f78fe5215641fc32b90468d2723040f68693061e0c2c31785570a16006c009888900fa01ecab393471d191a4e0f881ed05da0bac37d82a88caf08d411982a5054607d40f981fc8c5f18bc4a2465592ca078439792e48c5f18bc460831112c214244a581f1003607bc009888900fa256c6de807b0aba18c6730831f1cd118be284894b03e2251416682cb0c0a25941a488fb2bce583a302c5372c11155e0f885f90aae0b344a2455785ea155c2fc81f1128a0b44188830b0202251c460812d12c214244a5801b09f214040f78013111201f403d85bb0ece1eac96293f3063e38ac10b85631cc116ee0ea807b0289155e2ab801b09f207b4280801300fa158cab3457192c2256c6de855d2001155e2fc894503e20c4416645518e361b42284c1f103de4c9c47d8945066a06cc19b86f923fe23040f681bb0e060bcc4a3850512ca0c444b093f512a1016e0b6805a8a0b07c40f792a489ff16f4149401d8aba007227bc30b101d122e38186fb251e0ce2244d2c905a1121e31a812d0ed21eb44298149258a198422ec1012805116e19c83350b06195200ec1df0b660072208c28505310e7e57f858f16050e2e33586770e290e1e225844521f10e1638586fd0d110dee320854c86b318ac19c433d8066367a099c3491891016e0f881ef0d6a0cf2013cc5d069e2dba00ec729262500561cf8369002a2c7cb3d88a300f6104200ac36908b6016c09980151196230caf388bb279a21fa00ac05b003a009c1c2801507160d6418895e7023a387c7ce805b0cf60da422d927906f50d66099872700b61cc41ac8f9d003a25dc09792df12020784b46838723fd10767f7910304ba4202208c133003a07540a68769103648ea1edc3cd1c510e1e02d867f24f20e1a1cfc3db0d25068e11f9326826722bc0d18359073e00744fb88ef0c7a04ccaf193e908b61d9c4af87ab2ba1068e0d1899887b700749be439f91de01ec4574389a63213521c3c027070a00541c581211c3625d20d1c05b03460c344c041a3870e0e2c9f7801d034623bc4fb812f13de1cac07492df095612b448f93ad13f90dee9638e288347016c0d1869286df18f4450435d8e4e0a0a00ec01d10fe23bcaed81dd0e4e207441f88d9050616cc9d0401da4f200721acc9c100b5007600e888685af1cb4a9e401d85ea007416b83030d250b5e02d836903471cc422d81a2855306d48ff401d85ea016c181845b0d2620f400e894d00b611e4b0e82fd13122644449898f12922414097807b018e054c0848b40850703249e141e9a6aa219a0d7c7050dc10076181801c834747fc0da92c70045007617a845b0d26016c398880f003a47fc0da82fd258e263c011c64505e1007617a802300b61a4c398845b07160e243588027003a0e1427f8015023a068c8ff81e9099606d44e381af02123e3c7c0844322ca19ecb4596750422086c7a541af804e005408e802307160e2435886930996271c02d873123fe072c22d892511fa246c441931108f2206c40b89171006483c20d812f08be1bd431e8867120a07e43fd41a385ea008c1c583890d620e1c0d193ef130e24044bc850d12ed068e28482f5004613dc3148027002a047422d801d070a13fc1c582bd04223d1c4b582d712023d6c0848f588047016c349873108b6142401380230a0a1aac8ff81b3036a0cec19c825104de3e7496386df0cd6186c1ed405b85060e2c1c481a30d620aa40d781d908221c8c0138385002a0e1c02d811d122a24c40f4918b10361da43d688530cca1984961847b27de24149f9821d2cb9016e154805b06b21324b4243598346016c9e982a10d560e2c1c486b1035e0764208835906de53641ae89950f9212b440f918a86df142401384f7002a0e1c1c5862702420af4acb897286bb068c0b0805b27a606bc20884c92cee52b21acc1d90e4618d4096876c83470aa40d781d908221c8c02d81a3070e0e2c4d2890906b25a4c26489a9095a462c40d876910a60d740a48101138e11ec22c969106de11dc31a86fb0d390d760d7805b08220bd418396808553104439181af00b6068c15489a525425a4c40d89a910060d6496f830123b20dba1acc1af034604b4097836e8553016c355838b07121ac42088723035e0e1c154830706ba4b7c0938f9d08f611dc37d835886bb10440d7830713d212c407442a980b61aac1c583890d62104439181af08b61a4c397828306b20aa44f4967b12a64d9406889d486b3104439181af00b60e1c1c592a11036214c96f8bc5024e01c4443847b08ee18b433085f91b890a0e0d78309082106be0d188d100b606bc264869f0046141453a825108b60da435582830f5e03a4a6c896e8507016c0d784c90efa068c2568862835f016cb4981af03d227a4258891483d312b425d891a835f016cb498411035e07a4391918b2542077444141e9882227a4b3f8914835f237c0f481af0346106c43141e99036214c20887230a12) (q (ReplayFast.packedGroup 6 0x526a094c1eb025107d60e685d083e71c8c6e541b1843e413a06ec1cd2449016e0ae951280270094009827700b6216c0f096328037375c18084871035004e06e88110036004c0d884f903e207bc02d92a5004a0d7c4d588ab06420c7c063897d0cae280c3bb88ea81bb006c0f981ef004a16d406e8275014207d467a888129c215744468657116107d60f9801b00b612ac34d952081bb21840f9401b803606c448681f103de016c95281f3138a00942d4827501421a7c3518cf4803707cc0f7805b03ea07c40f7805b254a06c400981f3004a028400d8341135625b42da869f04e610b467a88b3095656b44d7401b836207c40f7805b254a23fc012891d0b6a07cc05080130d3e09cc2168cf5116612acad68920802708dc0098997138a25f418586048027216c3938811004a004c06e88908027006c0f680130efa01f46de82791c520c2c44642798e4e03740124237836213e40f881ef00b64a94012835f03da20443958237120e240c48e83230b6a48ec40b882310521f2c31692b1239d08de0f881ef00b64a940d8872b102200941a089ab0b6a08dc2c4935e846f07c40f7805b254a06c41a081f304ea08dc25d89a2846f028401289ab06d233d434f41b183e61d040d8885b00b6240c40880251122265c393936709ae238425589930d5254820d8c81103e207bc02d92a5004a07b40d888951356589c0fd91ad04463eba0d8c81109f200941af81f103da1f1c8208325046e16d413c82d9263e1f240d8812d11d50b6600d8013138a25f432b8630846f07c40f687c7208213e41938325004a08dc408835f106e0a043b6879d0f3606c416c86f6906f07cc02d85a903da009427c80d11f5e07cc12b805b0d7207bc13a905d0a3e1664417883723561e2ca2c808520ae0fcc82a48618b52016a408c1dd03a622023b6c72b0e461c9c4e2881114051d063a0885a8d371aa434d47418036004c3be863180fa36f43b6460580b607c430282ca8b27074c26c45578d5248aa27cc1f310b607c40f7805b254a009427c89ab112a16d43939229241e20ecb1b855689f3006c009807d004a13e40f6850103de164c7228e2b1cb207ec10b82130c62395c2b1830f0cae25a22c9c4f903da14040f7903d0ac6195c446807b118d155e42d81ef04ea1d0402d81ed0a02100c1f683ff2a421b9435485570b2640f48fd869b20760864841459380b61ae40f78e631c5639742c994528f8f07ec012442d8f8e20fc3e4875b004a07bcaa3842d1b05016e02d885b804a214613b829c909f178c42d8db48efb07c40f6877c80b7009402d88b5140e20560ee87af8e4e03769b395da80b7155c0f981ed01ba22ac0ee881513f6016c4d588111b7a1db43d786c9069212ac83b891d04e61e9a40ac1dd09f2140425787af0ac6204632b897c8f5f1c740f68e2912fa0bd432b830b140623ac4cb848729d103762ab81f3004a07b406e87af1c5222341858657112222c48f1887c8f5f13e428085630cae2232368c0bf0f4d037601285b50e3a07b406381dd26ce4b2c9de940f09561ebc050933901ba16243ad8e0910861b423d7c025018e16d40f782750b121734421875b2472239445c87a783c23142216c58908591df618787a28c6307c40f786308e83095c0f9d603004b00940f946cda9f247ba283c2191f6907ce00d81ed002601f43b683cd2b39009628381f3004a195eaf387ae83e7141c0f9872b2a46208c3e581f103da473c40a82f506061e8c46641f383e6195c44d89b7133e0774064835b138a1c9caed85b3102e20749af87ed0eb220fc44f86cc8a0f141c3a081df0e56136c41187cb0efa473a3a0c89b136e272c39193b5103a20fc98189c48cab15742e7450783da36f4283876d079e3bda283c1f31b7a006c01080130cae1d0403e85070f4e030440881ed03de1952408c885127222f41ae89328a0f006c009807d09f2141c2d588110e3a213c44288bd12660a0e0ee807b0505213e0f683472b9226aa408c8f5140e277c45a835d83aa01ec1ae47a783e61cbc2648537004a1e9c202917f033e36ac16481ae8ff7109c23d47af83e20c44b0482ca8cab195495f825f20791e9e0f681ef099214dca1786e50e0a0b2414981bd23a500960f987410cae1e9c3fd84c903e6009400987af080a59ba3fdc92b12da0d1447f47af804a07b40f7801303c213249158705052606f4b3847a7925625b41a3898285470324151477d83e207b417a8303060a0bdc46687a311e11db60f695668e830a540f946d18a9e173a366c0df03e207b40f785b3197a4fe499a932d0b9e0dfc2a785130aa6087481e8fab25ce1b2e2ee85e110511a8e25d89be8d3f226c44a834111011a76825821722011a6e34d8919095a244a34dc4b10976279a349c1db2a21195e0f881ef066a0cdc0de87051b5519560f6862fab0a37f46fd457183860a4a2abc01b002601f2284c1db26190a962c4827485470c0caf2423580f6052a0fec6a90dc107d62d4827483e70a744ad872703e623ec0fe88c10d26251c09692df12a107ce0f989270caa251431781f3124e07d447d895b0e36155c284894b0d3208d43668861118222240ea81fd0d26251caf3848712c108d60f78589046702fc13a41f58a12252c0fe88c10c5e054c0e681f50ede17444a841fd8d26251c17e88c083eb21443498947118218bc2ab801b03da) (ReplayFast.packedGroup 6 0x239c482439586b2025447e890d11f233b448483950fae1e2c042826519f5243647c8ced077e022447380509213113c2228d0d298e340a483cd4b0a2e49f46a894c729de356c4818d4491cf1a1c93943bf9a0a354c0188359012a239c292840308020e4c68d83bf1bd5239e1ac809507f636ea415ccf119fa00fc47341c7850a09d20e2c4f50ac507066a894cb1a4106e612b829e811306e40e281c70382365c1e68055011220aa482c22300a9240e290929092030f3434648ff9a1a340c2218cfc91fb0fec67e40898112087410d8cf691f701ec53648f986b2100c04a48f1a5360bca089c0e50225239e67e92571a19239600f8252914b0d641fd8094909f19f4402c529268e13f42b1405784c6015a389d2cd041d1c1e12e94828dbb0c7c42745df917a139c6cf456d850a09b414d4113807a044c91b839087f3175c2ec83f91aa1133e2ec88bc88ff183c273919c87f353bc6a243f1947e12bc51c435987f215b41e7835907e10fe62b68359021e1fac02a43f1821e11fc02a43598ada14a438383590cfa34bc1fc856d298e133c23d83eb11c90d6636e84cd07e20d6437f81b923fe3bbc2ef81f90e1a071417883d10e2633dc10a8d468e270c14a33470791ce23ea2efc3d10bbe33cc2b6852925361b761f8856d0dba23ea2efc3f10ada23ec2ef86dd8c3623e22efc6dd0ada14a41ac87130e0e071437f870d0bbe4f441778805114a083c46dc00d2c0920166b0821f1a81177e0e381c5037207041e685df1a6a050c6cb46dd8ada14a433e84cf08f64a6c6b545df87e20d64a78447f83f2201410e8cf087f323ec25587070dfe0ff437143f18e0e23ec37f84ab0dc615b4a6383f111fe23ec2b694c707e2369c2d4852d06b212ac38386ff037207042258d331bba177c8ff83f908fe59f419c812327a223c468c447f899a12b425d957916a60cfc5c243f991f615b4a6383f1089634cc2d48d511b4e16741ac87070382133400f80f30672094c6bb84ad097609645a943f187fa110421e83f111f616a41ac84cd1b4236dc23f8d4b07f2101468a43f984ca05f45a943f191f616a42b683590e0e070446d83f907e20cec6b98da11a5a3454045825f02fa2d346bf456d8dfe1c1c25588fb0ada1b7247dc35911fa23ec59548fd895a133425d84b9175915b647e89051202532c481844d0ad9240e69f844b1205241621f843d12070ff46e049019bca112447fc3fd1b7123f61ac84ab0e0e1bfc47d86e1165523ee1ac84cd097a52e247cc359099a315c2588b6e91ef03242d9858f251115b669a856d1a7e11241e38d2c91eb174c2eb85d924d63612478c67b00a123ae343831a86b312ac0dc81c1099a067405f88eb06b21bbe27b8bef095e2fa227bc4b9095a2fda1acc1c1095606e40ce88eb014213341ac84b9095a332447781dd019213dc37787f78fee136a377c7230e56338caf38cb489ef13346324359838212ac0dc819d033602ec4758cdd09ee0d642578aab18ba331406481dd038206e40ce80a10dfe1bbc4078cad0c0a1fde40e8759111d1bbe0e08b39025e06e40cd81010e0e0bd468988df06721bbc649815b23ad0d6638386ff0382133466a834d068e315c6538359191d13dea6584cd1b4e0ffc1f684051b4236946d8843d08fe1fdc66a94890d8635f42b98db286b313dc407898b06b123be55284b9156123ae25581b90382067438386ff29cd239e25594f491cb354c6dd8d871bba033c6e948df825e507a46cc4390bd21a9437048d1a96a2b041a18ac2891718f49d742a98616122ca7d82ef0df20aa2467c73105523552466c5a92b59232e2ce85a310d1231e00792709187010496b48c18c3a1854287457381e60b1c09043a18ae64b041d048bd8a42112436191eb072d22464cd87e6826f224409b84709177029c91345cf8e4e173a45cc0c7112522de3b795ee916b14a4314406b8a4e16aa033c06b00cd22ce2b0855f0a1d22c60b686b5299d22be0b686b5283610dc19c48ab813a161412848a790461f2caea48a583f249a42a0810e91470a5497248a1a0f63f5412e90b4913f10140cf489b85ce1942263c1e10e5e058c6af84c7188d225e1a592aa912b21e4123949d0a1d224e0ee92ec912311bc69c864705792236a3783a48a0314042a0853f00de00a2444c6a90dbd221ea0d83f70d61221634b84af1052205c9b448838e161bf4345488180964e2a43fc54103da14a433a91bb2be2160c28745438a86572a00ac0152c8921f600a965690f30054a8e414f802a053a0d3c015034d15e600a85788d5b0054356416b802a05aa43bc0151a6d21d600a8c6290e700546ba4871802a5772434c0152bd1218e00a95ec90c300549a8485f802a347a42dc01527f520de00a90e8902300549284801802a47e23f8c01510bd1f1e00a9220834300540d047a9802a48223bec01523691dde00a918e8edb00548c84029802a00a2287c0150a1d1d0609795e08def03942ec87a88d4740f4ab58e2a8d3f06fc97a427983a609e22a8c3470aa10076182801c819f10f4067469b86d246fa32bc7312ae518fea1694ae8c63077c40041b18362391a316c30d2ce9181639595228ba317c47b144f98d52517a243c0370fe110b629290c4864f09bc9ea43258c7e574a191c72b2b490c860798d0681a7005413b802501a50b660e992ae84f31c749b64237839a)))) (q (q (ReplayFast.packedGroup 6 0x561268fc2d1086e24ba5b4c33101f60b0219fc33f06962da268dcefb1fca096c83f4d19867605944a783369a2b423c784825b1ffd344e7e88d131de2096476b4d1384be09947e44d11a1ae3bfc12f9080931f263c0e0479f81a21e7a4a1c94305a1343e73a910704463fc259ccca5163e32b46ef8ca696672ccc2578b389a1b0d6408e4d0783f64bea682c7d30c41340e01e8eb499ef33dc43749a9935232aa4d9c64b136533f68248fe7042e439267dc21b04423ec267bc309060a2bd2679d039042e425a678c363038133bead982672b6609748484c47988e39025d6c4ad17592d4e5a98fba970b2e1412e8267206d311e6238e6299db41fc7f2825d21b9338e178950f05e5337666e8e2b04c238c266ec25d04ce3962664c3592931324e3bb8318991f55f471b4c639f823b7412f82651f9d24ee76b893b1e0d314627884fd0c41311e12c8e8a97ef556c8524bef86120c0c5ca4be98eda1ddc5524b859f5209847d74b77a10e096486e4b53a07e096482e4b4d8b0607225a0cea9043e409a1f1d12707c6409a199c365027a193c0e0833303912cde81282251c752caeab3907704ce09acac28dfa959350b4268820a95831ddc38a4aa58a7a194251cc8d1159d282e037887494131f4c2f782d0940f26641774a05825a511c9f94a038132094a218cd43086235ba359c6b30d5e22ca500c52713d127fe3ba91fa93fb1c8433249fba8762b8a4fcc5210a4a54e481a49f7925e0f824fac70b0dfa1a324f9d64d23b527c6434868893df12f4a9249e98aee16aa4f3c6b51bdd278e2bb86b693c3153428746238a5a188c2d549df8b4616744cc498f802e263a4eec5ed24b9276e0538b7492271cc448949d9924208224ebc99903912756268820e93a30b9c0e449cb889e3cea09bc747026d271e2258916938b245c227916493834e24325850e937f140c12949b7946e2a4c9718aaa93670eac2a649b1895a12e465a48ef91de12b42578aaa935f076450c49ab89724bc24d4cba925c6336a4d3c445089e3c6a4d2c5ed134703e492e49a19d7a3b1c2218ebe933f336c25e8ba8933b12e45d9499b889e11348a349998c9a1924287499784a6140c16045818b0207224cacf9b2295264e3368679039126462bd850e931f007c09f498da01a3cdc225902293172a049438a22931317bc31549878ce61a140e44983812e035a32dd0d7224a196c8944981a246112c7b8491d923a43724bec8690d1525e637087030a9a1ea24bbca3b151a09e455a497592d21c0c16b49738126116c126496f8a9227424b6c4492265257e4af85aa85d350b42f782e90aee143a48ec91d226125ae0a18ac892d3186c4b3c72d0dbd259638186f90d15064e0c9818d0381137604984dd2739258e0f181c092c3149c386c6832535137604984dd031e01a4386495f90d2102a4adc0f30051255e5368a13021228b23b1c0350ec61d3c6e3495581ee04fa4a9c1792045254628f85231f4d253e2f782bc87cb16041f2449f893e1a7a4a6c33304a508ae1158370929750dc34d84bd1891252635684a6928f0ccc12a49458d5205ba49dc26707c70994790416b82d60f8c04f49398e621a3249bc165005124ceaa693bc914f229c6eb4931a96e5462495c1a9046d0aa615582a8924f2044492c0d30525248e14288aa924301a403281c0923f03fc2fa949e923b0894745491b80be017426e4919803e048248bc91712323e542248f7c923310f421f8f86922f55247d1491581320702489c64526f5243e34c8349101524360f092d49213149c3f895ae920f14b4aeb85aa920b190c23c869092070eec1e7847480cf03240ee8759107e4e942e7405180a2019a47fc05125ad230e02888c290ff014443f454380a2150a1c5c051071523f602895fa8aef01442bb449d80a2127247cc0512c0123d60288ef48b2f01442cb48f380a2504a473c0512c15229602888f2906f0144afb482b80a2343a3f5c0512a0517b602885ec8fa70144af847c780a256a23bec0512bf91dd60288d308bdf01442f7471580a24f72386c051106d03e602880f88dff01449bf453980a24e1226ec05123ed13460289268899b014490e440b80a21f1a1fcc05123750f1e028877c8237014408d435980a246c20e4c0510e29070602881c8821f054c34c8774815b01442f680ac812b0c14074408980a2062408d405580a207b436986d70b3a49a42874051811207041e8805507f2377402880950fd6043a04ac3c71bd901461ac809500a2100c68d43c7878e110c28b8d8f0fae1f4c3b2883909990fe604481c107a201541e38071298e532ca778ded1a6a361c2278d8f07f217643e795590f424f9420544cd878e113c01e8359012a13348e384d12ad10fe61e394c729de37b44818d86878f22940e08dba877f14e441241c1879e02260e08d0524e60efc32981c101120bd437f870d1a1a1a2c1e38cfd07f2532ca778cef11ea55621fcc1c11a1a340c47f85d710550706044821f03810efe0e083cd00aa085c08741c18382354a1cacb1f16720d0c58a41c199e2022493981c102860f043298d4b120e015433d8d5b07f255620e0d2730ca633c40e0839500aa19ec1e38d5b1a960fe422190fc872b33c41128089877e0e5426e88f9072a344467883bf0112239c32986870cfe01446ad83f9089e43f2473d273077d0e561ca83bf0112) (ReplayFast.packedGroup 6 0x4df46e48ca4a2cb44fc13a4eef879e004c1e8829d1dde167c2d28baa9ddf3a1c7778d3b053a09bc13982570802067c8b286792cb2521c91f87d3051a0f3c1e283d1232244e689c8ea0a2cb3a1c69d840104ae0f3c1e2807105ea45928c8c93b1ded3bbe14e826f1dde0f3c74383d100860b2494b80d3070a0a4a777c29d04e60f3c1e28e8705ea10040cf82571b6a3a847778d1f28ea44e2777c9b72ca618c449d8d271ddd44e6b25935924b54106220913c9e5309947944f8baa9644c275fc8112081321e2818ebe9707453c3ff902a927744e45c18c8719590f8e1f18f8b1275463e644855d171145ce2c08620a24f0c640208b3b04da324c893510fa4be4d648898f6f0882443a8b5c23f05120a1441582f2a2cb2ca43a0514599a209d473b828713c144fe0208b3b124944e6a248b829e6b3cd4ab2513596760a7414f8e87118e004c020826d0eee034c32f88110525376614e829f0632004c94b8dd9226a090c4cc49e190220a4c121899913c144d674388c70026010c94b82c30eee449e069936e9cd30a7c14e80130b4e16844cc8e6905a239dc15788110a9a21f2886c5a9053d441e19180e9190a2d44a994c77825a31da87cc0430322062c47f50e993521574b2950dd88f234e2865c4792b9d3e2e1358f8a9d971a242f688b298c73b2c63150c589f649b427f50b58a4e157c4af4c8d869e3232820d041081542c685a90b101d2032462050b5a16250644498c44a16303a453450a9842e419a852cfc301da4022847d0b9227a44ec07690949f0342c4153910e9e273e04789817b1d79421e5c48b949f0305f40bb8f8082273b3c7ea8f311ff2044c7ff4763a21a3dbc889908b1e0a21340bc87630f29420e78481f699a30abca9549d78dae1b4c4eb4ccd99a212bc6664e578376395a83fcf3726b23dfa3a0cc5518861d0457c4f9d9f3a21ba83dd57f08f541b615f91b91055416e18482fd179d377e01e92d881ef03dc6ef49b393661ea24e3c0410312063c47f49c586b2048248bc9c5122e11344e350578e1e1c043454f9d86123e72827c12f046d412e29685770da616aa089c17902254106101837aa07f0f84616934d18b1127e24f8dc0a07b2ee41818ad099e34ca490940fb81f603dc67882ba9d1315742768dd69bc3080c43e4d179bc2345c744503b86062be26d0c72f1b4140de4f886290b0346e43e9457d8afa16027e8d1fb0e5e1b4c3ba4fcf8296076496e4fc198b257ac6214fb5860e21ba7d8c77d13a92eae192881117553ea61a8834b18913e8e2c1857f13253e7617f8af09e1300fc7844f9bab4e27c268bcde11a2e112c8bb4f958e5a1b824ebc36513ad2c4618182f716213e3e78e81771f2d3df618482fd18f53d8ea3882c09eb7191442d4df39eba37ca7a5c8c113e93c860e2960c9b9f160c6e782529e3745247cc844f22e5340e01c8d029e1300dc01d8ebc9deb05846e24ef38e061be43444ef18c6a04b48e54ee582ee1d8a0e2c4fd038931be21e91608c13174c3044b0b961631bc17e8b1e9dbb4d6422490289b6b44449ac8ffc97571cb46da4b8397062eac1a18b8e9d7f13d42d54ea1a28e4d648114d439a864a4c43e4e89a2aa11348a74ce38e06338a743c01124e92ca659493591bf939a694b8dd89cc740943ff91489cbb21348cd944c9bb3231c021807d10c250e46ec4e57836a065a26ed45509b9246e00b891a80ab168c02a43a184be0e8243bc01310ed2ede0eb95de867f0cfc5db47078a3e1c1a17dc72505f5053e009814e90e321cc43840578072015a6eec6af1bb913be2f584ee9c931cbca1f4e478e464a82467c30f119d2da62f98b689c8b004c28744ed8e424ffa1c1c4ed070538de39093029c3f596c69c47c787024b9a2bac5750f8d216ea64885a9c0f0c2454d4391a3b6080ca4a4111807a04441c84dfda28e45342268f7e8ff352243fc82a69bdf0bbca648776940f281c0f682ea938f11044e391449bdb13ec00b92069bd70c141818aec9bcb0bac17881f113312186a6488609bbf03ec0e04dbb860623446dd4ddd85660cda585c30305ee2c2a6ddc3031b762c6a6e9c2b1066904ce0998c349b9f0cbc1684dcb8eda11ca6e3d16b2046088c7524dc5813209524e2d165138a4adc48b4dc181f223e26ddc341147136e638e947909ad36de321964e938327040e44b49978e2d245dc4279869209e26dac86913e21b4c0e44db38bd20b426d8cffd0ffe44424f1c16313c535ce6b98bec9b5f12f45fe4dab83a20dc26d3c30510dd36966f48e2896930d3c5a44da18d5207226cbc30326f9364608b81190051363e703959293c706fc34f816113c5361e71893591cf936166c2821f04323eba6c2ce31042639226becd7d1afe400410f8e889aff08841128e309afb436c7f282231cd9352e6a58fe51f5e086c8004d4b9a960884109905a9aef113c223910e9aeb38647a082151e6135ce56f810916ad35be74882a71ccd35ae7f79101044639ca6b0cd6117ba0c0c56f4d61860a0c2456b41a5834a07da6adc21f042639326a9d41b086e279a268d42d09a135461c092f69a97411c10b90da9a8f004c0ce819f008621d26a2cfff1d0e088c8954d419db2097c7e54d3f84ca09647794d37a1ae3fbc1328efe9a6b06ec04f87769a67099478f82171dc934c65b5834d16f134b61a28b6a9a43559c95f903d04be)) (q (ReplayFast.packedGroup 6 0x3c7e50c830514493b36894911108864472753c2470a1d2e26166946b05a528e606b835891a3234451c8b2706822c6a192cb89064931d600c918e96232c4463a4e4d8b061ada6b5c46d134534ee1d6806e97c32f847004cd1877201ba5f0cf0104463b3249ccff326b24392283c63b2779019e0338b36873f0e6c7d64067873e019c49c85070a9e0a7caf38cd11ad6076491d881d107e173c2d98a4917c22d3c69d8bde9bb33fbc9ac90e09ad729445f88b5517d634ee03d904e99a34f846684067a32234ec2a7854127e20ee4283806706122fe4529835d17c9019e56e8a0f15b2077491d85b300ce207249ccd6b0abe24e41dc8c3292730e7c32180130abe0ee4ae781c3127135ae2a78507232215049f883b91a722b4a6a8c49f038124e614b829b053e24e44608dd909fd334656e8ad9101a283a569d05b15be0bfc5694bad8eea143a283c507073e33446a8868f2cc2186ca66840517593546668839f1aa2141c1278d6b1a2535461cf85071aa233426b5d42d210e27d44d68d51228a0a7a6a8d42d210e27d4009913b0af642d269dc52b253534464cc82f08a0f0e7c69d824f0a0e42345d6cbad1a22089478f912504be428a69dd08d1a75141e20285069a77557c7538d3b1c99141e846839f0a0e093c5fb45079ad6141c8b88ea90446409a283cef71aa23bdc1338506a11b36f40e2942d073e33442938c732566217c94d853d053e1cbc1bc8775036a412c35582f105a60b3407988f299a30f8c6688bf70ada356a753c21b04323a9a69dc225043241c259bcd6b166e088469d4bf7a1622fdc133825d211942c68589026a323356cab04deda6ea143a127c285108a0a64154824f1bda0932174c20305d121161428844a31f005c0b78920a2d706d41bc516585fe2c328a5c99905d9451639895e70efa0434af9513b853e1cc48ff968f053544dea8a88f2a26b09841338fbea24f145c28e9108a20f167428750878a5219a433a861b13d14096125829a9bef22cc6ecc57f0b060fe2619d0dd1bed2dde3ed939c96832ddc7fa49f3837a0a4a308c2850535182e07b82c089c31f6c12944118c221384305439f93e610441cf8e691ad527ce208839f1cd237621cfc41110de30cc57f855d210e0e7c69d9024873f3e7467b886f15fe1c840e28d5b2536149c294852b16820e7c397853713e6222455e8afd03a612c40aa88e110321dbc9568101086627da843c41110de30cc57f855d220210446ec4c33882256242758c331ad537662758c33a5365582617c537053d27ce8ed89f322ea0afa614c0930c7f0a24a80441188221a3cabb92451ad638a46ec801303f230a48c48af107a61cc429886910c7e0a6c43482850c5216741ff93429853588c14f4411a85a153c2b0855f210e10446ad81ed220e49641468af10e6230bc33483f90816412c614839f168130be84384111ab6441caf9925915e21cc414281ed0ac21a344348c2f0a6e04342ce9342985f153c6148a1315fe0e7caa195da98530bf45328c2f1866576c97f8ebe95e330a457a82f715e130a618182fd1851441e84384111ab650b4322829f0e621a3414d8201051a0a147d8904b1682337410f90b19f9209847fe44118abe1584ab08fef0822496414290b0882307b47f786450822441c146829aa20f19d4a16840b13d23342208c6450d1a1cc420890b1a3ba4202731cad100f629026adcd5b1cc5421e5688bc314821c9c03d8b511775411e8298ff69f374cf400c95c69bef46246fb95ce916b19d433488b488df470c8c4846f08e215246fb4eef842a411a45ac40b0fa622d275fc58f0b9539a6ac48ad09bb340f4398877d1bb1398e2838e3a9cbf38bc73682671cf1376656882fd176935461338e3a9a77087c7534d1f81ee0afa668d1e11fdd3296a0d87472c252eb67058e8504be397a4f0d58b2b411d8e76481771e551d06644918f0aba0c922f1c4bb09722eb21c2c6b3066d0c968438c8b069232ea013c0271885068e0d183670539068e14f832506360f3c1dd83191a72095c1e28e87118e004c1e882f5053a1d04b2882c528ea449c2f181a3221a554c6688275050e0a144f041a384ae0f141e883cf1cc60a740388385034643a22f1d64b227254349ac840107d244dc8a4914b227a44ec85c85350bc635423a0c29d079e0eec18c8d390636095c1e2801307a20bd40388e690a66376489a930f1a3e45141c2c3231949044e49d811326b21d8a192c07107a20f3c1928643077643741898475024e557417a832326fa42c2192c3bb079e004c1e88eef070a0c943a083130c8a274c30c829d138f191475f47418c363bcc4b4438580e20bd41c287411d0e0e1477789c728ea0f3c7438d3b078a0c4c12b83d100e20a747cd91389eff3dfc7c6843d1f2d26064c091109f3719e432282f50956100c7cd50b1a6ba28645a88b1c9f3709d4142916b047e395c8838ef6938f0c4c3228e871a760f3c1e882f50d121c5c4e3807105ea1d024e3c257079e0f140388b29095642c21c2c38524ee0f3c87c8eef138e09d41e882c9252e3bcc1e2825700260bd4038840f053a1614a8f8f9b0e2e32947508edd20c34184806821722910e1614e83c507a23bbcad3830d07760f3c743801305ea0e1430a8811132645942c1828506f623021c2c29d04ae3a1c038838505a2347c8b2823f11e61c5c652cdb5072a) (q (ReplayFast.packedGroup 6 0x45c4934977a6fa32d2493c26f04e645fc8c18013076e01bc4d447fb84463ce2339c7fb0631197e0b580288917169c0b4811b029609bc139829d03c60d9c493865f051a0a2c245830d08f61ccc1db8f0e8917046c14e827304de052c0b485a7124e197c145828d06ce078c12b858905ea0c644f891890ce61a1c4c382d10d2a0d6408e800d041e13f424589ab191235144bb8d87097612e403d8ace935726ac0748631097612e451f49abaa161624a4b8c851356328a245c3232a1652dc19a8fc90bc606ec23b8eaf01d2135c40d880312f6525c94c8caf091631c24bdca9100f62c7232fc01312f60c3423d813d084e197c16182ad10220134492497b85ea0c643438e4f097612e49be8b969297004c6ee8335102227ca493c367002609bc189831b023e19143428687122e1fa44938203051a17b443e492785e6559c72781bb10da252a0b4c5a902d113b62ae84ec919b51748ec42b19bba0ac44934169823605a418c847b12f61624466801304de09cc0cf95cd022e45fc1618427053a08044d4c87500520fac04f48cd85ea594c4d490e9136e13b4aed416992f623344bd830d02360bd40b4810106464df461d4c0398060e527e0c8db041130ee58f8c03a83e4df4a7b48ef85260a720b4c6870d0a25ec186811b0296004c1378273009a0b440cf88ef28ba0a74146828b03c6261c07b8b6911e60704490813f0eda0fac0b448ef833e559c727893b296e23bc59948fd8d5623f24bdc11b05ea3f0208dc14b06e60dd408d830b12f630ec14a836104ae16a4601870ea07f405474d821520d11c3e3878ea10892379a61dc29506c230ea6f3cde71d2530ee12b85a91806363c2a78c3a985b36c4616903e987746ec6d88c2d8e1e1b1c7504c0384162764104959f0a92476427e89e312ff003400c956292f7046c188830b052a0dd41b98361029611ec24f897b04e60f341b4825712fd27c61618931122d25fe72791731f7a1124ab6497b852a046c188836106e60dd4185847b093e0da40a5827304ae16a481f83cd12f5127e6f4820b13b2567c2a481bb037a127c23b497baace393c8b991d68fd347bca8c46af833e494c206411b8b42169c14a837506e60d840a5801304e6095c08d86af062e266443787230fd225fc4bd819f24a6460c94d94c1223a0bca3f4c3e1180631643f48a6c92f7363c6f483d28d5f0d84009830f10d227c42a7897b12fe06740b1918322fe1abc89e90a68d5f2294357849e92ff047c594497b985a300c62c91ad14d91abea9b95ce823716a414a837506e60d840a5826f04e6095c08d847b062e47848f186af084e37a492493ef10de4774391819f1a2e15745398b7512fe31a461d897b0c7650328f1c47b002609bc8f193ef20f647bea5b9212a3c716841d595370bde21f28f0c3e110de300c62c8a6d0e461fa63f48dd6a3bb03d408f8121033a058c8bf800d2aea37028ebc6c71f7940fe5558c1f19b6336442ac55d2c41046e1b4836105ea0c3c339868711f640fc42a820b13b20824acf84fd037a003424f89e30236245a42ac855023e06740b1917f23ae11e445251d79c9e45cc8eb48559a2e45cc6ae821d10a923be4778e4ea3b3082c4ec8b6909a123be0cf88ef00f637e4a5d51d7a02e57d47de46afa64e0cdc19a811f0d5e474448b503f9262245c08f9253276d23ee81f88fb07c13ef67219033043a3ef2810c2231cd5405e224843d20413f268e8886c81db40747e4901701da3f6a8e5c03902fa350a8b9d35920c6563cad08ee3090e1b1c0be878720ff1eec1ab4fc58622068a6a1d43d015e020c7e2470fa0524d648a642bd8e061c2c38789c081f703ec15e414b8346052c3cc83cf061e10a413982570b521004312819f20fe36d47508b2902f62dba3ccc30b0345052e0d183cf00e20bd41b083730f32040402186ff1d0e231c93b84290376062caf3816305920a5400982570b52350c21a8ea1029644f676e914d16f710fc89e414b87c223bc0a581d50ed61da43ac881b01be4ed460a4799852a509c1ba83d1079e2dec1888798926324c4a204799852a0d8413982570b52169c200819f0f3245cc59447998f3240de77b8ec11d412dee81b83168f332ea45d38b7b16be1e6451b5037852a0dd41b083d1079e004c2d485a70b4240da8e3cfff1e6205e47674db3aa3236cc21c51bf8aba45028ddcc1f1556588466c51b58442087c9ac8e969d4f3a9c9ac91b19bf6463e1128edaa2e30c145664f0f827a193c6a893ee9d4f3c541128e04928b082c26886ab285a082c10489d909a2005c00c89449bdb087c112902a86df4d6c1b749a7ab464ad47c884431f05253604c894c91cb160c19788e511e512a635684a8934326844d38f0f1e31359e54e84bd146522ee0ee88ba9a4b359c692850e8a7314e47538deca28b1ea436f513b897603a248ac097122937b629c8dec8163004405851358fd64e7288ec0f3105512de5c78ca7096e32b206bc01901ae03da636c19b0806065a582cb0506060bf46364e4d865e3932623ccdd188d42d6710844f1d552d36a1a8b4d173534d60e18d34a16301ec3918b50a1471c0c2a6509383ba074c506508da4962b345a3908d144933b6019803f1c5d2d065a0913519d942369e58b2ea10f439473782231fcd416e05c80b310c1413e8498b1f061232aa78fc5ed0865381e78f83031c0d) (ReplayFast.packedGroup 6 0x3c6078819e9d373a6c18b5113a2fe460c03751118d660ce285cc1190eda3a72853c8631f91423e5098a65145a29dc9fa8a6ca0f301ec4a04cf183ba2e7ca4b8bae933f1bcc980497ba7de33c483d493b92f624ea43bc1e110ed262e4c584ed03a6136a4cec99f09762672837d28714f941ae74a87ff1c7941a6219892e92c325844e046618e46198282cc2c32c2503c609080f103394156019803d1c25407e05980b90051407693294c509fa252280bc027026625dc48b4fc9837a06dc0cb4eb39d66085483c4e158446085c72a40cf819e447a44dc46f11351a6e10b8e1482671a6c09994369f57082492c92cc905b16d44164943897a2ada02dc05b12853e06391871d0e4e3392725ce4b03913b7682a82151cf916060ee9496835f1bf40d7436b81ee23ca0a5c6fb06d503b66da80ed26b2423a089c1771e7502a676e80a9022619fc33686790cfa14b40a585a916025964a4395d70bd616041e98d9b1e720c4a2c0c361052a160279cd05905e604e49264edd82260c34054867f0cfa052c43cc3d32312363a089c0a9022616a43124113815214b476e887901520b242968d2f04de09cc12b85a92886188420083eb247e067c14e82772272044a43cc0a90a5a21e476ec36106ea0a542d48c511a0a16842e0487981520c641db852d1a5e004c23d852d084e4fbc2f4944310f2167c2a289d69d5f407422190289d473f7c7d5821d1c593a760c8818b0381246600789189d3711ec21387e927dd392e26885c09b8f399c82182151fad342e72582171d2d33360c58119195e0702054c401015132d65498a3706822a2a657c09f0ed931c610a8e5a98df3a7410a906a9893148ca2281f698772c945a3834f1599300e1688931125d2e3e431829c97171dd495945f38be64f6a5bdc77705e52ce6354966a966710b4291851922a926cea2784a292c31c144d9470f8e1e405c4b0411b8446046a4f9cdf92b064a74ab3496d92da07da4f8c5ed24c9033e88d90b3222a033c800496d83fe3e02478d16911e1197e32f90a692c357d480a48f1a28210fc8aa47f192da445224eceaf0e1e088c24e470fa05e407c80744b7841e393a24ed177229e110c8b14487933223c20b4cfff26b2444a08dcea31d2210fc74d40a984de09cc08d81690152121c24e87f10fd225840cf810101e612dc4db82f506262ccc8e1870e936f472425244b784e6067c19080f304de12dc18d49ab98ba12bc62b47f184de258499382732306127424381690236052c189831b0c8a0bcc3f8825718862be461b8c5d068629b403d8d868fe33e543f889d292c3127424380a912772dbc25e85a918b9197e32f844916f5197e637914c8be312b425c8c64893b02a4243811b05ea127225bc72d1f2a29d4382882a893b16a425c8c4918d218c453b4487815205a408d826f04e6095c17a8487093a0b0c0cf85a9096d127624380a902d2046c137827305a204042d485f1022e0464993849d061a095c17a8323180636c224ed32722fe460c080801304ae0bd418c8733093a36c41ca870f02c64eec14e82f30402197a387cb39199a473c9848d0a8be309bc17a8257096f594c6d8893b296e57ac25b4487815205a424382c31bfa1124ae14487815205a4137825705a216a42438117023226ac18689b70be205a40a582570e1d17c6a16918902d202a408d814b04ae0f4c4b085f0936f09bc12b81690152121c13991830296573c8c4870e935709cc12b826f023605a4054848722fe004c18c8733093a046c18c826f04ae05a4054848704e6460c0a589ab28224acc6c749ab82360c641b2873302d202a412b85f1a27a2774146829c893b0d948e1864f1a72109c036820d005221d424e809e890f121c2f184bb097252dc5c58edd212a0c7c85c4487a252112488840a98be2046c17a80a901d2310a054c5f102d2046c0a5826f04e6095c17a89ab090e05c40cf82c3264e02a2243c25702d217c44d5811b04e60bd424382c31e3a03a47cb8177171d121e13782f505a2121c080893b296e25dc19b83350e0606ec23980e9167126ae7ff87ff2225121e35c82f504de09cc12b84868be326ac0b8826f02d2429c4bb91230236052c139825705ea17c43f480a893532bcc581834315e902a67528f1d2142451c81180e9218e0204292831f015201ec58945f184e626ac0b490a7029626a418689b704e6067c07a9265086a17c41f59336936f460cae791890772363a4d4c14b1d4a408c6e382150a4e26a2243cf1d2142408c8b780e9218e121c18f87870f760d524d5c26f02d2429c4bb91230236052c2c485a919123a9481182232a8925dea5b951912ed26a694d906e92f712ec25c85a916f125de19b83350be247420b4c5a902d123ae2ae85ca906f15748f2448b83b2525a0b4c0130b4e25dc08d8273091623aca16918302d2052c14e8203051a21f44bd847b0e660edc41b497b80260bd4342830d130e17b4356937d13623abc57a807b14d125de47582730916067c08081690236052c17a83130632045c3428323285a162414e828d07d64df423c89dd124e26c475784d312f6207441f897727f22c8a4bbc07b284629e2493c163094523ae139848b22fe460c0cf85a10b4e05a408d814b002609bc17a892713320bcc16187e911d6393c14e8293095a12e438284a512ed249e139848b033e046c0a583132b9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb9414681c102ba215464389e2857b36d475082bd1bce4d640be8ed693174e040ce815f033121562d191e30dc248bc3d444ed85d2006c033829f052e100427682d3252e010c03e805f123649dc29b880f2702321c37d917289db006c17480670536162420283d11a5a13b469b828529f10ba68a683fd10aa0b3413785a70b4216a412b840100360ba414a898b0cbe30b24c5c4371ada24c2174c2cd00260a7439982e912ff21946ec42e985d205d242ac3fd003602a412b897f052a21524bfccf71bb121564378dd92b1221524bcc19f270224640cc48f19aa213d493244ed9a26122a24ecd1301d90e4605f949882eb0abc4cc82f1102215c2090c72f12f1006e1fe801a813f23c461a872309b6027c56594971589027e391830909da28ec1418b9c80372e3c14d839106c2027c0908589002610041e783b7079a101400d85a30e5e39240d7814b0dc2368435287a90a9a07e4127820305162e2417a837306d60b44080817517760af424e8c350e4612c44c584db014e13b46ff807b167d127661a84b1198e525c67042bd91e230d439184db103613b43b48a3b046a2b2a0bacb5716960af40e68a0502ea12c45e542bd941e2b648e48adc82eb073415e807b0e463f3a00dc40507d60f341e78401171e0e4404f81210b1256dc643897f093a0bd4185801b13b61c8c66581752ace07e44c580a71d9e3c2c1118e0282eb1c8c1a8817d02ea18bc0fc824f131637fc03d84db09da2d12665cbbb049e393a4edd08d039a276c1a884bd1a89276e665949719c9006e4788723186a136c2768acb00362df224ec2d31afa38a4080824f1776276c0be849d17c1276e4788723186a136c40d881d0ed220fc4ed8309046a13b451d49db959e2b2c2ae8ebe846b0c2411a497f885a2d5c4bf89db06162d2c25e8ae114aa4e0c5e84b4b94522ae49c18b4a93b735f4714824f0ef23a9c1848caf157125fe14d83611c9e0a3468a830b06ea0dcc107892113b607245b4897e93b7194423289da9a2b343c83591b51bda0f225ddcbbb1a8234525c7c26f04e6095c04f812108020f041e783cd07d602a42168b8f19e335f43bccd0f17c2421c9ac80390ef2472a5c7c5a904ae3eb40158b8e998708247144b8f971e3a9c6be8cafa36a05f46f68e3c971f35f42168ea7236a599c6a187510fae0e4c80786c720290e461db839091e333c451e45818376070c6574391853e095c2d485a10b4e453423d839110ca027c09082d3059a03cc08e839b24ee10041e683eb127235f487487412652463408d43919bb64fbc1c8829c893f3bec0be817b1d71101e5548cd70b02330a11dc081287a491c11d409f880a0ff4090840708f6027c478830b05ea07840098401079e0edc1e695cd0f4e067c8bf91832cda47641d58101093e01bc0a581f902360f845c7872320de333603d8c06971f4a347c08c0693b7046c4bdc3e117da2f249c18a4a91e3048440782d30df6045c24fc401076e1e9c8c183ab08ed101e04f829e879338f472184491c650af65078a43140a294a04fc47b0242004c05f809f03c20af4054830b080e0f241da839b22fe460c8ec806f07eb0d841ba8295093d0af604f81e1017e11ec0908013101e1bec16981190802460c3d391d9231a54a204fc12108f60fd4a4980bf230645fcae6914d059a045c2d085a7002611ec2d48733057a02fc137829d07d6027c69a8029126254a21fac3f5229a02fc1698191002609bc14e8b8f06ce3332090c40108f6048418b91e106c223c41db83eb12f6109c14d837506e60a341458f0e875749ec643872f11b1048620291e106c223c42c48013080211ec090886f13b6168c0d7814b1c921cbc1bc8da1039206d43d483ab091634fc9f384771f3a236400f8e8703320f3468d9089078255c42248d0e93b723c48f0840108f60484639886f023e16241e083cf076e0fac6968d3f23a2345c7ce908f0aba276c5f0412186c2067c8bf938103c214dc407891903320d64adb8c8705361bf41498121057e00348ed820e9bf337e468751e386c206bc724872f10554786478829ea3bb2ef45b7835118b9476643a819ca3af02c409151d188f625ec8ed4b5796ae2f945298bf92393073ca4b518f833605740b1843a9df73d7c86c81791df523c61fe88f092f725ec23d4dd181de11da478c0a904ae23c414a886f10aa56241e783cd210e24e49ac855d1c5e01ec53948f18152095c4378cf7079a24e42ae937d18890ba614682e8857303cc15c45f3a3b611ea15ccdd10be60ae242acaff14262154571470f817a013224ecdff043e463a08dc70f093a046c47850938af653ac9b0507991ca0722744c9a71e6a088c70d4d3f96de29b457c8c591896073c83c4d2d90de39a45688e89178530d60ec909297732f249438bec867f0cfc61a8d2d17712eee69f8d1489172b445e1848b1775282e8bf91831416067269acd35013e4dc401451bb89fa1924a7651ad8df60af26d2cda507a545de24e906ba0d637b4687517385e22e226fccded1bf145a61108ffea2c708fc206514f9fca1ffc86845c78e42171a5b5cb6b060e2af28a6c3fd015128c6a998a31151e0d0451f409f82be027a89ec17d297540767cb916f088e45726a8d4c502c64072599c291041110b6599842d202a1454808446788ce11946a8512986c60ae2671c2ab19c60cda63acc75240d) (ReplayFast.packedGroup 6 0xdcc64394290b120bd414d8779050e0a2c690848a8ef3268c35bc11b11f51ab604f81750c970c4414f46239e4638341118ed88bef31f49f28cda813f027c24ec175053d027e2fb864b00361b4c0ba86230a5a0a6c1ba8013013e0b2418b867b0b3a277c4eb828d1a5e10a479c409f8bee192c00d86d302ea14b414d83750026027c18b867b07d616744eb850f051234bc2f48405093919ee32688e6813f17dc325801b0db605d4311852d06ea185c33d889f013d19ee0099106813f101436986db0b12134477b809f206e34cc76b89531e6d192e0ba947b0035188e1b08fd118e517de0ba8013076e0a6c14f801b06ea188c16485f68c4714b418b86230b3a275c144828d1d3517de29682c528f61b4c2ce952b0a1e11ec32588e68bcf110486f45c98aee392a00ac01510d2239a108c4d10421169e30a88b2840f081c42d45a1866a524449b409784aa371404b898e893f07242a686ac885b2dac4374175a29a05d21d0ce191ee6088c79842b791a201ec51841bf9e8a085470e417582ea16a40df801b18a24aca0dfc5a102ea149c0df80130abe21a446082b70e62240215bc175078605d400985270b4206fc2af88c111660b34157949504ae0f34200865f161637620bac3fd0b4216a415b852d04de095c0ba8c510c42510c5d283a1052a46ec10583eb1c520f3c07643a1853a0d9c2968ba500261ccc682828d229621946ec8273879e38a20bac5a10b520adc29681bf04e6095c009886902ea0a54af3873123fe241434881b307420b2c21b8401079e10b46be85e70bee127c6fc442d88020fac25143a1abce0b1c93b88db119e330a0bac013056e14b40df8615053a20442d088c102ea0dec1dd8e2882eb09bc0df825704e60adc2d485a10026230414e842d059605d4296861510220d9c1459189040a169c03e802b059624c412b83cf08020fac1d091391615169e1e98479071610044aa8b69033e258a216c0130a5a185440882c7085a169c14985e324ee38a22d3c1010b12004c94b918907a610041f585a71afa1724a5b85e70bee421c3bc8517127117de6578ea68bcf026c1e345c9aa1632244688a31292e1c9c03d8c851b76301a2d3c2c7264e1ada216c2030f450ba60de93c6856f0ba434783c1056d0f1e6878ded1d5a088471e42b7802609bc0df82cd05a603cc17482b7053a05d43478479086e220c139825708020f1c49280431c510f1e216929707d6046c5858cf082eb169c2d08175055e378215bc88312ca415c3988913226e47fa0dfc1bf0b52189417441bf837e0a541b085a70b4216a4009873110d20adc1e3868c856f0f340df80130b42169c3988869052a0d842d483c712f906fe2d481bf0c4a006a0dfc26f0b5206fc13982b708020a741b394870bce17ac91f85c907f20a343d18af10bee067c099893b21b117dea43829d0bce0d9c1fc828d085246422e4c26f037e16a4a43923f0bd62c04b2c85a10b4e09cc15b8401053a55dc2e4819f02660ff412b893b221e2e0c8b490d88b93047c8c1917f140e0a4c1fe8712856f0a741b3867b0cee521c91f87d3051a100415b819f0266352a15bc4291c5106fe15b868f053a16a4139826f04ae10042e4819f12760f0c59481bf2556310a2e4c40113ea047c8bf82930d1e26b408f855f0a9e162400983c307720fac619933711e217c432f8c59189629b40ee85c8856f0f3423c829d0b5209cc1378401056e067c49d8854856f220c08f918322fe0a4c4b2811f0852004c2d385a110d216a412b887d09fa0adc15c820f28c617da15bc429023e355415b87e9136e4f5c2f8917690fb047c2d4887d24ca080c2528af10be2343a42ac3c1079e21521d0d0d721fe3bfc84090ef074243da446c7db147204722f8c5f113551adea16852d08f219dc3358615187a15dc28784d107d6249c35b43c78aee14b458083c690ab35140dfc11f202d02260df80888ee31c6c47b46dd84b21b722f1c013214d15e61868f5a860f0c1c5db450580ca2cca276c3611b4112260f8895a886307bc4c844078e4e4d9a1d5c4f508610dae0e78770857b0dfc446408983660222138c5051129066629685788137178ca5d401b87fa101420082e9053e026c2bd92cf091213b4138837300360a5c4c582bd24ee0b0c3ed835903323924b098c730756197c3178e4f227a559a15ec40105d20a7c276837301360a6c144857b259e09c4185837505ea006c14b858900260b4450488e520f20dac3708249065a56dc0e08651024e1db46b5804d0cbe27dc03893df080d026e2028489013613b417a801b0802162442a810124ee344c15e485585d213b414f82710616006c6018d1312f5122627682e9053e09c41858375052e006c924918910aa1c4c1e989d52b6e3a1c8f38488813713b4174829f04e20dcc00d829b0802004cae684052cda034c0cf87a7033a476416183ab10aa13fc04d849c90ab49249664271880a0ba414d885505120a142bd92cf04e2047c2768317053e0dcc14b8401003621bc4bc85a30296368470f88a50cbe34fa4bccc731dee47745948d3313192156138811f05d2006c20084051a262ca45de427189da0c5c174829f06e6100400988550af64b3c4bc80bb016a2b04138485589da0c5c174829f06e60dd414d82970802004c4ed8405033e45fc8c1835926de215464386ae93b70dcc1ba828b05ce)) (q (ReplayFast.packedGroup 6 0x1c280837b21ca14dc7f3821720920a1414e4007817e198c28085a9224e015cad882570d7205c40158f010072332c87988f9210a13240cf8d9d0f9e1f5c3e887d90ea247c405780010b32001c27185670ec214046af91ed2c2a118c38b8415074a43aa015c5a904ea198c28085a9224e015c12b86b902e206742cc88350faa35640158ccb079e3802015c19d099256c4331819f005650ac04e8761098210f4876402b875e095c35c8d5f271600ac6cf419d8ace15a427186630a0216a489380572b620ebc00982570d7205c440984c9033e027448c9461087a33843b08d5f02c647b4b0a8c3d2716069c0ce871708c6116401581cb07261f3c3eb87d10fb21d448f884df247620743ac83a91dfa50cc70043a98fba000400380c301be10541d482231fd13386a04942b21d9204e2b484c10992027633183af0a02004c0cf90f1013a1d84a308d5f034e0f1a260c6630a0216a489383af06f612ac0cf84c10ccf1d8420744c18d7205c423e8d5f0982204c9c54057ab62198c1d785a906f6095c35c81712206438433380bf1dfe332c26490ef033e30f46af8b3300ae1d8484046678a0213ac0098db719c214046db84eb09924dcc8c1866708e5338605c80b326c6189c0d085e91b95336e99086929997020c6c5932526f1198e33183af0a6e2bc2661c6a726a5198e1d7853719ee1404009872d0c8a1a2c30c8cc30daa1ea466582030cc5332e322905b2306008a661c72d2a590ebe26483ae985b3cbc7f384451fd90ebea4980bf0b521324372861f0c2e045c08c83ae8e03516c20743af8b5209d4aa893730a6e1404009829d04820a1412180290a1e0ebc2a6437b8b5202fcb1595b1009602fc26485730a6254bc1e283c107664f4c66182750e024dcc28080130c36593c7d1840b185a0a141bd4cc3a7a609d48c193731996330c14e82c90a6d332e2808285052a0bcc18c8b368e131b9474e91810e11330e9b18c2c91df09b447749118df62442280c0bf0a012da60098b68975b0c6c96983188a03140429495b08a030f442d4942d04ea332cb158cc30a6e0a7414382412b6253042b18df1002620145d68119022e460c2804cc3a85a330cad84ccb8b5258ac13a8ccb0a6e0a54af3867d1232259c8ba86a704a9332ea16827500260a74121828910d2157c2054cc78db21b5430d87750ac525a6009887312d12eb636c86d50fa62eb2661c8050592067c36c86d513fd32be970906898fb386c79a82151e8d30ce0de815d0a0130b60cf827512320952603c9250535282e0098a0a849b094c12684fb0afe0d9c2054813902600aca4548f9a87a4c94a41452f95a207645e1852f0aba02aa297c6531cd1129e297809f180d11d623a84710df61c0c25388f891a341347db88d0980f14b42938bcb8d1e006a5ddd25d0cbd2ee637e880e976f046402649db837a05844ed4a07833e281c5144361837607841b08bb71186065a5dbc1bb03c20d8437f4bab82aa4a9a5d2c4931b812e3e2ae95d896ab20740d6931495730c3c6b64a2994522ae25a7c727261638da514cb5514520764aed881d0eb201ec9188b4e970715d44af4b6b861e068a5b4c87312cd08f62b5823c96af3c643628f0496973c2468147b58f6a35925a4cdd904ae019a599d18721fd198e41e829c89bb1804331931085230a4426e4b2b8d921662594c3c3013d2b06173820a94ff539423d4a058e46281251cc58304a1281e5038ec11f1d281e7b88f0702f2448a502c72717f123f639694c311fa259a07dc2df01f5256e170895b038127e6a598bda929313e4adb89488bdf17bc72681c893ef05dc78b49efa9861fa24f4c5f11c9d278e757900c93b7280c14949d78d1e593c31449d1884e50441d84947a54627f234fc221043e3a5a04cc0990d3e160c4a349bf810657fa167c437059d26deabf91da9363111471c49af896a33824d5c9f9242d268ea5b91750995265e87183871ecd26461358e30931f0fec372498b80261ea47ca497b813203dc196899692f303dc19688f292c70a344e8495b81320cb44df8d1e92ab46b423b4953a2f2254c8aa851b22a5254e289851522ad239e8db88e68e031c049ca494f9cb648f4747493ba12653323bcc779169124e610990648a4314848f549378e061be482548d191a24132480c9012062146c81949018a321454289903491f703a462246dd8ad61b7247bd16d22de1b1489148e79bba143a472c26b1db52116631884516551c2638486de91a340ac10990748d77170c35d46ad83be1ab221dc63514fd02b605693ed087522963c882e32c25227e54181fb14c1225654b84af153921f64f7950690b70974845457189f6080ca0882530ae1215683b86a304c2559a3f4c6df2146451209bcd39026d145e28b838e8ef33ea469846b7895e26c465341d783ae076c50e46ad83ba26ba33cd129129d122e5dc8ada813f027c009848b0ce21a0c33c88730d0619f40ab46798a4e05d414b89e88917122c356809f02ea0a7c33f866d0cf214b400983610aee2eac14d46ad82ea027c245829f0cda19e4296836113d1122e04f848b0e5a1ab477981568d5b027c24581750d5a11e41e7829f05ea0c3c2008f950d5259ac35b448b82ea0a7c04f848b1de605d420083eb190e1ab417a830f0e621a24321929f0866197c47d448b82ea100420286ad013e11e41e7829f061e) (q (ReplayFast.packedGroup 6 0x20c8ce93251a39347e130831f011a08f20bcc17902f605dc79241799e1a05e48964d1782ee345a68dcba106862e0268cce851d561b147544d179e4a1b147934c77825e31da687cd77224117462e8892e933707840cb4441a03a113422091608a3737f44cd844b22dd11fe362851b08fd340e031807c99f703946ef45218a42352212fcf6f04be3d4a363c5150d8d21ae13b820a8d8f1b1c224886a8c1f146c30792d11ac520be362851b0ad6520c41791a50f421764a4243bf86fe0efa435c60f25a221aa678c2e513b1216e678826710b533c68d18fc2999706a440c876f268131ce6eb881b1757214c39192870c6a52fc9f249919bf6264472046558e4219525aac30d004515de28787a90aee1b8a583c839160d1b7628f86dc9313050c55e416b8d8a1042010c02102d50eae28183aa86430c844c44b4b8afe332a25ac4b51755246ea16891a811306f4044478b89721e2a33cc70b0cf1271e032936a8cc70bd43314951871a2d2a0b2c1651ba5101e0ee8406916b14a445a43659f364962158c365138d07c60f882b09137152444d4539802614e21b1c3631a3105ae00b816a8a170da46dd43ab8a160eaa442c71d110924e600991108fef50b489a438580260e12368c4c50da11e2e0ec93688ebb2d549ef470d9b0a566a32bc0df0eba173a2bac3110539130613692ce875307743fb4239927240420a0c4c11f4e3cfc1d48f8702823b1c134935882833cfc11c83d10282389a11ccfa50472389c79f821716763d3a0a0c215043e3d3c0a08f6c8a5719bc63944c199e2389c11c8fa509822ca47b644c199e2389c10f8f3e87530f0c1d483c51c4d0ea67d2823984463cfa0a0c3a90a824cf4105801705be05042608fa7064e08e46878f568983150410582df02824cf400b8f770472130432b831f09e609547ab43a984720c7469e8285051a3d5c3868d0f028108e669e82391f4e15d41d442398b1208e499e80171e7e195c26084f30a5609547c38f5704ba3cfc1e88e271a060212260c541041613042b146578a82082c16f878b0e0a54142b1865705391e2e2c48f3f12a20f447138d3d1a2e14ac7c38cfb0fae1e2c7bb8267010908e62c483d11c4e09dc1428f570ad63cfc018895104ba08e268bc54103da158c35984cc9a2b0a14689c17504e908e60fb922304711c3616f94b11b86006438688f29a1f0c7c7bb4d0392a2088c7d287890faa0f0c67dc8591f0d165e2cb84cd00cd33c667d8f3f07a23e941c68cf11f4e027c1108f6c99e3340c6788f3e9a074d6479f4cfb878a3e1a1d4c5270a820ea49244cf184ce3dda674c0530e7250ca661c76d12a91c46112821f2b6911d601480510eda1c4423a4c078646507a3fad0d921aa434485587f521a525fe0ca86e4918716f466146fda53637c48a544eb8df61c0c385802a86cf49dc14bc04300fa0d9c14b891b0df90d9e1b3817504ea063c0c4849fa85a230a1b3c04304da0f145019183252e231c603849f06ce15cc175449f84da4e0414a825486cf0a74136826f078a280c1e883cf252e0eec8c1825700260d9c144840f0ec225fc25287030df2491424f886509d525fe61e95cf12fd301e136826f0b0a103a37ec043118e3a1c94b8a030dfa0a7c9c08ce904a51bf614f880f0dfa301a674c50309e614dc41e8620940750b487c4a0181ca05ec2258dde8d032e6c50181968cdf1a043378a00888f450c8ab84471f09338667d8cfc99970a2429d4c7198e240e24fbc9f71f092e0e10b8ac08ec71d8c7d74ac1958209a41338ee0958341741328ee892eb116421b452f90de14bc5df495f92be0c0c1848c8a92bf2c641828b12921352744cc48f984ee481a41ac7030df6134456046798df60b8c33c48138e620c3c9d447938bae33a23a6c1750acd1c5e2fe86030e85159e30d8b6912e9138e92295771f61137e00f800f04922492214c177145106863cc926c828305048228fe3042a085c0d08e6a8283137c0a08175219e10a4735856709c63be226fc14102ea433c2148e6b1fc600c428f82572b1a1f5a214c4df03430f44866414189be43340a083d11cd505060d084df219a36340a0828d03da150421490cf0ace3be4142907d1fc6097413b87170f2a21341f690be8e2f159c77c87d509c733ac27144298a4e2e0c95941a1834210a473541a189be43340a0828520fa3f8c38b90cf04ba0f2c0d0471789be433497c854125660a7c48486568acf0504142907d04ee21747f144df9fc640840a0828520fa09dc26f8b3b0ace3be226fd0cf033a137c7f145679fc600dc7f185191a9e1e543ea8393078a42f226fc221215d05060a084df219a3f8c1118e6b00c2095c7f1807d008a06869ac90bc82831d347f185671df200dc26f90cd0a321c5c7359427053206844898e69215e1e4c0ce907d216e433c0a0809d0f091e4e38b8e6b00c2231ca5541a18ace068477c474d85a21c5c94b8e6a8e2f137c86682231fc5159e26f90cd1fc62cec81044e387fe42f226fc3cd21911306187829c88c70c346aa44299fc6087c85743af84ea0a6a1d4c1ed02ea0a6c146895e834306847f141a7879a019a0d0c265216d06761e2809e813b02043c9874d23e2493c05783492905015e2eb85d9218500ae0e4838b26c60682003c0bf0b52198c003850122120ebc7fa84c90446067c2148e78800f02fc2d482750cc6) (ReplayFast.packedGroup 6 0x576a18ac24d0bd60c54313432f818e0ea218ac2c508150a5e36986d7052e072429685a9053619b42f485eb1abe1b4c36b8297039214b42d4832f27a61b6c202819f22fe460c12686b902e219b4146861726de2464691831503c20c5c8ff4315862a30c41fe8a7f0fea2cccadd429787fa1b6c20280130bca1b4c287819f13be0934296859d235a11ec552809f052e0f4a126c24d00261b4c3968b8b1197232c0e44b8b849a184c30c866d102316a414d454780a2151a336c277004a2042126c72d049a13249c64571800e0a7a126c24d0817001c617424d8cfe19f4336872d0026184c30c8b8b049a15c440881c908162d3436a922d053e078405a80bb00fa21d4014819b06b20a2c6c7457197160a6a126cb8b053619fc33680130c26186430d872d1022072420586d5033e45fc0459461123209342b882931a7e4a5c078804b23892e2e33680130c26186430d872d017e307440882950392102c18986d504062e2a60ec0bf0c362eac48c82751ad609525d5c0bf2c552e2e0cf918301160bca527c6d30dae2e2a28dd02d08963cf2107c921041d052e23d83cd029511266fe851b08923e5a15ac723141e07640968301056a2eac40d918b183a29545278a2925be292a527c72f03c258d452784ad1495307631a8c1c856b076452382b5148e1f14aea42b5860204b43b487ad10a605245208101056930766ca8a4a8a870b24b20450f8a5a1b5c2ce85430a1d306e9f783b72385306600989c09827536c1c5947a93e346f4a2544658bda27c493d84650926072216bc2d105a60c34305414b8c36052c16b402b8a5a241c36b802a981f09b477a819696bf076cae04ae78542233a52ec4ed136d0a8e1518c0f183a2d7c6098c1b14ba12ac25e84b1183e306435495210535297652e80c915ce01ec4494c1d8546303c6e2829b03c2307439892e50da236ea6e2ca5d15ce07546e284d7103a1d6403d9231182537163938c1a8547304c3958a5d05462b9a6e0c3ff07a536ee60f84af1831307660d8c1d15ce0c2452e95db103a20fc40d8853183a27f62ae86550dea27f267ec2011a7533862c1838a97932f2417c8ada935f163c980457799ae26bc5d744d1a6e615342bb421189a2084428788110b0d096e12d884c8883054c194443f888240740a0843f1f1908e667e8ce1047136de6db821304423b9a6dbcedb04363b226dad0bb042e410a089cedb022640026d5ceb71d6a085c7614cf1a85a33c269ad42d1a6915dea16857691ff50b447f460ba85a182a275d42d09d519bea16866e88eb50b423a49c5a85a2712686d42d1a1914aea16852a805750b40154ba5a85a2e92663d42d198d138ea1684e291fb50b447e4cc9a85a33222e4d42d0b9125e6a16897892f750b44bd45efa85a17ba4b1d42d12c502b6a1680ac911b50b44464da1a85a41e204bd42d012d119ea168466971750b45c54c75a85a31d26ced42d217127c6a1689f09b1b50b47254d77a85a3a724b0d42d12c127fea1689fe9aeb50b478f4193a85a064a45ad42d11692776a1689dc81ef50b407b4937a85a24da6b5d42d1f4515f6a16857c9ac750b47d84d05a85a3b2a66ad42d1b812706a1689c0969750b46824a09a85a28224ead42d13a9264ea168992930f50b44c349d9a85a2762490d42d12410156a16805480a350b4028487fa85a21fa2a1d42d0a850e2ea16838a91eb50b447a48f3a85a23ca415d42d10551faea1687ea8bdb50b42f647d3a85a1f4a3bad42d0ee903e6a1680f88dff50b437f44cda85a1332205d42d08150fe6a1683f886b350b41ac41c9a85a07220e0d42d038126961468ede92b750b44d2493b878a0f040334915a85a06246c8818f00a12296a1681ef1bed026e04d84b1097612f466a467982020b42315c4bd03a64ef490581828893112c22445bda85a46e42f640d7a85a41b400f80d68b2f50b448a82548a7716f47a542078a92081a206d42d0b2d0cbe144893a8643073490f42fb85f62d2ca1686830586133488e86ab285a0b0c07986790642447445285ee85f750b416180f30cf2352417d895b1ac618ac0e28df1081a0cbc29d81c89ac70b0c6a482fb12b60dd40e291630539256ea16895b1be24b3a6a4c373063518aea16823f0512447217dc1c50c550ad6962940305f5004600882b51bdd0e862278e24834f09bca66419d834e3dcc0ce83c31edd069e2a783a1033a0f147b7419d834e38646a48061033a3dd47988d6304d2097475d80e11ea1358e9ac8f309ab31474a36884c9a933d047988d49042e3dca6a4c1a707a238620d3cf3100e20e84038819d1eea0f346a48d591ea209746ba8541034d35261e68d4900e2019a6accd4900e20a6c1428d74889311240a04d51880609d26a4c071043e35d47af83cd0a82095c0d3d1fb071a4e443ff419d9a92386479881a71ee608840ce8f5e9a933cc40d382231ee5069e1e883fd034e3cc40548f5f043e38620d3c3d107fa027c0d34d43851a4cf21a7cb03069e2af242fc85f110520b61af882c9a83590c7f74cd187a233422d0c01304da02f42d04d3f83c20c4a330c6350cc134f636a86d909a134d63ba86909a671ca46d54d319a62099c12c8f549a633cf41308f2c90b7216c84c417d8e5e0dcc142894482f305e47ba8ec502fa3e82697cabd00f628b247fc1a306e623fa696cceb23aa347a690c26b0ad2)))) (q (q (ReplayFast.packedGroup 6 0x6240098047062e0b2408b897f017e0fb47508475124e1bba128c0b5031e062400980470636324c08b81c101a60a720a4c0b5008e095c20283ff031e062424f89c500260654050810105ea2fdc17d8df1038a0944148829f0912130400c813b0382049c3bb831705922eec1f0814915465084554414983aa05243b5875900f6036a17dc9731736062417d893885730bec15c49c5938a30c423d49c5817e30c41e7867f0d0e10140098195008e0fb4493897f031e0a7c14d95e7138a0a2c4f44c318026011c61880b50ed930c605f8189008e30c40c781c101ea034c14d4c31817e06240c781c1002630c4431829a98630edca508476985f38841118f36815302a413a4ba58d8a0d5a4e0c72f23d9249e478892689d30dfc28a84e892b7077c0ee8a9a904f209c022442984d610a24a8d51905a1143e287954a91cf0c0477845258dae149209dc13b1a75238e0dd8cf0877f190469a41e783ce0efa461c6f912b5057e0dd815e8c8f06f44734021801e00821d5c64707551ca600789c08d17254434547258e521c92045c29701151abe01f86ae8023007c008459f8b3e230a45bc1bd116d0226023808888cb2444a6186e508ca11ec23b83bd0dbe14cc47147e980261fa2477c8ef053d27be00989ee815b17b4056488d91b622324bdc2a919c525e61bf8ce88dfb36f437e409d84c2027235dc5c50d750fd61b983f49213004c484495b8e0a2e920afc15f1865239e0d989789177004c473446788ce256a45bc1b312f510f645b8f9f1f0610f47c848b7ab7e112cb45460b8c160b42324c8bb277a06ac45b881884e353f4acc864d0c9209c260fc13d19f9228e0f0872f114505fe40d88190ed21dbc0a481a902fd307625d94f3199613525a4c4b9255520de1a881d3097a163c4d786f32cbd1c863908836954b012c6864a4f89f615f4254499181260122134caa5132209a41328e8a9383007c0498924932f09dc99f498b880a100c37142a5845e0a924b9c57f0b061332472c133119708fc13a48739f2e45bc8119195228d20467e18e5d20111b4e35a84ca84e709cc6b88e33005a3b4234ec72d11951a2e7848ed1006a3cca2dec64510c110e62de84388cb74fb407c4651817601322e3c6f50b8d17a61e2809f1a9516a67e287990ca112260099285012606240c78489005225cc14383588b470b4c32d868f10dd16767c5850f1e5240c2287c26711c9055e69e8c50802b055c39780130a4e05d414d859d0802293c2af8873002a262a0abc5a302ae0de40da80130b520a6c2ce8d110e5e143c36980150d161c2c33685e90c2e3e7453f80448d171cbc14d859d0a1e1b4c0098015138211ec366450f802625f400d415782ae2044146872f0a82152428783fd013e1a2c00d415783da168c3d4872f10220a340ab85258fa60152287c6d30a1d10766c28eef1cd90c9e14a82551a25096e08f8d010cc501164cb8e73078a096c88190e1008a1a747f7803f053609dc1429081083a0c9c1f68d5921dd0c9e12d80450d3a0a6c142908104ee440c8708fef0a4a00fc77f946d1a9d096e34e89971ce643840228fef0a4a00fc1f58327080a0a6c87790811dfe09dca36825a8d3b3fbc4cb8e7307a21a72022cb491fde265c739804525021a72022c257132e39cc0228dd89693265c1e88e72932f265c88083c300e22d224cbc54f00e22cda2f3c4e718910e1e4cb83870bcd2eb61e88066900b15040f688b51009258601f9054805f00f401d802e92ab4e8c08f819c8e4b1c9438f8ce48e670dd439940f785a60b4407b82e1058125267c084da8eeb474c18c46d985a210fc07f95190bea10dc9948d390581166e058859b1249129637c84a48caf077432b46638cc63dac0ba87751c2e3cbc03383cd0db1198e3ba8e171e5e198c4a483c30db125267978eb904d24d647b04775879e3d92331c3ff1ec210147b586631e5d1b661118f688cc73d7c2bdc26726b1143e36b81c8864f231c193443183c24eaa196c749197d0b760fd88670dea0b72139c039006600fc6fd426f825e4c120f7c24d0dc9052e17a8663185d048636a86d9039101ae03d92da805709bc035802b04de0a7c196829b05120a142bd81ef0e5e0f342d189610802052a015c32d04e6168c0f7826f05360a14144829f079a0edc2008121126e00aa139c26f00d715ec035832d05360a14139432d84de0a7c2bd84a70b561cbc03383790366231c1299263053e1aac0ab840523fe06d419686ab0af607bc36d852d0bd60fac02a84311292143c68887752a3246144aa829b002a11ec50394f91a6d2e2e71092671d3d0bce21a94bd1aea006409a957505e5293e527801a970b53fc2e742b385660b425a9c2010af12cce04d83c695631a2c4b2864515912a967088dfb04ce380a521cf37089e40a215aca53056a290a53ac78709ce477a3fac6c30d924462357c0312aad164605c804c87e30fc425e84b1156115c602380bf2a81102e04993c0862b1c8c03d830927be06b49e242bfa3e61c1a12ccd3104b2111484f4193970a2d4a0aec3bb08e1022e18a861f0326022c2b883150c3e064c045824d0635022e2f582bf02ba022c0f085908327102c0c9918514ea0c5430f84f3049a17ac6a482e10e2a130426486ae832705843558a75062a187c279824d08162eb418b922b121a0b8426081928c4f006447945e5a326) (ReplayFast.packedGroup 6 0x29f417e940a84631ecc1a48699284a110431e82a1119e29f20f7c0dd03b6292c14a82a30b6a1cc41888125146e073c55584bd186a24142a794de83b7049451b81cf155620dc06e41cf94da186c188865a824b579c53695e706d22c7c06e883d05ea027c09281cf095607bc62e41cf80f61c9c0e7412581ba0da458f883d05ea01ec3938125039f224c0d6935c824b1ae441e95e70956066c2f840dd98b22cd40ed8ca9154e01ec06e823119b209c466b836b174e0a442fc88e681bb08c466c827119ae0dac5d38aa713d631e459a81db19520c2c1548c910692054c34c8125199e476c15083290f6e207c06e412582a60d6c184807b0e32073c319812f2676215c3f18125065a1d9c2aa855b0bf6031406487b3284a0af42b78c5a846309c459a81db195208c463c8c7319ad08c6185823084e309c465483110dc219ec66c46e184e232a4553836b174e073c27293bd17d6207414a8759054619e459a467b8c36196a1b5cb3506d6330455381d500f648c43ac881d1bae335caf38c588cf3031c6354425825a0b721b5c1db19510a4659a8cd7154e27ac4f6829101ba324440d82a90ed231e49fe830106420a8433c4271966a076e1818aa703b601ec8e787c90eb62a9c9188cc0846308c4138829f046209c402a8b35154e14dc1548379174e32440d981b50de2029c1a2948f0e3e1ecc1b58cd3084a20c45738cd686d71cbc55380130d5219ec66080c906d612ac91581990dc11c7e55387531b5108c615195ab195214dc154871f174e324455380550462029ca0e8cc08e3f2cd4553807b0e9a335c3918b51198109c61388295195109c61388c91166a0c0c5538007174e095c59a834100f639b41e2914e8de305440a992d319211bbe4108ada8dd301448eb46858d0a1cca346c2df11990cfe1b981e2813f0ff404f4297867e1aac3bc41af852e06ba344d2cb103a1d640ee9231044a203232dc01512ce2da44b24659a182088c7ec4657958a2834324c1dd169d096613382588c1b559c13390768007112c0014583a2e22b0a2bcc0c90b66195a2a3c1e108620144929452f817202cc2bc4291839e4ef4905829089cb12f432444c7801a005c1008860898316cc3938414897f16f458544a58b062532244c3e317362fda240d27700cd0b3ea3a82ce86db58f43eb875102ee34740048dde860f147c72842f99c26113c72142bb97120aea13cc4790d1d09be14e8d15053d07f68d88221043e383a0e8c4e5146d015656e81d117e207640fe863300aa2fec5f5878b060e18042408d9510362f6c5e68bc305ea200c154940704de2f4c20c8bf3121e28a440784c5094901565f5827903fa1c8c3298add03a22fc40978013060e11ec5ed8bc30e5e0be426386a9145212fc37086e325be34245e6861700aa277c17a82c705d90be656e81fd03a22fc41838bdb0ca611ec13c8bf32366106c2568bd322ba56f4724427983a22fc40fe863315ba076425584c323162fac5f9881b100609ba0fec1d117e22b740978bf906da1cc417c8a2904f22fec0fe8bd3091212ac2618beb17e6055437492a11036205c4018809054912263558a2915ba07445f886e10c36184c5f59399023e22bc2198cff17e507f613c8bfb17f20be4514836d0e6207445f88add025e054c2608bc30c3612245f586e917e6130c0fe44c197862fe417c8a2902a60d6c13c8bfb06da1cc40e88bf115ba04bc30d8a51091247040648be2891312ac25886e10d522fca13ccbf905f228a41b68add03b21c749de84bd102e20643d9876f109212240a983490d3235a448782790306316c0fa920d0bb2183441991fc891307445f88add277a206c3b4812f17a62f0c1548bcd14a20bf403d93e886db2b746cb8bda83a32b7452881d1062a2fe20e8c1d105f3122414f41d1945213045fd852f17b607445e682f925c507461b68bf909822fec514852f17b635943e188490f821ecc3e4877313f22fac0e8966312a90db62608bfb145214bc5ed836d17d514be5f58a2909822fec25e81cd0f16042440d88190ed21dbc95c8bd3178628a408482a9179a0bf419044c194522f0c260852f0e5a186c2a38bdb062211e4346454797862fac89d92bb05ea0be45e993d9179914be5fc8a2917d60424723881b0ed208d4528450786020c82260c64f179a190c51484bf97f20c040968a0525be2faa25ad25300a24eaa0e8ca2917f612fc5ed871f13f207445e98699257235a4367810128062f0a244d5e71785121e7598fbc88eb196c21c440d93f60a8a0cdc1e102c61e9c028819a880b0dd40d143b18d66103211bc237035a224a17dc1ad046d0a9625a86f104dd0a4625e8507014e060a128c5b50f3620fc91482a52a8d05266f8848681df1c0c2504051938a063c0c4849f029203bc1ff80b50026011c40383d3122a014418b938b0eee366c4e840ef938a063c0c4849f0292370405a89c5002606240c78047122a01444038659271603bcb2483b11b36151ca0883130e621a241268b00829302d44e28013008e09443388149077251a20a4c2510292271433e8047100e06541ff818902020bd45948b6912720a44188830d080a36c417d8394880b004c0ca865f07da23c217dcc77180d0a46080938b0cbe31643938c5511be2be2128c3ff013e2714128814907720a441858d39017e14ba148c9c5032a05241ff80b5031e)) (q (ReplayFast.packedGroup 6 0x33dc57892450ef917260ee92552461160e16486e88afb2fbc2c141a58e7e06943c384e7160d152e47180990381094605082508a470a342e44491813e019a224c09f0af90e861d08fdf079a3f6a015c09f00550e8604f8fd3044a38b41e78fda860f148c183400f803e003c4928241053d0c6e201932885e70f3c70d42119a1e0672106c37506e6119a0f6c1ed05f219ec83983a104463c6c106821105e649641428c0285e739dc108c92f08920c6c24882e71a7208441468d4305e6125449083730539124618d892f24b257cc1468019042252844ee420da31219ec1d082231e36083473b831b8d060dd418d420d8a96271c106806d12de462449784490392230c73b837306360ee477943a1a16a3a4a0f6c3bb05f20f3c83983d1013e14cc0f64211925e11242f681c9092632ba0f6c3cf1e3601844b781ed079e24bc224809f134a0e84a13926d050a13f465784910926101410843a1879e1124255879916d634e443785d10aba07241ba88fa85f30be41d082150cfa3a4c10b86e0834b099c36281a48dc30f4478d467d842e08541e783cd1d2d0e8617c8217042a07e433e8f1b079e0e84243467d879a0f4485a42f983f219ec1e782f9043a19f41e689cb090d19f633d83cf05f208741e690108cf7290c80642f985f238ca33ac2131ca919a64cf8db88ccf30bc7cc413382660672331ca7f08e5197e4978687134d196e93788591c0116962d295528ca31a0c33889731a0918fe5888343160918f63d186fc8c4f07ec13e45a781160b1c312459b9f5a047a29ac11d233e374423d4513813e0054886438388fa50aa029c5690a6a0dfc289882500a60dfc8d587350706546caff457d82ea019a14cc0930531156e28f81f68a7f0b7c31394a2853309b4614829914720dd40e440cda89a466c066453d85be0dcc1ba88cc8a7302049cb8d4e8a534c5c3f792ca885f24dc2968c1283fb07f45f042cf847e279a15ccc3d086e0b3204bc3cd012e0b3c15c88cf24b20ec61e89190859f025c14a82ce857310bc01282b907860ec4a20881308f210da217c097004a15842af873123fe06cc15c83c300261acc19d83b1292a091c81243b1879a12a204bc3b1013e025c13a83c3004a0ae43438403085d025e1e180250762004c4b988b305721a1c294809f16d2025a294c2950761025e188830f06e610bc6078096885f11240924097824a24bc26587472c2610bc04b43b1824a0f0c01282b90d0e0c3c188809f16d224bc22487470762584c49c816109950ec6343809f16d214a41e883b08a53398c343809f17ee25cc24443b1a72226541d88d19178d12a649781248763099c17c863c86cb1abc0fb42b987620c4408f8051061e0ae448c83d10d0e027c254829b06ca09dc2948c631cc61612294c97304a512a61d88311023e0c3c15c805112320a54689897304aa3bd449c43b1804a1cc441e91ff023e06cc1e882cd01e60f342af856100ce204c4fa853911e50e46ac3904686cb004c1d8863f0709048e028812285db0a246d04025804a0f44294929b0ab50b3e1e68bac804b0f4401282cf24b2156a167c0250cd20524a64855f29da17ac45982cf053a19a40a48675138619a433a8149079a4cfc1b2806723fe06cc9c942cf8cea19a40a494c9004a157ca7685eb116615f41e68d6d0a52186c15682c7059e0bb441e91ff053606cc12b84a90136132c1e18ea085db0a74012c39105da05241e68669098e2794033855f04ee009405e80b710c22d4c14688b485db0e441e88149079a019c17681750bd6229413a42ed82920f3403381750cd20bb4146887f04e90e4613b802502920f341c886b307f20a3c146853f0a7a0a545d6453d95e214f21c8c3d1079a052433a80670ab60a3443f95f30fa6006416088051a260e4416545859c763aa4ac88e0a8ab70f346ad853c8a7f09dc01286150b4e229427f453d8292156a1f2c9f7222d057e20785850b2e506c3334149909e0b2416280130cfa14a494d8563298214f40af81a306320a7414f8149038623bc149824116f60f0c026415f8cfa14a42b18c5106ea27fc427830b0cfa14a42b1853f0a7a37c4a6081c525360b24162815f067e027c1e68cc709da1aac970843307ca0a6c04b825704ea19f40e285290ac614f41e6853f25c210cc1e183ed01d90f9614a8489140e2d342cd872907360f9407641a58a3e069231ece3304ce3a620afc84f00260b24162867d0a520f0c1e886510c7a100cb4885630292057c3ba463d859219f4b158f208c1734c40ce4387870e198a017c02f1e6515be5978109173d0ea606483a88ab70f34022436b889633ea194cbbb0cbe03d4224426f8a4e1b942b7832904de140499e800d1f590ca613783290ab509be2938911298609bc27a836b0ab7156c14e456f850a35422adc527050a09d420186e486d71504280829509da4cf492c8c75003201a41b993a686530a54148c30b24b109be29386e522ea100c1374271963e2c541a08ac683df0c2c30541cfa15a07da092c1cf024a30d406e81ef0f5e0a8a0f7c1cf01ba1c9c14a81ef0dde2d445ef41ef839e03743938369163e04940f7807b16a22e62118c07b00b107be0e78369163e03742f28da883b748e40d6807b028d073e53681cf155603743938125146e0da458f81db14960a5415185b503de2a8c9de881b102e1eb41188a8b0552) (q (ReplayFast.packedGroup 6 0x106c54a43db8d76027c0ba83db09d60f341e7840107d6148c23c888312ca18e4643929f0be20f1a291c3db003613ae0ba89370a5a1aec21784eb0dae148c292425f9e263af412f8a2887b71aec1e7809f07b61aee0ba86bb013e2eb235dc6af0d67027c5e546af82ea144c483467788023922101c20305391706862829a89eb4bacaed432f98ba03745b78d8114d90976257930684b746840d587548287078c7e381c0802716fc0094133807a3fe2013c66b0cee047c01384ab04b6050c35795d71602132c09985c10f21096e013867f076e0f3423c825d0c32096a12ec11f08020fa4265825d2c2204ca12ec6ad0d75009e33b867f076e0f34013829d04b618a43e9828d0d65096e30982b115e24df412d41438d5a255c680840d09aa1cac40e953f26fa0cbc3ac817713121f32013c11f0cee19fc1e083cd08f213d4296861904ba050c0ce8133004e22bc21983868287255c680840d0c0a2074a9f937d0eb21f340a1834e84bb1ab41e783cd08f2097435dcd0112ae595491d953f0c6220743bc88e50eb20284b34834e84bb04cc35d825d03391aee11f8d530136388c3fd8f9e8d6719fc2fc83cf02291abe33586190c260484336829c87770ee41db83bb2506363a34ec39b0e1d03de07b81c08603375c40d88530f5a1c8c180812d258a198422e941e887b1314a494387a4be0e1c110843c8cfb0d7c063877a83ff4d640fb81ff1add19ee3ff90048a770c2c14a820889a3554426841cf92c62752017c9610d5e00ba01dc03b039d004e009853a8ca3004c32846758026293a31cc0130d3917d6009901e89a3004c26845ed8026217a2f4c0131b2113ae00984ea8bc3004c66145dd80262dea2c0c0130b0117560098d9c8b87004c69242b180260ac22cdc0131a0916560098c928aff004c5f4454b80261aca2a1c01313311466009897c8a1f004c4604505802622ca0ccc013033112fe00988748943004c4384483802621a21f9c01310c50f7e00987a8874f004c3bb429780261db2014c013005109763bc82970dc5073e12e81cf0e0d0e46023859a86ff2e6c2bf8b4c86fb45f4407426f804a09ba0f2cde9136d05ce25f904e822b38a401281151cf619d47214115a0a60e42060cb830b39023649b83eb0941020e041944b02e215a43e787d1235647c41ef8d8b08fa1d7a002c005079a3a12042c5f52919013e1be92e924dd00166be9567000a027c745804f001238c428c80851c0648143c291f124023a041f38d868113027c24283ae810b027c745804f07fe361a027c09f04d204dc66e40059afa027c74580091c62085c28c95671afe170c2e285530aba02646238e590a0a013c13b828d010a21bc04680c101121f1c0028e8106fa0f9c73e40c1813e3a2c2e285c30a3233e4414869513263a344b385d50d762614002408d8ea61f0406d94d114820a5453440898bba176c732891f1d0502166be80091afe559c7188519042e027c74585c30b8a154c2ae804f04ee02642828e031cb2311c042830d231239fc1bf8089000b15ac0f288250f021e0c3cb80050ab5022604680891cc9023672c82c3058a0674746919502e639f41f98e8081131764746867f1b81021613b809f1d1602642828e031cb215ac67c808506320b7c73280890d961f1c1f68e8081131d4c3e080db29a22a6a042c1e5052a0c2c529893f179e2b7c06d812d0eae1d4c3b487ad018216ec3c0803b2b19013e04f8e8b1c6202642828e031cb215ac62381e51bd20a7473f83730a7a0dd473280890aea0c2c1048ac9009e1a540468783010a120a046c37f0fb220941d383a50bba4cbc3cf8c0881130dfc0f2886f061e08244ec8ac9009e022434a819d007603940fb87830fb21cd41d383a5011a4cbc08a8bfe81330a142428835053a21bc1b98731061e2764acf80988a0b02842c48e59075e09dc42e4485850a20d414e830b06e60dd4282959f0a95120e1ff8e7c881736fc10443838c9e297214cc07b04790a0693f806684cb14cc3f4423d8eba375a0f3d3d301161b920afc09f1c51048e13382651e2d033e04d84cb1c9d007e12a801f0fb63262060c12d0c7220a42f082da80a70984417403f80a61d2a01ec3c11ff9002601e91150012057c86d809f22624004050850f26b100f61e0912480133c2c1f6800907fe4452004c15f21b600f48008087033a002401f408780a24a12004c15f21b6027c898803d08060304800911b00120a6201ed091080600f40ce900122560e340af90db013e446c06082c90dd2048cab38087019e0e0c448403da25642440af90db013e44c488d8dad007a112c1cb87cf0fa246ac8f89459289a12142418cef234a023428e85690b2a362c11e884d0b661b040689197235e210c41d87bf241e1ecc9a78281282a17740f3415fa24a0bd41e78d7c80fb010c48d807c82470e3412b900102461fc43ff41238956010c1c6929700fa352c2f4801900be068c16481230a860dcc14a815f04e90afe49080e0853335f4ab3809f226216746778137850a20d414c403f87fe44542018d5722550026004856d1a950026136840b02e20104895844b1a060104a0087d70eca1f3c8d5803f0a3a0f3c0048ddf2bfe0394073847d2166447ca5e82c5026d0306898912b071a44cc3f886c3200200fc15f90910ada559c1e791248013002403f920301810afe15f83968ba3) (ReplayFast.packedGroup 6 0x483c9a7851125f50d760918ed086370fb418d434b858e118c2f94313853a0a7c179c28504650b7614f8d2705390ac612382a5879e01120ccc6c3033109361e28247848e39bc12683fd1cf109367178589048e39bc72f824d1c0200dc00283fb07ce39d4a398e70849b091c1ff8e6e833311340cc4247848e005473c42479c5e15ec002421b844641920f5c7570ea61eb490782dc830f0bd40f6418395ea29a4622835d18810566b0f923b0dea251a094c09910dd034625e92cb103221243b788170f66208c38e835b2d2a35a40a981830d32273c05186cf0bb204a433e80d10e91009e013872d1be9034606285388133034425380d102b2027c2549553004e2444aae86e50e5a0c441db89ef013e194c201829f013209d20acc0d1094e009c04f898e81a3009c00a850f1222274c1e08027002a1b941f4802708d6009c00a89110a1e274c4b384a1167203440928159023e0bca0acc0d1024a009c00a896709422ce4287896502b2061c248811e830f197c1118f3482b3009c00a850f01a2244c47e812512ce128459c891113a6259435c8159023e34bc4d0865f042205dc1db8141030e111c7ac8f791ef609ac0f585d90ad213a20c3c4431f123e4c2b4826b06790566013846a81a3005401389110a1e274c4b38965053a0c4c35283b70782061c1584027804a034401382a506c6034430d821b054a1abc1a58247049a1cb432986e302b2128459c86671b1e49844ab809900f60ffc689934315a10d8e9228448854b0a94068867f07160d2c123847916720f041c342a58e0a009c0688448804f009c00a821b01a2184c30c872d0dc612841dd84d11b820a7c130c1c70539009e126861b004d086e1e7861b0d760344aa883c5049a186c012821b023e264c0acc61b0d76034412384a1167226040ac964b1efe099c75093592081086e30d86bb01a2184c30c937313ad034606886d50db612ac12386130c32186c126821b079a0e2c33f8027079e0024336811f06f2067448e81cb12ae59544fd85c5271d086e06886130c32086c336826107a23b7c77b42618c26186410d866d01a209840a4829d2c46567cab34261804a55da10dc21b0daa1cb40e4864107f21df406883fb0e26559a10dc0d10daa1cb43be81c913260fe432083c50e26352a0e6c4eb152d03463098619043619b4123861b049a09843098619043619b430d824d01a22dd45ad861b049a28b4255852a81a3186c3098619043619b42d6870b0956091c2fc8109039a0d8c5398a6b14ae0d7c06884d50e4e206c40b841710061ff4404839d08aa10642618a7126ca0a94093847714dd0d8e0e686130c32086c33684ab0c360d8c60284d5018e4e6a1b1c247095601ec11b4261957a284c57f93cd15c5086e36a89930716011426186d513260d8c1bc81cb0e5a186c12686190392120c321838b0efa1b6c25582472b7a086c1b78261081a055420d8afb14de317c0848ed4881b2bf45388c6102120f6e053872704b509861a28257023e457c7c682610852255cb2a8109213a33d4579824b08190dbe5b38b7116e60dbc26a421b86c61cb436a81c90c8619041fc838b0efa56f430d824d023e12ac12383db052a082c10d895713f65954293852b9a5e22e2293c95713f64f34b2a421b9f32086c7a443db823e2f04a3b9527177d0d8e36a872d07f20e2c4c9861b0ba201121a5c61b049a047a123c527024a184c30c861b049a1cb45b78c430a560d2c1a08bbd186e091c1ed86e3095614b2123c77d03920d8c12384828a5b29b433682a301ba101e20385928a57049430d8c4314da149c396801520a235ea293c1250c36310c1268b6f0d5630dc1a086a918ae29b42588d7a817302e45db451381aa307a287c01516d113ce00a8708895300544b444a7802a159a0c3c09f030d127633b9174835f06bcaa84491802a25fa235c0152c59119600a942e8893005491543a187423f820f3c01503cd10ce00a89c0885f144c232440184ae21120bfc1cd02fd0f2e0e98c1c821f0d24087427982f6345a12fc62d12f5069e27986748333147c9028a75265503be670850e8057101c965401b81de26ca00ac01b0a2600540ba825e8037144c0ba8015003604f40e1809f094e069c2d585c100cd006e0ba801b013e120400a851302ea0f6c04f802b2c7e51ec169402b82ea027c0338015005611ac481402b8a2605d400a801b07b6027c865847128f611249a482d2803705d414d8513190e0f6c015829f2bce519400d402b802a0f6c289802b2b6e027c0cc94db0b8609e41e5829f03c259b40cf913f00cd0f2e6438117023249ec237892484f3144c00a825f88f210bc00d41998a5a005404f852704f2006a0b3c25f0339005600a83da82bf2d141a38b16811b179444740158a2600540ba8c86802b127428980150866023423d95e7024a132c0af8175085e0ff448b415f813e05d4289808d085e11ec3378965093a579c2f688db079e144c337849d0e62358c0af408d82ce144c0ba849d002a10ccadb808d09220f2c95984a91d0e579c9f141678d6602362898015093a009429686212bce132c04d81752b6e588c224926d013e234200ac09f02ea0a7c00a817508020fac0468c87094e18e2046cc87013e14ac046801b12ca4a7a046d5b7190e06640b39475011918e6ad7929e8a4b01545c380a71519148e0928bd889d7))))) (q (q (q (ReplayFast.packedGroup 6 0xa8c0ee87af05b50346068810305b100ae0158183002240ec57c807b0b92312a078d245004a26b2015c2950055034696588190ede077406881072571028e2c5858d25962064424876f102e20243f687a50f721a5c90d9333006a040c05192430f26175c42391ab0fe6209439a83dd08560e8c65e402b802205145de401185b605140f5801114824b2c41187cb0056060c81e8692805705140088a41005621bc18a8ad0805704a40a2801114520b6c393883d2c2e2b4473182f525b62ed2008c01101e2060c0f58cf701d1004619780f1030607ac01580150132077c52b8a7701d24aac1a1801114cd077e0f582db01e2060c0ef84d910461f2c0158347126a2b8a1a3c1eb05b603c40c181df09b2208c3e586931af60cbc04c801500220c0c4d4401185ea547c11f8af10e06004426385f504e90cbe0f582db01e2060c0ef84d910461f2c0948a2d1af61a4c6d38099126a0d3a078c02b025203c414a8b5a820b041439e40f1852a07ac01582db14ae2b8c965881d0eb20b6c393831500f648e443781ad107a0bd49ae404b817e07849dc949301e2012c14a870104e907ae09484ab097212b4197838d068e07ac5bc438d865e12b425c802b02520b6c00a8183077628b45ad8b7916e654fc31886a9004e349c1c643bb85b6060c30288230f96077c00a83bb14ee17c405f84a307aa130462943bb83060264437814b28fd0cbe25684b9025205145148bc704ba2f02015c129028a00ac25584ad10a20cbc1a38a2908662f021a3c4490d52228c5b9432f90a200ac25c8129028a2de45e381eb8da217c2015c277053a0b6c015886f242a207441f872080570b6c0948727005628b450996171baa299440b81fb241e4bec535402b80560b6a094c1eb10de026425d812905b616d40e984d9103a20fc40c876f10361ff440f81710e4e0cbc4458a77023e284c4ab85cf0b9a06742ac85530b161afc362882d08aa115c2ed804f07964d04112892a865f12ec094840705b504a60e982db0976136441187cb02520cbc8e78182865f04a4197814514820b6c3938ad100f62f12197c29514ae0cbc03d8ae282530d1c094844b0306074c16d84bb09b2208c3e5817108c635ec6b2834f077608da231c1831aca29da225c295028a290416d84bb1cc608dc568412983d604a21a3ca5705b612ec3448c00865f0b6c25d8a57046e2b8a039c07308c507ae19781d305b612ec26c881d107e07ac04a87210896060a0f5c1d305b612ec26c81eb0ca6207441f82db028a56242ae88eb0caa57642d885af0c0217f430188c9118a1d0a197c1d305b612ec26c881d107e0514520892d1252157447586552bb216c42d786010e2d07ae0e982db0976136440e883f1036214c4fe412d825a07aa0a2c14505b729cc62782db10de2bfc0ee958905310b6e539809918d22bfc38e8282828b051404c886f05b6051404c886f062a21bc3248af685b7284c6eb881d107e38dc5354145828a1c9c6298a7707762d4212ec567281105160a28a6b142616cc0ec84f9135d051635c858f028a060c1a693b30a12312a0a2c58f065e051475f86bd10860b6c40f8dd710de025c28e8347001105160a2930709561574437883d0a8e066c12e42db8956077457b94310ee202843d34145868e05142ae886e828b163c0ee883d2c2e0bd428e92cb135e19a440d86f50b6616c42d785150ed21eb44b88af7185601ec09682db0dee051228ec83d095612bc0cd85471871128e26281630946067a197c51d16f214a425c832e8a532de40ee89af0b662db228ecd81014e1c9c62980c90eaa12ec62e44f9897229b2251c4a31102103a12ec4f918a6097462644f98b66147442184f919ce319228ec72703ba207c2f884d689f316cc39387b71086339c9fc8c3f268a098c28e445387a21672225c29514ad0bc60e189c705e111068b3943322b110b6305885b08961b9a1c6c42d1f6a0d04579401f803e0a5418c4325996e256c39384f919760e345ca93bd097a205c40c87b30ede21242298c8b064a1a6422092b910de1174367445388a613e465d8a9b071a2e5427285aa88a732dc6088a9b071a2e549e68caa871b058c27c8cbb153632dc00a84c5195612e4965881b103a1ff441f8ca10b6614a467383d517ba128c05f8419081e0e3422985ad8202524a27cca9b196e13e45ca85ad281113e654d8cb709f2130c5928151196e1c9c4ad8a9b002a1b942fc8cab097604248d0845701420e3420785ad87aa130465044f989f20f546508529097632aa2d5cd2717b9168e1e785a31a8216aa2d1c2a5079e00542d68827078a088478d91490ffe099c2d145ad879e16ae34782d310dd162664082fd1685161e51282fd150515ee5d780a71565159e14f81e108660fa422486a707da571229cc05515be14b62ae81dd02b1147628e8c688a5725cc6f8452781ba33144dd8aaa8a3b29dc4dd8c5289ff289c2c78a2289d7035414e44e9848613fa128c2511b0512a604d84cb10e5129e7eb900b214a04ca250c3df0b0e39121cbc51d23ea0e5a1e4c0c7018635321c7c85907920e3a248c01704020952241c48320ed121e10a8ac089071b1423bcfbd1c2a121a231c0c501bd113616887990c8d106e50481ee882f0b8c2f7440d91e60c2c41541cf839e0a4a1fcc005044600221ddcb0300f629da1b7c7d32c310d8e3e487c10f7e) (ReplayFast.packedGroup 6 0xd6408c8ddb02760a6c0018801038a38a2049c01b0219023e00883cf04ae012404883ff02e20054af38093004a37c40e282d103be26ac5cd830b10b6182c160944101c6023c6ef4093879e005400188552bce1ec412b8049012204dc14382890126094ca3e810c826f095c14f82570ace005400181e10a6e0a6c264813708ca06bc02886a713b631b209bc4c90221048e12b8027263a0072088c3c1081d03ee00e8257004e14b459740cf85120dba058c015024602c4135901281770b34008401b80922432001c0030036005463140b186ba3c1200dc2570c21000e1ff813f004a095c0de829f167602c4185918907a604fc01283ff037a095c14f80b10616462414d828b06e60dd414687d301f62cec09b809f188e160c305885b2aaa0284201842d10b21f3c3ec800302e204a46ef80e701ca006c8c786588037027c22c820d01ba149c2c78440800706f404f813707fe216c12b813f0b06182c14f837305360a2c1ba828d0fa603ec0128b3b0162033c185918908061b9c2168c472aaa21643eb876500060c4423d820d003601ec0e84003800604440bd80e5114102c60de813f16760ffc01280b123120c5c33f83d28163095c09f81bd053e0dcc14d828b051a0c3c10082e505ce1fac0e080b1017612fa058c257009202c40b784ed0c4903ee16280fa837b095c0dc8049081204fc59d8025002a2d043888c4682bf0b2c008413f84ae0a7c14d809100920a34145810d83be0dd41b9810388360042070c2d10021033e12b892307da0fac63140918122004205ac49f00cd02465bb8051107a045c14d818900a2078402380d300fa0704033847b016a0a5a024c04900562ddc02381e100a220f41be819508f60a6c07991a92cf2034c04982970e2900ae015809100920f3418d840302be0f3c59940918092057c1e6831b08060a6c00a80b107fe02841b98375012214cc04d80e108f2033c37380930496097414483331832373c18b40e1886a11ec48b8124812301240af83cd0636100c08683cf0121033e17a81030a720072048c67f0136520462882a9096d023e79a821104ce111c0088c7d090a0962024c011011e058404893c100ce05b40248fc7036606ec3fb82d1029203840af80ce81c3023c0b08049021a0382024c08f037a0584086809100924f040af813f0e0a0a6c1498095238904fe0478091036604fc14d81bd02c204349e08067039e16fc38581bb0fee01240f38025057d079e926897708e504fe047816101224f041ba8066811f023c033813f03c2127a09fc281011f04fc0f3815f04c6023c1628624811f04fc12e808f046206dc0e187f70092057c15fd4b7002a268c04d86e70951098e22d8287066904fe118813f273e1cdc19a413f8462057c09f8373012a052493f80b109de584c19a82bf019d04fe0088d99061608c408680b105360dcc0e0813f04c652dc19d87030e0a0a4c8c492e084c708c4058810d00220c2c1b981c1027e0dd414d82d102be0054050899105da11b449788870996026c47b852684bb0a1c14d42318806151a0f3c1e703d70c4400841e78e62203c14041df85a600420c1c0150c161b9c5a0896b188d057e355872f1315040e5ac8103046201520a2c31517f9040e15a809585520042013c027168a015404a8acb09ca007204ac095004e2d1402a810316460d3495541038206041eaf380108207009c5a2801d03ba025406e805516860044081815f05522c3417f8de2820703745a18601003a0774a9886970d322cfc58b84c52c2610c42d3912e812b009c5a284b901b9009e06e8027097612b4565825d167d009e02a801d03ba02645a1918b1036206400888530ede009c565814b025203a45914027803a0774053889725522c8c58b82a9093a2c342fc8026803b025400e8a19020e28349a58144812b289400e8a1903ce025200ec1df141e00745108a1d03d6289c5118107141a30d42868a1f0022060c50b82950552284450a835f0b6a098c0818a2484c7025c39885751209060e0f58a27020e28345118c35030507ae0838a0d144602640e98a25169e286a0f3c01d1442041c2588a0c83bf288c3938107141a007451088e1103a20fc40b87b3106e289c2588155013228940ef8a170d420d14303832b04c623aa0efca23020e283441b8a270e4e007451088e100220264512881b10a600548ba82a90bf22854013c2ff0cc1007600e8107141a009c5078a23106e289a013c011004e00745138a23020e283461a8183142e1ad40b6833b045e4ef440b920f116228545118a110b6a189a0c1d3bd103221243b788170f6612f434c83491ad24ae4921845d0021009e0c18a27003b1aa426184491432288c00a8027144a007450d4183820e28349a582951431051604c8a26820f00440a2829f020e289c2358bab0592001a083ca1d020e05160948a271446579c51281450da20a545108a11143a12cc2ae85b5170a288a0a2c129141e13fc51395e7144a288c2ae8a23143a12e4aa2412983c211ac26480151146119429b872f0c3e0b240f393732cda067cae683df05360dfc05a922d0051041e0838b491431041e50c8a230e360d341a18a0f142e005435684b9020e286c26b8817241e09d4117823f16622842083ca19069a02fc50740d581aa17d42f1402b8862100c4864011802200ac53641038c6a2212015c02b0022)) (q (ReplayFast.packedGroup 6 0x51c0bb80a31b2500fe19180012a16013c43e84d7102e2024999921b005a20743ac87ed1af2108401a8b2311a62c746338b51101a32f41ec80a512f100d603d82fb18d500b619180012a16013c43e84d710321dbc40b8809020a2a7454b8a332436055454981cd002200740fa8a312cc6024c17e8a78800305c402783230372036401a889d1132291c54e8a97112a134c40d8817103a1ff43f68809107e034405f80c3152216cc1ec83d70b9a173c2a78553053a09dc064802d152600fc3c087c70ea200047768f11050a0f3c317403f883e17fc228402d87820fec1e283b31e3a3a948ad8001005a00fa064c0350372291c05f8015020a0c8c0b880d9153a013c54b889509a6205c3f6880901862a4c54883d9103a20fc06887dd0b66173c2a780c925e6106422281cd08f258fc237801d024e36dca0f40c982b6232c54340c3a66206ac99a8a90806b00d406c8ca32bb620743ac80c924722c9a01ac04f0d6e036402780350186032464e40c3abb620743ac9239164100d606c832303720774aed881d0eb201cc40b880902e2061c0d581ad0186032497989b9136a2c74aed881b0ed2077403d814700b200d4073873c830f576c40e8759102e20243f681dd02e213d43aa923900ee234c58e84c1292e203465e83d9030700fca2540d9809e2a6465c8cb103ba503c40e8759193e03246358b2281a315642c685ca809f013c0dc80d101b2060c0c38a4714661ab454c8071098a02fc54885b32a9e153c54984b90c45061e027807b01a20c8c1d48b1c8307060c02740d9809e03640c1ca9d00f62c9a06cc29d01a2060c9e584bd037205c41918bd7035e1d540d5931a81a30a740c3950b04ee013c23e83230372136c40b87ed01a201ec06c8ac3164e2c8c56b8b1d266a12f4a4b8cbd07aa39744df880d139e1f94589873b059e1ac44ba943281a3542c0dc8a99148e28cc6b38a910b66525c06894e0830f013c23e8323037205c40c386ad113a226454c8a47153a349c543835b0d320004548874b09b616cca4b87d92356205caa788290b1a162c4df87ed0aa6209443d8412830f05c4016847d064601ec5918b1d03ba16cc20a949713e226fa027c323009e2d4464f8187009e06f41918b5103ba06e4aed84f5103606b43b484c517ae2c742d68146837b0c8c5a88b8c809f061c1918a9d14660a740dc8a471532226408280151a4e2a1c05f84c50d5a2a4426d85b3292e205caa794250b1a162c2a78553037a0f3c23c811115262a5425c86371c1a013c1f38e94837b06f475284b9152506f600a81a306261b320c3c18703072a749de881d107e06e45238a9903a60a7454885b3292e173c068ca931532154c54e858d04ee227406889cf121e060c315418786462d446518323030d06be6938c84830f2d4464f84bd193608dc58e41838bfe368a09cc099020904d609a81390bea395a082c1830e4e061c0ec923b10362074429883f020a157418492fc820b060c0c381d9247620743ac881b0ed206e419289c9139a2a6c6558073196601ec91c84ad01b606b40618237020a051a0c3c18303722c9400e88d311aa2c7caed855d103a587caec883f0b5e16c42fe86010c061d0c475418584de4a6a0c1ccb7153207747ae8299164505feadc815e827f0a7cb1c829c826f217484b410b8b66465a082c10b0209048e0c381de81df1584282866d26a5038e0978109028d03466938a86814f054c38d84bd01a1024e5498a3329c629e2046c09908f60f3400a83c12aa60edc39789ef122210bc4a88662804f095c14f8023811a11ec0f580270046095c047829b0e6247fc0d9809712ca0cec00a824b0a32077c08f839f2b4d008e04b802701321cc4046808f00060f3c33f866b23fe06cc0da80230126029ca6983390e0a057c08f80ef076e1532053c4cb04ae46140c182ed0535024e12b94b72c26584417688aa804f009c04c8122804f0234047825708f630d40928093262212e438e88190ede21240538027026e28ec5ce80e316a104de12b8351026d029e2c78551292e2a246c08b80812730d40538727247620743ac813f01260d1458d8da9151d04fe51f8acf05062e82053cbb1156a325c25d80a7068a181a049c72709764a8498e809310322a3c0849416826f061408492b90a49048e046847a81f72ea45638a3701ba5a745d140e3804e01ec51d408d811e11e404680e3186a03ec5d78b9d216228ea07dc0fb173e0c5451a40fba47620743ac8b4f117e28f2071c257004e195c566408d88f2023c07183e1003a029c12b802700061c9c25d808d04b60324008962501f615bc17f8b0881c7074c23c808f0246038c09b831518e629f209bc723021212ec8c5881b103a1da4429883f0a0e04dc184855d03e605fc332826b0b8d04de11a8a8081c7038c2c480dd0af60f2a091c0032c4a0042071c72701c631ec9468f7d25b5038e393810909764a8440d876907b6161c1908a82812712ec091408f811e005412b8c6304ba023c00a8c630022579c0f0813704ae024ca3e80e300361a02071c011012617e41e7800305920452049c08f002a318c12b829b0512024c00895e708f607841e7808f04ae004407183b7000604645058d77002a318c14d828906160dd4af3813708d217540e48249098a48d491985630801038e00883cf2bce07840018257101e077c05d86f908f6) (q (ReplayFast.packedGroup 6 0x298a05cc4b514064b5200bc01105360a7400b86cd166e4cfc4638b3b284e13ec1548326802f004414e829b002a0f3c714801703be02ec041857104ea0444a2d82a927023f0200bc3cf1c520a7400882a30536095c2fc80170e620264af384790cd647fc0e581b3036a026c25580830996057c21b81a71b1a1ad40de9311039a049c05c83fb039d049e4ae8126839f0ac487d822318590736515890f14b102e634480b9121e302a0dec173182e30945318689048d026e30a8479079e38a41e3809b115e0f040c78d55069610dc1c34017879e38a46f4829d0536005423d801709fa15140ab8c511a52001c1c1818f8412102c46d815e802f0a7423d85f9079e38a46f4801105460a6c00a820b240e0aa48ed907b002e0b1c21e818f035e51f4193840309760f1a0d7c4c30aad065679d8f4d042a38920c7cb6114562e3c5b1418994be01ec575417394c601ec5774155945601ec55d413983ba076400e4117846e0a8a05ccb5d02722d9205ac0b9022e06240c7826d0169045e0078015017237c45d683b1050a34ac1308ef503c2248205cc011022e046400a80b904ea06540c4818f2a6902e614f8bb900ce0a6c94b8924801f025c14e80b90516003c14f81bd002a078c1ac8154827312e4344411f991a346a05cc097079a03c401289f502720f4400780990172047a09cc29d053e0ba409f411f823e091c15b870c823f0004588934b157d02e60078097053a0a7c0de855f0ac21914178863d09d21414157811e801f004404b829d053e0f34078951f077200940de81cd13ea02ec0d783c3002a26ac00781b901320f4432980b907e60ae42f485bd11de444c5c4827307d2174c0b982470272441492b921882e700040b9863f1d99073604b829d053e005417941bd804a077a0d7c6eb21ba51020d5cb25159a2d1c3da8b188323431c891916f22da014c850416d8a861772007c00f053905a60b486c30d9219ec3fa416982d21b1481787ff22a1051e7108b8b07f64982057cbd115c20c045fe40838806020a046c58906124592041c083028e344a041c08d015e009c1e7829f1452074c0b684cb013211ec3978379036a062c0c882b515a6020a0c8c0110132376c1a5839f085d062e02a8adf169e2b620b6c027011a02bc51481d300aa051c1e683cf0956040426194b71afa29142c9881b103a1da43ac81db15aa0d245704147811a02bc1e683cf002203247149607028e132c8c6809908f64fbc7e04147879a02341e780c9053a38a40088147055205b435a8ac906ee27620a3c3cd011a0f3c71480c9015e1f6c46d94a904a9049e5b089590c763032082c27b166209f406385b5153d03a614a83271ec613ec9038dda811b02bc074837500220c4418587db0592027c17a802709560404082917509861b7c3538327056a14e4046812727d5041600880af01d20c4418588db0fb60cfc164809f05ea0f3401383cf0202132c82c814701120ebc12a89830aca2a940824147852a015415a80350e36333429c40e991b60cfc00882c3013e0a7c14e826104ea19cc1438289013211e418689870996126c47a40af895602bc000814705ea03a20a3c0af053a0a7c1e683cf028d02be00895e708f602bc262918d023206448ff86fb03160f341e78e2907d2306c33189d9050a1602057c0112bce132408c8117004e040417a830b015e0a540698055056a00d46bb871b0a72049ca0f40af80220b2423d8015079a009c1e78089015e15941fd8105829609cc00a90770c5e4cac6cf956c815f1314264868503220f34008808908ea00541d7876107f600441648459002a04640b88027079e55541398533076e178403f81050c5e02bc3a5874f0fb21e240fb9007202250cc7194105802a4d641c987dd0f9e04142118ed2830f1b141aa4183a6b2390c6fd8e411c721b14221860e82ff01ec29c4155a932071a0a5c4832acd051e06480bf1a250516398829c8273005488590e71e0643d401c865a820b3eec7d980391d91020e03d824680731f5c3a88039010503665e4852281a312647e340c9850a38a2061c17f03bd02ce5598a3d12861362052c0a3052a256a051c1dd14a5024e34f9086809f295403d8ae0807f01541f08bed17ce5a74525403595c2051452a402d802206e46b08865006a045c08c802d031202cc0c785f5074e13ac0e0402d807e004401a8119037235840ba904f10ca00b417a804f230645fca47829d038e0bac27485731bca0e64194404f802200d40dc8d6110ca0a7408c811701a635dc1d382411a2500fe008802d08f500d6008802d08f600d40dc80bf1ac100d60dc8d610022219414e82f5026a523c0ba814b03be071cb0686cc805b0bd40dc8d611be62194703802d079e576c40e875910ca0bd48ed82ad1bb606e46b08e071be60054000825104c217d42898dea805b476c1568ddb002a34e46b683ad0bea071a000c139005a0c8c000950b009e21f426b881d0eb200fc5cb8cad006a2c9a01fc001009e0c8ca85887d09ae20743ac802d007e2e446538035164100fe01683230002542c027887d09ae207441f8759102e20243f681b9007e2e4c4858093171a319c5a893f9101a32f41ec80770305024e34b848f035648e4561403f86460004a85804f10fa135c40b880926660e04016881d0eb2206c3b481050ca600fc06e8b1f137a01ec91c8059035a) (ReplayFast.packedGroup 6 0x4182045c03f0076004400a88c7004a022cad0823913c23b8c03980c103463f14162920506d21e1c3dd835706a61ae418e8db5004a3b8cad08d8919e651f4193825281170f3c012803f2292000c01f8011007601c411082b103463f141b981a1090a344c02a855d00c2000c0ab8d471ae6059a01fc015007600fc012804100064d62025c4ed11b101060609358807f0f3c00a803b02461ffc0018ac1042e114a01dc03f04ae4d640258071056200fc02080251676100c1ff826d013e01e4831807319e61b24008809f00e65554164803b1e85020631483110c4101e61e295a08083004402580710562068c01f80bf052a279402e837304da332403882b10f32068c18883cf002e010447f815113ca018c02f82d1080601de1af893108e210fc1f080dd186a31dc0a6832d0ece031c90787ab155229f421d91cc807f012c03882b1118e027c1e78041053e0a6c03e927f06e6012474389e511fe2cec069806302c606340088311025201dc08681ef0512348c1d586d917ee00fa03bc29f0622012404f802507fe01dca3e848880ef4d6401a95a120c61b24039d0a922a5012e1e8821304420f3c59d907080270bd4000829d11de0c1418182f70e16004c2638b0e8043469c59540078272005c003804b095600842da801509b2537c40d88170ed2483c03b82f5002e005410e83af045e09fc0d6814c809700542078017000e008414e85b5001604e4025807300f2205c26c83af002a516c694854701660fc4188830f194901e600b80070b6a0054025920f00ef06f413e407383d219e2025c0150042001c00b8139009619e43a9920f037a48a2025c015002e0a740fd840f07aa01cc188830f14f602645428933145e012c14d407385ea001c3938021002a04e400b800b053a01cc6e481f9081e0f542da889f155e0c2ca50813d084e2a8448193870fda205c41d837306ea001426c85cd01ae1b246948ab680e716d410e954e8043001c00e8815002d001e14e802103d6001c039847a8043001c039847b0e6247fc0db81b50366001c1e78097053620f404c8073002e04e406e80111c5207e455886150c3a19ac04d84ab0106132c34e815f086e069c7228d8d0d6a063c10380b7004201d611783890209001e005829d000e2d0c03a800b000e2d0c03b829c800f0a740058007156601d403bc1eb0089001e14e829b002e04e403d8007013201d4158830f010101d639882f501e2025c1df9623041653e2003c017053a01cc14d800b0272337c097807505ea562404682a9192a01dc5d780071f024d5c33c4077818e0d7c09c81530e921d4c33c407580e6002c66f812f002e01ec09c814d0ed61d6433c407380e601d46cb800080eb01e403b81eb00e9020633c8759103a04b4641940f277a31fc3688b7c80f311e403bc0730016005c00a8139156619e43ab87530eb21eb4907881d00ee193c26d89490c0a135437680010956219caa886e503f213b4213808b0aed01de559808d084a320203ac643001e05143484073802e0074063800b1686116414d8257027211e4596807300021cac03a837128322d7c3e0836300ee483c3f0809916621d445a2934b287901d617a82f71ada2c32039c00b16862cb423c829b002e04e404c8ab9168a2c34683879d103e503c9de8189167d002e00b81390e4605cc0e684db102e208c90787cb001658a4000807300222cb497d8d0703f258945864073803a04e439184db103a1d6406380df00ee223c03988e911da205c907881b10a6200c00a8b3d0c6652fc97d886704f61bcc2db85b9010201e4112865d0bf202ac2eb807507820f344a940ab8c6654ec22f83a502621ce203cc63311d223b409c872309b6205c404881b100600546e680ab0bf2145403a85fb0bae2d1422f872f0dca22240d484ab091a2cfa03ac77f057a1d140988460801705cc09c872309b620743ac8817241e206c4298803002e0c2433c88ad1152073c5568633025637346e480ab11be490407385d70a2a01e403a94bf0aaa4bec1d282bd0fc216dc065800a839f31cc0b9801702721c8c26d881d0eb219e454088a70002205c9078011002e58940fc92fb153d07360b98017027207346eb881d0eb219e454f8c731502375c40b87ed241e206c42983090e464bec9a7839d1a722ab431994bf1b9107360e6801d002e031c0b98139276a011440b881d241e1d6406f821925f62cb20e6c01d02e61c8c00b813905ea2cb49da8b51102e483c3f692fb1a0e4d3c10e8b0d073a02ac69c8b3c837b08bc1d741898da22b2a0b9c55d002e16d409c954e824f0c2c0934155852a005a093c1e52c49045e1858010822328fc5bf93c917610136026857e814f0d240534017853a005c0888aed024e0a740aa8c270536228c5b18117095612c422486a91841045e03d8111022e308a0aac1270222308c576807b02aa305444941558536044414e84bd095e2d8c3688c20824f0a740888a61002f025c0088575002d044614d8127053a05540b9811100f6062425e84af15761b445744189824e073c088c12702aa04e40c4801d02220a8a0aac127027206240e68127053a0a6c451815500f6074425584b10379074609381cf831201ec2ae880d15c906f622486a915d1049e093855d027206f418a81cd969e296a0dec01d0af22b92093ca5f15d60774184823c82230c242ae831509ba)))) (q (q (ReplayFast.packedGroup 6 0x499409f401f890a032c063803b01ce052481f86c5038a14ac12b83690616037c1aa8171063a007a022c01104ea121412b800d00760f0c1cd83990c5e011414a8241048605b418c4045807612141e19077240a1e148f887870f761e243a79567053a0da41b9837500fe052c02280f182e20d5a03fc3c300fd011601d83c320ee147cab3800d05a2052c55283550b32070c18e85650b2d010601d81fd008a0104123407f859214c404e8d1d02ee01fc1a98357063a1ae4a848b4a81a300ec83b84770296179c8ce409b801a00ec3f38e67129e0c7c72d404d8c2e1694250400d802201341ff800c809f0adc097404d801a0f0c01d809b05360a7c1b4804d013e0b0c162837306ea45ec183812d01ae07dc3c387bb01a21214146828b02060c7496a835306aa268c02740d1860e00ec8bd812d01e1013600a829b04ee0f0c01d8e2903fa093c026409b801a0f0c01d825701360da414a801501a20b0c162808922f60c1c078c1f701ae02740a5862f0f0e05dc83f40d1807600341e18b3707820032059c7311561026e12b803b01360b0c8bd82c5001a0f0c04f830703ee1e1c41c827504c2035c23b809d20ee18bc42581991a42393c14e8289047e00ec00680d106320b8c059837b0e66105c0e48493092e31ba068c00d00760c34a2083ef18dd02ce162803b001a0f0c04f814b08ee0a74143830705860cfc0598319055e0b8407b814301a2125463740b38ca6182416b409b853a00341e1803b1c520ff40e3408d8e4a0dc2027c17904f21b140a0404d808a010412640458076088410f8e6110ba3ac2020c03b03fa088c884885d210900ae1818305035500360088041004a003401d8045013e0b0c0278257000606e4325830b06e60dd407881c5050e0a2445b82ed03de070426f802b0099013e0208025008a0b0c0988123001a04dc09e80b3090a4a6c6e1831d0ffe00ec04f89ab06ca1e0c8d2878904ee0c6414a91750056006c0468a29009e0f945ab809b0d8a3b940a0413f80763a4410a905e81670104012803b008a0b0c09881230ffe40fc063809f13560d943c291f10f0e20e4059413d807601040128045013e26ac16183650f0e20e40988123001a194c341855f0ffe04f414684cd0a9614fa09ec03b018e40fc0b580ca826f00ec0208025008a027c4d582c306ca1e148f88787107204c409182df0ffe031c81f80b388fe032a022c00d007604c40338041004a0b4c022800f016a071415d823f01650116006803b0262019c14a8041004a0b4c155800f016a01140c29190808b000401d812f043e0112098c3cd008104be002850b048d0106020812d802a000c01d860c8083010400840d780760fe204ec03b01ad0106055809f2aaa0bd4006827700760b1416183650f064694020829f06d20dcc1ba830b013a1214145828d020600ac01f87ff1d12119c0f6403f8076024c111803e81ff48441e94041815600ec161812d001a0a5400082c501fe3a2402040ff81fe36cc693944080830bd4020412d807602ac04f955505860d943c291f10f121f5416282df20ee039c23b814b24de362c3ff844f1b560fb40df412b829e04841f4859f1211041611f81f081e300ec0c98215188d039e07382150435039e01d8d0a801b003400840d7832a088c34d400d81ae003206fc03b207e031c5d280ca801b003416282c30536095c14e853d0076048c3ff8de6819700ec06540d7801a027c16282c30536095c14e8369061614f41e6809c81973a6410a9066818f00ec76e409d807626ac1b287870f7620e4017956720ee052c23b8355063a510474487ff034a1044ab491be801b0044006829b053a078404e80c705a6035c05a80ca81af0f34065c2570155031e01d85f90bd604544ec816108150276006803b0536027406080b5166d030614e81e1107a0a6c041847b2a6a058c09340b1924200a2006c01101620b1c1c880c1053a0a6c00a80b1058e26ac1b48257007635c40fb87870f76003492c8097038a2e2418e803b1ca604540c3841c801b0304058803b03620824006954081830a7405882c705520304023954081830a7414d80c1012e37c43ed832681830a6c12b8015135600ec6b881f70f121f543f3808a81670e4468940b183be1ec401280aba6b2022a04ec1df04ae009401d808b002a55547dc8364811b38140468e988127381474c8d4f1cb502369278e5a811700ec0494079826a2d52039c1c71a950106af580dc807f454c09b8f1480770f1401f9297002a00ec03983d1008101ce01f929700f2023401f9297002a022c1e88072811b00fc94b803b07a23b8a045c03b016200fc021929700223a1c90287870f76022c14e836907a208e4164958f0d8a47a41ab408b811600fc8f3805d252e0f3c0388289011a00040d1813f056208e400780b512be0d042be408d807602c40458289002200fc8f38063252e005414a83d1047210147e2879905920994ac786c5015d022e1e7803b1a260a6c13b885d212900fe00880151d0e00ec345803f01160b4c16889ab034610143cc837306d2023400189a5090a02248418a09081a344c13b87870f0a016c18e87bb14520f9404d83550d8a2d5c04e909a81373c1442e908a811b00fc046807987a201e2046c03b079e0054008803f0116023416981a306d20f444d580b121061e1c3dd915513c22e94039408d8a9e) (q (ReplayFast.packedGroup 6 0x471a026c3c10035011600681331faa06741b58ffe806700cc45e86c309ce0cf2004c00d00124042021c00d1c861b0c71e404181ca05ec6ef4009801a3cec0048fdf140240aa01fc00d1452100c0bd900e807b0aac11f825f037621b2010c2f526fa000200dc00d0022008414d829f062200f4743801b00860b248f3807d01a6017c93b84f3204e3ff41f190290d8a00d200dc00d0022008414f803d1d0e01c4188830b06e60bd41e2803f0036028424f8163025201046d9964b01ba0f842fb858f204d0106006829b00aa0ad401a80db0eae1d643c6881d045a1574052940f17e9006e010829f007e006c01e801106c20f14743837506e60a6c2f1899b02c6010463182890d021294504810309f60724b23815d0b510106006899b02c60044aaa8db3201a3ff479b8ed72c960db201fc011004200f41e29555053e231c038831106160bd49e0803f07c60034345805514520ad408989e103a61d8c2ae839315be1f3c5028dc90fb21444022403f801a231c9e0807103f2000c113805514521e3c08981d30eb61574529923117c900f60088021053e0c2c43c829f061600f40488401007e363c14f831105920b0c18581f9090a11ac1fd848b033613dc0c8403f853e00f41b98d8f05360a2c552403d853e0c2c43c83ff053e0c44185803d003605c41ba83730536178c0cf899b080203f40b180411412043401f96470242226c6c74041801a45ec14d827705120a3483b862f0d460fbc8d3823a807f0dd4504810d0a62020201ec00d007a0ffc018c00d0802015451481130aba2b7c529807b1c2605dc6fd4021806200440208129004100c6008803100820a541b98e87118e0dd40108361046609b405c82552a124ddc27d8503039216a401f91e70dfe018c0b1843908e100fe00888c704aa54247e2899b28fa1132010c03100820a54010826d078a001a010c011006200fc020829506e60dd412b827513ca127c02f805d00c6100c1f68cc900221e647e283c502a23a1c463801700e20bd402682c51dee0084b0983370e061c1448180ad01d90086006955502de11f40298061131a003428b87d123e2409c0108ea080c300347eb8fc3019a4022029c00d1fbe3f34066901a809b01dc1684041834600c201fc0610a76068a018c011007e0034008803105920b0c02090772ace1a8c751805308ed0106018801104ea014402088db0a75010614e828b006209d4023805103c63432018c011006200fe2428d8e8063003412b801104ea00fc16280412aaa00bc03f8031052a0c2c7d5956d20ee1a8c75183930ad61f3c6cf91a51c12347c1fb8c8e8063004401f82c5008201fc13a80a105ea000414e80bf00620264ad3804d056e28c466d8c88809b168445d8205129500c613a80bd017e02dc14e82c5063200c4045814f02564dcc2ee820307da0132045c00d056e1d0471f4031817a02dc2ca83190b4200c412f407f801a3ff201fc03f0022010401782d104ae03fc006956d2af6052ca8b86a280830ffc13a403f801a38ea01dc395126a0372006c015001900c6ac0829c803f28c4a6b811e801b003401d801f05360a7c13b803102be02ec04885f9004a045414280408063007c14f800d00760bd4018809107fe0044188830b05a20524aaa812d01ae0d949ac87830f12039c8d287d50ada0fb415a817f013500c600f829f05ea0da414d8277001a00ec0188d7100220c44185803f029237c416889ab00fe000c242935903ee1e0c8d2809302fe0ad203fc03b1ae201fc243826880ff26ac01d935903ee032c06380ab207e1e1c36287bb06ae0d540b8831d09c100fe01d8d712aaa04b40fb93590f06039c8d28485007d011646e8be48063007c14f82f5053609dc01d83c3025a0044188830b00620b240228485056a14e403d83c10b09011614f83c301ae04b41b98369053609dc01d90770c5e052c42e92050d461e1c12e87bb01e22a92018c01f053e0dd41e1812d05360044188830b0732035c1b982f5001a00ec168803103f20a341458b4b035e0ad42458cd50a720f0403d814680630f0c00f829b04ee0a7c01d90770c5e027442e84290d4604a4067401f801a095c00f8031017600949ac83ff011500c600f80bd017e09b412b800d007600c41ff8011061a4d6402281490d0e0b4405588db238901161888575061a003401d80e7051646241e9867f03c63434168403185ea007c05e80bf016e09b412b800d008a00449ac807f0a9e052416889ab015607e40c280d1052a000439283192a160b54100822b0b4200a401882b701ea25b2068c291053902ae006803b18e2032c6e380c700a640fa03fc25726b2011400f80bd017e02dc13680d701ce01fc14a828b06320b54100802903c655549ac800d00760d6407c802f03fe088c85d9153212e1b748a0407f808a095c008935901ce007c05e80bf00760a746f4883506e60dd418583d30416251429a800d18a20b42022c3ff003f095c006801f01760094055800d003e02ec012803b006f0f0459b401f84ae00ec0089359003e194c2ba8275038e090c01b8d71018e032c073855b0a3e05242828787207e174c41c9630806f194c12b803b0786559c83b862f006e48143c291f101a219fc6c7401f84ae00449ac800d007609d424280451ae2032c0738dc70ab605240e287830f0e0b443d087bb003e0c6416a8427054e) (ReplayFast.packedGroup 6 0x32d403d82708017002c00883cf00260a9494b94f88023004400c81e1001605d40098155006e030471480bf019e21ac13a84fb01e900de0098b368033002c93b801100321cc400581eb02aa47fc46d81b51c5202cc271811900d500660058011002600642fc8043022a055446d88f900d61934628916b05dd00660098e29007a0044009800b02ea02ec07988db07221f6c087806b04ea037c04a80e908f5002e0088013001614dc41e80190b46078494a80bf28fa24341934019801600440f09295002620f429b815503be057c71485eb00320254a3e80bf064d006606781610221002e009800b00220f3c3668155009e0254069400b802638a40088155002605d40fc963b00da00dc1e9801900161cc4467812521ba47fc21b8387039612ac201807504e9002e008815500da00dcb1d83d300320254009817508f6047c0d78c5128fa23e4248827508060f1c005899c803358ec0098011019601ac435801900d213f4025873101320494865838b13ba046c36983868097152427e84f10c42055c53f872f009500de009803680db004c0ef404f918e265c59d84fb064d00f60aa8010802705d4004401182ea0024008803d079e1a3c15280990002214400983671d0e09b4029809300e6030c03c850a807b00440ba8099001200044288e29019235f4089803d017e011c02780e7023900f60ba8009002200f44288e2902260ffc0ef80a10716032400080990626057c6be8e29009e078c07383310e1e02dc058403d82ea00244288e29022635f40008011013237048c4806d020603340274021878a035a008c17500420042009c0130021005e00b803d0021034613b80d1002102ce13b80b2820b005c08280108183004413b80c08193032400b40ef81de005a039c073002d047e0088277024d01e603c8010800f09dc003411b84ee063a005c2770015035600880d5002d04661a580108227071c00b411184ee102a087c39f002104362638016820714bc008400d801a204207fc2b3002103f6006811281f317a400840f791ae004207ac2771de903c613b8575002103b600689e281cf059400840e584ee223206fc2771b49036e987801081af0034b25405b80b60042069c277284d033e13b89d8819b55bc00840cb84ee567a063c2ad002102f6144801681730b0c00840af861a0042056c00d1fcd02ae0068ff2814b00347f840a1851a005a04ec00d1c55026e120801681270a1400b4091850e005a047c1190021022e0068fe4811300341164087801a3cda041c00d1c6502060068fec80fb00347fa4077801a08a2035c277041101960068e3e80c700348144061801a3fda02fc00d1c6901760068e4080af00348134053847e005a026c00d1fd501160068ffa80870b1c0084041801a3f5201fc00d200900c60069002805f003409940218012000414e8021054a00b42be8013050a08fc6a5834112bd004e74383cf053a344c89f8b3b13ca0a3c009402180120a740648e29062635f400080210afa21941818305068230ecacc8b1880430034689827704ae3efc7fa8021210e33b46ac83ed1fd500861ff8d128037003401040098012100c00d402185f2357200dc02f00360f3c01080310012020c00883111f9211ec09d959510ed00be00d802100620024041801106160c441b9802f031a010c0ab820e805f004400d83cf00420c2c24281f900620024041808f06220dcc17a92d51f92065c07e808904ea058c146810d2c8e003415a83c10a72122c03d8e13136238ca004c00d00360f3c0108031011e05c4008837306d2002483b95671c120d5c3de87d5007e0ffc02895552ada00bc1c9403f801a067c317811924de282c1da956c8013006c0108031011e0044188830b05ea00fc1ff80512aaa010c16280410012011402a85c50aba2b7c5e7806b14a5011602894928087017c168403f86160c440cf82c9008500c6006801b079e008401f8083004e0044188830b05ea0f04201847b00620fd483b862f2ada49bc1f48039191d00c601882b502fe001201fc00d0022013416482c500360f3c1e09555001200fcab38e4f2ada3a8c5008e13043a3caa01fc00d0022006c0108311009a0b1416483c12aaa010401383b700a60c2c1ba837303f200fc4a29551052a0a2c233925f091501060069003205a404c79e83a10a36010201fc011061602841e082c9058a17e40138311001200fc02280551452012405785c50aba074c6d7810f17a90116006801105920b141e0830b090a0f3c01785f9004e0dd41b982950a76567c564806508ce1a541f6925f234e0e5c02b86c91016011202bc00d1a8a38f47ee8fcb1a5a406201fc00d0266403c79986c9007e05ec14a800b1765014e00882c900360f3c010830b06220dd4029805d04ea05f430f861709a10136006801b079e01340088901004e01841618063008e0fb4043919f0236129c1c787d123e2015c0b491a70b31015e0068e41206240d4801902d00ae1b1a031c00d0022006c1e7802106160c44139804320ee393c23b956d099e3a8a021c00d0dca009c1e782f5090a09d415a80350a7201ec0218e4080c3003400d83cf00421b9400882d1005e017402f90771c12393c23b85df2ad9017e1ba83730d1a0a54145828d0092040a02ec01100360f3c010830b0622014c14a8017011238244f98111159d014e0068a290062))) (q (ReplayFast.packedGroup 5 0x1f7c1db884100bd01462ae8309015500060009602809f0004051404d8002062a01ac0010069012e000853880930004024404780020ad2022c0010911010e00084808083000402a403f8002281201ec001127500ee0008280806f0004514403380022b4a018c00100cd00be0008d72805b000414f402b80022952014c00115b100860008ade803f00045ea401b80022fd200cc00114a5005e000893e8027000449e401180022f92007c0011491002e0008ae0800f0004526400580420364000c00b07a2002c012800b079a0044002800b016a000405d80f302aa003c6f88175000e526413a4007a3221504695886b012a1242000c00b07a2004c0058025000a003c1e1817504ae001c000802d10ca15f4181870d060a03dc945401380160094002800f078605d412b81850002214405d8113054202fc003886501ee00aa003c2b1015a33b40034011800a077a003c08b00fa018405d81df0d8a00cc6cf80a509ce15a4290804d088602140404005800a002c04b800502aa00441b98007008e01440724011801600140a48117038a0dcc00880bf00b5004600583c3000a055406881490036153c06e8c350b6a553a003c00b078600140038154800b002c1e8800b078605240098851000200442808051015202f4029852b0136005c34386710d0614142cd80ed0ba6194c08082f5011e02bc00283ab072a00ec63b87c50ed216ec01b40178016214400883c300260144054809b012205d41308319011e03e41d38cd08023002c0a480110a1e1a1c000801305ea153c05c801704da0e1403f801f1911005e008800b0292143c343865310a20f0c0ba825704ea02f4029852b0ca2141407685d3000a0adc0c18082800b001401f90fd005d004600581c510a2004c0a482f50786153c0ba82570172006418c82d5084e005c33980010202499407680fb01ba34cc3e287c90f1a1dcc0448011006200fc0178041008a00cc0c087f88033002c00082f50a9e07e40c2950b011a3bac03b401380160f0c0098591029205d4428803d0d0e0ef4189831901c2031c09a80d500de17d400c8028807b002c0a483c30246000442880130b22140417a854f01c2010c2b080dd03ae54443e2878d011201dc0fc81050079010e005814900260f0c091800110a205d428082f50a9e0c4c18c801701ba075ca8887c50f1a022401ec07f072a01ec01bcaab06862a2a00cc09b04e9004e00080130016542c0a483c30d0e048c04c817505ea153c07880dd2a221f143c6808900fe0adc2a582dd01fe13341228d2301dd004e00583cd00160f0c0a4800105ea153c091950b0632036c06e95110f8a1e34044807f0023) (q (ReplayFast.packedGroup 4 0x27c0f5802d0046001402483e2800b00b40118df10089000e0168001013e002401281eb022e0dd417a8003005a0f0c4d5854f008e001401a86e511121b7c8ba84ab0d2a001c00581d50095002e0208159008d001e020804f0042007c00d803f0d7a203403d815b091e466402c400580ae01fc36280628007000404f83cd00110006000802700620f4401380030d990006000800507a200c2002c3cd000300b402080070062000404c8537007600dc93b80fd0aba00bc0434001800e00040188005006a003409c80710082002c01089410051002e0168041054a00cc04a83150026005c00f80a7006e078440786fb021a27946a384ab0d120042002c02d00623a1c152868f0e62041cb118905008651d400240078082001c04c8139001e002c00c400f82720054026400d8082006409c800b969e003a003c007003a002c00381dd0099002e003801d079e001c0008e29012600b40208107006e074c393800b097a0f1c01e84cb08060fa4014847d03fa16cc20a8b51292e003401c8cea800f010400083cf1c52024c003801500a2006200ac0410e4e01ec18a8b510021001e016804103b20054083803700a600ac25e93bd08f2206c40e8125000e1da441f810901c603ac00782250215014e020872700f6019402e84f516a2027406283c90f2a) (ReplayFast.packedGroup 0 0x2027c0048003005a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35138 : (runProg 6 (evenMask 217) (s35138,get4 s35138 0) p35138).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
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
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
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
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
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
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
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
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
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
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h26 h44 h48 h76 h82 h84 h88 h94 h100 h102 h104 h106
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s35138 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3718,(R (R Z7245 u82 82) u94 94),(R u1 Z4 1)⟩,⟨Z960,Z4708,Z960,Z960⟩,⟨(R u104 (R u102 Z1964 102) 104),(R (R Z5423 u26 26) u103 103),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z2977,Z6719,Z2977,Z2977⟩⟩,⟨⟨(R u1 Z200 1),(R Z3978 u72 72),(R Z7429 u44 44),(R u1 Z200 1)⟩,⟨(R Z1154 u24 24),(R (R Z4835 u72 72) u120 120),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2302,(R Z5650 u120 120),Z2302,Z2302⟩,⟨Z3114,(R Z6831 u94 94),Z3114,Z3114⟩⟩,⟨⟨Z459,(R Z4136 u26 26),(R Z7679 u44 44),Z459⟩,⟨Z1404,(R (R Z4977 u26 26) u76 76),Z1404,Z1404⟩,⟨(R u113 Z2533 113),Z6000,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3252 127),Z6979,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z694,(R (R Z4412 u26 26) u120 120),Z694,Z694⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5130 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2743 113),Z6416,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3467,Z7133,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3763,(R Z7282 u82 82),(R u65 Z29 65)⟩,⟨(R u20 Z985 20),(R (R Z4746 u72 72) u76 76),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z2090,Z5501,Z2090,Z2090⟩,⟨(R Z3012 u106 106),(R Z6743 u44 44),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z247,(R (R Z4020 u72 72) u103 103),(R Z7479 u44 44),Z247⟩,⟨Z1235,(R (R Z4881 u72 72) u103 103),Z1235,Z1235⟩,⟨Z2342,(R Z5730 u103 103),Z2342,Z2342⟩,⟨(R u63 Z3140 63),Z6870,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4182,(R Z7722 u94 94),(R (R Z509 u76 76) u106 106)⟩,⟨Z1455,(R Z5007 u76 76),Z1455,Z1455⟩,⟨(R u49 Z2549 49),(R Z6104 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3269 63),(R Z7029 u44 44),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z723 u94 94),(R Z4484 u103 103),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1783,(R Z5171 u103 103),Z1783,Z1783⟩,⟨(R u102 Z2789 102),(R Z6496 u94 94),(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3553,Z7168,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3830,(R Z7321 u94 94),(R u65 Z62 65)⟩,⟨Z1052,(R (R Z4785 u26 26) u72 72),Z1052,Z1052⟩,⟨Z2143,(R (R Z5534 u26 26) u103 103),Z2143,Z2143⟩,⟨(R u127 Z3049 127),(R Z6762 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4062 u76 76),Z7620,(R Z294 u72 72)⟩,⟨Z1287,(R Z4909 u76 76),Z1287,Z1287⟩,⟨(R Z2373 u38 38),(R (R (R Z5820 u103 103) u106 106) u120 120),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3191,(R Z6896 u44 44),Z3191,Z3191⟩⟩,⟨⟨Z573,Z4308,Z7756,Z573⟩,⟨Z1503,(R Z5050 u76 76),Z1503,Z1503⟩,⟨(R u113 Z2624 113),(R Z6172 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3323,(R Z7057 u94 94),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z750 79),(R Z4528 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 (R u100 Z1855 100) 104),(R Z5335 u26 26),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R (R Z2855 u103 103) u120 120),Z6568,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,⟨Z3614,(R (R Z7191 u82 82) u94 94),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3876,(R Z7357 u44 44),(R u65 Z117 65)⟩,⟨Z1085,(R Z4811 u72 72),Z1085,Z1085⟩,⟨(R (R Z2214 u44 44) u47 47),(R (R Z5578 u26 26) u120 120),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R Z3094 u44 44),Z6790,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4098 u76 76),(R Z7647 u44 44),(R (R Z379 u24 24) u40 40)⟩,⟨Z1370,(R Z4951 u76 76),Z1370,Z1370⟩,⟨(R u49 Z2511 49),(R Z5866 u120 120),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R Z3226 u94 94),(R Z6921 u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z647 79),Z4362,(R Z7836 u44 44),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5099 u120 120),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u100 Z2687 100),Z6248,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3417,Z7108,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z787 79),(R Z4648 u103 103),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1905 102),(R Z5391 u103 103),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2930 49),Z6664,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3651,(R Z7225 u82 82),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3733,(R Z7249 u82 82),(R u1 Z12 1)⟩,⟨(R Z964 u84 84),(R Z4728 u120 120),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u102 Z1968 102),Z5441,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z2987 u26 26),Z6725,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u1 Z211 1),(R Z3990 u72 72),Z7433,(R u1 Z211 1)⟩,⟨(R u88 Z1159 88),(R (R Z4841 u72 72) u103 103),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2315,(R Z5660 u120 120),Z2315,Z2315⟩,⟨Z3118,(R Z6836 u94 94),Z3118,Z3118⟩⟩,⟨⟨Z472,Z4144,Z7685,Z472⟩,⟨(R u20 Z1414 20),(R (R Z4983 u76 76) u103 103),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u113 Z2537 113),Z6020,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3256 127),(R Z6988 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z702,Z4424,Z702,Z702⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5136,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2753,Z6440,Z2753,Z2753⟩,⟨Z3495,Z7146,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3771,(R (R Z7286 u44 44) u82 82),(R u65 Z34 65)⟩,⟨(R (R u20 Z992 20) u24 24),(R Z4752 u72 72),(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨Z2104,(R Z5510 u26 26),Z2104,Z2104⟩,⟨(R Z3016 u106 106),(R Z6748 u82 82),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z268,(R (R Z4037 u72 72) u120 120),Z7485,Z268⟩,⟨(R Z1260 u26 26),(R (R Z4887 u72 72) u106 106),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2347,(R (R Z5735 u106 106) u120 120),Z2347,Z2347⟩,⟨(R u127 Z3153 127),(R Z6876 u44 44),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4257 u26 26),(R (R Z7726 u44 44) u94 94),(R u15 Z513 15)⟩,⟨Z1470,(R (R (R Z5029 u76 76) u103 103) u106 106),Z1470,Z1470⟩,⟨(R u113 Z2569 113),Z6124,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3273 63),Z7034,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4496,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1791,(R Z5176 u106 106),Z1791,Z1791⟩,⟨(R u102 Z2799 102),(R (R Z6516 u44 44) u94 94),(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3561,(R Z7173 u82 82),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3847,Z7333,(R u65 Z68 65)⟩,⟨Z1063,(R (R Z4791 u72 72) u103 103),Z1063,Z1063⟩,⟨Z2153,(R Z5541 u26 26),Z2153,Z2153⟩,⟨(R u127 Z3057 127),(R Z6768 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4067 u26 26) u76 76),(R Z7626 u44 44),(R u15 Z309 15)⟩,⟨Z1330,(R Z4916 u76 76),Z1330,Z1330⟩,⟨(R u102 Z2394 102),(R Z5831 u103 103),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3197,(R Z6901 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R Z588 u44 44),Z4320,(R Z7760 u44 44),(R Z588 u44 44)⟩,⟨Z1510,(R Z5074 u26 26),Z1510,Z1510⟩,⟨(R u113 Z2635 113),(R (R Z6192 u82 82) u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3327,(R Z7063 u44 44),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z757 79),Z4545,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1859 100),(R Z5345 u106 106),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2881 u24 24),Z6588,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3618,(R (R Z7197 u44 44) u82 82),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3883,Z7361,(R u65 Z128 65)⟩,⟨Z1095,(R (R Z4815 u26 26) u72 72),Z1095,Z1095⟩,⟨Z2225,(R (R Z5585 u26 26) u120 120),Z2225,Z2225⟩,⟨Z3099,Z6815,Z3099,Z3099⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4109 u76 76) u120 120),(R Z7655 u44 44),(R u1 Z423 1)⟩,⟨Z1382,(R Z4961 u76 76),Z1382,Z1382⟩,⟨(R u49 Z2520 49),(R Z5934 u44 44),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3232 63),Z6930,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4370 u26 26),Z7841,(R u79 Z658 79)⟩,⟨Z1606,(R Z5103 u26 26),Z1606,Z1606⟩,⟨(R u49 Z2706 49),Z6272,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3434,Z7115,Z3434,Z3434⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4656 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5398 u106 106),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u113 Z2946 113),(R Z6680 u44 44),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3668,(R Z7229 u82 82),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3745,(R Z7254 u82 82),(R u65 Z21 65)⟩,⟨Z969,(R (R Z4736 u72 72) u76 76),Z969,Z969⟩,⟨Z1990,Z5462,Z1990,Z1990⟩,⟨(R Z2991 u26 26),Z6729,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z225 65),(R Z3998 u72 72),(R Z7441 u94 94),(R u65 Z225 65)⟩,⟨Z1167,(R (R Z4851 u72 72) u103 103),Z1167,Z1167⟩,⟨Z2326,(R (R Z5690 u106 106) u120 120),Z2326,Z2326⟩,⟨Z3122,Z6842,Z3122,Z3122⟩⟩,⟨⟨(R Z483 u26 26),(R Z4160 u103 103),(R (R Z7692 u44 44) u94 94),(R Z483 u26 26)⟩,⟨Z1433,(R Z4990 u76 76),Z1433,Z1433⟩,⟨Z2541,(R Z6036 u82 82),Z2541,Z2541⟩,⟨(R u127 Z3261 127),(R Z6996 u44 44),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z710,Z4448,Z710,Z710⟩,⟨(R (R Z1734 u36 36) u38 38),Z5143,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2774 u38 38),Z6456,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3517,Z7160,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3813,(R Z7290 u82 82),(R u1 Z38 1)⟩,⟨Z1025,(R Z4756 u72 72),Z1025,Z1025⟩,⟨Z2125,(R Z5519 u26 26),Z2125,Z2125⟩,⟨(R u63 Z3023 63),(R (R Z6753 u82 82) u94 94),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z273 u38 38),(R Z4042 u72 72),(R Z7578 u94 94),(R Z273 u38 38)⟩,⟨Z1267,(R Z4897 u72 72),Z1267,Z1267⟩,⟨(R u48 Z2352 48),(R Z5744 u120 120),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3164 127),Z6881,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4264,(R Z7730 u94 94),(R u15 Z525 15)⟩,⟨Z1492,(R (R Z5036 u76 76) u106 106),Z1492,Z1492⟩,⟨(R u113 Z2575 113),Z6140,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3297 127),(R (R Z7042 u82 82) u94 94),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4508,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R Z1817 u103 103),(R Z5191 u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u63 Z2811 63),(R Z6528 u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3579,(R Z7178 u82 82),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3859,Z7341,(R u1 Z91 1)⟩,⟨Z1072,(R (R Z4796 u72 72) u120 120),Z1072,Z1072⟩,⟨(R Z2157 u44 44),(R (R Z5564 u26 26) u103 103),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3068,Z6776,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z320 15),(R Z4076 u76 76),(R Z7633 u94 94),(R u15 Z320 15)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z4938 u26 26) u76 76),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u48 Z2470 48),(R Z5842 u106 106),(R u48 Z2470 48),(R u48 Z2470 48)⟩,⟨Z3201,(R Z6907 u82 82),Z3201,Z3201⟩⟩,⟨⟨Z618,(R Z4342 u106 106),Z7765,Z618⟩,⟨Z1520,(R Z5081 u106 106),Z1520,Z1520⟩,⟨Z2652,(R Z6212 u82 82),Z2652,Z2652⟩,⟨Z3380,(R Z7071 u94 94),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z761 15),Z4552,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 (R u100 Z1863 100) 104),Z5351,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6608,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3635,(R Z7201 u82 82),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z141,Z3914,(R Z7389 u44 44),Z141⟩,⟨Z1112,(R (R Z4821 u26 26) u72 72),Z1112,Z1112⟩,⟨Z2237,(R Z5605 u120 120),Z2237,Z2237⟩,⟨Z3106,Z6821,Z3106,Z3106⟩⟩,⟨⟨(R u65 Z437 65),(R Z4114 u76 76),Z7663,(R u65 Z437 65)⟩,⟨Z1392,(R (R Z4966 u26 26) u76 76),Z1392,Z1392⟩,⟨(R u113 Z2525 113),(R Z5964 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3237 63),(R Z6941 u44 44),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z671,(R (R Z4391 u26 26) u103 103),(R Z7846 u44 44),Z671⟩,⟨(R Z1631 u24 24),(R Z5109 u26 26),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2717 49),Z6292,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3455,(R (R Z7123 u44 44) u94 94),Z3455,Z3455⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4668 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1956 102),(R Z5405 u120 120),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2955 113),Z6696,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3686,(R Z7234 u82 82),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,(R Z7268 u82 82),(R u65 Z25 65)⟩,⟨(R u20 Z978 20),(R (R Z4740 u72 72) u76 76),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2083,(R Z5489 u106 106),Z2083,Z2083⟩,⟨Z3002,(R Z6737 u94 94),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z237 65),(R Z4005 u72 72),Z7451,(R u65 Z237 65)⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u120 120),(R (R Z4856 u72 72) u120 120),(R (R u88 (R Z1230 u84 84) 88) u120 120),(R (R u88 (R Z1230 u84 84) 88) u120 120)⟩,⟨Z2330,Z5707,Z2330,Z2330⟩,⟨(R u63 Z3128 63),Z6846,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z502,Z4170,(R Z7696 u94 94),Z502⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5000 u76 76),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u49 Z2545 49),Z6080,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3265 63),Z7000,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z719,(R Z4460 u120 120),Z719,Z719⟩,⟨(R u102 (R u100 Z1750 100) 102),(R (R Z5165 u103 103) u106 106),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R Z2778 u38 38),(R Z6476 u44 44),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3536,(R Z7164 u44 44),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,Z7297,(R u1 Z42 1)⟩,⟨Z1045,(R Z4763 u72 72),Z1045,Z1045⟩,⟨(R Z2134 u106 106),(R Z5527 u26 26),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3031 63),(R Z6758 u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z290,(R Z4050 u76 76),(R Z7592 u44 44),Z290⟩,⟨Z1282,(R Z4905 u76 76),Z1282,Z1282⟩,⟨(R u48 Z2360 48),(R Z5751 u120 120),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3177,Z6889,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z555 79),(R Z4302 u120 120),Z7742,(R u79 Z555 79)⟩,⟨(R Z1496 u94 94),(R (R Z5041 u76 76) u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2610 49),Z6160,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3319,(R Z7049 u82 82),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z746 79),(R Z4523 u103 103),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5329 u26 26),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u63 Z2824 63),Z6548,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3596,(R Z7185 u82 82),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3866,(R (R Z7348 u44 44) u94 94),(R u1 Z103 1)⟩,⟨Z1081,(R Z4801 u72 72),Z1081,Z1081⟩,⟨Z2189,(R (R (R Z5569 u26 26) u106 106) u120 120),Z2189,Z2189⟩,⟨Z3082,(R Z6782 u94 94),Z3082,Z3082⟩⟩,⟨⟨Z354,(R (R Z4092 u76 76) u103 103),(R Z7639 u94 94),Z354⟩,⟨Z1357,(R (R Z4944 u76 76) u103 103),Z1357,Z1357⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),(R (R Z5851 u106 106) u120 120),(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨Z3215,(R Z6913 u82 82),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z633 15),(R Z4357 u120 120),Z7785,(R u15 Z633 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5087,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u20 Z2660 20),(R Z6228 u82 82),(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3395,Z7097,Z3395,Z3395⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R Z4632 u103 103),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1886,(R Z5366 u106 106),Z1886,Z1886⟩,⟨(R u49 Z2921 49),Z6624,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3642,(R Z7221 u82 82),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3954,Z7396,(R u20 Z155 20)⟩,⟨Z1145,(R Z4827 u72 72),Z1145,Z1145⟩,⟨(R u100 Z2276 100),(R (R Z5635 u106 106) u120 120),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3110,Z6827,Z3110,Z3110⟩⟩,⟨⟨(R u65 Z447 65),Z4128,Z7674,(R u65 Z447 65)⟩,⟨Z1400,(R (R (R Z4972 u26 26) u76 76) u106 106),Z1400,Z1400⟩,⟨(R u113 Z2529 113),(R Z5985 u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3248 127),Z6970,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z689,(R Z4404 u26 26),Z7852,Z689⟩,⟨(R Z1655 u94 94),(R Z5114 u26 26),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2732 113),Z6340,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3462,Z7128,Z3462,Z3462⟩⟩,⟨⟨Z917,Z4692,Z917,Z917⟩,⟨(R u102 Z1960 102),(R Z5415 u120 120),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2965,Z6713,Z2965,Z2965⟩,⟨Z3704,(R (R Z7238 u82 82) u94 94),Z3704,Z3704⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3719,(R (R Z7246 u82 82) u94 94),(R u1 Z5 1)⟩,⟨Z961,(R Z4722 u120 120),Z961,Z961⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R Z5424 u26 26) u106 106),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z2979,(R Z6720 u94 94),Z2979,Z2979⟩⟩,⟨⟨(R u1 Z201 1),(R Z3980 u72 72),Z7430,(R u1 Z201 1)⟩,⟨Z1155,(R Z4836 u72 72),Z1155,Z1155⟩,⟨Z2303,(R Z5651 u120 120),Z2303,Z2303⟩,⟨Z3115,(R Z6833 u94 94),Z3115,Z3115⟩⟩,⟨⟨Z460,Z4138,(R Z7680 u44 44),Z460⟩,⟨(R u20 Z1411 20),(R (R Z4978 u26 26) u76 76),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u113 Z2534 113),Z6008,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3253 127),Z6981,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z695,(R Z4418 u26 26),Z695,Z695⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5131 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2744 113),Z6420,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3488,Z7134,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3764,(R (R Z7283 u44 44) u82 82),(R u65 Z30 65)⟩,⟨(R u20 Z986 20),(R (R (R Z4748 u72 72) u76 76) u120 120),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2095,(R Z5506 u120 120),Z2095,Z2095⟩,⟨Z3013,Z6744,Z3013,Z3013⟩⟩,⟨⟨Z249,(R (R Z4024 u72 72) u106 106),(R Z7480 u44 44),Z249⟩,⟨Z1247,(R (R Z4883 u72 72) u106 106),Z1247,Z1247⟩,⟨Z2343,(R Z5731 u103 103),Z2343,Z2343⟩,⟨Z3149,Z6873,Z3149,Z3149⟩⟩,⟨⟨(R Z510 u106 106),Z4184,(R (R Z7723 u44 44) u94 94),(R Z510 u106 106)⟩,⟨Z1456,(R (R Z5009 u76 76) u120 120),Z1456,Z1456⟩,⟨(R u49 Z2550 49),Z6108,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7031,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4486 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1785,(R Z5172 u106 106),Z1785,Z1785⟩,⟨(R u102 Z2796 102),(R Z6500 u94 94),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3557,Z7169,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3831,Z7322,(R u65 Z63 65)⟩,⟨Z1053,(R Z4786 u72 72),Z1053,Z1053⟩,⟨Z2144,(R (R Z5535 u26 26) u106 106),Z2144,Z2144⟩,⟨(R u127 Z3050 127),(R Z6763 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4064 u76 76),Z7621,(R u15 Z302 15)⟩,⟨Z1317,(R Z4910 u76 76),Z1317,Z1317⟩,⟨(R u102 Z2382 102),(R (R Z5821 u103 103) u106 106),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3194,Z6898,Z3194,Z3194⟩⟩,⟨⟨Z579,Z4312,Z7757,Z579⟩,⟨Z1504,(R (R Z5054 u76 76) u120 120),Z1504,Z1504⟩,⟨(R u113 Z2632 113),(R Z6176 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3324,Z7058,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z751 79),Z4536,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R (R Z5337 u26 26) u120 120),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨Z2860,Z6572,Z2860,Z2860⟩,⟨Z3615,(R Z7192 u82 82),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3879,Z7358,(R u65 Z118 65)⟩,⟨Z1086,(R Z4812 u72 72),Z1086,Z1086⟩,⟨Z2217,(R Z5579 u26 26),Z2217,Z2217⟩,⟨(R Z3095 u44 44),Z6791,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z406,(R Z4100 u76 76),Z7648,Z406⟩,⟨Z1371,(R (R Z4952 u26 26) u76 76),Z1371,Z1371⟩,⟨(R u49 Z2514 49),Z5868,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R Z3227 u94 94),Z6922,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z648 79),Z4364,Z7837,(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5100,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2695 u84 84) u120 120),Z6256,(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩,⟨Z3418,Z7112,Z3418,Z3418⟩⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u112 112),(R Z4652 u106 106),(R (R (R Z810 u72 72) u76 76) u112 112),(R (R (R Z810 u72 72) u76 76) u112 112)⟩,⟨(R u102 Z1906 102),(R (R Z5394 u103 103) u120 120),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2932 49),Z6668,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3661,(R Z7226 u82 82),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3735,(R Z7251 u82 82),(R u1 Z18 1)⟩,⟨(R Z965 u84 84),Z4732,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u102 Z1969 102),(R Z5446 u103 103),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2988 u26 26),(R Z6726 u44 44),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z3993 u26 26) u72 72),(R Z7434 u94 94),(R u1 Z212 1)⟩,⟨(R u88 Z1161 88),(R (R Z4842 u72 72) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2317 u47 47),Z5661,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3119,(R Z6837 u94 94),Z3119,Z3119⟩⟩,⟨⟨Z474,Z4145,Z7687,Z474⟩,⟨Z1421,(R (R Z4984 u76 76) u106 106),Z1421,Z1421⟩,⟨(R u113 Z2538 113),Z6024,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3257 127),(R Z6989 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z704,Z4428,Z704,Z704⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5137,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2755,Z6444,Z2755,Z2755⟩,⟨Z3496,(R Z7147 u44 44),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z35,Z3773,(R Z7287 u82 82),Z35⟩,⟨(R (R u20 Z995 20) u24 24),(R Z4753 u72 72),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z2107,(R (R Z5513 u26 26) u103 103),Z2107,Z2107⟩,⟨(R Z3017 u106 106),(R Z6749 u82 82),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4038 u72 72) u120 120),(R Z7567 u94 94),(R Z269 u38 38)⟩,⟨Z1262,(R (R Z4888 u72 72) u106 106),Z1262,Z1262⟩,⟨Z2348,(R Z5736 u106 106),Z2348,Z2348⟩,⟨(R u127 Z3154 127),(R Z6877 u44 44),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4258 u26 26),(R Z7727 u94 94),(R u15 Z517 15)⟩,⟨Z1471,(R (R Z5030 u76 76) u103 103),Z1471,Z1471⟩,⟨(R u113 Z2570 113),(R Z6128 u94 94),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z7037 u82 82),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4502 u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1799 100),(R Z5177 u106 106),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2801 u120 120),(R Z6520 u94 94),(R Z2801 u120 120),(R Z2801 u120 120)⟩,⟨Z3572,(R Z7175 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3848,(R Z7338 u44 44),(R u65 Z70 65)⟩,⟨Z1064,(R (R Z4792 u72 72) u106 106),Z1064,Z1064⟩,⟨Z2154,(R (R (R Z5559 u26 26) u103 103) u106 106),Z2154,Z2154⟩,⟨(R u127 Z3061 127),Z6769,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4068 u26 26) u76 76),Z7629,(R u15 Z314 15)⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z4918 u76 76) u120 120),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z5837 u103 103),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3198,(R Z6902 u82 82),Z3198,Z3198⟩⟩,⟨⟨(R Z589 u44 44),Z4322,(R Z7761 u44 44),(R Z589 u44 44)⟩,⟨Z1514,Z5075,Z1514,Z1514⟩,⟨(R u113 Z2636 113),(R Z6196 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3372,Z7064,Z3372,Z3372⟩⟩,⟨⟨Z758,Z4546,Z758,Z758⟩,⟨(R u100 Z1860 100),Z5347,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6592,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3619,(R Z7198 u82 82),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3884,Z7371,(R u65 Z129 65)⟩,⟨Z1096,(R (R (R Z4818 u26 26) u72 72) u103 103),Z1096,Z1096⟩,⟨Z2229,(R Z5586 u26 26),Z2229,Z2229⟩,⟨Z3100,Z6817,Z3100,Z3100⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4110 u76 76) u120 120),Z7657,(R u1 Z424 1)⟩,⟨Z1388,(R (R Z4963 u76 76) u120 120),Z1388,Z1388⟩,⟨(R u49 Z2521 49),Z5942,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u63 Z3233 63),(R Z6935 u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4372 u26 26),(R Z7843 u44 44),(R u79 Z659 79)⟩,⟨(R Z1628 u24 24),(R Z5104 u26 26),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2707 49),(R Z6276 u44 44),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3436,Z7116,Z3436,Z3436⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4661 u106 106) u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R Z5400 u106 106) u120 120),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u113 Z2947 113),(R Z6684 u44 44),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3670,(R Z7230 u82 82),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3746,(R Z7255 u82 82),(R u65 Z22 65)⟩,⟨(R u20 Z972 20),(R (R (R Z4737 u26 26) u72 72) u76 76),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R (R Z1998 u40 40) u47 47),(R (R Z5481 u103 103) u106 106),(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨Z2992,(R Z6731 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z226 65),(R Z4000 u72 72),(R Z7442 u94 94),(R u65 Z226 65)⟩,⟨Z1181,(R (R Z4852 u72 72) u106 106),Z1181,Z1181⟩,⟨Z2327,(R Z5692 u106 106),Z2327,Z2327⟩,⟨Z3123,(R Z6843 u44 44),Z3123,Z3123⟩⟩,⟨⟨(R Z484 u26 26),(R Z4162 u106 106),(R Z7693 u94 94),(R Z484 u26 26)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z4991 u76 76),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u49 Z2542 49),Z6040,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3262 127),Z6997,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z712,Z4450,Z712,Z712⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5145 u120 120),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2775,Z6460,Z2775,Z2775⟩,⟨Z3521,Z7161,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3814,(R Z7291 u82 82),(R u1 Z39 1)⟩,⟨Z1031,(R Z4757 u72 72),Z1031,Z1031⟩,⟨(R Z2130 u106 106),(R Z5520 u26 26),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3024 63),(R Z6754 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z281,(R Z4044 u72 72),(R Z7585 u94 94),Z281⟩,⟨Z1268,(R (R Z4901 u72 72) u120 120),Z1268,Z1268⟩,⟨Z2354,Z5745,Z2354,Z2354⟩,⟨(R u127 Z3165 127),Z6882,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4282 u103 103),(R Z7731 u94 94),(R u15 Z531 15)⟩,⟨Z1493,(R (R Z5037 u76 76) u106 106),Z1493,Z1493⟩,⟨(R Z2593 u82 82),Z6148,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R (R Z3316 u112 112) u120 120),(R Z7043 u82 82),(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨(R u79 Z742 79),Z4512,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5192,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u63 Z2814 63),(R Z6532 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3589,(R Z7180 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3860,Z7342,(R u1 Z92 1)⟩,⟨Z1074,(R Z4797 u72 72),Z1074,Z1074⟩,⟨(R Z2158 u44 44),(R (R Z5565 u26 26) u103 103),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3071,Z6777,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z340 79),(R Z4077 u76 76),(R Z7635 u94 94),(R u79 Z340 79)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z4939 u76 76),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),(R (R Z5844 u106 106) u120 120),(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48)⟩,⟨Z3208,(R Z6908 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z621 15),(R Z4344 u106 106),Z7766,(R u15 Z621 15)⟩,⟨(R Z1521 u26 26),Z5083,(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u20 Z2654 20),(R (R Z6216 u44 44) u82 82),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3392,Z7072,Z3392,Z3392⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R (R Z4621 u103 103) u106 106),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u100 Z1868 100),(R Z5360 u120 120),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2912,(R Z6612 u44 44),Z2912,Z2912⟩,⟨Z3637,(R Z7215 u82 82),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3915,(R Z7391 u44 44),(R u20 Z147 20)⟩,⟨(R u88 Z1118 88),(R (R (R Z4823 u26 26) u72 72) u120 120),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2238,Z5606,Z2238,Z2238⟩,⟨Z3107,(R Z6824 u44 44),Z3107,Z3107⟩⟩,⟨⟨(R u65 Z440 65),(R Z4116 u76 76),Z7664,(R u65 Z440 65)⟩,⟨Z1393,(R (R Z4967 u26 26) u76 76),Z1393,Z1393⟩,⟨(R u113 Z2526 113),Z5968,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3238 63),Z6942,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z686,(R (R Z4392 u26 26) u103 103),(R Z7847 u44 44),Z686⟩,⟨(R u88 Z1649 88),(R Z5110 u26 26),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2719 49),Z6312,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3456,(R Z7125 u94 94),Z3456,Z3456⟩⟩,⟨⟨(R u20 Z876 20),(R Z4672 u106 106),(R u20 Z876 20),(R u20 Z876 20)⟩,⟨(R u102 Z1957 102),(R Z5409 u120 120),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2956 113),Z6700,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3697,(R Z7235 u82 82),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3760,(R Z7269 u82 82),(R u65 Z26 65)⟩,⟨(R u20 Z979 20),(R (R (R Z4743 u72 72) u76 76) u103 103),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2084,(R (R Z5491 u106 106) u120 120),Z2084,Z2084⟩,⟨Z3004,Z6738,Z3004,Z3004⟩⟩,⟨⟨(R u65 Z238 65),(R Z4006 u72 72),Z7452,(R u65 Z238 65)⟩,⟨(R (R u88 (R (R Z1231 u72 72) u84 84) 88) u120 120),(R Z4857 u72 72),(R (R u88 (R (R Z1231 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1231 u72 72) u84 84) 88) u120 120)⟩,⟨Z2331,(R (R Z5725 u103 103) u106 106),Z2331,Z2331⟩,⟨(R u63 Z3136 63),Z6847,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R Z506 u76 76),Z4172,(R Z7709 u94 94),(R Z506 u76 76)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5001 u76 76),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u49 Z2546 49),(R Z6084 u44 44),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3266 63),Z7026,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z720 u94 94),Z4464,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z5166 u103 103),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R Z2779 u38 38),Z6480,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3540,(R Z7165 u44 44),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3826,Z7303,(R u1 Z43 1)⟩,⟨Z1046,(R (R Z4765 u72 72) u120 120),Z1046,Z1046⟩,⟨Z2135,(R (R Z5529 u26 26) u120 120),Z2135,Z2135⟩,⟨(R u63 Z3036 63),(R (R Z6759 u44 44) u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4052 u76 76),Z7594,(R u102 Z291 102)⟩,⟨Z1283,(R Z4906 u76 76),Z1283,Z1283⟩,⟨(R u48 Z2361 48),Z5752,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3182,(R Z6890 u94 94),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z556 79),(R Z4304 u120 120),(R Z7743 u44 44),(R u79 Z556 79)⟩,⟨(R Z1497 u94 94),(R Z5042 u76 76),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2621 113),Z6164,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3320,(R Z7050 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z747 79),(R Z4524 u103 103),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R (R Z5332 u26 26) u103 103),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u63 Z2826 63),(R Z6552 u44 44),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3602,(R Z7186 u82 82),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3869,(R Z7350 u94 94),(R u1 Z104 1)⟩,⟨Z1082,(R (R Z4805 u72 72) u103 103),Z1082,Z1082⟩,⟨Z2203,(R (R Z5570 u26 26) u106 106),Z2203,Z2203⟩,⟨Z3086,Z6783,Z3086,Z3086⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4093 u76 76) u106 106),(R Z7640 u94 94),(R (R Z376 u24 24) u40 40)⟩,⟨Z1364,(R (R Z4945 u76 76) u106 106),Z1364,Z1364⟩,⟨(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R Z5852 u106 106),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48)⟩,⟨Z3220,(R Z6914 u82 82),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z634 15),(R Z4358 u120 120),(R Z7787 u44 44),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5088 u26 26),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u20 Z2662 20),(R Z6232 u82 82),(R u20 Z2662 20),(R u20 Z2662 20)⟩,⟨Z3397,Z7101,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4640 u103 103) u120 120),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1893 u38 38),(R Z5370 u120 120),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2926 49),Z6628,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3644,(R (R Z7222 u44 44) u82 82),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3966,(R Z7412 u94 94),(R u20 Z158 20)⟩,⟨(R Z1150 u24 24),(R (R Z4830 u72 72) u103 103),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z5636 u106 106),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3111,Z6828,Z3111,Z3111⟩⟩,⟨⟨(R u65 Z449 65),Z4130,Z7675,(R u65 Z449 65)⟩,⟨Z1401,(R (R Z4973 u26 26) u76 76),Z1401,Z1401⟩,⟨(R u113 Z2530 113),(R Z5988 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3249 127),(R Z6971 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z690,(R (R Z4409 u26 26) u120 120),Z690,Z690⟩,⟨Z1659,(R Z5120 u106 106),Z1659,Z1659⟩,⟨(R u113 Z2733 113),Z6344,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3463,Z7129,Z3463,Z3463⟩⟩,⟨⟨(R u20 Z922 20),(R Z4698 u120 120),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5416 u120 120),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2966,(R Z6714 u82 82),Z2966,Z2966⟩,⟨Z3708,(R (R Z7242 u82 82) u94 94),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3722,(R (R Z7247 u82 82) u94 94),(R u1 Z6 1)⟩,⟨Z962,(R Z4724 u120 120),Z962,Z962⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R Z5428 u26 26) u120 120),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2982,Z6721,Z2982,Z2982⟩⟩,⟨⟨(R u1 Z206 1),(R Z3986 u72 72),Z7431,(R u1 Z206 1)⟩,⟨(R u88 Z1156 88),(R Z4837 u72 72),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2304,(R Z5655 u103 103),Z2304,Z2304⟩,⟨Z3116,(R (R Z6834 u44 44) u94 94),Z3116,Z3116⟩⟩,⟨⟨Z463,Z4140,(R Z7681 u44 44),Z463⟩,⟨(R u20 Z1412 20),(R Z4979 u76 76),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u113 Z2535 113),(R Z6012 u44 44),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3254 127),(R Z6982 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z696,(R Z4419 u26 26),Z696,Z696⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5133,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2745 113),Z6428,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3491,Z7135,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3765,(R (R Z7284 u44 44) u82 82),(R u65 Z31 65)⟩,⟨(R u20 Z990 20),(R (R Z4749 u72 72) u76 76),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2096,(R Z5507 u120 120),Z2096,Z2096⟩,⟨(R Z3014 u106 106),Z6745,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z258,(R Z4028 u72 72),(R Z7481 u44 44),Z258⟩,⟨Z1248,(R (R Z4884 u72 72) u106 106),Z1248,Z1248⟩,⟨Z2344,(R Z5732 u106 106),Z2344,Z2344⟩,⟨(R u127 Z3151 127),(R Z6874 u44 44),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4188,(R (R Z7724 u44 44) u94 94),(R (R Z511 u76 76) u106 106)⟩,⟨Z1464,(R Z5010 u76 76),Z1464,Z1464⟩,⟨(R u49 Z2551 49),Z6112,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3271 63),Z7032,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4488 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1788 u36 36),(R Z5173 u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2797,(R Z6504 u94 94),Z2797,Z2797⟩,⟨Z3559,Z7171,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3832,Z7331,(R u65 Z65 65)⟩,⟨Z1057,(R Z4787 u72 72),Z1057,Z1057⟩,⟨Z2145,(R (R Z5539 u26 26) u120 120),Z2145,Z2145⟩,⟨(R u127 Z3051 127),Z6764,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4065 u26 26) u76 76),Z7622,(R u15 Z305 15)⟩,⟨Z1318,(R (R Z4913 u76 76) u103 103),Z1318,Z1318⟩,⟨(R u102 Z2383 102),(R (R Z5822 u103 103) u106 106),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3195,Z6899,Z3195,Z3195⟩⟩,⟨⟨Z586,(R Z4314 u26 26),Z7758,Z586⟩,⟨Z1508,(R (R Z5055 u76 76) u120 120),Z1508,Z1508⟩,⟨(R u113 Z2633 113),(R Z6184 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3325,Z7060,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z753 79),(R Z4542 u120 120),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5338 u26 26),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2870,Z6580,Z2870,Z2870⟩,⟨Z3616,(R Z7194 u82 82),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3880,Z7359,(R u65 Z126 65)⟩,⟨Z1093,(R (R Z4813 u26 26) u72 72),Z1093,Z1093⟩,⟨Z2218,(R Z5580 u26 26),Z2218,Z2218⟩,⟨(R Z3096 u44 44),(R Z6807 u94 94),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4102 u76 76),Z7649,(R u1 Z414 1)⟩,⟨Z1375,(R (R Z4958 u76 76) u103 103),Z1375,Z1375⟩,⟨(R u49 Z2515 49),(R Z5872 u120 120),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R Z3228 u94 94),(R Z6927 u44 44),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z656 79),Z4366,Z7839,(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5101,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2700,Z6260,Z2700,Z2700⟩,⟨Z3420,(R Z7113 u44 44),Z3420,Z3420⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4653 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1923 u103 103),(R Z5395 u103 103),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u113 Z2940 113),Z6672,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3663,(R (R Z7227 u82 82) u94 94),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3737,(R (R Z7252 u44 44) u82 82),(R u65 Z19 65)⟩,⟨(R Z966 u84 84),(R (R Z4733 u72 72) u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u102 Z1970 102),(R Z5451 u120 120),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R Z2989 u26 26),Z6727,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z3994 u26 26) u72 72),(R (R Z7439 u44 44) u94 94),(R u1 Z213 1)⟩,⟨(R u88 Z1162 88),(R (R Z4846 u72 72) u120 120),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2318 u47 47),(R Z5686 u103 103),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3120,(R Z6838 u94 94),Z3120,Z3120⟩⟩,⟨⟨(R Z480 u26 26),Z4146,(R Z7689 u94 94),(R Z480 u26 26)⟩,⟨Z1424,(R (R Z4988 u76 76) u120 120),Z1424,Z1424⟩,⟨(R u113 Z2539 113),Z6028,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3258 127),(R Z6990 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z706,(R Z4440 u103 103),Z706,Z706⟩,⟨Z1712,(R Z5140 u103 103),Z1712,Z1712⟩,⟨Z2764,Z6446,Z2764,Z2764⟩,⟨Z3510,(R Z7158 u44 44),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3774,(R Z7288 u82 82),(R u1 Z36 1)⟩,⟨(R (R u20 Z996 20) u24 24),(R (R Z4754 u26 26) u72 72),(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨Z2108,(R (R Z5514 u26 26) u106 106),Z2108,Z2108⟩,⟨Z3018,(R Z6751 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R Z271 u38 38),(R (R Z4039 u72 72) u120 120),(R Z7573 u44 44),(R Z271 u38 38)⟩,⟨Z1264,(R (R Z4891 u72 72) u120 120),Z1264,Z1264⟩,⟨(R u48 Z2349 48),(R Z5737 u106 106),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3162 127),Z6878,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4259 u26 26),(R Z7728 u94 94),(R u15 Z518 15)⟩,⟨Z1490,(R (R (R Z5033 u76 76) u103 103) u120 120),Z1490,Z1490⟩,⟨(R u113 Z2572 113),Z6132,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3291 127),(R Z7038 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4504 u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u100 Z1800 100),Z5186,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2806,(R Z6521 u94 94),Z2806,Z2806⟩,⟨Z3575,(R Z7176 u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3854,Z7339,(R Z87 u82 82)⟩,⟨Z1070,(R Z4793 u72 72),Z1070,Z1070⟩,⟨Z2155,(R (R Z5561 u26 26) u103 103),Z2155,Z2155⟩,⟨(R u127 Z3062 127),(R Z6774 u44 44),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4070 u76 76),Z7631,(R u15 Z315 15)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z4919 u76 76),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5838 u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3199,(R Z6905 u82 82),Z3199,Z3199⟩⟩,⟨⟨(R Z590 u44 44),Z4324,(R Z7762 u44 44),(R Z590 u44 44)⟩,⟨Z1515,Z5076,Z1515,Z1515⟩,⟨Z2645,(R Z6200 u82 82),Z2645,Z2645⟩,⟨Z3375,Z7065,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z759 15),Z4547,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 (R u100 Z1861 100) 104),(R Z5349 u120 120),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6596,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3620,(R Z7199 u82 82),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3885,Z7387,(R u65 Z130 65)⟩,⟨(R u88 Z1105 88),(R (R (R Z4819 u26 26) u72 72) u106 106),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2231,Z5587,Z2231,Z2231⟩,⟨Z3101,(R Z6818 u94 94),Z3101,Z3101⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4111 u76 76) u120 120),Z7661,(R u1 Z426 1)⟩,⟨Z1389,(R Z4964 u76 76),Z1389,Z1389⟩,⟨(R u49 Z2522 49),Z5956,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3234 63),Z6936,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4374 u26 26),(R Z7844 u44 44),(R u79 Z660 79)⟩,⟨Z1629,(R (R Z5107 u26 26) u103 103),Z1629,Z1629⟩,⟨(R u49 Z2712 49),Z6280,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3437,Z7117,Z3437,Z3437⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4663 u106 106) u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5401 u106 106),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u113 Z2952 113),(R Z6688 u44 44),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3680,(R Z7232 u82 82),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R Z7256 u82 82),(R u65 Z23 65)⟩,⟨(R u20 Z973 20),(R (R Z4738 u72 72) u76 76),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z5486 u103 103),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨Z2995,Z6732,Z2995,Z2995⟩⟩,⟨⟨(R u65 Z227 65),(R Z4002 u72 72),(R Z7448 u44 44),(R u65 Z227 65)⟩,⟨(R u88 Z1210 88),(R Z4853 u72 72),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2328,(R Z5705 u120 120),Z2328,Z2328⟩,⟨Z3124,Z6844,Z3124,Z3124⟩⟩,⟨⟨(R Z485 u26 26),(R Z4164 u106 106),(R Z7694 u94 94),(R Z485 u26 26)⟩,⟨(R Z1443 u76 76),(R (R Z4995 u76 76) u106 106),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u49 Z2543 49),Z6064,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3263 127),Z6998,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z715,Z4452,Z715,Z715⟩,⟨(R Z1736 u36 36),Z5146,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2776 u38 38),Z6472,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3524,Z7162,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3816,(R Z7292 u82 82),(R u1 Z40 1)⟩,⟨Z1032,(R (R Z4760 u72 72) u103 103),Z1032,Z1032⟩,⟨(R Z2131 u106 106),(R Z5521 u26 26),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3025 63),(R Z6755 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4046 u72 72),(R Z7586 u94 94),(R u102 Z282 102)⟩,⟨Z1273,(R (R Z4902 u72 72) u120 120),Z1273,Z1273⟩,⟨Z2355,Z5746,Z2355,Z2355⟩,⟨(R u127 Z3166 127),(R Z6884 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4284 u103 103),Z7735,(R u79 Z550 79)⟩,⟨(R Z1494 u94 94),(R (R (R Z5039 u76 76) u106 106) u120 120),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2597 49),(R Z6152 u44 44),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3317,(R Z7047 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z743 79),(R Z4521 u103 103),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1846 100),(R Z5327 u26 26),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u63 Z2815 63),Z6536,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3591,(R (R Z7183 u44 44) u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3861,(R Z7343 u94 94),(R u1 Z100 1)⟩,⟨Z1075,(R Z4798 u72 72),Z1075,Z1075⟩,⟨(R Z2159 u44 44),(R (R Z5566 u26 26) u106 106),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3073,Z6778,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z343 79),(R Z4079 u76 76),(R Z7637 u94 94),(R u79 Z343 79)⟩,⟨Z1341,(R Z4940 u76 76),Z1341,Z1341⟩,⟨(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),(R Z5846 u106 106),(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48)⟩,⟨Z3209,(R Z6911 u82 82),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z622 15),Z4348,Z7767,(R u15 Z622 15)⟩,⟨(R Z1522 u26 26),(R Z5085 u120 120),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u20 Z2656 20),(R Z6220 u82 82),(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3393,Z7080,Z3393,Z3393⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4624 u103 103) u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1871,Z5361,Z1871,Z1871⟩,⟨(R u49 Z2917 49),Z6616,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3639,(R (R Z7216 u82 82) u94 94),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),(R Z3946 u106 106),Z7392,(R u20 Z149 20)⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R Z4824 u26 26) u72 72),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2240,Z5607,Z2240,Z2240⟩,⟨Z3108,Z6825,Z3108,Z3108⟩⟩,⟨⟨(R u65 Z441 65),(R Z4118 u76 76),Z7666,(R u65 Z441 65)⟩,⟨Z1394,(R (R Z4968 u26 26) u76 76),Z1394,Z1394⟩,⟨(R u113 Z2527 113),Z5972,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3241 63),Z6944,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z687,(R (R Z4396 u26 26) u106 106),(R Z7848 u44 44),Z687⟩,⟨(R u88 Z1650 88),(R (R Z5112 u26 26) u120 120),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2727 113),Z6316,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3458,(R Z7126 u94 94),Z3458,Z3458⟩⟩,⟨⟨(R u20 Z877 20),Z4676,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u102 Z1958 102),Z5410,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2958 113),Z6704,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3701,(R Z7236 u82 82),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3761,(R (R Z7278 u44 44) u82 82),(R u65 Z27 65)⟩,⟨(R u20 Z980 20),(R (R (R Z4744 u72 72) u76 76) u106 106),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2087,(R Z5492 u106 106),Z2087,Z2087⟩,⟨Z3006,Z6740,Z3006,Z3006⟩⟩,⟨⟨(R u65 Z239 65),(R Z4007 u72 72),(R Z7474 u44 44),(R u65 Z239 65)⟩,⟨(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120),(R Z4858 u72 72),(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120)⟩,⟨Z2338,(R Z5727 u103 103),Z2338,Z2338⟩,⟨(R u63 Z3137 63),Z6857,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4178 u120 120),(R (R Z7718 u44 44) u94 94),(R (R Z507 u76 76) u106 106)⟩,⟨Z1447,(R (R Z5004 u76 76) u103 103),Z1447,Z1447⟩,⟨(R u49 Z2547 49),Z6088,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7027 u44 44),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R Z721 u94 94),Z4468,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1765,(R (R Z5169 u103 103) u120 120),Z1765,Z1765⟩,⟨(R u102 Z2787 102),Z6484,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3542,(R Z7166 u44 44),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3828,Z7304,(R u1 Z44 1)⟩,⟨Z1048,(R Z4766 u72 72),Z1048,Z1048⟩,⟨Z2141,(R Z5530 u26 26),Z2141,Z2141⟩,⟨(R u63 Z3037 63),(R Z6760 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4058 u76 76),Z7596,(R u102 Z292 102)⟩,⟨Z1285,(R (R Z4907 u26 26) u76 76),Z1285,Z1285⟩,⟨(R u48 Z2364 48),(R (R Z5817 u103 103) u106 106),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3183,Z6891,Z3183,Z3183⟩⟩,⟨⟨(R u79 Z557 79),Z4305,(R Z7754 u44 44),(R u79 Z557 79)⟩,⟨Z1499,(R (R Z5044 u76 76) u120 120),Z1499,Z1499⟩,⟨(R u113 Z2622 113),Z6166,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3321,(R Z7051 u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z748 79),(R Z4525 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1852 100),(R (R Z5333 u26 26) u106 106),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u127 Z2847 127),Z6556,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3603,(R Z7187 u82 82),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3874,(R Z7351 u94 94),(R u65 Z115 65)⟩,⟨Z1083,(R (R Z4806 u72 72) u106 106),Z1083,Z1083⟩,⟨(R (R Z2210 u44 44) u47 47),(R (R Z5571 u26 26) u106 106),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R Z3092 u44 44),Z6785,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4094 u76 76) u106 106),(R Z7641 u94 94),(R (R Z377 u24 24) u40 40)⟩,⟨Z1366,(R (R Z4949 u76 76) u120 120),Z1366,Z1366⟩,⟨(R u49 Z2509 49),Z5856,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3224,(R Z6915 u82 82),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z645 79),(R Z4359 u120 120),(R Z7833 u44 44),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5094 u103 103),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u20 Z2665 20),Z6236,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3399,Z7106,Z3399,Z3399⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z4644 u103 103),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R Z1894 u38 38),Z5371,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2927 49),(R Z6656 u44 44),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3645,(R Z7223 u82 82),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z3974 u72 72) u76 76),Z7422,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R Z1151 u24 24),(R (R Z4831 u72 72) u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2295,(R Z5637 u106 106),Z2295,Z2295⟩,⟨Z3112,(R Z6829 u94 94),Z3112,Z3112⟩⟩,⟨⟨(R u65 Z450 65),Z4132,Z7677,(R u65 Z450 65)⟩,⟨(R u20 Z1402 20),(R (R Z4974 u26 26) u76 76),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u113 Z2531 113),Z5992,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3250 127),Z6973,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z691,(R (R Z4410 u26 26) u120 120),Z691,Z691⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5124 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2738 113),(R Z6408 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3464,Z7131,Z3464,Z3464⟩⟩,⟨⟨(R u20 Z925 20),(R Z4700 u120 120),(R u20 Z925 20),(R u20 Z925 20)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5417,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z2968,Z6715,Z2968,Z2968⟩,⟨Z3710,(R (R (R Z7243 u44 44) u82 82) u94 94),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3724,(R Z7248 u82 82),(R u1 Z8 1)⟩,⟨Z963,(R Z4726 u120 120),Z963,Z963⟩,⟨(R u102 Z1967 102),(R Z5429 u26 26),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2986,Z6723,Z2986,Z2986⟩⟩,⟨⟨(R u1 Z207 1),(R Z3988 u72 72),Z7432,(R u1 Z207 1)⟩,⟨(R u88 Z1158 88),(R Z4838 u72 72),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2313,(R Z5656 u106 106),Z2313,Z2313⟩,⟨Z3117,(R Z6835 u94 94),Z3117,Z3117⟩⟩,⟨⟨Z470,Z4142,Z7682,Z470⟩,⟨Z1413,(R Z4980 u76 76),Z1413,Z1413⟩,⟨(R u113 Z2536 113),Z6016,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3255 127),(R (R Z6987 u44 44) u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z697,(R Z4420 u26 26),Z697,Z697⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5135 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2750,(R Z6432 u44 44),Z2750,Z2750⟩,⟨Z3493,Z7136,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3769,(R (R Z7285 u44 44) u82 82),(R u65 Z32 65)⟩,⟨(R (R u20 Z991 20) u24 24),(R (R Z4750 u72 72) u76 76),(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,⟨Z2099,Z5508,Z2099,Z2099⟩,⟨(R Z3015 u106 106),Z6747,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z261,(R Z4032 u72 72),Z7484,Z261⟩,⟨(R Z1259 u26 26),(R (R (R Z4886 u72 72) u106 106) u120 120),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2345,(R Z5733 u106 106),Z2345,Z2345⟩,⟨(R u127 Z3152 127),(R Z6875 u44 44),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z512,Z4254,(R (R Z7725 u44 44) u94 94),Z512⟩,⟨Z1465,(R Z5011 u76 76),Z1465,Z1465⟩,⟨(R u113 Z2568 113),Z6120,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7033,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4492,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1789 u36 36),(R (R Z5175 u106 106) u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u102 Z2798 102),(R Z6512 u94 94),(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3560,Z7172,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3842,(R Z7332 u94 94),(R u65 Z66 65)⟩,⟨Z1058,(R Z4788 u72 72),Z1058,Z1058⟩,⟨Z2146,(R Z5540 u26 26),Z2146,Z2146⟩,⟨(R u127 Z3056 127),Z6767,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4066 u26 26) u76 76),(R Z7623 u44 44),(R u15 Z308 15)⟩,⟨Z1324,(R (R Z4914 u76 76) u106 106),Z1324,Z1324⟩,⟨Z2384,(R Z5830 u103 103),Z2384,Z2384⟩,⟨Z3196,Z6900,Z3196,Z3196⟩⟩,⟨⟨(R Z587 u44 44),Z4318,(R Z7759 u44 44),(R Z587 u44 44)⟩,⟨Z1509,(R Z5056 u76 76),Z1509,Z1509⟩,⟨(R u113 Z2634 113),(R Z6188 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3326,Z7062,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z755 79),(R Z4544 u120 120),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u100 Z1858 100),(R Z5339 u26 26),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R Z2880 u40 40),(R Z6584 u44 44),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3617,(R Z7196 u82 82),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,Z7360,(R u65 Z127 65)⟩,⟨Z1094,(R (R Z4814 u26 26) u72 72),Z1094,Z1094⟩,⟨Z2219,(R (R Z5584 u26 26) u120 120),Z2219,Z2219⟩,⟨(R Z3097 u44 44),Z6808,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4104 u76 76),Z7651,(R u1 Z415 1)⟩,⟨Z1376,(R (R Z4959 u76 76) u106 106),Z1376,Z1376⟩,⟨(R u49 Z2518 49),Z5882,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R Z3229 u94 94),Z6929,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z657 79),Z4368,Z7840,(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5102 u26 26),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2701 49),Z6264,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3432,Z7114,Z3432,Z3432⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4654 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5397 u106 106),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u113 Z2943 113),(R Z6676 u44 44),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3665,(R Z7228 u82 82),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3741,(R Z7253 u82 82),(R u65 Z20 65)⟩,⟨(R Z967 u84 84),(R (R Z4735 u72 72) u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u102 Z1975 102),(R Z5457 u106 106),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z2990 u26 26),Z6728,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z3996 u26 26) u72 72),(R Z7440 u94 94),(R u65 Z221 65)⟩,⟨(R u88 Z1165 88),(R Z4848 u72 72),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2319 u47 47),(R Z5688 u106 106),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3121,Z6840,Z3121,Z3121⟩⟩,⟨⟨(R Z482 u26 26),Z4148,(R Z7691 u94 94),(R Z482 u26 26)⟩,⟨Z1427,(R Z4989 u76 76),Z1427,Z1427⟩,⟨(R u113 Z2540 113),Z6032,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3259 127),Z6995,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z708,(R Z4444 u106 106),Z708,Z708⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5141 u106 106),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2768,Z6448,Z2768,Z2768⟩,⟨Z3514,Z7159,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3810,(R Z7289 u82 82),(R u1 Z37 1)⟩,⟨Z1023,(R Z4755 u72 72),Z1023,Z1023⟩,⟨Z2121,(R (R Z5518 u26 26) u120 120),Z2121,Z2121⟩,⟨(R u63 Z3019 63),(R Z6752 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4040 u72 72) u120 120),Z7577,(R Z272 u38 38)⟩,⟨Z1265,(R Z4892 u72 72),Z1265,Z1265⟩,⟨(R u48 Z2351 48),(R Z5740 u120 120),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3163 127),Z6880,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4260 u26 26),(R Z7729 u94 94),(R u15 Z519 15)⟩,⟨Z1491,(R (R Z5034 u76 76) u103 103),Z1491,Z1491⟩,⟨(R u113 Z2573 113),Z6136,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3294 127),(R Z7041 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z736 15),Z4506,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u100 Z1801 100),(R Z5190 u120 120),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u63 Z2808 63),(R Z6524 u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3578,(R (R Z7177 u82 82) u94 94),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z88,Z3858,Z7340,Z88⟩,⟨Z1071,(R Z4794 u72 72),Z1071,Z1071⟩,⟨Z2156,(R (R (R Z5563 u26 26) u103 103) u120 120),Z2156,Z2156⟩,⟨(R u127 Z3063 127),Z6775,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4072 u76 76),Z7632,(R u15 Z318 15)⟩,⟨(R Z1338 u82 82),(R Z4920 u76 76),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5840 u106 106) u120 120),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3200,(R (R Z6906 u82 82) u94 94),Z3200,Z3200⟩⟩,⟨⟨(R Z591 u44 44),(R Z4340 u103 103),Z7763,(R Z591 u44 44)⟩,⟨Z1516,(R Z5080 u103 103),Z1516,Z1516⟩,⟨Z2647,(R Z6204 u82 82),Z2647,Z2647⟩,⟨Z3378,Z7067,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z760 15),Z4548,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 (R u100 Z1862 100) 104),Z5350,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6600,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3632,(R Z7200 u82 82),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z139,Z3886,(R Z7388 u44 44),Z139⟩,⟨(R u88 Z1106 88),(R (R Z4820 u26 26) u72 72),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2236,(R Z5601 u106 106),Z2236,Z2236⟩,⟨Z3105,Z6819,Z3105,Z3105⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4112 u76 76) u120 120),(R Z7662 u44 44),(R u65 Z434 65)⟩,⟨Z1390,(R Z4965 u76 76),Z1390,Z1390⟩,⟨(R u49 Z2524 49),Z5960,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3236 63),Z6940,(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨Z669,(R Z4380 u26 26),(R Z7845 u44 44),Z669⟩,⟨(R Z1630 u24 24),(R (R Z5108 u26 26) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2713 49),Z6288,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3452,(R Z7118 u94 94),Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4664 u106 106) u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1955 102),(R Z5402 u106 106),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2953 113),Z6692,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3684,(R (R Z7233 u44 44) u82 82),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3758,(R (R Z7267 u44 44) u82 82),(R u65 Z24 65)⟩,⟨(R u20 Z974 20),(R (R Z4739 u72 72) u76 76),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z5487 u103 103),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨Z2998,Z6736,Z2998,Z2998⟩⟩,⟨⟨(R u65 Z232 65),(R Z4004 u72 72),Z7450,(R u65 Z232 65)⟩,⟨(R u88 (R (R Z1229 u72 72) u84 84) 88),(R Z4854 u72 72),(R u88 (R (R Z1229 u72 72) u84 84) 88),(R u88 (R (R Z1229 u72 72) u84 84) 88)⟩,⟨Z2329,(R Z5706 u120 120),Z2329,Z2329⟩,⟨(R u63 Z3127 63),Z6845,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z491,Z4168,(R Z7695 u94 94),Z491⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z4999 u76 76) u120 120),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u49 Z2544 49),Z6068,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3264,Z6999,Z3264,Z3264⟩⟩,⟨⟨(R Z718 u94 94),(R Z4458 u120 120),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1737 u38 38),Z5147,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2777 u38 38),(R Z6474 u44 44),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3525,(R Z7163 u44 44),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3817,(R Z7296 u94 94),(R u1 Z41 1)⟩,⟨Z1038,(R (R Z4761 u72 72) u106 106),Z1038,Z1038⟩,⟨(R Z2133 u106 106),(R (R Z5525 u26 26) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3030 63),(R Z6756 u82 82),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u102 Z283 102),(R Z4048 u72 72),(R Z7587 u94 94),(R u102 Z283 102)⟩,⟨Z1277,(R Z4903 u72 72),Z1277,Z1277⟩,⟨Z2358,(R Z5750 u120 120),Z2358,Z2358⟩,⟨Z3175,Z6885,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z551 79),Z4296,(R Z7736 u44 44),(R u79 Z551 79)⟩,⟨(R Z1495 u94 94),(R (R Z5040 u76 76) u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2598 49),Z6156,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3318,(R (R Z7048 u44 44) u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z744 79),(R Z4522 u103 103),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z5328 u26 26),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u63 Z2821 63),Z6540,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3595,(R Z7184 u82 82),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3863,(R Z7345 u94 94),(R u1 Z101 1)⟩,⟨Z1076,(R (R Z4799 u26 26) u72 72),Z1076,Z1076⟩,⟨(R Z2162 u44 44),(R (R Z5567 u26 26) u106 106),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3080,Z6781,Z3080,Z3080⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4080 u76 76),(R (R Z7638 u44 44) u94 94),(R (R Z349 u72 72) u103 103)⟩,⟨Z1343,(R Z4941 u76 76),Z1343,Z1343⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),(R (R Z5850 u106 106) u120 120),(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,⟨Z3214,(R (R Z6912 u44 44) u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z631 15),Z4352,Z7768,(R u15 Z631 15)⟩,⟨(R Z1526 u26 26),Z5086,(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨Z2658,(R Z6224 u82 82),Z2658,Z2658⟩,⟨Z3394,Z7081,Z3394,Z3394⟩⟩,⟨⟨(R u15 Z764 15),(R Z4628 u103 103),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1885,(R Z5365 u103 103),Z1885,Z1885⟩,⟨(R u49 Z2920 49),Z6620,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3641,(R Z7217 u82 82),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3950,Z7395,(R u20 Z153 20)⟩,⟨Z1129,(R (R Z4825 u26 26) u72 72),Z1129,Z1129⟩,⟨Z2241,(R Z5632 u106 106),Z2241,Z2241⟩,⟨Z3109,Z6826,Z3109,Z3109⟩⟩,⟨⟨(R u65 Z446 65),(R Z4120 u76 76),(R Z7673 u44 44),(R u65 Z446 65)⟩,⟨(R u20 Z1399 20),(R (R (R Z4971 u26 26) u76 76) u103 103),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u113 Z2528 113),Z5984,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 (R Z3247 u47 47) 63),Z6945,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z688,(R Z4400 u26 26),Z7850,Z688⟩,⟨(R u88 Z1652 88),(R Z5113 u26 26),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u113 Z2731 113),Z6328,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3460,(R Z7127 u94 94),Z3460,Z3460⟩⟩,⟨⟨(R Z889 u26 26),(R Z4684 u120 120),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u102 Z1959 102),Z5411,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2961,Z6708,Z2961,Z2961⟩,⟨Z3703,(R Z7237 u82 82),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3762,(R Z7279 u82 82),(R u65 Z28 65)⟩,⟨(R u20 Z984 20),(R (R Z4745 u72 72) u76 76),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2089,(R Z5493 u106 106),Z2089,Z2089⟩,⟨Z3009,Z6742,Z3009,Z3009⟩⟩,⟨⟨Z244,(R Z4008 u72 72),Z7477,Z244⟩,⟨(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u120 120),(R (R (R Z4880 u72 72) u103 103) u120 120),(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u120 120)⟩,⟨Z2340,(R (R Z5729 u103 103) u120 120),Z2340,Z2340⟩,⟨(R u63 Z3139 63),(R Z6869 u44 44),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4180 u120 120),(R Z7720 u94 94),(R (R Z508 u76 76) u106 106)⟩,⟨Z1452,(R (R Z5005 u76 76) u106 106),Z1452,Z1452⟩,⟨(R u49 Z2548 49),Z6092,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3268 63),(R Z7028 u44 44),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z722 u94 94),Z4470,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1782,(R Z5170 u103 103),Z1782,Z1782⟩,⟨Z2788,Z6488,Z2788,Z2788⟩,⟨Z3543,Z7167,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3829,Z7305,(R u1 Z45 1)⟩,⟨Z1051,(R Z4767 u72 72),Z1051,Z1051⟩,⟨Z2142,(R Z5531 u26 26),Z2142,Z2142⟩,⟨(R u127 Z3045 127),(R Z6761 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4060 u76 76),Z7611,(R u102 Z293 102)⟩,⟨Z1286,(R Z4908 u76 76),Z1286,Z1286⟩,⟨Z2367,(R (R Z5818 u103 103) u106 106),Z2367,Z2367⟩,⟨Z3186,Z6895,Z3186,Z3186⟩⟩,⟨⟨(R Z562 u76 76),Z4307,Z7755,(R Z562 u76 76)⟩,⟨Z1502,(R (R Z5048 u76 76) u120 120),Z1502,Z1502⟩,⟨(R u113 Z2623 113),Z6168,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3322,(R Z7052 u82 82),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z749 79),(R Z4526 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1853 100),(R Z5334 u26 26),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u127 Z2850 127),Z6560,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3613,(R Z7190 u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3875,Z7356,(R u65 Z116 65)⟩,⟨Z1084,(R (R Z4810 u72 72) u120 120),Z1084,Z1084⟩,⟨(R (R Z2212 u44 44) u47 47),(R (R Z5574 u26 26) u120 120),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3093,(R Z6788 u44 44),Z3093,Z3093⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4096 u76 76) u106 106),Z7646,(R (R Z378 u24 24) u40 40)⟩,⟨Z1369,(R Z4950 u76 76),Z1369,Z1369⟩,⟨(R u49 Z2510 49),(R Z5860 u120 120),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R Z3225 u94 94),(R Z6916 u82 82),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4360 u120 120),(R Z7835 u44 44),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5095 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u100 Z2681 100),Z6244,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3412,(R Z7107 u94 94),Z3412,Z3412⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z4646 u103 103),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R Z1896 u38 38),(R (R Z5390 u103 103) u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2929 49),Z6660,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3649,(R Z7224 u82 82),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z194,(R (R Z3976 u72 72) u76 76),(R Z7423 u94 94),Z194⟩,⟨(R Z1153 u24 24),(R Z4832 u72 72),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2300,(R Z5644 u120 120),Z2300,Z2300⟩,⟨Z3113,(R Z6830 u94 94),Z3113,Z3113⟩⟩,⟨⟨(R u65 Z452 65),(R Z4134 u26 26),(R Z7678 u44 44),(R u65 Z452 65)⟩,⟨(R u20 Z1403 20),(R (R (R Z4976 u26 26) u76 76) u120 120),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u113 Z2532 113),Z5996,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3251 127),(R Z6977 u44 44),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z693,(R (R Z4411 u26 26) u120 120),Z693,Z693⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5126,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2739 113),Z6412,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3465,(R Z7132 u44 44),Z3465,Z3465⟩⟩,⟨⟨(R u20 Z926 20),Z4704,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5418 u26 26),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2971,Z6716,Z2971,Z2971⟩,⟨Z3716,(R (R Z7244 u82 82) u94 94),Z3716,Z3716⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35138 ok35138)
