import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s29426 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195205) (lf 945853784457363506) (lf 90117)) (node (lf 1826971) (lf 8264843985735028801552) (lf 1826971) (lf 1826971)) (node (lf 1597507) (lf 131956428636256) (lf 1597507) (lf 1597507)) (node (lf 138554573168868) (lf 801717708613107724) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 2885787659) (lf 3309941) (lf 2885787659) (lf 2885787659)) (node (lf 10994736881380318601250) (lf 131951596797976) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 12322920488879339945998) (lf 1008919572671742028) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16443547829) (lf 111063023550538) (lf 16443547829) (lf 16443547829))) (node (node (lf 3422724115) (lf 107212853280796) (lf 3422724115) (lf 3422724115)) (node (lf 103915996995749) (lf 9150593952646429409308) (lf 103915996995749) (lf 103915996995749)) (node (lf 120410684874907) (lf 882782499154460684) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224719085) (lf 7453367388276404027404) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 101715094446217) (lf 1008913530592428078) (lf 101715094446217) (lf 101715094446217)) (node (lf 94905178124558541550600218) (lf 11677564974) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315693637) (lf 1062954526560845862) (lf 7315693637) (lf 7315693637)) (node (lf 3375377) (lf 6936777502612443775012) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1597575) (lf 3359055) (lf 1098993770148298834) (lf 1597575)) (node (lf 10805813393) (lf 117657408552976) (lf 10805813393) (lf 10805813393)) (node (lf 125357547602052) (lf 1008905279020531764) (lf 125357547602052) (lf 125357547602052)) (node (lf 1974385) (lf 882786899952435220) (lf 1974385) (lf 1974385))) (node (node (lf 42333143965709) (lf 3408255) (lf 42333143965709) (lf 42333143965709)) (node (lf 11745452199) (lf 10469310492) (lf 11745452199) (lf 11745452199)) (node (lf 131956429406352) (lf 9298167939321234718810) (lf 131956429406352) (lf 131956429406352)) (node (lf 16577880247) (lf 1098986070345678916) (lf 16577880247) (lf 16577880247))) (node (node (lf 29139004497941) (lf 102265520603176) (lf 29139004497941) (lf 29139004497941)) (node (lf 6936804533563976614036) (lf 16643981352) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 68725987057693) (lf 860278798225293332) (lf 68725987057693) (lf 68725987057693)) (node (lf 909407) (lf 7305649324896429572116) (lf 909407) (lf 909407))) (node (node (lf 12550627475) (lf 1116992774085738550) (lf 12550627475) (lf 12550627475)) (node (lf 1548349) (lf 12214403126) (lf 1548349) (lf 1548349)) (node (lf 7986798663) (lf 1098983324385181746) (lf 7986798663) (lf 7986798663)) (node (lf 3375389) (lf 7453367401470543560740) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074084997) (lf 3391835) (lf 7453376426261984362564) (lf 11074084997)) (node (lf 1400995) (lf 981863889644388368) (lf 1400995) (lf 1400995)) (node (lf 4899528773) (lf 102259682246714) (lf 4899528773) (lf 4899528773)) (node (lf 8255332435) (lf 1062939681140604964) (lf 8255332435) (lf 8255332435))) (node (node (lf 5301739535) (lf 107212048007184) (lf 5301739535) (lf 5301739535)) (node (lf 16107552912) (lf 10469605404) (lf 16107552912) (lf 16107552912)) (node (lf 2007237) (lf 12349145151) (lf 2007237) (lf 2007237)) (node (lf 8389615731) (lf 6272559594774731063308) (lf 8389615731) (lf 8389615731))) (node (node (lf 6641530511650192507012) (lf 12215148598) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135802102669463) (lf 981884780365135912) (lf 135802102669463) (lf 135802102669463)) (node (lf 1585320401457348640) (lf 81370236551188) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 8658067577) (lf 801722103706828820) (lf 8658067577) (lf 8658067577))) (node (node (lf 85837127663781805736280084) (lf 113262784528460) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139100906021045) (lf 12885524544) (lf 139100906021045) (lf 139100906021045)) (node (lf 1925227) (lf 105015977672764) (lf 1925227) (lf 1925227)) (node (lf 3309863) (lf 6936777503711955402790) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208302727) (lf 3260771) (lf 11208302727) (lf 11208302727)) (node (lf 30239724199943) (lf 83567715876888) (lf 30239724199943) (lf 30239724199943)) (node (lf 8634058124478159274122) (lf 131948912148552) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13724918087124272316468) (lf 909820592344612906) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1224996691971784716) (lf 107212584878104) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 8929061901273685835922) (lf 85767007830044) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1843415) (lf 129755190984812) (lf 1843415) (lf 1843415)) (node (lf 68727732084845) (lf 6936777489418304241676) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1253401) (lf 14631067738) (lf 1253401) (lf 1253401)) (node (lf 106115288703129) (lf 136347495530536) (lf 106115288703129) (lf 106115288703129)) (node (lf 1925351) (lf 945860936114782244) (lf 1925351) (lf 1925351)) (node (lf 17248952513) (lf 882786896999645204) (lf 17248952513) (lf 17248952513))) (node (node (lf 270351) (lf 1135026965952036954) (lf 270351) (lf 270351)) (node (lf 1581247) (lf 14362001484) (lf 1581247) (lf 1581247)) (node (lf 9224444023324234301610) (lf 1062958370959122502) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506487) (lf 1062950679075455026) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 90119) (lf 3342661) (lf 1062952878501363772) (lf 90119)) (node (lf 8191210140627507527822) (lf 927820693310341136) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 680003) (lf 138554572243056) (lf 680003) (lf 680003)) (node (lf 7449927727) (lf 891789701160681484) (lf 7449927727) (lf 7449927727))) (node (node (lf 9597722763) (lf 3408249) (lf 9597722763) (lf 9597722763)) (node (lf 837765199679471754) (lf 819738699897421848) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 13893197967) (lf 1008926169741606988) (lf 13893197967) (lf 13893197967)) (node (lf 8121147479) (lf 134152767733876) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570453523) (lf 981891931620196380) (lf 5570453523) (lf 5570453523)) (node (lf 134702322573477) (lf 11677319208) (lf 134702322573477) (lf 134702322573477)) (node (lf 999919527894007962) (lf 909832137485139980) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1153060609606975724) (lf 891789698207891468) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10805780617) (lf 927848737702264884) (lf 10805780617) (lf 10805780617)) (node (lf 103916399583387) (lf 102266661453876) (lf 103916399583387) (lf 103916399583387)) (node (lf 6778560549) (lf 882798991828877354) (lf 6778560549) (lf 6778560549)) (node (lf 3490065) (lf 9002812838871671652388) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1335443) (lf 3490127) (lf 7453367414664683094076) (lf 1335443)) (node (lf 12953329817) (lf 138548129792016) (lf 12953329817) (lf 12953329817)) (node (lf 47833655336967) (lf 981883680853688372) (lf 47833655336967) (lf 47833655336967)) (node (lf 16175194349) (lf 81372988014612) (lf 16175194349) (lf 16175194349))) (node (node (lf 9887797112474035109892) (lf 3539327) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 16040452263) (lf 927827290380107804) (lf 16040452263) (lf 16040452263)) (node (lf 63228026216531) (lf 81372987777044) (lf 63228026216531) (lf 63228026216531)) (node (lf 9150697582724241866934) (lf 1098987169857306694) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10182836931263069331460) (lf 113262784528424) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 9002857884217955877012) (lf 1135002771930857512) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12839492374438441861148) (lf 101165002645524) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2105583) (lf 6567788569145960087572) (lf 2105583) (lf 2105583))) (node (node (lf 14698373275) (lf 963877535123947578) (lf 14698373275) (lf 14698373275)) (node (lf 33539064504349) (lf 131953610063926) (lf 33539064504349) (lf 33539064504349)) (node (lf 16577781959) (lf 108864470450246) (lf 16577781959) (lf 16577781959)) (node (lf 3522845) (lf 9002902910864219226148) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221601413) (lf 3244381) (lf 9003074065242245660740) (lf 13221601413)) (node (lf 10773348927599102173218) (lf 7896134284241535614992) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 58829979623499) (lf 1080969471201968192) (lf 58829979623499) (lf 58829979623499)) (node (lf 16846332147) (lf 101166210940966) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731956875) (lf 1008913528579162128) (lf 9731956875) (lf 9731956875)) (node (lf 1466419) (lf 131951865233436) (lf 1466419) (lf 1466419)) (node (lf 134154513055892) (lf 107764958429252) (lf 134154513055892) (lf 134154513055892)) (node (lf 8255135803) (lf 7231790286609372577804) (lf 8255135803) (lf 8255135803))) (node (node (lf 5838659591) (lf 12886237248) (lf 5838659591) (lf 5838659591)) (node (lf 135801968320663) (lf 105558217064488) (lf 135801968320663) (lf 135801968320663)) (node (lf 2105569) (lf 860278799299035172) (lf 2105569) (lf 2105569)) (node (lf 8658034785) (lf 891813891221798932) (lf 8658034785) (lf 8658034785))) (node (node (lf 103914386186381) (lf 136352529055820) (lf 103914386186381) (lf 103914386186381)) (node (lf 139101174472861) (lf 123158187999296) (lf 139101174472861) (lf 139101174472861)) (node (lf 7449960523) (lf 909834883244310596) (lf 7449960523) (lf 7449960523)) (node (lf 3326251) (lf 101166210580518) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11208417415) (lf 3178861) (lf 11208417415) (lf 11208417415)) (node (lf 88859811084653856798556166) (lf 1116976278524985368) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59929625469003) (lf 981897974504865864) (lf 59929625469003) (lf 59929625469003)) (node (lf 16712114419) (lf 1098971776694517802) (lf 16712114419) (lf 16712114419))) (node (node (lf 149535729000460) (lf 981891931351760920) (lf 149535729000460) (lf 149535729000460)) (node (lf 64325524299827) (lf 1116978477548503068) (lf 64325524299827) (lf 64325524299827)) (node (lf 15101255833) (lf 134149546344543) (lf 15101255833) (lf 15101255833)) (node (lf 70926889558077) (lf 9002812825677532119052) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 153933305790484) (lf 16107462768) (lf 153933305790484) (lf 153933305790484)) (node (lf 864792845495992472) (lf 1135020364117164072) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1990891) (lf 1062954526426628132) (lf 1990891) (lf 1990891)) (node (lf 3219847) (lf 9002902902068126203924) (lf 3219847) (lf 3219847))) (node (node (lf 188431) (lf 1135039060579942512) (lf 188431) (lf 188431)) (node (lf 1581121) (lf 16643981388) (lf 1581121) (lf 1581121)) (node (lf 13429788193594314408036) (lf 1098989372571549770) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3440955) (lf 846774592655032370) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1106053) (lf 3293511) (lf 1062957276547874884) (lf 1106053)) (node (lf 6509830173) (lf 1134986279256391696) (lf 6509830173) (lf 6509830173)) (node (lf 1728707) (lf 927837185985019950) (lf 1728707) (lf 1728707)) (node (lf 16175194319) (lf 1062926487001071628) (lf 16175194319) (lf 16175194319))) (node (node (lf 11476787339) (lf 3539321) (lf 11476787339) (lf 11476787339)) (node (lf 8633913991695749628042) (lf 927825091357114392) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8781650092016033906830) (lf 1135030259721961548) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986798679) (lf 945859284968292412) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161191059) (lf 1135014318951071772) (lf 14161191059) (lf 14161191059)) (node (lf 134702859493557) (lf 12885426216) (lf 134702859493557) (lf 134702859493557)) (node (lf 53332555817037) (lf 945832893937762316) (lf 53332555817037) (lf 53332555817037)) (node (lf 1139548161054703804) (lf 9002920912068589207564) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1269787) (lf 1080971125033140276) (lf 1269787) (lf 1269787)) (node (lf 138001260109995) (lf 113261777895476) (lf 138001260109995) (lf 138001260109995)) (node (lf 16443547845) (lf 1098983323848310826) (lf 16443547845) (lf 16443547845)) (node (lf 3277077) (lf 945857087824085028) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409392645) (lf 3227987) (lf 891816086486958140) (lf 1409392645)) (node (lf 15101075617) (lf 9150449830861283524624) (lf 15101075617) (lf 15101075617)) (node (lf 98531217821732469624815622) (lf 837769591349788726) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1974509) (lf 765702105733611556) (lf 1974509) (lf 1974509))) (node (node (lf 702640716170477700) (lf 878287698908119056) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 131403384938639) (lf 1116978477548240924) (lf 131403384938639) (lf 131403384938639)) (node (lf 12470512451469747699730) (lf 90169080799268) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 136905775554745) (lf 1098989368880562250) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 99516339658901) (lf 131954482479144) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424633258023) (lf 98960878764072) (lf 65424633258023) (lf 65424633258023)) (node (lf 778331) (lf 882786897200971796) (lf 778331) (lf 778331)) (node (lf 2056431) (lf 7231889370199221420052) (lf 2056431) (lf 2056431))) (node (node (lf 33537051025421) (lf 13086851144) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723839311925) (lf 12482838586) (lf 68723839311925) (lf 68723839311925)) (node (lf 8121098343) (lf 12819300444) (lf 8121098343) (lf 8121098343)) (node (lf 3490079) (lf 9002920925262728740900) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7231862348606289805445) (lf 3408225) (lf 9002956974950468698186) (lf 7231862348606289805445)) (node (lf 98967120789636) (lf 9298140877041540218896) (lf 98967120789636) (lf 98967120789636)) (node (lf 99740291179273090748661770) (lf 981890277923455040) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846315731) (lf 945847190340386854) (lf 16846315731) (lf 16846315731))) (node (node (lf 11745222795) (lf 13087473688) (lf 11745222795) (lf 11745222795)) (node (lf 92487031301390908245950482) (lf 7084360458003596869660) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12618104422856248672278) (lf 111063493312586) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980598971) (lf 6936714439023520940044) (lf 16980598971) (lf 16980598971))) (node (node (lf 12282175639) (lf 622627) (lf 12282175639) (lf 12282175639)) (node (lf 9076653869361651826838) (lf 1116998268757737512) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 843811) (lf 105015709827108) (lf 843811) (lf 843811)) (node (lf 8657838145) (lf 1062950677062189076) (lf 8657838145) (lf 8657838145))) (node (node (lf 103914386137229) (lf 1008919579315667022) (lf 103914386137229) (lf 103914386137229)) (node (lf 9298023808194401697948) (lf 622664) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 16846266603) (lf 107758515617860) (lf 16846266603) (lf 16846266603)) (node (lf 3506479) (lf 9002857875967457067046) (lf 3506479) (lf 3506479)))) (node (node (node (lf 684626317392527492) (lf 3342701) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 127005875298439) (lf 100065759117336) (lf 127005875298439) (lf 127005875298439)) (node (lf 51132458639373) (lf 1080981565829988424) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980582645) (lf 891810591881609266) (lf 16980582645) (lf 16980582645))) (node (node (lf 88520417976457) (lf 1135014318682636312) (lf 88520417976457) (lf 88520417976457)) (node (lf 33538661720085) (lf 1116978477548535836) (lf 33538661720085) (lf 33538661720085)) (node (lf 2039961) (lf 738667311078342668) (lf 2039961) (lf 2039961)) (node (lf 68726792364093) (lf 945857086213472268) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 101715094462613) (lf 16644595832) (lf 101715094462613) (lf 101715094462613)) (node (lf 1116998273120780440) (lf 1080983764853276712) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1990819) (lf 860285396503117862) (lf 1990819) (lf 1990819)) (node (lf 3318163) (lf 1062930883168403476) (lf 3318163) (lf 3318163))) (node (node (lf 1319067) (lf 83572547584016) (lf 1319067) (lf 1319067)) (node (lf 11806492703664705601568) (lf 138552290541646) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13429788193594314358860) (lf 1098993770618060882) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3375425) (lf 882803389674061874) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597573) (lf 3244363) (lf 1062960575082758218) (lf 1597573)) (node (lf 4362346513) (lf 105562780467216) (lf 4362346513) (lf 4362346513)) (node (lf 97926681079912863791333380) (lf 837768491569725492) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911055) (lf 765693309640589332) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624500363) (lf 3441021) (lf 13624500363) (lf 13624500363)) (node (lf 61026049810447) (lf 1008889885857775640) (lf 61026049810447) (lf 61026049810447)) (node (lf 16175079569) (lf 9298122896727891165262) (lf 16175079569) (lf 16175079569)) (node (lf 16712130791) (lf 891820487486259268) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161240211) (lf 1597480) (lf 14161240211) (lf 14161240211)) (node (lf 103915996881045) (lf 14362001448) (lf 103915996881045) (lf 103915996881045)) (node (lf 51133398229021) (lf 1062972117002059788) (lf 51133398229021) (lf 51133398229021)) (node (lf 1056863) (lf 6567779561946705330196) (lf 1056863) (lf 1056863))) (node (node (lf 10537361555) (lf 107214598111286) (lf 10537361555) (lf 10537361555)) (node (lf 9224227824150620029098) (lf 131953475846196) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892455) (lf 945860937054306354) (lf 1892455) (lf 1892455)) (node (lf 3424537) (lf 7231970443788607258660) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630683653) (lf 3359063) (lf 945859282015502396) (lf 4630683653)) (node (lf 352291) (lf 1008885487811231760) (lf 352291) (lf 352291)) (node (lf 963883583311200390) (lf 1135007169977614390) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7852679251) (lf 882795696045457444) (lf 7852679251) (lf 7852679251))) (node (node (lf 85771571798148) (lf 878297594512916496) (lf 85771571798148) (lf 85771571798148)) (node (lf 16174669969) (lf 100066027552796) (lf 16174669969) (lf 16174669969)) (node (lf 8929206034056095482002) (lf 91268592689190) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712114361) (lf 129751499767900) (lf 16712114361) (lf 16712114361))) (node (node (lf 99516339626117) (lf 11678277678) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107957911) (lf 981883680853491752) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827035) (lf 909808494965243924) (lf 1827035) (lf 1827035)) (node (lf 2023615) (lf 7231925398996240449556) (lf 2023615) (lf 2023615))) (node (node (lf 51129237020685) (lf 123158389325896) (lf 51129237020685) (lf 51129237020685)) (node (lf 106115557187765) (lf 131953878499386) (lf 106115557187765) (lf 106115557187765)) (node (lf 8121098281) (lf 134152767570015) (lf 8121098281) (lf 8121098281)) (node (lf 3260709) (lf 1098968476817260580) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4765048839) (lf 3514795) (lf 4765048839) (lf 4765048839)) (node (lf 1026919682161262724) (lf 7084252369413516525592) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1053962173398212802) (lf 113254932774984) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 2007157) (lf 101166479376426) (lf 2007157) (lf 2007157))) (node (node (lf 13892968591) (lf 837759151089598488) (lf 13892968591) (lf 13892968591)) (node (lf 6863008549520194945170) (lf 8043591149838238384156) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14430036119) (lf 9127559231) (lf 14430036119) (lf 14430036119)) (node (lf 16846250171) (lf 8707601870102859120652) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282159239) (lf 13825761358) (lf 12282159239) (lf 12282159239)) (node (lf 136901614297269) (lf 138546787188776) (lf 136901614297269) (lf 136901614297269)) (node (lf 1925349) (lf 891817740586237988) (lf 1925349) (lf 1925349)) (node (lf 17249050817) (lf 7748479269057321205780) (lf 17249050817) (lf 17249050817))) (node (node (lf 846764701413228684) (lf 1080981571400237142) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 532543) (lf 16107044936) (lf 532543) (lf 532543)) (node (lf 16040943787) (lf 1098986074036666436) (lf 16040943787) (lf 16040943787)) (node (lf 3326259) (lf 9002857878166480322602) (lf 3326259) (lf 3326259)))) (node (node (node (lf 83572548509830) (lf 3539313) (lf 83572548509830) (lf 83572548509830)) (node (lf 1035927981061849222) (lf 10201169944) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 61028197556295) (lf 1117015860944044104) (lf 61028197556295) (lf 61028197556295)) (node (lf 16712114357) (lf 1098976174741028914) (lf 16712114357) (lf 16712114357))) (node (node (lf 1187981) (lf 878297595318222876) (lf 1187981) (lf 1187981)) (node (lf 103916265447603) (lf 8265123215508996046876) (lf 103916265447603) (lf 103916265447603)) (node (lf 51133398278219) (lf 105015709630476) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792886373586534460) (lf 7231970430594467725324) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12416393367) (lf 878301994572759086) (lf 12416393367) (lf 12416393367)) (node (lf 67624059232299) (lf 1135043453861691432) (lf 67624059232299) (lf 67624059232299)) (node (lf 958565) (lf 882796792805621798) (lf 958565) (lf 958565)) (node (lf 3178765) (lf 9002758795676143108132) (lf 3178765) (lf 3178765))) (node (node (lf 1826977) (lf 8264825971336519286800) (lf 1826977) (lf 1826977)) (node (lf 17248559293) (lf 136353804124246) (lf 17248559293) (lf 17248559293)) (node (lf 1135039063399416036) (lf 666609719791747084) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3506497) (lf 9002902918560800620594) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 155653) (lf 3227973) (lf 1062947375842820146) (lf 155653)) (node (lf 1237135) (lf 9664004112) (lf 1237135) (lf 1237135)) (node (lf 565315) (lf 136354475212896) (lf 565315) (lf 565315)) (node (lf 1957999) (lf 101164466110476) (lf 1957999) (lf 1957999))) (node (node (lf 5033271307) (lf 3342709) (lf 5033271307) (lf 5033271307)) (node (lf 10994736874783047434250) (lf 136349643374616) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12322920488879339913230) (lf 1008923970718318668) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 9298276040563618513076) (lf 115461070061650) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5570207763) (lf 107212853313564) (lf 5570207763) (lf 5570207763)) (node (lf 103915996995733) (lf 9298167905236374257692) (lf 103915996995733) (lf 103915996995733)) (node (lf 138003407855771) (lf 1004410478438940684) (lf 138003407855771) (lf 138003407855771)) (node (lf 141304224719037) (lf 882782498953134092) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10268876937) (lf 1080971124630487086) (lf 10268876937) (lf 10268876937)) (node (lf 103916399648939) (lf 123156980039726) (lf 103916399648939) (lf 103916399648939)) (node (lf 7315693605) (lf 1098983323579875366) (lf 7315693605) (lf 7315693605)) (node (lf 3408145) (lf 7231925407792333471780) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1204363) (lf 3408207) (lf 129754720993372) (lf 1204363)) (node (lf 12953329821) (lf 123154966773776) (lf 12953329821) (lf 12953329821)) (node (lf 1630279) (lf 1080962874132201524) (lf 1630279) (lf 1630279)) (node (lf 7584211053) (lf 891794099207192596) (lf 7584211053) (lf 7584211053))) (node (node (lf 9887580933094851559428) (lf 3441023) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11745452175) (lf 837755296490520604) (lf 11745452175) (lf 11745452175)) (node (lf 131956429406352) (lf 9298276029010826690656) (lf 131956429406352) (lf 131956429406352)) (node (lf 16577781975) (lf 909835985507401798) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182728842672787832836) (lf 107214866432040) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9002857885867424759972) (lf 16912449576) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 68725718491165) (lf 860280997248581652) (lf 68725718491165) (lf 68725718491165)) (node (lf 115457138689183988937637950) (lf 7748371182666264117268) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698111123) (lf 1135014320695902262) (lf 14698111123) (lf 14698111123)) (node (lf 35738222026805) (lf 12214435894) (lf 35738222026805) (lf 35738222026805)) (node (lf 6912794663) (lf 105015978426428) (lf 6912794663) (lf 6912794663)) (node (lf 3391773) (lf 882795693092667428) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221568645) (lf 3490139) (lf 909834883042984004) (lf 13221568645)) (node (lf 1466531) (lf 1008885487811264528) (lf 1466531) (lf 1466531)) (node (lf 180324806475844) (lf 1116994970222919738) (lf 180324806475844) (lf 180324806475844)) (node (lf 8255332403) (lf 1098968478159634468) (lf 8255332403) (lf 8255332403))) (node (node (lf 3154239495) (lf 927848735286345744) (lf 3154239495) (lf 3154239495)) (node (lf 131954281660560) (lf 113260167282716) (lf 131954281660560) (lf 131954281660560)) (node (lf 1613973) (lf 12819300488) (lf 1613973) (lf 1613973)) (node (lf 8389615707) (lf 6567707499954620760076) (lf 8389615707) (lf 8389615707))) (node (node (lf 1237015) (lf 13087719478) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 864793387331960872) (lf 100617327796375) (lf 100617327796375)) (node (lf 12987084341976450695200) (lf 1062954525352886292) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067569) (lf 9002812830075578630164) (lf 8658067569) (lf 8658067569))) (node (node (lf 85837127663781805736280076) (lf 117660831105100) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 139100906021021) (lf 113262583201856) (lf 139100906021021) (lf 139100906021021)) (node (lf 7449976939) (lf 103360469106748) (lf 7449976939) (lf 7449976939)) (node (lf 3162411) (lf 9002812839971183280166) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13355786375) (lf 3309923) (lf 13355786375) (lf 13355786375)) (node (lf 56628540203047) (lf 83567984312344) (lf 56628540203047) (lf 56628540203047)) (node (lf 51132458688581) (lf 136347495530568) (lf 51132458688581) (lf 51132458688581)) (node (lf 13724936101522781798452) (lf 945849389363642410) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 149534722342924) (lf 927848735823216664) (lf 149534722342924) (lf 149534722342924)) (node (lf 1482805) (lf 927827290380369948) (lf 1482805) (lf 1482805)) (node (lf 2040023) (lf 129751499767903) (lf 2040023) (lf 2040023)) (node (lf 68727732019261) (lf 7231925394598193938444) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1261025489527685140) (lf 14631329882) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 136902151184565) (lf 138546787221544) (lf 136902151184565) (lf 136902151184565)) (node (lf 1990887) (lf 945846088077295652) (lf 1990887) (lf 1990887)) (node (lf 17248821441) (lf 8707745989688981749780) (lf 17248821441) (lf 17248821441))) (node (node (lf 778273) (lf 1117015865977405536) (lf 778273) (lf 778273)) (node (lf 1564859) (lf 14630469708) (lf 1564859) (lf 1564859)) (node (lf 1941613) (lf 945866978798223434) (lf 1941613) (lf 1941613)) (node (lf 3522871) (lf 1098979476094484530) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 155655) (lf 3162439) (lf 1098981675520393276) (lf 155655)) (node (lf 2214830105) (lf 963849490866176016) (lf 2214830105) (lf 2214830105)) (node (lf 1614019) (lf 138555109113976) (lf 1614019) (lf 1614019)) (node (lf 7449731119) (lf 909804099670196236) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403029131) (lf 3424633) (lf 10403029131) (lf 10403029131)) (node (lf 1053944579064422562) (lf 864774696171208728) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16040714439) (lf 1135026961187029068) (lf 16040714439) (lf 16040714439)) (node (lf 8121147447) (lf 882808890184990780) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659219) (lf 1008913529384468508) (lf 10134659219) (lf 10134659219)) (node (lf 134702322573461) (lf 12080021544) (lf 134702322573461) (lf 134702322573461)) (node (lf 1126021967331868826) (lf 909804096918732812) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 9445872513900345131196) (lf 7748542315054057996300) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12416458905) (lf 963877534721294388) (lf 12416458905) (lf 12416458905)) (node (lf 138001394393259) (lf 105565196386356) (lf 138001394393259) (lf 138001394393259)) (node (lf 16443613413) (lf 945860936517435434) (lf 16443613413) (lf 16443613413)) (node (lf 3522833) (lf 846777896021753892) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1597587) (lf 3539279) (lf 882808887232200764) (lf 1597587)) (node (lf 15100813465) (lf 810727102864588816) (lf 15100813465) (lf 15100813465)) (node (lf 56630687883271) (lf 1008905279020564532) (lf 56630687883271) (lf 56630687883271)) (node (lf 16175194349) (lf 1062930885047582740) (lf 16175194349) (lf 16175194349))) (node (node (lf 86321394720907) (lf 13086818339) (lf 86321394720907) (lf 86321394720907)) (node (lf 16040452239) (lf 963856087935942684) (lf 16040452239) (lf 16040452239)) (node (lf 50033618214931) (lf 105013293678612) (lf 50033618214931) (lf 50033618214931)) (node (lf 2039929) (lf 945866981549686858) (lf 2039929) (lf 2039929))) (node (node (lf 99516339626131) (lf 117660831105064) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424645268) (lf 819754091852234792) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12839492372788972978204) (lf 846758098034458644) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 2105567) (lf 828753600833699860) (lf 2105567) (lf 2105567))) (node (node (lf 8043618171440365453450) (lf 981891933633462330) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860085) (lf 136351656640566) (lf 68723570860085) (lf 68723570860085)) (node (lf 16577781927) (lf 108863999959110) (lf 16577781927) (lf 16577781927)) (node (lf 3359007) (lf 7748542328248197529636) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11074183301) (lf 3277149) (lf 909835982554611782) (lf 11074183301)) (node (lf 10773348921001831055364) (lf 8855401004873196158992) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 50032947060747) (lf 1116998268757803072) (lf 50032947060747) (lf 50032947060747)) (node (lf 16443662515) (lf 846767998538055718) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956871) (lf 878287699444989976) (lf 9731956871) (lf 9731956871)) (node (lf 32439284441139) (lf 136349911810076) (lf 32439284441139) (lf 32439284441139)) (node (lf 1761367) (lf 107761267105860) (lf 1761367) (lf 1761367)) (node (lf 16980599027) (lf 7453151215494289850380) (lf 16980599027) (lf 16980599027))) (node (node (lf 5838921751) (lf 13087801408) (lf 5838921751) (lf 5838921751)) (node (lf 7010591510958326464662) (lf 927847081589604392) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843361) (lf 747687704472633380) (lf 1843361) (lf 1843361)) (node (lf 8658034753) (lf 909828289731313684) (lf 8658034753) (lf 8658034753))) (node (node (lf 88521223348365) (lf 138551552344140) (lf 88521223348365) (lf 88521223348365)) (node (lf 139100905971869) (lf 131954281152576) (lf 139100905971869) (lf 139100905971869)) (node (lf 8255266891) (lf 1004413780731969604) (lf 8255266891) (lf 8255266891)) (node (lf 3359023) (lf 1062950678270148646) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355901063) (lf 3244397) (lf 13355901063) (lf 13355901063)) (node (lf 88859811120682653817520134) (lf 1134990677302902808) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51132458688525) (lf 1117005965339246664) (lf 51132458688525) (lf 51132458688525)) (node (lf 136905641320629) (lf 101167016247346) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 9731956877) (lf 1008913529116033048) (lf 9731956877) (lf 9731956877)) (node (lf 29140480991253) (lf 1134992876326420508) (lf 29140480991253) (lf 29140480991253)) (node (lf 16711868569) (lf 860268902083624972) (lf 16711868569) (lf 16711868569)) (node (lf 68727329366109) (lf 846777894411141132) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 153933775577110) (lf 16107724912) (lf 153933775577110) (lf 153933775577110)) (node (lf 1116998273120780468) (lf 981902372551442472) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1925315) (lf 1062939679261450276) (lf 1925315) (lf 1925315)) (node (lf 3227907) (lf 909808494763917332) (lf 3227907) (lf 3227907))) (node (node (lf 778263) (lf 1135043458626453624) (lf 778263) (lf 778263)) (node (lf 1441187619047702560) (lf 16912449612) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 13429734148749317144652) (lf 115461539463250) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3506491) (lf 8707709977384637136946) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138821) (lf 3342663) (lf 1098986073566904388) (lf 1138821)) (node (lf 2214797329) (lf 95667175669776) (lf 2214797329) (lf 2214797329)) (node (lf 1613893) (lf 963865983540854830) (lf 1613893) (lf 1613893)) (node (lf 16175194287) (lf 1098955284020101132) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624270987) (lf 3187075) (lf 13624270987) (lf 13624270987)) (node (lf 1433647) (lf 963853888912949272) (lf 1433647) (lf 1433647)) (node (lf 16175079631) (lf 1135043453861691468) (lf 16175079631) (lf 16175079631)) (node (lf 7986798647) (lf 103363220570172) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013723795) (lf 327715) (lf 12013723795) (lf 12013723795)) (node (lf 101716973625493) (lf 589864) (lf 101716973625493) (lf 101716973625493)) (node (lf 68725987057755) (lf 105012756447244) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153060609204256956) (lf 945832893736435724) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 3959660571) (lf 1135006070465912884) (lf 3959660571) (lf 3959660571)) (node (lf 138001260109979) (lf 117659824472116) (lf 138001260109979) (lf 138001260109979)) (node (lf 16443547813) (lf 105015709941810) (lf 16443547813) (lf 16443547813)) (node (lf 3293461) (lf 101166076362788) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2483134469) (lf 3277139) (lf 909830484996472892) (lf 2483134469)) (node (lf 8265006124671490523280) (lf 79169938063376) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 98531217821735768159698950) (lf 100060658991158) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2105585) (lf 801730902752641060) (lf 2105585) (lf 2105585))) (node (node (lf 79174300680324) (lf 107212047712272) (lf 79174300680324) (lf 79174300680324)) (node (lf 8781505959233624260750) (lf 1134992876326158364) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12470512453668770955282) (lf 105014367420452) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712130745) (lf 115457848475730) (lf 16712130745) (lf 16712130745))) (node (node (lf 10537345173) (lf 136350381572136) (lf 10537345173) (lf 10537345173)) (node (lf 11437512784544503578646) (lf 98961147199528) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 778327) (lf 891817739512496148) (lf 778327) (lf 778327)) (node (lf 2056415) (lf 765693306687799316) (lf 2056415) (lf 2056415))) (node (node (lf 18143888187405) (lf 113262784528456) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723839311901) (lf 12482871354) (lf 68723839311901) (lf 68723839311901)) (node (lf 7584145449) (lf 129755191378028) (lf 7584145449) (lf 7584145449)) (node (lf 3522847) (lf 945846087875969060) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1105927) (lf 3440993) (lf 1062960569982353482) (lf 1105927)) (node (lf 125356406513826) (lf 9298167898639304491024) (lf 125356406513826) (lf 125356406513826)) (node (lf 99740291233316286277107722) (lf 1008911876090331200) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846315699) (lf 91268592664614) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892706443) (lf 878297595049787416) (lf 13892706443) (lf 13892706443)) (node (lf 92487031319405306755432466) (lf 810733699665920028) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12618104422856248573974) (lf 111059801989194) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846315739) (lf 7231862344203410636812) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429659287) (lf 1335372) (lf 14429659287) (lf 14429659287)) (node (lf 9076653868811560468630) (lf 1135012667535654952) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942187) (lf 860290893927120932) (lf 942187) (lf 942187)) (node (lf 17249050873) (lf 1098979474081218580) (lf 17249050873) (lf 17249050873))) (node (node (lf 6936696433977169445004) (lf 1135020368882270286) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1135012671898730652) (lf 13825065032) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15906726091) (lf 1062957277017636932) (lf 15906726091) (lf 15906726091)) (node (lf 3162419) (lf 801734198334734378) (lf 3162419) (lf 3162419)))) (node (node (node (lf 684626317392527492) (lf 3285391) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 819750800901554310) (lf 102264782405656) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 59928551661581) (lf 1135024762163740744) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104933028021) (lf 909824990391124018) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 9731940489) (lf 107212853018652) (lf 9731940489) (lf 9731940489)) (node (lf 64325524299813) (lf 1134992876326453276) (lf 64325524299813) (lf 64325524299813)) (node (lf 16711950489) (lf 860278797688422412) (lf 16711950489) (lf 16711950489)) (node (lf 114852675792889672658419804) (lf 101164465750028) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10268893333) (lf 16912769148) (lf 10268893333) (lf 10268893333)) (node (lf 1116998273120764056) (lf 1135030259721961512) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 8929278100447367282850) (lf 105015709843494) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326211) (lf 6567788577942053109796) (lf 3326211) (lf 3326211))) (node (node (lf 1319063) (lf 7084234350616960499728) (lf 1319063) (lf 1319063)) (node (lf 1441222253865320480) (lf 119861129461846) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 139104396091627) (lf 129749620613212) (lf 139104396091627) (lf 139104396091627)) (node (lf 3408193) (lf 8707746006181656166450) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138823) (lf 3260747) (lf 1098989372101787722) (lf 1138823)) (node (lf 6509830161) (lf 9664266256) (lf 6509830161) (lf 6509830161)) (node (lf 11953940559313576148996) (lf 864790089333997620) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040911023) (lf 801722106659618836) (lf 16040911023) (lf 16040911023))) (node (node (lf 7453250302387237781643) (lf 3506557) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11142328850567594852390) (lf 1134990677303197720) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16107962574) (lf 8265123247394833252438) (lf 16107962574) (lf 16107962574)) (node (lf 16712130775) (lf 909834885995774020) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161436819) (lf 107214061027368) (lf 14161436819) (lf 14161436819)) (node (lf 134702859460773) (lf 14630469672) (lf 134702859460773) (lf 134702859460773)) (node (lf 68725718605853) (lf 1098983321835044876) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007735) (lf 828752501322055700) (lf 1007735) (lf 1007735))) (node (node (lf 10537361547) (lf 981891933365026870) (lf 10537361547) (lf 10537361547)) (node (lf 9224227824150620029082) (lf 136351522422836) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843847) (lf 105015306584114) (lf 843847) (lf 843847)) (node (lf 3473689) (lf 7453331372673524531236) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4630814725) (lf 3424599) (lf 9002956967253887303740) (lf 4630814725)) (node (lf 417827) (lf 1116971880478736400) (lf 417827) (lf 417827)) (node (lf 1035941177349128326) (lf 8265123229802647207990) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7852679219) (lf 891802895300214820) (lf 7852679219) (lf 7852679219))) (node (node (lf 1171471) (lf 878300893047848976) (lf 1171471) (lf 1171471)) (node (lf 16174817425) (lf 102265050841116) (lf 16174817425) (lf 16174817425)) (node (lf 1728709) (lf 105014770073642) (lf 1728709) (lf 1728709)) (node (lf 17249018041) (lf 134149546344540) (lf 17249018041) (lf 17249018041))) (node (node (lf 10537312389) (lf 13087653934) (lf 10537312389) (lf 10537312389)) (node (lf 135802102669491) (lf 1008905279020367912) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827031) (lf 945837291984273428) (lf 1827031) (lf 1827031)) (node (lf 1958111) (lf 7305712375291212873748) (lf 1958111) (lf 1958111))) (node (node (lf 51131384569877) (lf 131954482479176) (lf 51131384569877) (lf 51131384569877)) (node (lf 106115557187741) (lf 136351925076026) (lf 106115557187741) (lf 106115557187741)) (node (lf 7583899689) (lf 882810542942093372) (lf 7583899689) (lf 7583899689)) (node (lf 3309861) (lf 9003074047650059616292) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9666409167489918418951) (lf 3539297) (lf 9666409167489918418951) (lf 9666409167489918418951)) (node (lf 1368103) (lf 8264843990133075312664) (lf 1368103) (lf 1368103)) (node (lf 981897982089117834) (lf 117653516157000) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 68727597867061) (lf 846770197561311274) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7600842263877932630150) (lf 878304192119652376) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8929061901273753084066) (lf 837755297430192156) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16577650839) (lf 12818907228) (lf 16577650839) (lf 16577650839)) (node (lf 16846119099) (lf 9002749775282748817420) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429642887) (lf 13826023502) (lf 14429642887) (lf 14429642887)) (node (lf 106115288719513) (lf 113254932774952) (lf 106115288719513) (lf 106115288719513)) (node (lf 1990885) (lf 891802892548751396) (lf 1990885) (lf 1990885)) (node (lf 17249018097) (lf 846758099980615700) (lf 17249018097) (lf 17249018097))) (node (node (lf 846763051944411276) (lf 1135024766928781398) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 516155) (lf 16643981384) (lf 516155) (lf 516155)) (node (lf 16846250187) (lf 945864786217418822) (lf 16846250187) (lf 16846250187)) (node (lf 3359031) (lf 846777896961278002) (lf 3359031) (lf 3359031)))) (node (node (node (lf 83572548509828) (lf 3178869) (lf 83572548509828) (lf 83572548509828)) (node (lf 8486322024707295297670) (lf 113259898847256) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 43435743043599) (lf 1135030259721961544) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980549861) (lf 103366442156092) (lf 16980549861) (lf 16980549861))) (node (node (lf 1187977) (lf 878300893853155356) (lf 1187977) (lf 1187977)) (node (lf 101716973740197) (lf 8855419025868775440412) (lf 101716973740197) (lf 101716973740197)) (node (lf 50033349713947) (lf 860290892316508172) (lf 50033349713947) (lf 50033349713947)) (node (lf 139105067245805) (lf 846753701934104588) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 88520954912905) (lf 878304193596047406) (lf 88520954912905) (lf 88520954912905)) (node (lf 32439015923739) (lf 98967723868206) (lf 32439015923739) (lf 32439015923739)) (node (lf 827461) (lf 945860936248999974) (lf 827461) (lf 827461)) (node (lf 3244301) (lf 6936741473815424745508) (lf 3244301) (lf 3244301))) (node (node (lf 1269911) (lf 702640709391581200) (lf 1269911) (lf 1269911)) (node (lf 12953526433) (lf 138552827412566) (lf 12953526433) (lf 12953526433)) (node (lf 131957302051044) (lf 738667313829806092) (lf 131957302051044) (lf 131957302051044)) (node (lf 3522881) (lf 909824987438334002) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 286725) (lf 3260741) (lf 1098976173398655026) (lf 286725)) (node (lf 1564823) (lf 864770297587630096) (lf 1564823) (lf 1564823)) (node (lf 581699) (lf 138553498501216) (lf 581699) (lf 581699)) (node (lf 7584211023) (lf 846753704886894604) (lf 7584211023) (lf 7584211023))) (node (node (lf 2885804043) (lf 3252619) (lf 2885804043) (lf 2885804043)) (node (lf 10994736881380117200906) (lf 138548666662936) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 13893198023) (lf 1080981565829988428) (lf 13893198023) (lf 13893198023)) (node (lf 2023543) (lf 12349145180) (lf 2023543) (lf 2023543))) (node (node (lf 5570224147) (lf 927848736091652124) (lf 5570224147) (lf 5570224147)) (node (lf 134702859460787) (lf 9150666010240467468316) (lf 134702859460787) (lf 134702859460787)) (node (lf 138003407790235) (lf 891817738975625228) (lf 138003407790235) (lf 138003407790235)) (node (lf 141304224653501) (lf 8707745985290935238668) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12416393365) (lf 878304193998700596) (lf 12416393365) (lf 12416393365)) (node (lf 103916399648923) (lf 138550143057966) (lf 103916399648923) (lf 103916399648923)) (node (lf 7852564549) (lf 105015709876266) (lf 7852564549) (lf 7852564549)) (node (lf 3440913) (lf 7305712384087305895972) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1335435) (lf 3440975) (lf 134152767570012) (lf 1335435)) (node (lf 15100813469) (lf 131951059927056) (lf 15100813469) (lf 15100813469)) (node (lf 47834058006599) (lf 1135006070465953844) (lf 47834058006599) (lf 47834058006599)) (node (lf 8657969261) (lf 909808497716707348) (lf 8657969261) (lf 8657969261))) (node (node (lf 81000833945388945089052676) (lf 3473791) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452267) (lf 864776894657396764) (lf 16040452267) (lf 16040452267)) (node (lf 16107962512) (lf 105012756807692) (lf 16107962512) (lf 16107962512)) (node (lf 16577781943) (lf 108860778709062) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182836929063844724740) (lf 13086818344) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002857885867424759956) (lf 810743593928343592) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12839492374438441861196) (lf 860285395295158292) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 2105595) (lf 738671708923527188) (lf 2105595) (lf 2105595))) (node (node (lf 12550627467) (lf 864793393975787578) (lf 12550627467) (lf 12550627467)) (node (lf 35738222026781) (lf 117659958689846) (lf 35738222026781) (lf 35738222026781)) (node (lf 16040911047) (lf 107764958822468) (lf 16040911047) (lf 16040911047)) (node (lf 3473693) (lf 8707745998485074772004) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10000375941) (lf 3539291) (lf 8707773037675025088580) (lf 10000375941)) (node (lf 1351717) (lf 1116971880478769168) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 105558217130048) (lf 1663051) (lf 1663051)) (node (lf 7718199347) (lf 765703205245239334) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301723143) (lf 963877532305375248) (lf 5301723143) (lf 5301723143)) (node (lf 131954281660560) (lf 117658213859356) (lf 131954281660560) (lf 131954281660560)) (node (lf 2007189) (lf 12349145183) (lf 2007189) (lf 2007189)) (node (lf 8389615675) (lf 828743704692031500) (lf 8389615675) (lf 8389615675))) (node (node (lf 3691192343) (lf 12483584058) (lf 3691192343) (lf 3691192343)) (node (lf 135801968418983) (lf 1135009369000722472) (lf 135801968418983) (lf 135801968418983)) (node (lf 12987084341976450695200) (lf 1062930883168428052) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067553) (lf 846777894948012052) (lf 8658067553) (lf 8658067553))) (node (node (lf 86322065875085) (lf 119859854393420) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115557138589) (lf 117660629778496) (lf 106115557138589) (lf 106115557138589)) (node (lf 7315742795) (lf 1098983325056270396) (lf 7315742795) (lf 7315742795)) (node (lf 3244331) (lf 846777896155971622) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11208351879) (lf 3342691) (lf 11208351879) (lf 11208351879)) (node (lf 56628003266567) (lf 981868287690604568) (lf 56628003266567) (lf 56628003266567)) (node (lf 59928551710789) (lf 138546787221576) (lf 59928551710789) (lf 59928551710789)) (node (lf 13724936103172250566708) (lf 93467615920170) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1224996691971784716) (lf 963859940656201752) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 33538661834789) (lf 1008892084880998428) (lf 33538661834789) (lf 33538661834789)) (node (lf 1761433) (lf 134149546344511) (lf 1761433) (lf 1761433)) (node (lf 70926889558125) (lf 801717705660317708) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1261025489527685140) (lf 15033720928) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 136901614280857) (lf 963883575726948392) (lf 136901614280857) (lf 136901614280857)) (node (lf 1892547) (lf 105014367060004) (lf 1892547) (lf 1892547)) (node (lf 3162371) (lf 9002893894868871446548) (lf 3162371) (lf 3162371))) (node (node (lf 221207) (lf 1135030264486920288) (lf 221207) (lf 221207)) (node (lf 1564855) (lf 15033172044) (lf 1564855) (lf 1564855)) (node (lf 68727060930637) (lf 111057050501194) (lf 68727060930637) (lf 68727060930637)) (node (lf 3359035) (lf 7231970451485188653106) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 155659) (lf 3211591) (lf 909834889216999492) (lf 155659)) (node (lf 2214830097) (lf 981863889644093456) (lf 2214830097) (lf 2214830097)) (node (lf 1630403) (lf 6862999539014284247086) (lf 1630403) (lf 1630403)) (node (lf 16175194347) (lf 945832896689225740) (lf 16175194347) (lf 16175194347))) (node (node (lf 11476770955) (lf 3449251) (lf 11476770955) (lf 11476770955)) (node (lf 1053937981793255562) (lf 8265006119719660945432) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 13893165199) (lf 1080987063388209228) (lf 13893165199) (lf 13893165199)) (node (lf 7986896983) (lf 891816089439748156) (lf 7986896983) (lf 7986896983))) (node (node (lf 10403094675) (lf 1080971123422527516) (lf 10403094675) (lf 10403094675)) (node (lf 103916265447589) (lf 12214255656) (lf 103916265447589) (lf 103916265447589)) (node (lf 1126021967331803290) (lf 1004413776973873164) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1153060609606975676) (lf 909804096717406220) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12416393353) (lf 981891933230809140) (lf 12416393353) (lf 12416393353)) (node (lf 138001394393243) (lf 12080185396) (lf 138001394393243) (lf 138001394393243)) (node (lf 15906676933) (lf 105014769713194) (lf 15906676933) (lf 15906676933)) (node (lf 3178773) (lf 882806693040783396) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7158066364012550996100) (lf 3162451) (lf 8707746011679214305340) (lf 7158066364012550996100)) (node (lf 12953329809) (lf 864770298124697616) (lf 12953329809) (lf 12953329809)) (node (lf 98531217821735768226848834) (lf 1080962874132234292) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1974511) (lf 1098959682066612244) (lf 1974511) (lf 1974511))) (node (node (lf 86321394720901) (lf 113262784528419) (lf 86321394720901) (lf 86321394720901)) (node (lf 96218744414351) (lf 1008892084880736284) (lf 96218744414351) (lf 96218744414351)) (node (lf 12470512453668972421186) (lf 81372988039188) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 1693423836756623476) (lf 111059801964618) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 10537312403) (lf 119859854393384) (lf 10537312403) (lf 10537312403)) (node (lf 1499191) (lf 837768490630152232) (lf 1499191) (lf 1499191)) (node (lf 12839492374438441746460) (lf 860290892853379092) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 2105535) (lf 6936723450620822208532) (lf 2105535) (lf 2105535))) (node (node (lf 1286173) (lf 1116994973108994106) (lf 1286173) (lf 1286173)) (node (lf 68723570860061) (lf 138550679928886) (lf 68723570860061) (lf 68723570860061)) (node (lf 15503777959) (lf 111063493705802) (lf 15503777959) (lf 15503777959)) (node (lf 3440927) (lf 909817290856939556) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221666949) (lf 3318163) (lf 1062958370959097926) (lf 13221666949)) (node (lf 88255274414891845003001860) (lf 9298122862643030704144) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 99740291233317385855918146) (lf 1135012667535720512) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16577880275) (lf 882796795557085222) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745239183) (lf 107212584583192) (lf 11745239183) (lf 11745239183)) (node (lf 63225610018867) (lf 138548935098396) (lf 63225610018867) (lf 63225610018867)) (node (lf 65426781003847) (lf 108864470057030) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980599019) (lf 8707529812508821061644) (lf 16980599019) (lf 16980599019))) (node (node (lf 10268893331) (lf 1335368) (lf 10268893331) (lf 10268893331)) (node (lf 9076653869361651925158) (lf 963875879145439272) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 876645) (lf 860280998322323492) (lf 876645) (lf 876645)) (node (lf 8657969249) (lf 945857086750343188) (lf 8657969249) (lf 8657969249))) (node (node (lf 103914654638229) (lf 963883583041880142) (lf 103914654638229) (lf 103914654638229)) (node (lf 864795044787683484) (lf 136352327729216) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 7181262891) (lf 945863686705791044) (lf 7181262891) (lf 7181262891)) (node (lf 3440943) (lf 1098979475289178150) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13356032135) (lf 3260781) (lf 13356032135) (lf 13356032135)) (node (lf 100617059360903) (lf 95667712540696) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928551710733) (lf 1135020364117164104) (lf 59928551710733) (lf 59928551710733)) (node (lf 16980549875) (lf 846774595607822386) (lf 16980549875) (lf 16980549875))) (node (node (lf 9731956877) (lf 1080971123154092056) (lf 9731956877) (lf 9731956877)) (node (lf 64324987412517) (lf 981870486714155036) (lf 64324987412517) (lf 64324987412517)) (node (lf 2040033) (lf 666609717040283660) (lf 2040033) (lf 2040033)) (node (lf 68727329366077) (lf 882806691430170636) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 153933775577108) (lf 16644333688) (lf 153933775577108) (lf 153933775577108)) (node (lf 9150449853405433594008) (lf 1080981565829988392) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1925283) (lf 1098983323445657636) (lf 1925283) (lf 1925283)) (node (lf 3285391) (lf 8707773011286746021908) (lf 3285391) (lf 3285391))) (node (node (lf 778255) (lf 5756068777307456864272) (lf 778255) (lf 778255)) (node (lf 1441222253865320508) (lf 123159127523406) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 13429788193594314408012) (lf 115455097012306) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3326269) (lf 9002857882564526833714) (lf 3326269) (lf 3326269))))) (node (node (node (node (lf 1204357) (lf 3424585) (lf 1098987173078532166) (lf 1204357)) (node (lf 4362346521) (lf 98965710602256) (lf 4362346521) (lf 4362346521)) (node (lf 55530505183301) (lf 6863008549512073887796) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040943823) (lf 738671711876317204) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476885643) (lf 3391869) (lf 11476885643) (lf 11476885643)) (node (lf 25841409253391) (lf 1008889885857742872) (lf 25841409253391) (lf 25841409253391)) (node (lf 15101190289) (lf 8265105228598277226574) (lf 15101190289) (lf 15101190289)) (node (lf 7986667575) (lf 1062952875280138300) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161207443) (lf 1335336) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025317) (lf 622632) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332555816989) (lf 76972190040076) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056887) (lf 1062926485121892364) (lf 1056887) (lf 1056887))) (node (node (lf 6107144219) (lf 837769597188259894) (lf 6107144219) (lf 6107144219)) (node (lf 138001260044443) (lf 119858847760436) (lf 138001260044443) (lf 138001260044443)) (node (lf 15369543845) (lf 860290894866645042) (lf 15369543845) (lf 15369543845)) (node (lf 3326229) (lf 1062950678135930916) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630618117) (lf 3293523) (lf 8707773033276978577468) (lf 4630618117)) (node (lf 303139) (lf 927820693310603280) (lf 303139) (lf 303139)) (node (lf 118211393151111) (lf 963870381587365942) (lf 118211393151111) (lf 118211393151111)) (node (lf 1990771) (lf 101166076723236) (lf 1990771) (lf 1990771))) (node (node (lf 85771571798154) (lf 10939924496) (lf 85771571798154) (lf 85771571798154)) (node (lf 12953444497) (lf 95667980976156) (lf 12953444497) (lf 12953444497)) (node (lf 14698602707) (lf 90169081061412) (lf 14698602707) (lf 14698602707)) (node (lf 17249018101) (lf 1062964969908043858) (lf 17249018101) (lf 17249018101))) (node (node (lf 10268876933) (lf 136352529055784) (lf 10268876933) (lf 10268876933)) (node (lf 11437512784544503480342) (lf 927840484519739432) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 778319) (lf 891794096455729172) (lf 778319) (lf 778319)) (node (lf 2056383) (lf 828760197903564820) (lf 2056383) (lf 2056383))) (node (node (lf 33537319477261) (lf 117660831105096) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570810909) (lf 113262180548666) (lf 68723570810909) (lf 68723570810909)) (node (lf 8121098341) (lf 129754720993375) (lf 8121098341) (lf 8121098341)) (node (lf 3178789) (lf 9002956954059747770404) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764852231) (lf 3473761) (lf 1062964968028864594) (lf 4764852231)) (node (lf 125355399856260) (lf 702645107438092312) (lf 125355399856260) (lf 125355399856260)) (node (lf 99740291233317385788735498) (lf 1135012667535753280) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16309182643) (lf 1062940780652232742) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745222791) (lf 878300893584719896) (lf 11745222791) (lf 11745222791)) (node (lf 102816619602099) (lf 810733699934355484) (lf 102816619602099) (lf 102816619602099)) (node (lf 14430134471) (lf 115461539823698) (lf 14430134471) (lf 14430134471)) (node (lf 16846315707) (lf 7453223273088327909388) (lf 16846315707) (lf 16846315707))) (node (node (lf 12282159251) (lf 622659) (lf 12282159251) (lf 12282159251)) (node (lf 106115288719541) (lf 5100863528) (lf 106115288719541) (lf 106115288719541)) (node (lf 106994141370981130044981282) (lf 882810541331480612) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050865) (lf 7305757411287486660628) (lf 17249050865) (lf 17249050865))) (node (node (lf 720662262378037388) (lf 981902379597906006) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1135011022429913244) (lf 14630469704) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 15906726059) (lf 1062957271447494724) (lf 15906726059) (lf 15906726059)) (node (lf 3227955) (lf 909828291207708714) (lf 3227955) (lf 3227955)))) (node (node (node (lf 79174032212100) (lf 3482023) (lf 79174032212100) (lf 79174032212100)) (node (lf 1035927981531652258) (lf 105563317338136) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 59929625468941) (lf 1008926169741606984) (lf 59929625468941) (lf 59929625468941)) (node (lf 16712114405) (lf 97865662431282) (lf 16712114405) (lf 16712114405))) (node (node (lf 9731940489) (lf 10940022812) (lf 9731940489) (lf 9731940489)) (node (lf 64325524299797) (lf 8855401011470265925660) (lf 64325524299797) (lf 64325524299797)) (node (lf 136354475983000) (lf 765688908842614796) (lf 136354475983000) (lf 136354475983000)) (node (lf 114852675792889672658288700) (lf 1062950676525318156) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 101715094462601) (lf 16913031292) (lf 101715094462601) (lf 101715094462601)) (node (lf 1531963) (lf 1117024657037197352) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 860290894061338662) (lf 1876069) (lf 1876069)) (node (lf 3408135) (lf 828753601907441700) (lf 3408135) (lf 3408135))) (node (node (lf 1319055) (lf 684626313029550096) (lf 1319055) (lf 1319055)) (node (lf 12953559225) (lf 123159664394326) (lf 12953559225) (lf 12953559225)) (node (lf 139104396091621) (lf 134153237332060) (lf 139104396091621) (lf 139104396091621)) (node (lf 3440961) (lf 9002893911361545863218) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204359) (lf 3293515) (lf 115461069701202) (lf 1204359)) (node (lf 6510092321) (lf 9664299024) (lf 6510092321) (lf 6510092321)) (node (lf 11953940561512599404548) (lf 864790089602433076) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040714415) (lf 101165002981396) (lf 16040714415) (lf 16040714415))) (node (node (lf 1155085) (lf 3359103) (lf 1155085) (lf 1155085)) (node (lf 11142328850567594852366) (lf 7896134288639582126104) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15034073232) (lf 8855446081551400173658) (lf 15034073232) (lf 15034073232)) (node (lf 16712130743) (lf 107761267081284) (lf 16712130743) (lf 16712130743))) (node (node (lf 1220629) (lf 107214463729704) (lf 1220629) (lf 1220629)) (node (lf 134702859460757) (lf 15033172008) (lf 134702859460757) (lf 134702859460757)) (node (lf 68725987057741) (lf 860277698713649172) (lf 68725987057741) (lf 68725987057741)) (node (lf 1007727) (lf 6936714443421567451156) (lf 1007727) (lf 1007727))) (node (node (lf 12550643867) (lf 1008913531129298998) (lf 12550643867) (lf 12550643867)) (node (lf 9224227824150619963546) (lf 138550545711156) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 843815) (lf 97862910967858) (lf 843815) (lf 843815)) (node (lf 3490073) (lf 846766896073637924) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9463472261) (lf 3539287) (lf 1062952873400959036) (lf 9463472261)) (node (lf 1351843) (lf 1134986279256653840) (lf 1351843) (lf 1351843)) (node (lf 1035945575395639430) (lf 864793387868880954) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986896979) (lf 909817293809729572) (lf 7986896979) (lf 7986896979))) (node (node (lf 1140973575) (lf 878301992559493136) (lf 1140973575) (lf 1140973575)) (node (lf 12886327440) (lf 105563585773596) (lf 12886327440) (lf 12886327440)) (node (lf 2007251) (lf 105015306944562) (lf 2007251) (lf 2007251)) (node (lf 1153058410315284664) (lf 1099008060578234476) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12147990677) (lf 12080930868) (lf 12147990677) (lf 12147990677)) (node (lf 101717107859607) (lf 1080962874132037672) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827023) (lf 81370034987028) (lf 1827023) (lf 1827023)) (node (lf 1958079) (lf 7453286327881157722132) (lf 1958079) (lf 1958079))) (node (node (lf 51131384569869) (lf 136352529055816) (lf 51131384569869) (lf 51131384569869)) (node (lf 139101174472891) (lf 138550948364346) (lf 139101174472891) (lf 139101174472891)) (node (lf 8120770601) (lf 882808887433527356) (lf 8120770601) (lf 8120770601)) (node (lf 3326245) (lf 6936741474914936373286) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9597689991) (lf 3162467) (lf 9597689991) (lf 9597689991)) (node (lf 30239724216359) (lf 10200875032) (lf 30239724216359) (lf 30239724216359)) (node (lf 1053955576127045770) (lf 119852807848008) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13724936103172250681444) (lf 882798994580340778) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1187857) (lf 107212584845336) (lf 1187857) (lf 1187857)) (node (lf 8929043885775664726162) (lf 864776895194464284) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804116066455) (lf 9127583836) (lf 135804116066455) (lf 135804116066455)) (node (lf 9298289549712696230074) (lf 828753600296828940) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14429905047) (lf 14362632278) (lf 14429905047) (lf 14429905047)) (node (lf 136902151184567) (lf 117653516156968) (lf 136902151184567) (lf 136902151184567)) (node (lf 1876163) (lf 909832139095752740) (lf 1876163) (lf 1876163)) (node (lf 17249018049) (lf 9002857866071852417044) (lf 17249018049) (lf 17249018049))) (node (node (lf 846764701413179532) (lf 1008926176385433690) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 516151) (lf 16912449608) (lf 516151) (lf 516151)) (node (lf 16846250155) (lf 945864779774967878) (lf 16846250155) (lf 16846250155)) (node (lf 3424567) (lf 882806693980307506) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1138699) (lf 3228021) (lf 1138699) (lf 1138699)) (node (lf 2751782949) (lf 117657945423896) (lf 2751782949) (lf 2751782949)) (node (lf 61028197523471) (lf 1135043453861691464) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104664461493) (lf 107764488667204) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1319057) (lf 878301993364799516) (lf 1319057) (lf 1319057)) (node (lf 101716973740181) (lf 9298140883638609985564) (lf 101716973740181) (lf 101716973740181)) (node (lf 104576584825608357357895706) (lf 846753702135431180) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245757) (lf 8707709956493916209164) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 101715631349909) (lf 107214061240366) (lf 101715631349909) (lf 101715631349909)) (node (lf 67623924949035) (lf 105564793733166) (lf 67623924949035) (lf 67623924949035)) (node (lf 827429) (lf 105014501277734) (lf 827429) (lf 827429)) (node (lf 3293453) (lf 7748398213060121411620) (lf 3293453) (lf 3293453))) (node (node (lf 1269903) (lf 85771570872336) (lf 1269903) (lf 1269903)) (node (lf 17248559289) (lf 123159932829786) (lf 17248559289) (lf 17248559289)) (node (lf 138554573168874) (lf 747674513084563468) (lf 138554573168874) (lf 138554573168874)) (node (lf 3547567) (lf 8707773027779420438578) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 548869) (lf 3293509) (lf 103366441795644) (lf 548869)) (node (lf 1826967) (lf 79169937801232) (lf 1826967) (lf 1826967)) (node (lf 614467) (lf 136355548954736) (lf 614467) (lf 614467)) (node (lf 7584210991) (lf 882782501905924108) (lf 7584210991) (lf 7584210991))) (node (node (lf 5033517067) (lf 3375481) (lf 5033517067) (lf 5033517067)) (node (lf 129204361715851) (lf 810731500911099928) (lf 129204361715851) (lf 129204361715851)) (node (lf 16040714443) (lf 1135024762163740748) (lf 16040714443) (lf 16040714443)) (node (lf 8121147495) (lf 129754721222764) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570256915) (lf 963877533110681628) (lf 5570256915) (lf 5570256915)) (node (lf 99517816152213) (lf 9298275991627431346204) (lf 99517816152213) (lf 99517816152213)) (node (lf 1126021967331868874) (lf 891789698409218060) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 139104664527037) (lf 7453376395475658784780) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 101715631349897) (lf 107214463893556) (lf 101715631349897) (lf 101715631349897)) (node (lf 138001394393267) (lf 100067638165556) (lf 138001394393267) (lf 138001394393267)) (node (lf 7852564517) (lf 882810541734133802) (lf 7852564517) (lf 7852564517)) (node (lf 3457297) (lf 801730899799851044) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1597579) (lf 3457359) (lf 1099008063799459948) (lf 1597579)) (node (lf 10805780625) (lf 136349106503696) (lf 10805780625) (lf 10805780625)) (node (lf 56630687899719) (lf 963869282075770932) (lf 56630687899719) (lf 56630687899719)) (node (lf 1657395039200723052) (lf 945837294735736852) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9887797105876965343236) (lf 3506559) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11745419407) (lf 85766739132444) (lf 11745419407) (lf 11745419407)) (node (lf 1728595) (lf 76974941528076) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 1062958372838277190) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182836931262867980292) (lf 13086851112) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9002839869819446395028) (lf 95662343831592) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12839366271999406604316) (lf 105015709696020) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 2105591) (lf 9002749779680795328532) (lf 2105591) (lf 2105591))) (node (node (lf 14698111115) (lf 927848738104918074) (lf 14698111115) (lf 14698111115)) (node (lf 68723839311931) (lf 123157516910646) (lf 68723839311931) (lf 68723839311931)) (node (lf 16040911015) (lf 107764488331332) (lf 16040911015) (lf 16040911015)) (node (lf 3490077) (lf 9002893903664964468772) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074117765) (lf 3178845) (lf 1062957271447470148) (lf 11074117765)) (node (lf 10773132748219717271556) (lf 1134986279256686608) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 50033081294923) (lf 1008911876090298432) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577896691) (lf 801732002264268838) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301985295) (lf 981891930814890000) (lf 5301985295) (lf 5301985295)) (node (lf 16107700368) (lf 123155772080156) (lf 16107700368) (lf 16107700368)) (node (lf 16443285653) (lf 103363220332604) (lf 16443285653) (lf 16443285653)) (node (lf 8255332411) (lf 6936642381429482881036) (lf 8255332411) (lf 8255332411))) (node (node (lf 5838675991) (lf 13087752250) (lf 5838675991) (lf 5838675991)) (node (lf 135801968418967) (lf 105557948629032) (lf 135801968418967) (lf 135801968418967)) (node (lf 1585337444088922144) (lf 1098983322371915796) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 8658067521) (lf 882806691967041556) (lf 8658067521) (lf 8658067521))) (node (node (lf 103914386186389) (lf 123156241842252) (lf 103914386186389) (lf 103914386186389)) (node (lf 139101174472885) (lf 119859653066816) (lf 139101174472885) (lf 139101174472885)) (node (lf 7315742763) (lf 909834889686761540) (lf 7315742763) (lf 7315742763)) (node (lf 3309867) (lf 882806693175001126) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13355835527) (lf 3211625) (lf 13355835527) (lf 13355835527)) (node (lf 56628540137479) (lf 1080947480969150488) (lf 56628540137479) (lf 56628540137479)) (node (lf 42336231399437) (lf 963883575726948424) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104933028083) (lf 1062942979675488298) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 149535729000462) (lf 963877532842246168) (lf 149535729000462) (lf 149535729000462)) (node (lf 33538661834773) (lf 1080949679992668188) (lf 33538661834773) (lf 33538661834773)) (node (lf 16711950551) (lf 134153237495924) (lf 16711950551) (lf 16711950551)) (node (lf 70926889558109) (lf 8707664920497642422284) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1261025489527685140) (lf 15033983072) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 136902151184537) (lf 981897974504865832) (lf 136902151184537) (lf 136902151184537)) (node (lf 1892515) (lf 90166329573412) (lf 1892515) (lf 1892515)) (node (lf 3187075) (lf 891794096254402580) (lf 3187075) (lf 3187075))) (node (node (lf 221199) (lf 1117024662070427760) (lf 221199) (lf 221199)) (node (lf 1564847) (lf 16107044940) (lf 1564847) (lf 1564847)) (node (lf 110016824881924623630630988) (lf 1062972121162809418) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3391803) (lf 7453331380370105925682) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260743) (lf 107764488306756) (lf 77978150488493595035746308)) (node (lf 4362346525) (lf 1008885487810969616) (lf 4362346525) (lf 4362346525)) (node (lf 1663171) (lf 9298023799943902789678) (lf 1663171) (lf 1663171)) (node (lf 16175194343) (lf 76974941503500) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624254603) (lf 3506553) (lf 13624254603) (lf 13624254603)) (node (lf 1053944578863022218) (lf 83567984574488) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16040714383) (lf 1117015860944044108) (lf 16040714383) (lf 16040714383)) (node (lf 7986896951) (lf 909830487949262908) (lf 7986896951) (lf 7986896951))) (node (node (lf 12013707411) (lf 1116999920441557020) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447573) (lf 12482723880) (lf 103916265447573) (lf 103916265447573)) (node (lf 9224371956382669815962) (lf 945860934504169484) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606910140) (lf 8707773006888699510796) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 6789122479188201341064) (lf 1008913530995081268) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 102816351084699) (lf 12080218164) (lf 102816351084699) (lf 102816351084699)) (node (lf 15906676901) (lf 93464864456746) (lf 15906676901) (lf 15906676901)) (node (lf 3227925) (lf 909828290805055524) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1089541) (lf 3195219) (lf 9002893916859104002108) (lf 1089541)) (node (lf 15100813457) (lf 8265006115321614434320) (lf 15100813457) (lf 15100813457)) (node (lf 98531217785703672605851654) (lf 1135006070465986612) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 17248952557) (lf 747687707224096804) (lf 17248952557) (lf 17248952557))) (node (node (lf 702640716170477700) (lf 878285499884830736) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 131403384971407) (lf 1080949679992406044) (lf 131403384971407) (lf 131403384971407)) (node (lf 12470404365078690807826) (lf 122605479723028) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16712130805) (lf 1062960571861532746) (lf 16712130805) (lf 16712130805))) (node (node (lf 12147925139) (lf 123158389325864) (lf 12147925139) (lf 12147925139)) (node (lf 30239992635415) (lf 864790088797028392) (lf 30239992635415) (lf 30239992635415)) (node (lf 794719) (lf 882810540257738772) (lf 794719) (lf 794719)) (node (lf 2056439) (lf 828755799856988180) (lf 2056439) (lf 2056439))) (node (node (lf 15944730714125) (lf 1116999922454822970) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738221977629) (lf 105565599039546) (lf 35738221977629) (lf 35738221977629)) (node (lf 1108016365720617126) (lf 115461540216914) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3473695) (lf 8707773020082839044132) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221798021) (lf 3375457) (lf 945866978596896842) (lf 13221798021)) (node (lf 10773348927598900822020) (lf 8265123208911926280208) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 99739700883462732043010058) (lf 963875879145537600) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16577880243) (lf 891803994811842598) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892722831) (lf 10939990040) (lf 13892722831) (lf 13892722831)) (node (lf 63225878454323) (lf 6715425576528734748700) (lf 63225878454323) (lf 63225878454323)) (node (lf 47834326425623) (lf 108860778733638) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980599003) (lf 828752500785184780) (lf 16980599003) (lf 16980599003))) (node (node (lf 10268893319) (lf 1597512) (lf 10268893319) (lf 10268893319)) (node (lf 9076653869361651925142) (lf 1080969471201902632) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942181) (lf 860285396368900132) (lf 942181) (lf 942181)) (node (lf 8657969217) (lf 101165002620948) (lf 8657969217) (lf 8657969217))) (node (node (lf 103914654638221) (lf 981897981551394894) (lf 103914654638221) (lf 103914654638221)) (node (lf 1135012671898730676) (lf 138551351017536) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 16040960235) (lf 945863680263340100) (lf 16040960235) (lf 16040960235)) (node (lf 3457327) (lf 846767995585265702) (lf 3457327) (lf 3457327)))) (node (node (node (lf 7305658333200028598407) (lf 3309933) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 127005875364007) (lf 98966247473176) (lf 127005875364007) (lf 127005875364007)) (node (lf 59929625468997) (lf 1008923970718318664) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104933028069) (lf 882803392626851890) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1187983) (lf 1116999920173121560) (lf 1187983) (lf 1187983)) (node (lf 64324987412501) (lf 1008892084881031196) (lf 64324987412501) (lf 64324987412501)) (node (lf 1843353) (lf 860277698176778252) (lf 1843353) (lf 1843353)) (node (lf 68727329235005) (lf 909828289194442764) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 84122774184073) (lf 16643981379) (lf 84122774184073) (lf 84122774184073)) (node (lf 1116994424628740248) (lf 1135024762163740712) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1990851) (lf 860280998456541222) (lf 1990851) (lf 1990851)) (node (lf 3293443) (lf 945837291782946836) (lf 3293443) (lf 3293443))) (node (node (lf 86441664369572614215221262) (lf 684626310882066448) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11806492703664705601568) (lf 136353267253326) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13429788191944845590604) (lf 1062964968028889170) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3350935) (lf 7453367409167124955186) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3162443) (lf 111063023190090) (lf 1335429)) (node (lf 6509830169) (lf 100065222246416) (lf 6509830169) (lf 6509830169)) (node (lf 11953940561512800755778) (lf 7084369478396991160372) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16040943791) (lf 747678911131074580) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624369291) (lf 3416479) (lf 13624369291) (lf 13624369291)) (node (lf 61026049810471) (lf 1116976278525247512) (lf 61026049810471) (lf 61026049810471)) (node (lf 16174932113) (lf 8855401038958056620110) (lf 16174932113) (lf 16174932113)) (node (lf 16712130803) (lf 1098981672299167804) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013756563) (lf 548904) (lf 12013756563) (lf 12013756563)) (node (lf 134702591025301) (lf 13825065000) (lf 134702591025301) (lf 134702591025301)) (node (lf 68725718605901) (lf 1062926485121916940) (lf 68725718605901) (lf 68725718605901)) (node (lf 1056879) (lf 1098955282677727244) (lf 1056879) (lf 1056879))) (node (node (lf 6107389979) (lf 878304194132918326) (lf 6107389979) (lf 6107389979)) (node (lf 7010609527555859234970) (lf 123157382692916) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1099008066820014244) (lf 882810542271004722) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3375385) (lf 1098979475154960420) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2483200005) (lf 3342675) (lf 9002920938456868274236) (lf 2483200005)) (node (lf 319523) (lf 963849490866438160) (lf 319523) (lf 319523)) (node (lf 1035945575865442498) (lf 1008906378532192310) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8255348851) (lf 846766899026427940) (lf 8255348851) (lf 8255348851))) (node (node (lf 85771370446980) (lf 13087408144) (lf 85771370446980) (lf 85771370446980)) (node (lf 16174817455) (lf 98966515908636) (lf 16174817455) (lf 16174817455)) (node (lf 16309248211) (lf 122606553464868) (lf 16309248211) (lf 16309248211)) (node (lf 141303956283577) (lf 1098993766927073362) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12147957909) (lf 138551552344104) (lf 12147957909) (lf 12147957909)) (node (lf 101717107957927) (lf 963869282075574312) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843423) (lf 909832138022010900) (lf 1843423) (lf 1843423)) (node (lf 2023663) (lf 6936777493816350752788) (lf 2023663) (lf 2023663))) (node (node (lf 33537050976269) (lf 119859854393416) (lf 33537050976269) (lf 33537050976269)) (node (lf 11658900736126696767516) (lf 123157785346106) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 8121098313) (lf 134153237889140) (lf 8121098313) (lf 8121098313)) (node (lf 3227941) (lf 1062939679261425700) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2617434119) (lf 3490145) (lf 1098993765584699474) (lf 2617434119)) (node (lf 1026919682161262724) (lf 85772107743256) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 129207314800843) (lf 9150666030031676768320) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224480056519836713138) (lf 1098969577671262246) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892706439) (lf 878301993096364056) (lf 13892706439) (lf 13892706439)) (node (lf 102816619585683) (lf 7896017197248293535772) (lf 102816619585683) (lf 102816619585683)) (node (lf 16577650887) (lf 115457848500306) (lf 16577650887) (lf 16577650887)) (node (lf 16846250203) (lf 738667310877016076) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429642899) (lf 1597516) (lf 14429642899) (lf 14429642899)) (node (lf 101717107974297) (lf 119852807815208) (lf 101717107974297) (lf 101717107974297)) (node (lf 1892581) (lf 882795693293994020) (lf 1892581) (lf 1892581)) (node (lf 17249050849) (lf 7453331363877431509012) (lf 17249050849) (lf 17249050849))) (node (node (lf 846764701413228692) (lf 1008923977362178134) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1135012671898681500) (lf 15033172040) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 16040943819) (lf 1062972120760156228) (lf 16040943819) (lf 16040943819)) (node (lf 3309875) (lf 1098979475557613610) (lf 3309875) (lf 3309875)))) (node (node (node (lf 83572078723204) (lf 3506545) (lf 83572078723204) (lf 83572078723204)) (node (lf 1035923583015338118) (lf 10201137176) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695823) (lf 1117012562409111624) (lf 1695823) (lf 1695823)) (node (lf 136905641205941) (lf 1062947377721999410) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10805715085) (lf 13087506460) (lf 10805715085) (lf 10805715085)) (node (lf 64324987297813) (lf 9298122869240100470812) (lf 64324987297813) (lf 64324987297813)) (node (lf 1794139) (lf 860285394758287372) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672121417788) (lf 1098979473544347660) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10268893321) (lf 878300895061114926) (lf 10268893321) (lf 10268893321)) (node (lf 33539064487979) (lf 1135039055815114792) (lf 33539064487979) (lf 33539064487979)) (node (lf 893029) (lf 882810541465698342) (lf 893029) (lf 893029)) (node (lf 3457287) (lf 6936723459416915230756) (lf 3457287) (lf 3457287))) (node (node (lf 1564833) (lf 684626313297985552) (lf 1564833) (lf 1564833)) (node (lf 12953559201) (lf 131955757547606) (lf 12953559201) (lf 12953559201)) (node (lf 1135039063399416036) (lf 1099008064269221996) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3473729) (lf 891810588928819250) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335431) (lf 3342667) (lf 1062964973129269330) (lf 1335431)) (node (lf 10805813401) (lf 113259361976336) (lf 10805813401) (lf 10805813401)) (node (lf 15369543813) (lf 981883680853655604) (lf 15369543813) (lf 15369543813)) (node (lf 8855513644349823500462) (lf 846758102933405716) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 42333143932939) (lf 3383707) (lf 42333143932939) (lf 42333143932939)) (node (lf 11142328850567594819598) (lf 8265123213309972791320) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16107815056) (lf 9150593986731289870426) (lf 16107815056) (lf 16107815056)) (node (lf 16577880279) (lf 1062957273326649412) (lf 16577880279) (lf 16577880279))) (node (node (lf 15944596496403) (lf 107214597963816) (lf 15944596496403) (lf 15944596496403)) (node (lf 134702322458773) (lf 16107044904) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332555702301) (lf 738671709124853780) (lf 53332555702301) (lf 53332555702301)) (node (lf 974959) (lf 7231862348601457147924) (lf 974959) (lf 974959))) (node (node (lf 14698127515) (lf 1080971125167358006) (lf 14698127515) (lf 14698127515)) (node (lf 9224227823600260169882) (lf 105565330604086) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7449927751) (lf 1062954527366152242) (lf 7449927751) (lf 7449927751)) (node (lf 3522841) (lf 9002857874867945439268) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10000343173) (lf 3359067) (lf 1098981670956793916) (lf 10000343173)) (node (lf 1368227) (lf 963849490866470928) (lf 1368227) (lf 1368227)) (node (lf 8486466157489704943750) (lf 864793388137316410) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7986896947) (lf 90169081036836) (lf 7986896947) (lf 7986896947))) (node (node (lf 3154255887) (lf 107212047974416) (lf 3154255887) (lf 3154255887)) (node (lf 16107700398) (lf 10469572636) (lf 16107700398) (lf 16107700398)) (node (lf 1728661) (lf 97865662455858) (lf 1728661) (lf 1728661)) (node (lf 2056315) (lf 6051198665889813790732) (lf 2056315) (lf 2056315))) (node (node (lf 12147925125) (lf 13087703092) (lf 12147925125) (lf 12147925125)) (node (lf 135802102669479) (lf 1135006070465789992) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843297) (lf 105013293318164) (lf 1843297) (lf 1843297)) (node (lf 9445859000902036996286) (lf 7748434233061047418900) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 85837127537679366701088780) (lf 138551552344136) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 103916399665309) (lf 12885491776) (lf 103916399665309) (lf 103916399665309)) (node (lf 13282160192310947151912) (lf 945860937725395004) (lf 13282160192310947151912) (lf 13282160192310947151912)) (node (lf 3162407) (lf 828760199111524390) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10134560903) (lf 3228003) (lf 10134560903) (lf 10134560903)) (node (lf 56627600613383) (lf 864774695634141208) (lf 56627600613383) (lf 56627600613383)) (node (lf 1053962173196812426) (lf 123151745384520) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13724936103172250681396) (lf 891806193835098154) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1224996691971784716) (lf 89620398833688) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 8929061900174174208146) (lf 8265006121918684200988) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9076798001593970114710) (lf 14966390876) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 6936723446222775697420) (lf 2072701) (lf 2072701))) (node (node (lf 7896026202252887867526) (lf 14362894422) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 136901614297241) (lf 123151745384488) (lf 136901614297241) (lf 136901614297241)) (node (lf 1876131) (lf 909817291058266148) (lf 1876131) (lf 1876131)) (node (lf 17248952545) (lf 7453367392674450538516) (lf 17248952545) (lf 17248952545))) (node (node (lf 270359) (lf 1117012567442522202) (lf 270359) (lf 270359)) (node (lf 516143) (lf 13825065036) (lf 516143) (lf 516143)) (node (lf 15772246187) (lf 108858027245638) (lf 15772246187) (lf 15772246187)) (node (lf 3473719) (lf 101167015886898) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1006739467) (lf 3277173) (lf 1006739467) (lf 1006739467)) (node (lf 1400875) (lf 123155503644696) (lf 1400875) (lf 1400875)) (node (lf 12322848423038629232654) (lf 963883575726948428) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16980549813) (lf 108864000294982) (lf 16980549813) (lf 16980549813))) (node (node (lf 1204243) (lf 878304192388087836) (lf 1204243) (lf 1204243)) (node (lf 134702591025331) (lf 8855446047466539712540) (lf 134702591025331) (lf 134702591025331)) (node (lf 138003407855819) (lf 882810539720867852) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067180221) (lf 9002857861673805905932) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10805780629) (lf 981891932828155950) (lf 10805780629) (lf 10805780629)) (node (lf 94905178124558541550665754) (lf 11677532206) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852630117) (lf 91265841201190) (lf 7852630117) (lf 7852630117)) (node (lf 3326221) (lf 828760198977306660) (lf 3326221) (lf 3326221))) (node (node (lf 1564827) (lf 7084252365015470014480) (lf 1564827) (lf 1564827)) (node (lf 9445602264933595545760) (lf 131956025983066) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 138554371817700) (lf 765688911594078220) (lf 138554371817700) (lf 138554371817700)) (node (lf 3178821) (lf 9002920932959310135346) (lf 3178821) (lf 3178821)))))))
set_option maxRecDepth 524288 in
private def p29426 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa4221fc40d087d10ee206843a886f103421b4439881a10e222ec40f08b9117e207845e87ff0f841ff450f8a72143a285c5390a15142629c85088a1b14e42865067881e419a8c8c58f21e13c561208f14863f164c18f4257847a095a0eec24303b942b61f290aca31f04041689119024d46360b3918b90a61e66446879884ef16b413b51898072106a8c3c5630d051f7644687dca30b06740e95183900e22028c0c793110145fe2d586bca2fb17cc2fa857285631cfc1588208a2f7090c36886cb05c145e606a80d10059106e201841aa2ef00642ae8254a2eb159401090fca2e714bc3a88542a2e31b3c386516f8aae09528b6c19303811ea6108885b03821ff43d4516b843a455a8b4c6d10731151e2978546a2cf183c3068572a2cb0f940a8834aa2c7214c445c88d111545868b09163037606f46fc51639c5206dc70751619c3e38140dc8e92a2bf018401f8070a2571654895515d8fa61ffa8adc7270e5e1c228acc75521d2452c2b951578a5e1d442a190f307e10e6e1f1839aa2ab07c40fd818e8f931fbc3e45153a292087c0fd81d6a2a300640108070a29b452c8a6514f803a01c28a6c06104f1452e2d585a70e7d0b4611d82d0a293087c0c751478da20e6a874c75521d145163ac83fea287163c12a514187c208a41e383fea27f02fc14f439d87c60e7289ec19d03b13c562ef8099051d3c3e3a0865b0de93c3689e8f05847202041424f039e1a3c1478184651e293c167868f0f08c63c12787c4691e1b3c3c786846f1e0144f68448778a27711ac2339046a27300d420e51378472021c1424259847a096220ec58108391d9e23985810b8e100c11c8081006a1d9a403c84d100d095e2ca804f04ad44d62c98682a267040c01b82f7213e425e84b81248f2721343c94251808e094212cc04704b144c62c587070d0544be20184710372428c871912d90121e563f78794a257013c12a512988de11c470851278ac2158c36e50718b5a41c2892c7350e621cbc137835304060aca891c3e10ec608c41ff51218eb21c3a1f7c74707dd443e297874d0a890c7e11e831f221d447e2bf86ed0bdd44762c185c7047202048648283223742243da51198fa61e3288bd0ff0ea61cfa88ac2b30126036422e5113810e0a0a3e9c8930fa544465f285e51809443e0258256a093443c2c385832091443e7d2857f1f4d443608d84b886670f7419950ef87b243ba13bc23f00da0aa413b510b866e41c2884c08f08b5441e0cf819b08b5441629d8157005a066410447cb913e1f2a881c8512203225c3d150ed8d1643b287fc6cd0d9615ca05cc51517c502d605a8013017143f611f8276a1f7023c22e5071847e41c20f3c1e701c943e6367870ea1ef065427e50f5811e117a879c7f910af216442b50f1808e0952877c21d07e543b61ee825d0c0e0a7c0f48334a1d71b240cb837e8db30f8c36c90e98c1a1cfa873c53907c61b6c39f4421809a1082872c6710e19077632a811b05b9076e0ed81f103b9438e1778101024d43862d180590861437e07a8074a1bb03d405850db81f202ca86cc7ff0835435e368873ea1ab1d5438450d390d61eda868c839113e1e5a867c6eb08ea17ba866c80b0ffd105e2018416a1971bac33150c9846a00cc12750c78b8a17aa862c03d2165430e0d68126a18308d485fc2f3049d42f6201841ca177171c2f550b9815e07140e58208a16f200c435c88510d542d631082c081e3073c07880aea16703cc05950b18abe156414650af85e61f0e37686628edb1db443f86628ecf0a143e187670ffe1072856c6a702ba0d3a855c0fb00e905be045816ea153092c2dd85ea902f205c44987fea14f188424f50a581f2127a0bdc81711261ed20b7c01b0026022407a807302f605bc10450a38b0a00e420e50a18206049a84fc58705ee093a84ec21103de150c3d5889f109d426e2048639020612ca3c1c6f501ce225444b8782a133049c84bc7b90f2321cc3c85095902e224c3bc508f8f3a216444745f18d9e142a03dc08d015d01e603d801100f117b6207908e8a9b17c42a685eca127042c1048171028142462e284690bdd423e2ef809908b9423636c8398821b0504011810b01ee02ba085c10d02160822389c53d0c3a1242388c7110e4a1c4a836c243061641b2408c84d1021422e449881690171d9c405508991261f0a843c3f506e5001600280010b8e0a0a0a9c153041120ce3b68832a10b166c21748678b2a09523b4c76910cd20363b4880ca10708f41898250a10320644428830a0ff08f4128481d881610823b8c7711039095611e82548f7f224c3df47d58faa1f1644287c4a0fb08f412c507b90aa1e1e43a87868c03088405681d482af055c0ad802c8bfb18042ac85fca0f305640aa802ca0ef053c0a6802ca0eb1b3c0cf850aa0e702fc073507180da09e21f8c3d907e141be17e810f05b941b6087864b05b941ae0f981fb03b141a6834900f08ce405a834c46b08e24032833c19b033e117a832d065203211cc806506588da119c8085061881e102c830903520c711cc814506188da119c8164efd83ea07f40ec4efb9df63bf4238903c9df711cc2378efa849708d4125505f9dc23b441768efe9fb73f6c82ed05d05d20bcc7bf505d9f2e0b947f14fdb9f163f6c176900aa0b701940348208a0b3416470a80331bf1416601880371bf5) (ReplayFast.packedGroup 6 0x47ce8f988248f4b039c3d281c0a48b1e643bb45458a421512921c0a724831dfc404523f8e6a1c3a91ec747247747741f95239807e44ec0165237a332150a91ac79924671fd41f952318b5210f2917c4c70e2148b62c98252a16341fc1298013216148ae05d8774a45320ec429484190822142913c3f103861e9c3fc522581820392911d1eb083547e60c991f8a44306640cd802ca3f30eb48fc521f828a05aa90ec19f03b1208e4208822a43747b40735219833204b40eb52178e4e1cbc387521589de01e234fc69f0e7d484e22392118c161202907c64f0e7d4836305829ca417088c89e5209809641f2903d0670921481601a80a8a4070ecc1f75201841a438c349c3ad0d2547fe3a28542a3fb21543c39072a3f70ecc8ab51f98d8a0e028fbc5d50515054e29d8152a3eb0fc437b87f390fe1fca8f9c83b09a521de43b8626a3e3086c8f7c547231605aa8dec74f237947b63cc8784a3d71ef440451e981d2479e83d8546a3cb1f2c3c051e38406063a8f0c6c9088e13f28efc3f123bb46a40b551db818e120a8abc20f0a42455a867c6db0a1d1a4e362819307b614843a282110a5e213c42887e5220221fc1c0837f0382070c37b86f5219e02042e3863b020202842f5886921121f4c3d8828305a21a4c304885ca3b305441a751d7808a02c28ded1bd23ab21e431351d382a20d428e8c06121f9473e0c68078a39b051c0b551cb8b1e094a8e4c19f0a19471e2d6843ca38b065428d86c309f9470e2c191952383434c2f751bf843e04cc0ea484583521b6c286479f8f3e21128dec20f0e9e0fc28ddc7890ff146e610e91b78ea20fc48dac7f910ae151a8d9c75107e146c63c380e6a35f105c8c18664a35b023c05b51ab8386440e881854290f31fec43c487790ee151a8d4c79d0ff1469e89d8074a34b150c43bc85710ed468e4108780a34303ec03c519f8c160a7a3d2c7870f4946764198804a337150c37b919990fe21428cbd07b01cd456640387aca29b1f243d7513f90ba213a89dc05d00be082289cc76f0f59079e0f381c2a26707bc430512f81ca189c3c58878a22b00f40579113803601c287bc6c3112543a606080e6a1cb010483f50e38e8a14842a150d98236195416f50cf8dea15fc37b50cb847e4562860c58521b10436022810c85630f9c15850b9808a42e284ec52f213942be11f914ca13f103c88a50858afe432a454c587215d229e2bf90ce914b11b489d48a388e644e2450c6cd21d1227e1ef913e87df0f641f7489d846a44ca20ec4030839225e01c912e912b173488948938a6243da446c4052109221601b909e90eb161c86040f1807a03c242cc03921c5213601e90de90871d4c8724247846a091a1f9c3d907e50a761ef829c850308e4140428584720a12141c2390505115620384548ffb0864839442d880a10b2218c40508610cd61ee833484d708dc1354269846e09a214fc3df053d1146203845085370f7c14d424d846a0932124c2350491093e11a824e85a708ec16943ed87b20fb21f5c3d907d51066201841889631024258442f880a10ba219c405086512b620484ac895f102425744fd8a6213f2240c53509011e8e3fe87a28ff71ff43fd47e38ffa1f8a3cfc7fd0f3d1e2e3fe878a83df21640f747a790b21e9a414c85910511fbe42c88428f1321643c4479d90b21e72007c7ef001d1fb63f787ec8f7b1fbc3de477f8fde1dfa3ecc7ef0fb11dbe426876e8efb21343be4835909a20d23b9c8750ee5209e43a88268f9f21d43e7483b911a20ea40ac88d102921fe44b88949083225c42047e7912e1f9a42ec89f10b91dd644f8774907f227c41f4839913e20e2410c89f10411f9644f87e48fb7227c3ed487390e621fa425c8731095212644288489033221440c477b910a1dea3d8c8930f611d964498764905b224c4164723914a1c8a432c8a90e45218e450872290c3229c391485f91461c8a42ec89d0e45155643085548f67217c2aa47b190ba15523d7c8650aa91eb6431855483df1ec40f747ab8f5e07ba3d1c7b303dd1dde3d681ee8eeb1eac0f7405b8eea016a3b9c77700b5003e3b9800e8edf1dbc007476b8ed6003a3b2c765001d1516108852f0a8a214444b87a30326070444a86c50dea213c44f87e505de0dfa85fc2350afe42fa1bfc3db06fd0e061ed838089a314cc26844d38a66134a23fc53508fd120e29a8482889f101c2274453880e114a226c407089912ce20484b28a8714bc2a145418a5e15028b9c21d22e545a61f191688be314e42f8514587c245128a3c3e3228d45061b09140a21716b48854251847a0942877c75121dd44de2e69136a20f103c8835109881e4422886c655221943d620790f4a147100c85151958b064322875c3db21d543ee20790faa1c310148704421881610828c9c049103942361f1908ca107012c84142b387ce0aca129c23d04a5124629e849085130904144428d84820a32145c2410515141e29c850688c3103c230445b881e116a22cc40f08b141be121906e869b0f941a6435187ca0d421a9c3e506a50e7e1f1839e87330f8c1cc439787c60e5a13cc23f04f109d611f827484f708fc13d428f84820a3a16cc24305b10b7612182dc8973104425c4273847e09ca21ec40d0879137e29d84de86970f941a5434f87ca0d3a170c24305c10b6e12182da85bf090c16f42918482)) (q (ReplayFast.packedGroup 6 0x1e4c96c83e307ca32ec6878d1b0206192c09282e1194a058400a801d25b932ee01d82cd04fa091c3dd87931a5e4b2496c83e307ca362c6c881030c96049c17081ad1976005401190dc9a5f00ec166827d048e1eec3c98d2f22de03fc09381ad1b8d34be3dd8793059a16741f183e50206049c0d68d2f05c2371e00a802301f202c26ddc0f519cd34be31a864b1a5d361e124803b059a167413e92d907c60f941f382e305ee0b6416d80ff004618d42b4864b0522346c6c88df1049634be20182cd046e1ed441687b10966171c2e684f71bee35246f4424985920f8c1f2824905c6466466682f71a5d092696c8dcd081233fc166859d04fa08dc1f183e507ce092416c919905b603fc0118d2f0c6a15a401b8291048e361c3da882d0f6212cc2e385cd09ee374c6a48dc684930b3413e824919fe36ec6b78dd29b771ee44398dbb2617376417f8da49b774b646e686391b4a0be44548dbaa613171c453530789f2114a982c24921a617aa981c3e707c20b0a980c59521e14bfe0308d96a5fb0bdc69352fb8de234828b7c3e307ca4b64170864b1be133ce08081031a9e4b646b042cd99e645bc16652f98b9a453489b516f87ca0f9c139801107ca0f9c8b78274a5ef15842ff50a7802209526b8c3e307ca0f9c1458d7105110b3685382cd0afa15ec6aa42cda14e33cc97b82cc8eef1f743bb52f787ce0f8431882bea5eb155c2b085faa5e70f8c1f292f1821e0b82854c0f51b2f00fc0c180729aef423c0b34ce18e5a1ce466dc6790d7933462b48682997b0f8c1f283e719b609ca166c3e307ca0f9c1668cbd19a2336e00e82e10ac609d2668c3e507ce09ca65ec3e507ce09cc0308cbc999b0f8c1f28dd9257e365a618c08d05210b3e04080a6859b4bc4166929d19910b36166929d19c10b36166803b1aee4a741678ccd101611043ff841908de336a167cd7707ca0f9c1398275253a014c00d8561199a334422e844108ee2232166c03b080630c411d84650b8a0b3c16687ad0f5e1ecc40387bd10d642a420c4c319aee0f941f385990b3609ec0308ccc859f119401d8d77049e1eec403841908824a7466642cd87c60f9416782cd18614bc694e8cb2a5df00ec911824aa14f33cc85383e707ca155c13a52ed8b8e1ec2975c5cd08a14ba6355836d1b254b9e2b0845ca14f33cc853881ca53f14d406381eea14f0f941f3801104e5360623b80dd214d35f625988350f7535de1f283e70b5a01b413d4d718ac2006c13d4d498ba643d2690c583049e434c8484cf399e635dc6b884c31a4133ce6be8d4908de11c46c08cf31adf0f9c1f0863101f20b0a6a4cd6f1a9200ec2c4929f05c64b9685e880925b71ef412752a78106360e3dd877d015135ee24285ec885b166c2164d7580c610f26b9c083015135c66be8d6f1a9208d46b98d83110a35cc6c18d711ade35242c38d7b006e4a7c17187bb0f721e4c43992da9ae735ec6b78d49006e4a7c1718d750f761e4c09381bb1ae535d66b78d49006e4a9c6b78d49253e0b8c1274d739aea0c446b952e38b224b5296dc1270cc61b7c96d52e181ea01ca969c1ad25a54b7e1d68baea5bb03ec03952db835a0f8c1f081bb07a635d2968c3cb157935c631d92d11ae135ee08181011af635c496cc3e307ca046c32a82e0a5af174c2fb52d580862072969c6df07a54b461f183e50c6a18e4170811b1af54b3e43585e8a59b164c12a52cb81e60af2964c3e307ce4aba963c28b05124b162ac801304a935be6b9929f061a0c5417d83131aea360c6b88d21258a33cc6b7912b1aed35be0db863b02024a7c171840310b21e343c887d3100a0b4c45183771b024b0c6b752c587ce0f8407c82bca5870f8c1f391f6a58307441e652bf8c960b6a95ed08910d217a295dc08101514ae61bb92b78b8e3c1295ac77b0f6d4ace1f283e1030a4ac635c836ca55f023414452ad90e61ee2955c3e307ca4aa616d82d90ab6005483e52a78b1213046bb52a58c761982951c707079d4a7e94f83e507c235cc950c4f106d14a7e1f283e106d635ca94ec3e507ce0184139529b87b61b1442e52998fb61fc294bc03b082e4a568f5824aa41f194c90752938d8a1bda948c591232548460639210a51f48dc379528d842e4a2e0b3879910a6151a944c1a90db6142a432c74510c94a1e06480cb00594a168dd83f2a5071a941a952818436151a93fc69502960cd293ec521038513460a3868909a149ee1648659065149e68888c00a4ef0514345833496f316dc5bc527582ba137a939c21702d549c634486ac974b05140a38ba4a4d7051493550439e062294821847320a5045608c8115041149be2f28c0a95fb147428f851115f949b60ec913d03360a3a935c74923df085c8f75269833a0efc0e943ef842a0ec41f7526787c606741045265833a0e72924c14b2491498e04692618baa0a328d9c21d23650e0636481970fca0e0292fc19d228d4976112913c83cf08343c487a703cd496e21e8490a4b3086c8f3d1e701cd495e2ee828ea1c7048410581c096030844871479d82d61e743f04af195e22c042918c8e95e3148428e8af0904f209c42a5255833204b40ea5253859643aa8ccc10f05b121962a191990de91f8e3f18864a4a312e4264519b8e8a466a927c411081e1422926c19d03ad492e0f480e6a4931a541995247803a0502922d24502d5) (ReplayFast.packedGroup 6 0x162401d8c15049d32966998589007633dc6758cfb1a360404127863b182b1ed43dd87b90fa61e4c43982d310b20eb4331424999920c1c07f8ce70492305467b8ceb1a86346a60ac249064e34cc6ac87bb0f2600ec1f183e1194a0f340d681270202364a124c3e307c2092417192a31a3909262c4803b1ab21eec40390bd049234fc6b08463182a34da124c03b1ab21eec3c983e307c2353c6b281ad04920f326b2c127020612f46cc4d598b1200ec1274d4f8202162401d87b50f7620b43c98807024e42f46a6c4bd1b5e36c467fc5191999339e18380ff19ce33dc6758d4319fe346a6a1c63b05d60404166827d1ab1339e1838cc901fe35bc673489191221ab2652cd331949339e67f8d33194a33fc69985890076350c0808d4d049e1eec3c98127024a06b40b08ce69a9b04042c4803b1a9d350e2c4803b059a08dc6cf8da1110a1eec40390bd08de366a699cd4d1a4a0bdc6d04d1d9a3a350c1758d9e9a3b162401d8d1d217a20243de8d329a3b35841758d1c9ac334fc2378d4299ff0c441f183e507c20f3c338836a9993332467f4d4f849e18ec6a74cc987ce0f849658cc89abb0b443e987b49ab300dc2c38d4f0499355610792269aa703e405a4d4f87c60f843dd87b90f2621cc09392d30cc5339e6738dbb222932962c48ca51955353617682eb1a8d30563838c14999b04246664d338b1200ec67782cc9a3b162401d82cd1b3611bc85e88090f7a33be13e824a999b19142594263a53e2182130c2cd046e0f8c1f3826304c21ebc3b285c100fa0a4260bc00d05a530562c585d30bfd30361d38b8a91231fec448430781fe353c6aa8cef182e0c1c6668d1d1aa60b9c16683e307ca0f9c9648d4d0f3f0ddc606879f1829333607f8d5519de305c1838d511a9e33346a982e9256635b2666c3e3182e354c07f8d4f1aaa33bc18392c91a9a0ddc1f28c15059a0f9c596cc0d0f3f097459643079a9e333468e879f1aa20c5c6b6858505c6354c18383770c760b4c3e9887b0cc61bbc6b24ccd9a9e07dc0ff811d0652075c66647d985a61f643d74d2f842a0fca693c74b0d5a22443fd83f299f31d2c1f94ccd9aa64b246a6837707c60f8455d8baf0cfe32ee1d98bbc982f03fc6a78d551aa233bc1f183e11976305c9608d1c982f32ec6778101199a220467c8d6d0c760bbc60b4cf9807204041f183e507c20f3c1e68cf9035a20243ca812302c20da2666c03907c60f843c98807199a35b41e78cf98e0e35946b48cf388de1072666c3e307c221640d683cc997733bc171830f062234746b68101007218ec60b88810f26049c0d68cba982f161401c83e307c2198c36f83d3035a049c6b28791210a20146b4841b217a118c6ae808f0ba611742208c16997733bc05a80f51965305e2428d58959f0f8c1f283e1182a305c1d28ace860f042425f8d60849319fc1e940ff87c60f94124830719de03fc6b6864b05c230c600a802321b503fe124830719de03fc3cfd2c91a9903fe12492d9060e358431c8cbb19de34bc1718d550f3e4bcc68e83e307ca0b8400a80ff004600e46798ccd1ad2352427b84b3106e1e546184ccd84924b641838d610c7232ec6778d2f05c635543cf92f31a3a0f8c1f282e1002a03fc0118ccd210a3592679cd610c7235742e68cf300721e446184cf388060b3411b859d0aa9333601c88810f2630c609381ad016d1e7e6668d6925b215a46b0863905c6100c3cf86630dbe30c23cfc87b0f3e353439a81ff19e617346ae850b1a9133ce16682370b3a1ec2666c5690f3e353496c8d610c720b8c20182cd046e171c666800319e634741818d530dda198c693887b10fa201c3d8886b217a168c2f484651ab218846ae80f9090a127a666c5690f3e35342e392d91ac218e41718cf91a3a0c0c6a986ed0cc6349c43e883510d612cc666911e99f315a496c8d610c720b8c67c88811a66198a67cc63919f134ce3758d649a5f4b641f183e523320b6c32584c89a4f100c16682370b3a1eb267cc835100e12cc8518ccd89ee119487a8d5c860f0f8c1f292a9199a0c1c65d92d9059a08dc171830105f634bc6d28d271b5e33e46d184030c72040c96487c31b0a21ec44085c7105a1ec440384b10b32168c85184cb1b52119421b84851b59344e0dd8d129a5f0bec6db83e307ca192c18482da999b34bc6668db29a5f35bc67c8ccd85f64aaa183c3e307ca0c1c8cc4cbb8af209242bd82c91aaa33341848dd884930b2412485890b0e32ea687c015004602ca684c01b0165341600a8cd5804602c2661d0bd216e17aa65dd30b19991f0e31c87c29863156c2b485fe8f3f0f8c1f38c3084930b341f183e504fa092401d879f23320b8c17e82470f76201c67c8cc3083611046d4889380c642a23cfc2490f3e33ac65583e307ca00f44498d470c960b8401190b291270f8c1f28ca505c64bf416c801d007a03d44494ca5807a00ec166827d048e1eec403841b088234cc69380f500c6224e0c680728f3f092401d8403059a167413e92d9046e361c12387b50f761ee43c9880710e632ec851841b088232943cf8cd51bb600f407a806300e606346d7479f905a040c31c90a1024a1ec425884b30cc6082c0a384490d861464449879f02d5329641682cd046e343c6528d05020618e403187b1096212cc2658449087212146844cbb80760b3413e82470f76))) (q (q (ReplayFast.packedGroup 6 0x1ebc304c4b10b3600442b084cb087a0bdc0838043005e3a8c6c18ea48aa31ef4442437b809e010c08385c10c7238f40628831103238fc132c08308d64c1a062c043009e12cc27c8e3e813f08d411c8e410baa38c202dc1070ad218e4021804f005e0054204857f0f86016c11a85511c7a38dc66480c280b715fc2e086390812016c04f87b080b7016c017857f0f86041c2b48043009e00543da88851c7a38c47198e3707060b7c17180c39b0638fa04fc05b005e15fc3e181070ac218e4021804f00221024845882d096612c4265843d0186027c3b2842b1c763a8c2bf88850f761edc3be8d68813f020c71e8e731d1e398475182f71ac20e0c213809f1881030e298908b07b643ac36481970fd61fbc0618765010638f427e82f703723582061c149085638ec75182f71ac22cb40d980c503dd016e017857f0f86170431c84090472030c02d87b0818708e42e087b5110a030a02dc08104724224782805b0505041e2e086390086013c026802f002210242e985df06f60b240838e151c8238c4081857f047202043e188351e0a0a0c061805b0f61030e027804310d21e3a02dc409105a1d9425984b10292030c132842b21d61f9c02d410786f60b240088015005e013402780430c82177c2e985c10c72102411a85870d22093c08181070f6a1ee46568ca91c56386484487b110e622a488e8f050cc6198430486c50e821a1c43187e706fd0dee021804d06f61a4408481031c351a462c38011002a00bc026804f0086190431c85d30bbe093c3dc88730cc2198c3a087b710d608d42e084090f6a1ec44168561096612c429884cb0d8610f43b588a71cca1a4411a8081223a1d941ef86090292030c132842b0ee61c8a3b5ce671d4e0204215876486f7004400a802f009a013c02186410bbe174c2e08639196a38546588e411c6238cc081857f04720204672837b106a0a0c3b5886b0f1f229c71f476b820618e420488310f1e1ecc3b584b1214205240618265085606cc3d548358ac2170420487c70f8a20d43b787b30962132c2158c0e99cb0b4c3ea92b68c831904666cccd05da0bbc70a4ccd9c360bdc719464185c6177c2e985690ac218e420482df05ba0dd43208e151c8238c4081823901024adc71a87c7066e20d43b78e2f096201642658c0f887a38ea320c5df0ba6170411a82f70b0e38ac70c8e1d256e0cdc3e28e170b3a1eca31ac043009e01340178015002238b47218d85008600bc0268e2d0206013c72186411d7a160c68e8e971ade3ac400a8013211220b460782e305d639e4666845f09ee12cc31a8d64999b15a42ef82df1cd20dd495b4c0f808600bc0268e2d0206013c72186411d7a35b46b04641808635bc758804f1c8608d40268e2d02063394674802f002a004c0088409094e174c22f84f71b0e422441684b3199a12bc2a9854f0c6a39e468e8d3f1cd2020478282830eca0dd4061814905be0b8c60787bb0f26049c0d981af03de1fac3204d878086013c721804d1c5a00bc00a80111b0b1ed46074d838106040c0dc846b09f2049c3c6908b105a114c6c0c55309651906320864506fd35be0218d6f08d63aea6b7c011002a00bc021804d1c5a013c7218c0f01061eec3be80a91adb06e475d4d6990d633fa6b2c2df06ea0e0c95b8e688f571dcc3d54d61a13246526a7c82d0f1933262bf82e305de38cc16f8375070638c411c8cc89a9b10f47114d478c7217042e68e19051e0dd41c18e1b05da04241698d43999a20d43eb4d3f8baa4a241474d378b0e0bcc6c1824e9a671b3c2834d2d8baa17fa692c5d50bf5303e2be824f04960bac13e8e791d12395c19b8c0f0ac609e2691c6310bf5347617881b72132093a68dc5d308b9344e2ef845e99ff17142368b2d19ee36042f54cfb88ee2cb267bc08308da029a0c5c18b02f20822675c38305bd2cb604185c51659339e17c82df06ea0e0c95b8e189993171c8a692b68f870bd43e181b711021e4c8504ca5866e09e260ac6d10e15303e17182dd066e3a22596c46d08a12b4619b82dc959f20dc092c79502491e7e84b9194860f11cc20c42618d4e49d2124c5590aae121421d801b08b904a61e1925c81ff0c1c07f8cc900761624124812904c233dc6758cfb05d6040412787bb0f26344c0934261959e098417282eb1a590986567858900760984696824f02021ed43dd882d0f26201c09390bd097a36fc67f8dc084c32b3c2c4803b07ca0f8412787b50f7620b43c98807217a09843cf8ad10202049c092816125623532568c2cd07c60f9c9648d2306ee2cb2130c03b0b12093c3dd8807217a1e4c3da90890f7a2b3c13092c91a460ddc89b8d370e6a07fc25e850b1a923582130c67f0fa6100c1f383e10202049c0dd84bd1bd6191416982d106ee0eb41d28d8d04c2303a567c589007634946ca82f1049e1eec3c98ad11ac91e7e0fb81ff159d04a62c4803b065234cc652879f1b42093c3dd87b90f2621cc0944acf83ae2b3a094cce71b2a34940948ad18376366a094cd951a4a07dc0ff83e1025230540eb8ad0982b05841f283e1074e3052673c3e31711305697486648f3f162401d879f1a8e3714080824f0f761e4c09381bb1be91e7e16683e307ca0f9c60a8d2d25921e7c6914c158c76162401d83e507c2040460a824f0f761ee43c98873024a19840b086ab06da368a60ac1010c76) (ReplayFast.packedGroup 6 0x82270bc23f081a16b487f4df7897a49d2473c5150a85239647288e70ae527b61078219042a27b26fac849106137c66f8846f08ca40ca6f8d02b08d240a26f5c6150ae537a601d92e49bb702341474dd98e521cc43844dd384460ffa6e6d077031d371610881c09b831d249384dbf806e0bdc61442d18c760b426ddc441231112c641684b09b6f0bfc16e4db3806e42641264db18b260c6c1294887a4e220e44434daf8b260c541294da9807a36a26d6c311210d36a603092e09b0300f403090de84cb13e46c082649b4b19e46104da38b26367a6cdc2f51b35368619b836a8dcf03ec3734d9f808209526cdc1bb0dde30a26ccd2ad04993656401886b0bcd364e00d80b69b2302341464d8d866e0b6a6c5c6df0bf9361e04690da9b0b08e42bb92ec9b07059c8d483f09adf0c3483f4d6d81f201ea6b4c0472599359609e80b48fb3042432287d89a9b1bac32e4d4788064c2485b88a29a7f0b8c6584d378046050268ec10f02811e9610687a499df422c5964ce78afa092a18cc04b063241fa672c5d5051d336610e875107e643cc8b94cc9a4821062661c3f5058d32de06092589967043c16f4cb1809641fa657c57d219132ae2c9831b20f90c2e325810f06160b7a654c015229d329695d9241083930a631c86f92141303e29b853d01f2127256ac11d099122760a382170e8a46342a1489b88ca17144188833103220142298001083922662e2846909f2113241ac76d10091fce2ab92f68f8f16348c947ad98562b5428a8c288f57119c85e44cd8ad212e2092c125101111ee32582de88f3133c266847b08f244ca3c7c59304b11dce1c183cc8ee300ec94a90bc8edf11c485e476b86a60dba391c67f0e191be68c086628def031c90646e987ea0c341eb46e78a7a14dc24e46918a6e14f424d46878e9e0fb2320c7f30de918d621c84370c1300442e5c55710390606030803f03024b722e4c4112219170607d915e8b3301048a1455185ee093227dc58f06324822215c5d308b10dee031843884d32fac5f2851317c5097e3a286f8836b051c3a5923a82931b6c0d4839c82471d1c36191f4818b160466140c38c861b1416940bd80da471a02dc3c1228d015e3aa90d680ab4464169400b8086013c026802f002a004c25386350c72016c0058e15196e32cc081805505c6333417a8e371c6a38fc0dc80bd05b20b7c19b8e2f00ae38f422e845f09ee12cc41b879502460584242848704c2483c35d854909e9015e11b804f0086013470a8e3f0372040c31c802f0812020c23584f9018a20dc4188795001e212409180570a56149c37391ee817b38fc2538383251238c422f8e3d09f21734259908104c901560278043009a38540818639005e004c02a8e3d08be13dc25988370f2a42840dc8e3e80ab013c021804d1c2a00bc061400b80b618d400580bd00aa0bdc2c38639008600bc00991951ac21ed43dd87b70372422c416877d10d612cc27b845f19fe3ab202ac02f001618d42c380bd1a3a0bdc11a863900861024442889d0f6a1eec3dc882d0f2621cc25984b12142198c3308531028e06cc0d781b90e821b0c34486f71132226c41d87ef09a613f4041876f00aa33640f7410780b209a205ec00b0c6a161c02d86390086013c026802f002602f46668106817b010c02680bd1c39041e083824e817b004c026804300b6002c31a85870c7200bc00a8011017a092c083c7b5105a12cc27b845f1c4a13e471440bd817a329412f40bd995232b42c382350c7210242cc810708be3894041837b05c60be41278e1f0f6a1eec3dc882d0eca1ec43be8873096612c42e485cb0cc6198422484fb02921ba43448d37014e21840da80bd03dd0dee2b1837b05b9041e2c38639094e13dc25988370f7a093c171842a801718d42c3805b0086013401780150026004425381090206386c00587b5049e092c1718e1d020e117c215d28905b20dee19b825f84fa385a083c587049e0bcc70f82350c7210242538e251c52170423584f9103e206c3b88d470f9220cc3d6837b095a166432984cb0a0e10f462e84271c45002e009804d0086016c08181091c36002c31a801521121efc845882d020e0b8c1798e1f1c3a097c7158ce70ac6154422f8e250b8a10aa2a8c6390086013400a8011094e13dc25684cb087a388c94482d9065a0cdc70b859b04fa09aa12fc103009a010c31a805b020e0bcc70f82e32116004c0848e1b195e32ac00a84a704be1c1471485c11c4a117c94482df0aa2483a2e0c4f91a8e09922a8c48708b9097e20f85fe820f18e42c3802f009a010c081824f0f7221cc20f85870cc61b7c2ff8e2b0dd638a202dc6350086013c026802f002a1704083805b0212040c70d8e151c4a097c3da908b08570994714437b85c60bcc16f8e1f06ea0e0c7828e1884bf161c2b4824f05c60b7470e833719de385a02dc635020e15a42e086390086013c026802f002a0044204805b1c2a389411a858701060dec3da824f05c6333417982df05ba387c70e837507060cdc70c8e171e0a092c97c87c704be1dba1bdc5610b82102441687b10eca12c4265842b1a99016e31a81070086013c017805b05de0dec0618e3c86f718d42c3805b0476170431c8409110a1ed441686090f61027e31885fc80b7010c027805b013e0dec2a8837b0b0e013c021805b013e170431c8409106e)) (q (ReplayFast.packedGroup 6 0x9d41e3835522894e2e2c09048a6d34e2c5df4a5b94b64da29c5cabf074a2ec2999d33309e921de3a6821710ed4da69b7936897732ee45644dc5832a14546e24dbf8b0e06e46df52978e9e0fca8dac589252d1f3e8da90ee85370cd43e7829aa7131d3443b534da69a2b1a9c3c7290e6e4e1633986bc97730e945dc534d874a2eda8a3d169269a451a9c1c74f0c4d296e9b78215041e296a8b1c74922c637028d5c48f01b541162eb848708b1410e0cf91be9e07086c8d548a59e06410c452847508e241128d5c0a10a3e46aa135d0d904c1016602c826aa11f051c8479270a70304f40ed537f823a059a3efc5e525251f3e3e787dea6fb1cc4394872293ff085410589fea6f708742a352e1a5c2150a9bcc10f268d4dde0989148a6af0b549ab839aa5f3016497c5375807a01ca99dc43500dd45be3a4916e9ce71104739530780664cea61ec3a918791cee39e873b02264c1a9b9c4671ec54cc62999330a6e3192c16e4afb8a3e144457d536f843a084410b8a58a6db008c16f536b8b4a10da065c0cb02b201ba61ac147028a30d29b4ca8d04162b7a9b3c5230a3632229b2c5d708b944d63259134a6c7022c0448208a6c30124057535f8022004c06d535d80ce10ea987c689084a4c3c269535b8bb20a32924c2cb24914d6604a8208a6af07ec1a74d938022364a8afc14306a544fe297913f11cd440e290910322bd4d5602f815e80f7011c03d5353929e25342b94a73859629ca413c4250a8e209c8ed461f8ac615a430f535188221034130895ea1974d4455b83a51711224639e87310e761cdc8b390cb0482090c4485351875e0e8c55d534f869e0d340ac90fca1830e64860839aa69b069414641e58e8a048429081e4a6932e9484e4891a6920d4a1f7c3ef0cb6224238dc7410e354d2e08e81be8e37084438d518ba316150a9a4c1fb073d4d1e0228140a68b173c2fc53438cfe376238dc3b50e350796105854310a621443cc910103ca059a38dc5210cb61c6c2a14deb8b9e17ea30cc6191bd54d061099324a5e71a2c979914e816f006401380b6a12f0ed455e44b7896e425a99fc411081a257c1308942a67b233c468857292e325b44b8857292cf25944b38572a677160c12553398b6e16f458f5337833e0752787c21113fd1c6e4298851111621fc356871b1e1d44361e1870aa1e702441464823a1e6208c8865273832637128f9c14524e51a56063814b0d293e160a38f848d2b109434a91f2a65f4cbc27a5335828a1d148f753338976137a998c6c50fc54cbe25a82609aef35dc356532d8e92151a995c0a1157d46368c68540a46f05741a9425f84161d04290923704bd1ea63d48542a59b0d7435e4ccd999a4b32994c3bd078e0b7a3f1c3dd0d2a1f8c93f51f3a3e6120a993c2211c314c960a3932121a343440b55323828a47ba990c147262d4c7e16a805aa63b0b5402d931b83f60d4a98cc14521314c5e21293158d12134a444c87f11113c863a685469ce739cc7905313888e2f52988c7dd06694c3e0f48482a61b00ec85e410b8216057a340c6810b2d4c2e3a891eea60f045c104508fa11e05aa832d0651dea3bb42328eeea60b1bc43769024a5fb1b8442e4dcd8abe15746e652f98b4610ca97bc46508394bce84786aca5db05741a852e98c3a127a126c03b04994b961e1870ea59f4b3c3db52e1a0f60382083c5a3020d4ace08b92b2a5b304840b14ccd848a333471682eb1cf105ee0bd845282db00dc125416982da077c0b441e583ca07022a2c7450a89477e3a58f849f5301a413c4ceb860a33aa7c2c21523bd3c867d48f2105de3e12870c08b21c148ee0d4839e9f5f48ec7d78fa508c63eda969c06d21f94b4618886b906e54a8e03492a2a59b333472152998e96085494c4ea99d52110475052cb8352067c1ea52c180d6136421e52b3870a0b7a958c7410cb61ab2956c6b90b2d4aae3a492a9842e151a870c1c9015d33560228cd4902342dc20e47c18f82204487052a3867a09e294fc08b039202da889c01322254a6693b929907e14a7625d8260a52b0e24147527d884a134a93ac10f05b949760858140894713b4251513f8d9244fa66ac1d119aa0502920c115097148ee91d8fa308d23e8291dc46508de3eb28b1d1630a8d2ef691d83b107462ef291dcbaf07562f3a913cb1116460e9c587521f811a02ca909cbeb17660e9c5e0520d82260b72904c14723dd47d631d810105a547a6093800d0151478608082d0a38f2c8c55083b31621462600d828ca183025414647d988064302204c4090fb146062c193049ac300cc6b0479f80661e7a8b7c21323d135362bf8d4c8f8715fc3e1515f842249f28a7c213243d15161d58544a15f4a74857509f87ce427a732c1171cc9239e10888e6a28300cc12547ab806a1eaa6ddc57b1b75015e1f180568edf00d43b75119878e4b42886c0c7242543ce0cb91e0a19316248644df78d4e37da18bc3172565437e1079202a1bb089490e48a38806228a44ac2391129221611a8884a1af1d648a050758a7241d2864c03b083137a62c48de8a16702042e38282a1331a2c1995097833e142a840c7370e62195c8b3502980d610e27fcc1fb03e607527b4c5a508753cee03382089e0b088406582089ce739cc17682eb1ed139ce79d82f71ff139a613e82cc9ccb08040ff8e1ba41e0b7a70cc53d019e) (ReplayFast.packedGroup 6 0x35f27a1cffb04923fda6bec46d08ea3fec7c390052002117c31c888509ee35f23cfc2f70f3d3cde17682f305ee3cda3bbc77705d60bc47f647779eba0b947a14765a376038a34fc1450eee4c620e1c193075a070a168c75d286d09ae13590ac84cf1f4c11b863b02021ec43b2826705a114ee29d869ea8af483c1705455854e43f20f0c38505c103a62c4876e81c7038c0f080e88f470f740a287a2a87b07ec1cd4d558e8e065428d8d549083144422384fd8a86210427e51218da244823efc7430fbd462613a82730ac24622a0bc75d28794d660cf93b503ae505c0ec51e5851202449ac48e1a3ca039a46fc8e111be00b291ac169042a48d2a29c7470e96324aa28c98717362624990898aa56b174c22f410b821608227b2c2451ee23fd41758f64814700cc12792b5014549be9378c068bef15ac2ae85f6a89f155c21e53d184824f42a26c3e70ebe184c39f544b8d3a0d3aa24c031036e02a24fcc215043227e2a23c60b0d29337e2e385ee8dcf1b9c66f5391802620726ccc5871b324e42a22c63909654b5e2c692d6a8870adc24f46758a4208444324669833e08940eb41a78cea19a42b941a3834e068aa20c09308b950fe2c585f6a87b0d746e9543b86aa448aa1cc1a90db60e6aa1bc36704520ffaa1ac86921755096207858b2849068e0d1802c8a1f07f428750cf8352433a369c6d30dae15caa19c4b5191150c62c386ef05e64e42a17c5850edd50b63de9306a8570a849695429a80e06e440d94279096149aa12c5d30ae5508e315873ea84314d429880870b9a1152914c44d24525022a0fc4bb19ad50762618d40a817502c3da541ba81e4472a0cd40d1b9d4de60c29378a82f023ca0ac0450165504e04780b28fb310b440587d8a80f14d42989406a823344425f8ceca81f0a4c1604d4f9a9e4282a06c6390a6214cc2564df58a6214cc31c94091bea12b2a04c5310a5e5022a05c6390a6214cc41684aca33b14c42998639233a1072a04c6eb0a4946768ce84ac889b14d429885c5089910b629a85330859501e041844ea80b06e49d38df50a4d500e0dc8526a74f14c42998103095d48a6845884688a717142294f219e4248a4269514d818e4e9a11cc23922995006020806100e94ffe1f2869d0e7d344e04c8d12a7e701b49f953fd87961c429fdc69b0d794fe600b80250165416e82d827a9ee33dc417b82ed1e714fde26181d4a7eb06340c28ccca7e716b421d511ba236093a9f8ce39088238ea9f7cbdd171a196c5ed52578716495a7b8cf1f05de3e0a7b1d20f05b519467b88f6308c63db2326c6510c9a1cfa6d9c2f71b654fb62c6881c93ef11bc6f44649841608344fb46478c92191c39f53eb8da20e7a9f4c21901cd467e063919e9b8b0ecc6e253e78d321a5c2b953e587e607a43fa879927bd453e10c9235229d4f8e2ea8ddaa2fb1d741b193e0a12b1d6c8be86970cce1af267bccf7212a2cb2942c219250a039a98ac14726294f861e28dd2a7bf084c0b553dd8e9a4a029edc7530e1103fe0ea809d01fd4f6618d878ea7af428c8d2852aa7ab161442c863b0df132962398ca4a7a716a439f4b3d8b6e2cf29e8c23f05654f3e0338438a74f182c90893a7053d4f360a8818ea797181c42e53c985660b0a9e3c13303ad25364a6894f005930365c48c0d17394f160318074a787176c22c53c1878a0d846e953bf8ce21af29dec6710e214eee33f87108f9f08743a887cea7731d2c10e87cea76f05441b953a790521f428eac74f23aa0fb2551c3a715452d0e5528b53075a2d0a3e1c0310f8518a631493a6a717178c9c549ff842627fa89ac3092269476e30591da896f1b4c25b53b58d9e4722976c6a725d94b4e2d692d2a4bf0f0c92f44798a6a11e29d9c61d0c220afa7b4c48b1ed14ec63a48542a75742dc20b538d9f9a09f47cb53879f9209f47c953838bae11629a1c017003e01da8dec16b235346a41f5487981f621e28d2c84910053e6e7cd8ed090f318b443c45a78b4e09d28a6c5cd229a2252313c74d234a189a7eac5c50b8e3f5243cc879268546365df8cd917ad39565868b1d14ba49ac5904b519c8209f472a4897842e463243cc7310e5246f444b938727524e342f183a1079637ac2c7939f162621e49c1820f169f2d442db8b4ea7072ac42db8aae90f3180c58f93af10f20faa44bc8970e621ca48decdeb0cfa1c32704cb1123722c725bac4411c11225e07c83c70e0e0f2c9c685e301ba37ac2c682bf0c3a126c2778603074215d49c1855f0aba2dd4276830d061e014482c82f905c61cdc1b8835320f201f470a88971bfa093c3dd877d100e028c3b793aa96eb13b41d086030e6e4e3c5ba8a55154a2ac455581b5842a06d25bad1bd16ea2d3c5338b6d041e06d28ded1bd275f16dc5a8538397b22efc8de8abe90f321e49c152eb810e4baa7cdcf9908ce3e6a9d6cb1119b22c729d5c1b91c413856729827d1c7d225e7218e391bf6385444b8e32a69b4d345e453a9845a0f1c8a253a78b1a37aa6fec27d1bf94e362d3938d055208b415f52239ab2162401d9222a7434e841b853a59ab247ac86453a386564e8619b8328a73f4e6471a539d8b4e43f29cdc5a7055243f2391c3c70e454e6613e8e48a72f18ec3314bb997722f2a9cac27d1c894e4e43993918c72198a725ce3704fa392a9c7c37105f248da9c6c2a9057e)))) (q (q (q (ReplayFast.packedGroup 6 0x1024393876108f223bc47488cb11a623b436188e7075a0f7c303884f10ba1a2434584fd11ad11e63b083a10822103c28387450a5e15bc2ae856b0aca085c2a1884f08f20eb44b882170a86214c44587610e4e3704356868b09fa267c2db899889fb1034208826106aa4d5c4d44479921e23e4484890d04be0f7c36193ca881323dc32c811f07420eb420480270ad608b41ff828d128e0bfc1cc4409a2a204740138019016245820dfc53f037e493c4f288d10ade15742b5856512e21d1432c82170a86214c44586ad04c71a24345933e84bf103420886890d1651e20dfc7310d7e1cbc3a2852f081a103c208819103f607f426f849104be1484465890f11f2241c482821707be051c34481be84bf1034398840f03fa1244397841103f6137c0f881910e4a1afc32c840904be252c8b983b310a6243c483888b1b81097e1d0874507fe0d541ee856f0aba15ac2b288f7267a24d49a441bf8c16098a08fc40b081e104420486bf0d8a1b0c36085071356277c48488e90772097c08f902b206640e444d84b28213030c32c81bf28be04743a2856f0aba009c2b5856500324cf44b182170d86150c4328851074221fc0ed86f3291202cc4ab896b092e08844ad81d7088e064427e40c3818604f408441bfa8be06fa184c9d504c2266a084d45f0cb20b8c4b181090a260c547a741bf8a2614744e241098e8a15bc2ae856b08161594207933d12c6085c36185130a863d847b58f2510a237a443f84650de5030e32c853f05c6104426281bf07420c1418489e51ede3d0408484090d86350c06144098cea219410b88ca86131d14206840f0822493c28381fb0e5e1afc26f86751aed06fe3a2853f081a103c20881bf1eae3d546958f591eb61484a3788cb249e141c10b819103f607f439786bf0e62137c248890708f224120dfc7450cb214fc171840b081e52644f28f611ed606fc1ba83091196242410b86c30a86214443f86f308ca240a184c40d1ece103c7b5840b1ec210447b787450cb214bc1088543109e214443f83090de61b0c4b143099a7a0b8c37185c50b0211946f48f2506123d0411d84090b3e168442e41bf881614fc4f28f610e8a1964013856b226a236c47f89ab042e06541d988e728e22144148910110fe3ccc0df8767291d44d6207853f13ca3dac2058f610e8a1964013856b075a0e9c465890f28e2085c9d8829110a23ccc43f8377291e3d0423291351bd23c92a4cc745081a103c20890cf249e141c0fd872f09be52641d68d779196243c6bb8906a9331d144d788db135235de3448147042e35daa4bc3b31aa9525624d84a52927033c24854918e8e4a12a47c6f30d8a1b0c4d5548d87b20f7ca388980a87b10948ed50f793a2519c4c0432188ce40da09bc13706c20c827ffc44721ed1bd636187470de93ba67ff8ee908ce3fd289bc2010e7d1f5631882c6849b1624126434d8d3a0d32169c37705a61f5489b47aba1161ffc3d55393a72621b2a1ac19d072d268e44a8465211250d222ac021003242aa007c00f103e11523b8c5890ee1168e16a834d06961cbca1e40598b46016218dc31b063e076a4bcc9a304c2276a49ac95b018e24ea38dc937123a1c6c49a43dd87ba0f7c4bc548b8a22208a2fbc6310bed2796a3789e5122151c6a3882b512953cde2ae856b0bf51dde79b8776a91317944ab5487867e09e2313c21b0c4d52162078411032a064c4b190cf128d520e4ce826113ad52060f883fea8ff15bc2ae856b0aca25c2a3ecb511c2a1bc4725547b856e128aa3bc22307924512a38d47112952796a3b89e4a8f323f41308906a8ef14544f054758f12039aa39c40f082234ca302c605271151c6a3394428d272c042a28692a8df51bc28d852113b951be485851312113c1e013801901653c06205840d081e3c1c2208f00a8db02840e1546b83a21322a34c13d09914a4e1d69292a8cf1874206840f01b21242a32c1fb03e6075aa31c40d081e51863088490a8bf067c927545d804e006424c80b28e270364389539b88f6436408b85f0a4e30d7434e83e5069e0d34103815927361cfa8bfc69d069a45fc9a750eb832608443a488e710a6213c428888b0fca440487581c105de49c2a2dc1990256075aa2cc223078a075a99bc5e50c4d3e2610f92669e4f087c99b4f198b1617ea173c2e705e61dda173c2e71e4e0ba478c42e785ce0bd47c44d1b890a346aa1bd2cb071a449a2d4c5a906a14efe26a84c88b5316a43538d74a65b0d6c8b2532b8ea64efa7b8c4ff09913d967b88f648b9f173c2e8873ea5df1624977426995fa09a27d2c51522d533462ac8cd08cdf15f42bd85771f49199e333866f0ae54b9e1f380d1012e0822921c69b0d4e0dba60ac759182948de14682890bba0e6a60bc8a3006a490a142c377182e0a12868c14721a24c528ddc21b26593ea60a88fa8a0031a9c91b4f659eca3e9a7fbc22927993fb69958a1a9fa7121481444a788e6129c23a8ff09ebb12149f940998132177c1464f438126122422d44a7894e11d42618f409ceb0924242881d1afb004400992e70875129e23a846d094e004c6be8f431039361600d8013215535f623a8d7d098240126bec475094e11b47fd80991fa6101473a85951f0e22142cd87b51b0a18e46be44a788ea129c2ac8e75a5aa39d2253c475094e35f625d9000894f129c08184c12256) (ReplayFast.packedGroup 6 0xfa4a3880270ad60a340b387971072134498a9473080223dc4b1851912ad10062cd855d00320b8c83e84010816103c7b08f6b1e4a3ccc220857b046a00ec2e6841b0ffe1ec42548962884f196426443ef824223da13dc20b042622c2061c0c312e9098e1dd94348387181c3058991092e2622061c0c3038609ec4a587470ade15742b58565127e23444b8826307dd09ee06181c30ade1574341802b08160064208827b0282132213dc0270ad60fa4a38828d0186157400c907d0ade1a0c015822304f6109c1ff872524ca0b7c7ed893e884f09ec2ae80c3004e15ac1f49471051a06b42b78683084e17dc2b7855d0ad6102c2b2893f12e2196c8098fd7204e0f4477b427b87ea09ea213c40b082251aa13dd45f018609ec2b7855d0d0615ac2b2840f082224fc4b889630cb640ec81b84f9207d0f4601a8ca484f724fc1e8894b004e15aca38828d074215bc0158019076a0eac47b89470446067493281d9072e1c9439982dd1ba60ce493380eb0165070e2ae8019018641f42b7868303860f444a5893f076a23dc099845504f610a21e8c3b1127d09ee1d0855d003241f42b7802b06b60b74a3f82e70955070e22a844b0386252ca3880c30ade157434184ef003241f42cf827b0aba006483e840f082245d4a3f91d3273e1cbc48e892f0a0e196c1e8427b8042159413d939f084d167e2ae801920fa15bc01580210aca0d6c0c2827b05ba333448e854387ea392a225c1c31296030c2b7855d0d06006483e802b02661154214835b05ba51fc22584ab930e16f448e444b8aba006483e8ccc8853252ca38856f005600842b28ff704f60b749cf8ccd1239109e479871b125d0f4649688f30d8619d20e1c3e9018615bc2ae868309de006483e802b081e10440e190cf28be0b7c1e884271fb6102c20881850991109e4c7915711f5070e2b7855d01861a0c20584110386279409984c8838745ac4f1898f13ba070c32d86f511124ac2061c0c309de109c4df8427085227aa224c60b104d10a62de8936884f0424213891928be030c21489df0a26112466c894a88934f043b08448885316f40158021004e00644a6442791ee04243a280c3042214842a18853109e1f743e5842907420ecca38894b22ea08a41b083ff0e4e1d848e9891928e2112421385bd137643b44cc4449937a16ec4f344298186042448c874523f6252c1b0947122ea52144ab91771e064e7c07d88b686130aec4a5411f88ee1272061c0c3023e042212fc76127c1070e20684110d121a2ca41411f823e070c12f84e1061210a448743098ad61004205840d081e1044a2f813d099250fc4b58309137a22ac4da89b71362145c2f28651209a411c82a90530b6216d46dd84a908924562184c4ab0bca102c2258309208d112e2068309089512ae2db89c88613145c184444b88824132214c9010b6e2432213c9830b6e25f2070c78101c110564ec85b7136910261df924c861316dc4ef425f881a103c249825f093222c445f88c328be138446388c10612231212fc4930ade00ac010855d004e15ac2b28019081a103c12f88cb11ba238c270945f11ca23a446f8309884a111c28b904a84bf037424980210802102c00c840d081e104403984e104be24144e688ad1366517c09e89c1139e145c7568eb31d4a38a474e844b089212ac2548427085200e420a913884bf103c184890128be26dc12f89b08613102c206840f061210949a08e991d463a9423189c886131384207890728be27544e1825f888e145c75641c3823e008400c840d081e27ac488945f13c213844df89db0b6e27a4249849913a601cc4e58425088e3a8a0dfc0c1017e43da08fc957035a02da084c56f0aba15ac2b28966816f15742b5840b081e17fc05b88a48187102c2078411018625d4084811f0386433c264811d037e0c220e1c957023e25d408480c3038647ec4a541c38a421d14108854310a244040e1811d0812251a0e1c3e928e214843a282110a86214443f884f1042070c1d09485128e24ec12f910325261f7c45b846d12d6125c908895a838714843a282110a86214443f910110a61f740e189af09fa45dc19544fd87d251c44bd8355132e248c12e927683870eb40e192930bc6418223cc2d506490c2629087450422150c4298799081a10440b3889d028a0c22204c3ad22d906fe2b7855d0ad615944b887450a420654108854310a244046e294710d86252c0df825f8422150c42d852f12760f7c05f909d0f46051c99f41bf837e22dc15d896a837f1d142a188570a5e24ec1ef860704c6218208fc9750212030c0158021004e006447788df0a421d14108854310a24404205840f0822047c457946d0142236c86788e9032a4d2c264411f823e238c24b88dd0b6e23b208fc5210e8a08442a1885110fe4404427883f1042103c2088fff11d2433c46d83ad03864a4c3ef846d11da484415c88d282132344a3f81090f32214c955410981861034208810904c214fc27a4109842e102c20884c9023a04f40b3814511f9030e06189eb11e2196408f888f0211047e42b92aa82131d2420684110d5a3704345897881870424061947123f623da061c0c302121d1432c853f081e10440df850713ca047c4a5936f22e6214c428885b111621fc3fd825f121e277c1d986f484bf480c12f86ac823f104420785070e8a1964297811f0742)) (q (ReplayFast.packedGroup 6 0x9e90d93de8033253c00c85bb123100867398f64803325ac01580b700ee009c00c80210f9e11fa010c4970572126401087cf1339008605d825d004102ee3e7898080431f3c4c08027081a10444e8919f0f9a1e643ee927f13ae13ac34d84df11d6050c10a816a8033252c00c82bb117d00664a594710042159413c840b0032103415d88bd00ea22e412e8e4f08823932015c0771286006401080dd00ea02dc03b856504f202ec0158e4904ba25f411394708057006401080dd00ea159413c80270ade00ac2ae86b9044e51c44a5897d06c6097416e907d130e395c71782ed1c8d089e06e802707b6089a05dc0190042037403a80b700ee159413c840d01761104727827d22ee38ea05dc40b1c9a09f48bb8e38816f008403b80191262247c05b88b300ea249401380bb119a112c49787cf12960d9c26740bb828a4f7c109879b0f0e039c87480bb28c624a205bc2b91236126449280b7119a0514497930b061102de24b89290c16009c2758695125501de01380b706b20d7420a840d0822098435c8401129600640108077004e12a44c58147261613b44c744a9929608542ae801920fa102c20684a90fea1e640b58169028e26d49f882f71d5112a64a582150aba006483e90ef07d612a411380268953102c2068455a7e20bcc75440b7882a02dc010840b003210344dd8077081d02de05b84150952009c22a81bf22ea519c8a8840d0822098425584cf88161034207c40f1cf912ae46e89b5028e12aa22ad151081a1044130856f0aba15ac2b281430406518c25588e511c6115446e44ab842a102c2068e7d1cfe05ac3cd8787088226cc87488be895310542068497004200649a8895b00ee11544a7447f89da232222ac4251cfd103e2208e7e816f009c4a5875d28e2105434e840d082209842b7802b0aca103c22a9175269e45dc0df81f307fe0e84994847f05761af49cf8305119a24ac49b82df123a14cc86781c3125a02dc479447fa2ee45d49cf893088fb1d6c35e444b89e6009a214c6310949105627880268803009c27888d087b722fc10c87510a8e0f6c42a89b30f0e519c3fe897c87df1d4c9c243db8182479a1ecc7310e19089e27689b8837f1a741a840b78416065428d90e30f42440442891ff037e051c05b89c2837f009c27681be83870eec6e9411fa0d23bca084c72f0e19030e6f89035205a118c81e405b842a4a5a013d47f00b61394013405b80b604242068411004e0984061926b1285030e46e85bd1199009e013895e80b7009c06194730042102c00c840f09de13844ea89b500b612642498073139a270c2238ead1d3611c4a2e8f0080b7009c2708414804f016c11381c3116e1d240e180c300b613bca39855d004e15ac00c83d912c6255c2fd811f0a22256ca339463127602ec0fe83df0166103420891bf11ee0284a42909d1e26133c78443d98816103c78388a512ad070e0e1805b044f15bc2ae856b0aca13bc4b341c380b6030c1ec93b90e92016c1138689018651cca38894b08020f6c1f78429131a23ec4c28977038644fa214c42911ed0fbe09983ee8853251c4b184278752145487544018ade00ac2b583bd228e45141ad82dc87df0f241eec0f903b50f663a49473084e435c43c894b26f6214c427883b10420f641f7840107ba24144808447262e10940f4847e880326dc2de892c87df26c42de892687bb06543a4937b109e2084429883b043a00ac010802700320f74420871d261e25321eec87912b60f66206840f2925016e02d840084f71d24473405b8852030ca39840b0822051c1f7867f04f62424105805b0f2e134202dc0c328e610a413d890904160fbc0a385330fb620e41ec83dd139e519c4bf83df0eea06440c989ab263e016c4cd82c921310f760a39473262e26da1ecc0c304f60fbc26580bb09ea19fca39855d081a103c4db9321139e124c2488deb1bb109ee06183ef0cfe051c21486890a66103420784a9095609ec1ee83d90e96477c0b590d107421e5c3cc87db037e1d5c9be870d0d7e1b4442f844b0eea02ec23e8491134e0e94482444b832a112a1eec27b028e0f743cb816a87bb252c1e3875907c251c413d867f028e14cc265947300560084013840b08221f6c1ee81bf921652344648195037e1dd2255c3ef036a12aa27ec74b1a5d0f7629b82312246132438683550da20f740d584fd0216065c91544d1a6fe1322255c0c30cfe15742b5894b078e0aec2fd8710895314fc25443db87b60f7c4bd444b8322065c47f805b263e0b2498c88fc87df0fbc22584a9899613d2225c98708964d04254898888530fbc061842711aa051c0618427099610a44c7898709564f7c225c8bb0932112a255c9870f2e20e4a2884a98926112e2db89908853051c20584110e92085c8b1928b0cb22b52213c40b082219fca3443ef87de10062b7855d0ad6159499e43ef828e1a241f7894b0e96085420092330f32222c0b382f50d59100610a874b081610441f88d830fea047444584270d590fbe17180c30ade00ac1f78223079210a40eb946503b6067416f83c928ee0fa4a3880270032100422592168853030c1f783c9004e006426287110852112e79b82bb016510a606182e307de13141f494710eb20f2438686d10ade00ac16f872f28ee41ac200d1750ed50fbe06183ef0802082c47b4401828e0b8c00c802b0282) (ReplayFast.packedGroup 6 0x233a0a0c5b5017e0f7c121823f12c22504298819720021a0c4ae8141119d0a5e06f8299003e005c16886e3282e01c44a085b5048608fc12e893d0596391a0d8c2130d3e0ddc14b4141828e084c9224137a55612ac42940df91ea050406f8137057606c424a89588363254c1218241005245a44a285b50abe15b42fd829512c2146441140df916a037406f854303610a661218241005245a44a241b18362252406f8141032a14c42da820d017e0f7c14c8243047e0cbc4a0900112ba051c14d432f828a0a6e27788ce836306c40a0802912c218c414a42998eea1fc41f542958eae43e20d8c5b501ba222206fc0df03620e944a441b184860904014916901be1ab44d240df8052090c12091690dea050410685b5017e03741218241005245a41ef801f047e005ca1d86e321ae01c414a8995124226b446c868b04ba051419a8cb90fc21e240f781b101bd0a5606e801f002e050401490d700e21b8ca1d820d0b6a090c11f8193052a2684499825d052e0ddc7234295828250ec4a080dd003e005c01490d700e20a541bb8915052f16d411f824104ba391214ac0dd003e005c03885710abe15b42b3933d0b6a02fc1ef8243197e1a7a0a0c29b12ca050429788f50422090c120802922d225140c985b507be08f437a86ad06ee0de44a490d70dc6233c4b68749052a0d544a0868b09561a7c14c885e852b00a4121823d10fd05064b2852f11ea08441218241005245a44a28193053616d41ef823d047e15bc7bb8f81052e0a540a089690e9a0cbc4a087a1072d0df641f89148283090c120802922d2251411e8f8106fa16d411f8f77052a0a5c00f801702822504357894905761a0c2b546af8a5e16d41ef8243047e1d448d987f90fe207bc357885c828305042da456f92ca23d411f86f70fa215bc15d8fcf12d22454014851512c21b3c421883e8adf23d44a4856f12a51bde37b87d184fa245237bc017004a02bc45a88f5047e3b7c184c0a112a50a76a0785b485371bdc2da829b057623d44b288b5017e209c3e8829d0e2e0c244a94827857622d42da80bf11ea0844a3a429b922a1bdc1218241005245a42da8293058225a41168607228a0a6c37a8826853700a42da90d70dc60d54467896d0536250237bc243048200a48b485b5052625244b282bd057e1ab43a883ed0fe21f2c37b488985260b0a14dc25d028a1a2c14d487f8cfe0c8a432c7f907d51ff62da829305790eae2348e9c80530eac01441378b6a0a4c24c82be805304dc01485b5052625244b98915128a25943a383a7043a46cc3fa87f10f321f2c1cb82bd0ffa21068cf88408ffb1f2c2da87fd0def1bdc420c49712b11ff6121823f0b6a09744a089650a5e0a5c94d868506a6050c0a8816b119d1abe342915e881b087c9e343ab805216d4149839709320af21cbc5b505260afa09bc973048609041cb819d026e23d21ccc035257504de01481370766252209bc5b50ffa04dc0a0c25d122904de11f823d1eee090c7e082411f7a0e5c0ce83990d7e0f6c1ba80291292258447a851b041e3554206812300660bb42c3911b256d00a62da8243005208fc12080170d5e210448a897304ba0eac131839911ea1c9442d8137127a05841da812102823cb21d5c6af0b6a210448a825d048608fc4a2885b075624f41658fc090b72454371883e8ffb1ff44a0484192821abc3d0c9150f4220fe2dc896c8f43090c11f87a0904f08f411f82411f7a09f47bd46af8d5e0aec4b447fd848608fc1208399072e1cbc98d47df83e60ffa3d1c22324391e861ae834c8d07090c11f932c826f16d42b88243047a157c2b6823f0ace25cc99e822905a204dc1ff896d0d0624f41ad865b128209747e18fd105ca3de2357c6af12ca25cc3a285b5116a02fc92c471b8e8a151a357c9730d5e150e38d854312291abe3d0891511ea0ed449e86e312da16f435747a1922a16d43b183df0486007c11f8241002e098c9fc83ab21ba50ec9e086e300e2251445a89611282233c4b680bf0a62065c12e82130d3e0ddc722476b852642d238dc01f002e01d22a1c23d047e150c9cf4137848608f409b46e3848608f41b186e28deb24f44a283a911e90eae49e897307562512198c67f27f90cbe1be832f066244ca379d3eb07991b8e33c83228d87030494246c1827a075235acfcb04fa3e52357c5710abe15b42b393528d5b23d41d289448bef03042ae45cd84324a5a2dac9390b9a254c2da85f727f215b4012845d0abe005c40e863111491a566fe8dfa8ceb080c159464189da04cc1b945f78b6a173424f45b58ada1734012845d057203e42b6855f0bf6005c2da45cd81b218749e845b5903a22922d8c55f0ada348a2d0c12102d1167e81f8f9d05da3fa22b7c51f22d5058e10981628ad701c471b43db83520f6a2b2c617056515763a5928489a308940ea44cf86aa4f821cdc72f0e4e0ee4a40839a89071094410883909061c7c93e42d785ae0e7a255c68b028a1e643ee888b02ce4c64356811d24f512a626a80bc88ff0e6c1cb85dd1b21112e35786b50e7d05be04791d680bf42a407a816f00be017485c44158d3216ba208c04300e910363a3864107d9102e3a8928488030844107820d145d0f6e12182410db60e7a113c0d9044d0c26108851f01424b82113c0cf057902ee2208e8a816f161420d407781f60b1a015c74d2519))) (q (q (ReplayFast.packedGroup 6 0xc260fc830891af07e489d42b183f20ac2450c1f9114123560fc914a91a707e4857420783f2081a36cc1f90db123460fc9092821b07e4086473f83f21cfa104c1f90411233e0fc864d248123360fc883f087522b657e88ac919700cc0188f1a9193192c67546e784ba45320fcc1f90dcd231e5c5916b172d2316011828e9187004492348c1802243f2132d08b105a099245cc3c9058d13362668460915f2e545cb85131739114e229800d2889226e2c382ed272d21063318553223d1cce17793d48e5716dc2dd8ab08a7b4a841b545398af600e485e4125a14600e4092424d849a16248f5930c8a6f0854420420187922f1a0fcc53d0a6e2f94457853d0a72226c399872b03f2080445c853d07420f2445fd1b9178122f609e94589177291c2898a4091731c3426281d6916f03cc45ac03d1a1201d2459cc510a263152458c01b00e922be457853d158122be29e8539017122b644e8af30a262bb244ec5150a42322a44dcbe30a262faa348c5690ab617ea29ec6910c6214f429c889b08b2303c44e489b8c62226a455c0111a11226e44d889d115622b46f384631bad22b623784691b9522ae2ac9192913b227468c846b1bcd227623a84691a19226e2ac85390a7a442422d93911136375c23a8d02913711bc2388d1881c3084c07048918a3a3362447ce691aa11f7e3a291f087370d541cd9357069e1c943ef488b8c5e508a33bc363275119ae33b866b024522261f087610c990a1631d857f0dda171c331887b21121f4c14248358b0a11bc3758835083921fe17082dd05f2052243ac6070ccd217e9db835290b70bdc79a4841828e360a00fc01f122903fe0ff81f701fd20fe0358f3a83cf02840f347fd8a3a443a391c7590e451fbe2b981d48fc7352422f85db0e1d1f867cf82ef1f011f4606b802c8f83067c2064479877e11e23d4c06308211e9e08184b28e8709ac9f992ec8da71cdc39486bc81c303040a3848301c1199e28e93368c331f0402c45a58b4a4f4a00cc0190ccd069e00c81a68b6b006436941a38032068a2b9c019244115c600c90948adb00649f3455f803218621edc01921010e7e00c92868613006491c42638032459a103c019222d070600c91048363006487f4195803241e20abc01920ed050600c8156805b00640164123803215ca038c14726150096375854c803f007c45a8071005216d414982bd078a23d40128017015e0fd43e8823f06123b7200fc7d100e203740918945003e16d40148141078e0aec4b989690fc21b1430387430362138c4ae41418fa200a41d085b50526050415f412380520e842da83bf07820f6c1dc88f512e625844a4820f21be146ca4b8123032a1fe43f887a70fde1f2c0e091c5233e00c467b40718fa200a41d085b5052601c415f82bd028325240a088f5041e0fac3f887cb108101c600f893d0fa200a4121823f04820fd47df82cb128a0f6c13183bd12c223d44b9851b1f91007e3e88243003e08fc00b89410abe081c1cf9165069a1f843f180711c91157e11f8243128240044ae87d10b6a0a4c014801f002e157c3d4885b12da1f842b682bd00e20fd4724456d828e00a41d082bb23be25222afc5710abe15b42b389410f524cf23e8c7fd0b6a097441f87fd047a08fc9a187d1273d216e121823f06b20d3241fc7a91281209e13e8f1a8ffb16d412e8243003e08f411f80171282081c8b2834d073e1ff43f18071273d1f8e0a087e28ffb16d412e8941047e090c1a687e18fc225b23f1c96d00520f3415d87e18b7225a2103c029074216d414983f5040e0d7c15f82bd129225b40a0874b079a23d41f683db041e1fe44b088570932259428a93b08fa308fc12185b504ba2504800895d0f52233c0a3802907420fd41ac894923be25b23d4c243047e0d5c8b247a189ca1aa23bac50109910e7e2da8293048608fc2b38241073d081e2da829300520fd415e85b5052600a41fa820702820afa37bc1b927ad1bd69ca8e30840f00642da829300520fd415f85710486157c11f86af06e60f341eb869d11220d4c10380568dc708548de46af87ea0da21cfc34b269e07ec397839e8d5b40041b8469f8cf20c9a341c27d1db915be0ff913685cf0e84173456b8eba49c22a1c6cf0e1112ae06093e885af068416b41e1822e07821efc03310e90e5e1ad8ff686fb08744fc4379811e4d82197c53728990a7604692568533006414985b522f10a5e10887a883cb0ed40f241b18a661f8a0a0c95302820a5c4b98029074214748b581b0852f12644b241b1857625220a0c0290792050424c894912ca087401483a1236d050601483c90ff9037e2c085e6805324540d88029092e050400f823d047e005c03a8e4a805300a406f856d004a11749da81b1053216d44a9895912c2522c4b28225093218c49fc819683630e5c0d88969053205042da8243047e245412e8fc10596216c49e41b192d2037c4a0941706f905064a9856d0abe06c431085fb0052037c0a08221052e065a14dc4a71dc50a5e07c81408363050406f8243048200a48b485b5004a15b44a289690932125c4b2895908ba254c9da948b12c1065e0ed81d920ce48bc45241418ffa22d448a80df00520a743aa822326b20a6414b81410b6a0974121823d047e25b44b08531032e06c49e0893d05963dcc17881331e5106c62da80bf07be007c00b80710362) (ReplayFast.packedGroup 6 0x3f431984f50d4e0574492873e84d30aec03883731b5a0dc415c8221077e2c94353938f02ba4b4c318849901f218b43199333265e19344528ca511662f92038c0fb05760ae43ad86a3225618041eb83d306b2182424b84990c5a1acc87384e3124e24c4038826917ca148c56340719c2a2c74588807116311a8e3ad801f05760ae4318860107ae1ba41e9831106b20f8c2cb86b3092e03bc31680fd12ce1a8c1c68187136e1052300c75b05760ae424b849901f203bc31684e30c01182e88388a48c031acc110801f0c160f3c357819d11b2439c1f1896707164f0c04d813b0c01182e1ac83bf0c1646e45e28b9f177e1b065be9447178519361e786c1061e07fc32684c8964b126427a464d8e7e19347b88b248c172e0c5f6860b180a2f245c18b1d17ea2e9c5db874704ba4cc265cccb9179247bc53a4cb999b21b8c53f4ca597ca45ac5e04c8b84fa3f1204dc1fb013606525bac51d16e90b861c9811705c1303e2fa85f30c5e15b44af86fb11152fee0a286e297c7146428a8c5e96eb148c5564b5f80723afa4d8cfc704fa3e32341c6831d9d18ae1f2862f0c5617cc4d8470b87c6082200cc02900321c2a48fc91f07a52306129907f0aae230259bd38f06e52cd61a0815e96570f5c1e982f90db52c962ed86dc95fb177439f4447888e1b9a579cb3716562c94a238b3495db0a244ba88ec95ab2dcc8dc8b5295a32d7c8dc8b48830f20fc0c38208956309246be8254948f11b48314a41886e10e44fcc557214d27ae129907f0ab2004c22e49e986021b6a4e0c459258a116a4dfcc1d237230aa1c4c9bf07ca0e2c1c489c0937f0f9414588ed0bba26fa304c2750c1209ca4f3c51f19b1279662f8c6515c214844f1cc5f22d631124f0d39f111e235413a48b3a37222ca4efc7550e1527762f985f5036226ba4edc6ff0ba217fa4ecc28b11420f3a4ebc50d23b107e61f081f90c8e13224eac0952529274e1878cd493a3139435489918c8e2642102c5e1024507de0fb8205031d273e04a828e939b16142c4938b1f75272e04784908d470f8c39f86d90d4504be097802c938b1cbc4e2496d92da23b234fc17722250d0e1a1869e9393173c2fc438b8bba0e2a4e2c5e10a191b6e36d923a9303073c4c04975803625d24e1c4d709e9270610489bf86821cfa4dec01101650e2e1c5828a9377150c22f48ff8eba23fa4dcc83f087926de0348272936b23dc45249b39ae207d4879856111c926c62fa86ff135f143439f49ad8e5e0e1c1a749ab9f2e3dfc1778f1a93532dd4703497986a20d4c17c837280f7094403d90f1077e25e24becf9512fa3d424d3c69d06b20fba4d2c75311bd26866e39346933f235413c499d8e7e2354286827893370cfc39f46a38daa048a29dc53b0d46048a4ccc047243d265e10b89f2932b152c270897293231934264498f80321b4a4c6c56112f5262e9b98f6c93133b2476684651d95261e2d2843a930b38842208e228a1b1a9435081228347068c2864983851e15a417049819a1e02cc0af88e692ff176c39f497d85d63f824bdc5690d5125e62ac8dda92ef1ac435b873e92eb008c0af49738412042c0af8115099125c626d873e92db0e24104496b8dfe1c1439f496983160db44b3c6b30d761cfa26ec4d70e7d01ae03584dc92cb121488346f98df2049a4b1ce9f08823a9a4b0ce5d0882397a4afc56d0d7925760b9817f0411256e05d8e8c8ce719cc39783ee88ff023423f8288816f3b1c77c8eff1dc247848ae80b692b31a7435e49578b56521a4a0c9410bf119ce33989538ea61c2a4a7c1fd03ea075a4a6c72f0e4a1af24a5d3a106e52526024921e928f040c6d94945a0160bdc7a249438b1a4b524a0c56d040d24fe2c685fa830f136421c4175830e05d4473493d830e05d4104417782ee0624104493b91ce02ca07bc0f701d6082249cc57d0aee3b6249bcf0d059d24d63a9893383621c22498ca7114da29dc53d944714f91e363dd80310f261df48f444b189621e32497d01d03723bc22a8c587006e1542496d0d3004905ee2e2817a9257236c16e46c1879e1b041e944618a0a176c23045038a0615ba494c6f10a99249e5fd8bdd17e22e14a238bac903315fc375939300490a461ca82908f671b3c0d544538afe171420384f90c721ecc2aa88191066114a492c38d0411248e07d841092433b3c7c981b91e35247e0d281a10059137626e9230923b025c22f48dd91ba364a48dc1f523c524661f2815104111f863bb87e11e39173610991dd0b9924560d48f148a1f115c36b850f092124461ab937687370b541dc839a921f0e0c86c490d8e7e20fc7b4490b8b124c3232ac299056501a603480650411046e08d865515a116562ca92d4921300c40dc90a0920f0bbc8f04905807e23ca481c6d1077a1c32480c095041123fe34e92cc91fb083c96c48fb97b22f442f28bdc91f30bdc91148f788ba116c2ed850a911308242b988f283f307e4444483f83f220fa2d2c1f90b49222e0fc888a80bf07e402f444b83f2112a47ac1f91ec523ce0fc925c91e307e497345cf83f2173a477c1f91f11042e0fc810a831707e40c548ed83f24792475c1f928ad23a60fc8e1a91cf07e49b1464d83f21932323c1f90c8d23960fc905a91c707e48d348df83f24ffa46ec1f91e09015e0fc805691b707e490748d983f2499a08ac1f90229)) (q (ReplayFast.packedGroup 6 0x171c49b4d0d82d2085c8c54d0991be267a66dcbd10b762f9a35bc8df06d1069e35b81a6994b41a47764a75807629d262bc5bd194a315a4afc75312bd32ee3a9870c935f0f944d74cb9a872344a36bd36508ba116c36b89768d4b1a948e84b5f806a2d7a53ac033006e3b2248fc91f14e92ea62dd8ba88caf1cdc39886570abd21de3038876960b1cac58285bd155d32962dd93ae8e03162c38085cf0bf5322e89388c6984b1d2c7c24c0d90f225aa601cbe7162a16e45f449b38e8e1b0a358c6b113663e8c2358ed29367118c2338ed68d633b547d084711f59069e35885cf034d15165f58be5171e2b042a28bb2913b2adc5ce83ad17110a1617482848c8304f432042ad855a26ca427c51f11391856329884e8a1f18542874bf58c9636da488c1511221240e3ac890285c3194c1704bed86020e0c2ad855926da0a3a463c25b118d16ae2d5873e801f101c0074bc5842a360a4d1c581134508e62038238977b2f943e78bc097770bc41798f52840b007c10241e1864e078419548b1802622c25dbc2f305d23e1a5d2c56116fb006c87e4b4588ca405a5a1c117041106860d080f6964b39f42398e8695472a8c5a183b3074a2d12551cab315462a92558c67b04c50816131820494fb29f470584651c2129f623984671d5d29ee5698c1b07663092536c745251d291e1d88b2288932efc2248cbe8a7714ec39f42b9973a0ae45c549f9977a30324f0cc0b074e2eea335c66b212e2f3a4ecc7550e1d249e13a89f904e522fe9f8898505e2256a447cbd70f9e2efa427c38705b5205604b845a8e8701a487e40ad815602b401646f397ca2f045f591fb1581126627a84bf04c10aee0a2923c80e312640388b1d00e20aec24bc7cf162101c624c807088932afc1d78b8c80e3112415d8071124d112603887cf088f1ba45eb4443874a32ea038c4f100e10ae61d98ab6832f1b444ef407185760ae40cb84970c62126407d80f90c6601c453a8b7d177e2f0c5e08bc90892085c2218749084a2f345e293fb117e13048a6844520c9031e367873e80e318cc31684990c62125c0cb80710742007c15d82b9102a43e442780c70b7a111c34cc7cf1805111e0d2869b00ae1d0c3e78446818f1bcc10a87cf17062fb45fa80c70d31213e5eb8bd117aa14448c6481581fa03e424c881500e11bce3798a7e8893085c22492a9178a213c45f888e92631a7466d491f8f9e29fa45fc25b04ba4bb45cf46738e621c3a2d7ca850a3a29e20d2c1a50ce5065e03882bb032e0dc41b98497093203e431680fd0b5e1a9c45f891f124f2f342de8bbe923f1f3c9a68057102922fe1d09380902b1f3c40a45af85760ae42d78bcd14ea2df45e18bbf17922f143a48217089116be3e785ae902b29fc45f8c04825704ac09c802c8b5f300c53f81b517e9065e03883a105760ae440a84970c62126407c862d01fa2f945eb8bc9170629fc5f685af042a031c45f8699180a2fd434d80571142065c9a648bf87620ecc3a383a7172e2b1c91a8bb7023a49a240ac2bb0572125c3e78bc3177e29d45be80c7042e1a642718bc48887476c4128821102a213c22191290a811a660a38698911f1f2c8cf46f3843a1d4453e8a6d14ee112453d469982d6120c3cb466b87620ebc56645af87ca0b3412e8ba680e301c42d782bb00e246e4588438d9c6e4e94745407181f601c41c68e7a8c9b322c7c5438d85760e3424c8cbf0b7a2f348dc8c0287db1d2c1f6462b898613049d1438d80e20aec15c84970c62126407d80f90d7232fc1a1838d12b644ac2618e4b0c120d6419b8ccd172e46e45c5438da5a6392c74a912b1562291c7024343917e2f9218ec60f034d01c60388499057613c436040718c6603f431680ef01f203ec24c8631092e01c415d82b91c121b0400f838d0d3a237c35e838b0dfa36c49cf831d07ae0f3c46c86d921ce1164592431d863a0c141a1944a871b18ac447939f13c226dc13a894d0dfa0e34893819f07a518ae65f912b1b621af49fd8699086e19344988e8912c6249c5d286eb0dca32e22d7c499163916a648c92b322c915c637983d6883f4b4c2d443ef8a1a16ba1c4c573123d0b5e77b847520490806967824e834b15c434c83ee81971834307866b0da501c600f82bb0572188403886df0eaa080424b8631093203ec07c80ef0c5a03f465f89d9079a0dd41f186d100ae259c315833f06760dcc3538389123209a416b86db034a032c016845b138a15d420f89a912c6258495b85c72579276618886c1134e138c326ccbf0a86111c8dc864c91ab096c13a88c7859a2352315c36b12ee1c22134d02904d108060388755003e0aec110849709320f2c1e189d906e60dac1f2862b02a21a8c077862d123239940cf8cbf07960dcc46388b30f9e2f042888200918f3294305912b09824fd446349d989e21ae4359807107860f2c24c849704421d5400f82bb05721abc1f289d901f603e4077862d11be1b3c9e1925511d22c941048353038e2304681cccd19d72e5c3e78b8a997f2efc8dc8bd6964b3fe409d809a924b4004969826080e3126415d80710d831b045eb88b3963a1ba62de8c028d831f3c5df8bcd0b7a2c42351c1c901ed01c627880708c9b2f143608b9e888f2f945c18b1d174e2fb42238bfc8c0316944dc4269a5a64a0c21b4071857601c41b883e504d20f4c24c80ef0c5a) (q (ReplayFast.packedGroup 6 0xc8e7428dcb08963a2218ec07b0926188418e87691d0e380c1918e7d1d0a00d43068e890896244c2e285ed1d0118366d8922d06361072225c6eb15d5107673d81bd15810c76316807b092601c46878e87063a0af4771939f083a0e6e1cd8e84883b281c5b08b490bee2d6a18ece8700e2343c05a809d00f6124c3af82bf22464f841e481c303a20944474939f063a200487d8cd11d12333474286eb167d0e6e2378e7c869b09449cf8b12863b01c45038a6316aa2d6c27080e116b906fe33f90d480f701ec1cd875b003e10741a681bf0d3a055435e847b0db2112c1c3831d11bd112e34e875b0d7a48b40df81f30eb60ffc34e834d0d7a055423d89810c1a015a20ec631089601c420e89df0ed1107622586611b620e6c3ad807b04a641fc35e802f0aea18847438e7d1d121074401886b21763964711915b1e0e1bac742444b8c6219841cd898f0eb6183415f844b1333456c35e444b8dfa112a4c7d39f1e1919863188661133201ec4c749df808e02cc0478800931f094472246618736007c4ef898f073619844efd39f00f60e6c4ef8981a73e26024efc75b1ba62c745918a5d1db22c2a4ccc39b064601ec8e5866107360c8c03d89df1e0e48b44cc49df8eb618841f082b720fe094465890b1245a0054369892b1e59263e15f8c0e8c1b007c306860f131d260634b8e7a926305143ef46979616291c58846618ce225344ef4323a73e2c5203dc39b0eb624c41cd8ce10c6201ea062c0b50166006c4c0407b86461a5c15e839b1e4a01c400f80cb0eb61aac310807b1c8a031203dc0b51a1e0efc0e888eb064e01ec77040c585c63a247438e7d1c0615fc451880510e619842a980c48d2f18c41fb83b9078e0e6c8be82b70eb61a5c9fd8aed1c4239f472286211d0e2d1470149139c36380a34bc07105c618846d8939f12250c8e318839b003e3c9479481a50d2e0c8c7228f069e672f3c3e78c049e0f31543e78c908d2f3c944cc432380e2007c065875b0d7a1a5c4a693fb06453a9698290270dde408a4ccce891d0e1bb473d4323816a343c4cc9265064623ac02383250166072c783499993323a9490f4f2d9d0e39f473d8e451c0639642c08081217621a443790890efa4ae4a248f349cd30e447344f298c623c941cd917d05c61aac0388e871cfa39ec74486ed0cbe220440388a3016a380a792c67907353c365868a5d163a4cd4591415b8bae43d206bc15b01ad3c26271899124a13c1e4ba88e69e0b121445249cb8112272a76ec47301892bae76e841c81af035c99d4a7b95d629ea57ed2c915fa376a781d3d928d53c0650c87cf14450e6e318839a818b00d40624e559c8a3a1c73e8b459cb22c9601a85c701890e6e592839b1c8a2ef2592c39b1c062d145928e1b9d0e39f472c80351e012d1615b839b0c66395471180991ba62d121cdc62d1caa01c41cd82bd1332386a1cdce5507360942780c6210b8e031473e4e5589ea4bb49cf8e549df742dc20c409b8406026a77ac09304111da63b48ef508e211cc8114ef59dea11bc7794ef98da20f324f4c9e907ad3bb655e80a11431343677d8ef9205a11d48154b45a0ca2b0453c8be517d239ec70181b70e9206f468648019dda20042378b449ddf04b40e2883f00593bb6808902308c64062771c9991dc3011c32a4edf85d63f7276ed0b701bd3b660f28aa08b7f16fc7764ec983fa01ba682cd05268d3a66336867b024520068078469201902c647380b08ed3404480784751dd916fe2bd8dcb083620043b485bf0b3a3a6476e4ec7951e30cc622929918c53a9e74482f71c390c8e19192f106553a96022832a925b160c496824a9bd300746f44ea38b76301a74cc4731f9536de58f8db7164539ce24a8493058d39a62ee86dc9c470adc71190b09cbf231c3a14e4f84521d841ff4e4780e2127248bc58d08410a1e14382b2892f125c58e491392262c7448b8a0315422c8c9008b0e9c8b2c947014e3b83a202d2718c5d5127d38be30e8ba4937b10f400d89bc9c470adc1dc92c69c4301c405a439b80e20e6a70dc49d174b036415949bd80e226f421e439b8ec24f8405a428b854237f415e839b05162e941444e098b1e34926fec2a1231137a600d81ab00d1379e65d85fc9baf03e44a44dcb80723872332cd7d0cc9371e16382bd01de0aca332c0f9058d197e332854f0cbd04be09f812e9b8b409c7ca82f705da3d4493a8fe09b830a949ad4db78bca2c526d9c3b123710b2e47a825d05963efa15fc3e1057d364e303938896773a143758e86965f2cec8dc8b2e928b25147c54d8382260b7a6becd71016a35de3ae8dd29ae308b43ae83fe95d72bac62683b515b90afe1f382bd857e0af26aacc65188a0ecc5704c49989616e46244aeb87620ebc5754d51a2f61c3215fc071057d350e19c838504111f863f082f305ca3fd23f0cfa705d23e0a173c2e70fc134f60e781c90411271639b89c49a5f155c8c34b4385be187c474411382262d0a652c7010bf925fe0dd897e98af08fc19e8888823f41a408f8ca508c63bba5a7cc57169d262e5898bdb0b722f624c4c989131611b42398f5e8df7162c2e786fb0bf1105613784149847175c22c470ba6e2192c08bc11702261c2c16d4b3d97362cf459885b918452cf62de8b3c9a57175c22f497f8de214aa063c759018d175e2eb897e9a33117c25d850a926f) (ReplayFast.packedGroup 6 0x16345a2c5fd25ea2d12598cb4f18912bce5798b3099432c8499c8b12992b06e42964bd597a22f5428b8bdc9713146464e4a8d8c464bf2495c37d125528be1be8a8d042628ba4c6c19b20ce26346954a8d86fa24ac546451396362c742898b2296eb0f94611845b08b20cfc14346758ac209bc941828f0ce92cfe5f58ac1143a25444aa8bb324022f9253fce150d2a11d45a84a73850a39724eecebd08de3aea1d5ce9f07563a6a2fac46f08ca3daa2f9ce9f1d3611b470343ef8bea17cc1f789dc94e315ec20b47e18fc22cfa4cbca7314e116be2d78a7e9257086c4cb43e387c624aa3d6c7ad172d208e5c88b8f16f62e544118b88864702d402283228c1b173c306419983321322583ce150d2a392c56c81bd156d2c0e58a8b09161e2c5c4118b1a95f301447fc81d51d921fba36dc6db0676439a52cc403080a41024f6c9ed14b12bc629785330a6a3252559caf1160e324a529c613273929465ba8ca1156522b642788ad15de2c0c28b8af8816305f40228171026202c22d5c2750b4e449c2d548bb9176293c5298a429177294445d4a538a2e294a583caf1160e147c6514ca18a3e2dca528c51d0a2229422b6c56d08f92bfe57d8afe93bb0f944ee48dd91ba22aa229c46908a5213e4278ca09e3b01c42fd44158c3610526e0c3bb2415031e1f080c6850f03441434c15877a3052156c1fd05590abe2ec82ae88c3025c23049d18e4e2742133c2ef04cd27763aa89dc8c17072430541f98ec207e23f1c08f0fc500663a98018834b00a40d2414d9b820532787ceeb037a06ec7624f0d8ae60762290cb9d156e14845cb4f079c5e0b0a69bc0131a6d3c0e0cd81d89dfb370439f44b9827604b4016419983ae06640cf84b89dd73d1480381b91dd5194e08792750ca60b6277dc519158d2e966898ba49deb1c4c1614eef81422c520a6c14d0e7d3ba63ab870c9dc7432c5c54bbb8eae45c2358cce527910abe15790f28643231477a92b485cb0c8417286b0974b10ac95a861d17762e92770cee11d092eee00d8278928b25145dd8f9705ea3c6a29dc7270a753b8673e84711c053b6610d8f0e9da3044c16c4ca1a6ce328256cc2e91c951eb63d685110a3e2b6274ec0610821303e8388713181d39ce95981d4910f1a240a3888709a539c61ec93449caf086c8b14e5586760e1c39f43e387c60b62172c2f305ca3ba2361c6c315c506861f181a09c8711544ad4e33907e139a711cde921f9386e2208e7084d340041344dd389c249426aac1cb1ddd32866488519194133861088546826f085c09b4cbfa1b2132265ec26d06d5306660c8c1b074a2b4a645c1fd03ea074a1c9c33906760e4c2b782088c3f0bcc13e8e5685d3187c1744c0fa5a609cc2d3806509210c867cd905f167e119c19082ed1fcd2b6e27a84bf086a137a3e8c0d30fa10e8e1d18ada87b31ca41ec48eb822623aa138c02903b641ac77e813b250609c444441098e4e04225dbc68b1a4d217e42f836a86430c8477f4b79a0e209dc4d74b4583621c3259fcf991fca0bb48174aeda33241bc329c65324c90e4e10483931b052bae0ca8352948f1d1c8a749e5991643f230fc2e505e639e2051c9a927e23aa44b080810b0e028a247c2d911ea0b6c089848f0c3d139e273843893732de45bb4509833e1422170ccbd05c11ce6835835303b644f4659459f8e72167a170c275136e0b8446342e99c860ba4719491d8142038a39ccbb71f720b94802453b8e5e1cdc39c853a918b174c48e4117822e0b723f9c35723411ece71790710e2518362d281228bd73e7478e81b91da116fe6aa89e4883b04cc8a4434d8bb643ea191c1cb1275096677d85ea82af09d446386d102ad07de2ab85610ac632cc4eb415784b60b3413a8273136e231c00d801d0f65054e8948e9f08ea381a0a6c5dd07222314475407b829a13c403d414d8c620c8c03d8133064601ec10f915503aa007c03d8323229205340fb821f22aa246c0a9841d069a1834023825902ae156c04793b509723c0c2df460d80f60c8c48d834d28ee4e7c2df83c30c1a200458a460d9e2a23322dfc32322a601ea20ec07b064604c41a683cb22a50d3603d8323026601ec1a6832303ee087c8aa891b02a645240a693cd081e3f4c4dc85570ac61fcc20e8d2f05ba07544008259273e3334599441d80f60d3419181f7043e455448d8153081e26e43f991492052124c7e9841d22a620041a1c3a1068510761e28e4e869b0c8c03d813300f60c8c10f915503aa0d3403d832322a60e841e284ef197d0c8e31885bf1c4210743b48e850c5a3a1c7018621162a4e7c73e860d1d120c64191915b1a8e171402b8e591e2a3a0220ece211c063a143b4841c94832a940508a048b7f18c42df46f39446028456345bf9c42291c2df8e2100f64e7c72286f309d239cc5e88a41081d1bce72286f28b7f388403d8e4f0b7e0c649cf8a478ed22c522dfce2100f608a41f0891b22aa054c0c780710c42291c58a90651fa6103c33085be948f01ec7278621273e380c7118e5493bf1314388498f81121242466c2bd0c5a0aca286c4570a19204624688cc845708ac9e6454d902215324c0c15722912406048890082e705cc489c8e723ad1b6608788e88cc33fb45e8444b92c626a423a84731d390e9e1f19289184501ee318807a863b2efc5d883a717b901ee03d84ed0639)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b243098ab50c222b0c03889fd072a2b2c55f813f158e13a45628689084a50f4412882b10761e2c26981df21d104fe2418ac90c222b0c03889fd072a04fc5654483872a04e609c8aca872b0e542768ac6873f030487484830f010e5629f814105cb13c452b4141958e0e5456482e5028227f21cacac700e2184429f849c85cb2a84038828d959216ec55f41c18cce2b020a0c74d27ba21543c38141156a187465b8ac28283085c839413f8e9232da097c139159232844fe821b0e9204bc2a341398b722a82097c8550f0e32844fe821b02230adc06bd0731569033e06789fd0a3a1d1410d85e50cce1c745368659154216e456582d111fe295c9918ab8819f179428e80cf13fa086c1d0919b0e3a189a067cca114ae085c0388ac9056a21d455a40c98e921d14605406f8ba63c62015c0710056012e276898a8057328401583e1045a03bc479806f00523c34025803f1b820ad400d82892106131426184f501563b441ae865305c901be014802b00de07f406480cf01ad01be015802901f60ff415a822d07c232844798f0d03b241ac3d1801b20ce2594695856113c601ba06bc39f022223da055c07119b5012e1fa822d009602ac781404b80560fd4014812d073e0ff415a822d07c207040a088d909c604f4650807106de138435384bf15b62d0c492403f97c613b4025835d007d012e025802b045a0f84650807109ea04bc1b7849902ba0ad496990010486043c68e839f11b222241fe80d7168504be1aa803f823a00fa026c8ed072a02542ec90c0809732848d0403f994201c452e8b1f161a04fc58e402b825e04e41fa803f00960134008811d194201c452e8b1f16262c2c5f1835d0d722c340a2802b163a12542738e42827f05140154139856a137c1fe801300220f8409c828d26b6177439f83e109ae169209ccb0709c204e4038849a82730fd4025803f008a0ad426f92d300e2392c58384d709b20ff400a8013045a0f8423b84850916386439f813f0df61a442fe80c70da206ac09c87390ca63d6a09fc045007e012c34a802f01ba2d4467b8e3d007e04fc262861f1da12c1e01f8045056a137c96983f5009601340088071087210f424292f5098a1c44a3e88a517d504be00b8013002204ba26fc045007e137c1fa804b002a0044650906b1eae057c1aa833d067213145834f5789be32847b384e11ead3d9e00a801119420d74271815e89bf0fd401f8045056a012c02680111942137c7b184f5027e04ec262835d04e61a547258e15037a3b4422a8abe9ec713b45f144df89c20fd401f82b5009600446508f5706c60d7435986b904e6137c0ee8f5b95b23b427abc13f09320dba768c0711da13bf692b8efc999300d466492049dc70af4792947696bf29d45af4ed196162e3473bc5bb17311ca633f85428ce71ca43394e71a0f6038a47ac73f067623d2734c2ef23e90a2e150828b216102468e58e0907ce01c40484d5181222e963189302939306348d04075802a007403a487f9aa20ca239dc05d01b50246048867f013d02463188090855713b42778370812312942a482ab01221f54160835505521cec2c7912b2286004400a895704f227242b180c71ba51cee04887d507ea0aac1aa82c105520a9c2a4854b065223ac48185fc855718c4252854b01221f54160835507ea2e9431482a51ce20aac2ad858f06521cec43f8dd2974b02443ea83f505820d542a4854b0bfa127c4818e2f01b223ac704832880173acc0058e0e93c70cfc13a49cf8c621ece101849f0bfa4bd41ec89e2812318c42528631061e024404f8bbb0faa0d54160849f0f664bd45d240918a92130c0c2830f0baa027c38686d1139e0a3c00d8091132a0d543ea4137961a2c8452e81371639307e26c84f497732c842db8b1e84d34b4c134414d829a48da5dac55908b91d3e57f8c608a6f1d3c29b44b9805212e239cc1090e7118165dc8bb50c0a4d3236acc2115a6306c7d28c1e88ff3b4408b819d0daa11fc1ce4e01a89e20725c4cbd722d62efa57fc74f178918d627086348d331a645e649718a9225c257dcaff15f62e226c8c51f17f90ea686583a91dc532f66c183529387259c4e14c3591b639a439f4a93a5be2f3a544cc351526052c5444c3d9c02129c73b4c198e0a17f2286c50d13892f0e65e82bc8d4b0d2c35291d894fb160c8e093068b4b169421e443fa0024a0c21f45f398320e8e61e83af074515be53e85f28523025c5e1856e812b02542b785dd05212b9e5828aa715d216e4573447f9b2211fc2b481169eab15bc1ca8afc939b27348244acf959e426a79dc2b905ce45a477148e5812e1172166c25b059a4f348aa88e49787141422f4bb597862b0c1d28bb49e6f33345854983881e223a1c7c09502260e3c4c1499b8552266a29dc53b09bd16a61ad916523a61c9c32785a907fd30f661e8adc8e5b1cb491f466b8afe17bc85b90a2857319ac15c4f2d957e0ebc5df4ea388de1dc2650c4f117c701c44c54baf8aae094a4f1d2c10921262e650898b26723a8a4b0c9e315c22f8c62e43a9975e0ea455e4937817a0acc717936a899b25844d4893712c50e260378388823304642664f298e5e1c9437d44cd812e14042664f2587ea0af277dc2bf04113b262be85790aee3eea703ce771c820bb475e4bfd97fa3bec5f24ca38b1a17ec6f592f527da174c008925a9893) (ReplayFast.packedGroup 6 0x1c441f3854b00ce4ff4038944307b207241b6831687b3016c24981d90e220f0c1f3915b11420b242a5806727fa184c038944303aa07f41598e9d062d0c862778372862f333406bcb91173628542fb8b8a80b7019c06b81db0792016c24a82c6827724dc38940d780b60c5c06b81d906421cb206bc05b062e12540ec80670a961d5c06b866928ca1f8c49d804709da4eec09d834b89da300a09dc19101863ebc1788b3c81af016c24a83c901ae016c1a584950392343c37e83c9115607642a587570e7e0dfc27084ef097a41d477a813b1e8634f40af83491e0d0dfe26b86008697016c24a81d911721c4218bc49503b21d5c26080491bb2456c38484e10a8602cc45587351c02056c4c7405ba14a016c24f81d906fe376418b875706960f0c033854b03aa399412b80fb1e6e0f646668e7687b333345c6437f8982016a1a5c1d900ce076c9488710862f076403383cb27fa19f48c981da8593019c2a58ddb062d064632885f51ec211a47af405b893e019c02d83dc81db11840ad81d480b7127c1e583c91942016c276837280b70f2c1e483c307420764033854b01da0d2c0ea8ff90322067c30588b919422e346208c4518c22a3c62e805b0d921fc43f2925306fe30cc164944b18050d2e07c88b881db0f24033854b0696075419080ec830f152c1b640ed86da103c0c380ed058d0db601e80f511c50d2e27681d90c16300a190c1d900ce1d5c39a80ff27b21c2218bc9d503a90766318804a838f1c4c717861d09ba02f209dc7571a2643e41e18f148253469485e4067827a04b403384c5097e41d418b81290eae0c846ec87090e6a1b348ad81d91e2a071c1e483a1098613bc09d84e10a964f0c7a18d2b09261254104801b02be0d2c62b811d0ed21c02190c067098a12fc83a83170252076478a81c70792130c27784e10a9610ac8228f430926125498192b50036174c4b9896b06420d241a5d09f058507662a58711118a076218bcd4903a21c42036c1d9033612e2033c13d00ce061403684ed069603e40c2802b06e501b6276806d040607ec09e8067062e007c0c2854b09d20db40ec8045016622ac27084c512ea315c3d983d90926061c1f7436d862e06141e4836d068218c416192e912d513a60338185027a277c1a5c3c906e50c8e547874f188901b603384c500da1c441e4864080db13b4262812d0276152c09e8067030a0c8c18b801f0c621a4424f87d1111208240e383d9092201b439c836e862f1d5c39a8317174a1c22191c1d10646131439a8ee880cf019c2ec947719421f52033c0670c62176208fcb9b183a2a1c0ef8a2a80cf1d5c262811f00ce0744386873500be39ea08fc13d098a51dc333811d0eae0e8437c870d0e6a1b4436c905d09d1019e09e85d90d2204a465992f528ee019c856811f258202f41a5411f8986047408f871d18c2311462d8537151d019e09485d928ee130c08e84e125ea189c38e843d086e02f400d8067092a122c358471da342103a313c11f0c4d176627685d88e032f8453c8bc10a6e2f9a2ecd477098604744ef83a103a2229427084ef17d22f842ec8a788df701ec16346f98e6e1cf41ec87010ce51b0e2078bd08ccf04f4658462798c22a245478aff1889177601992a7228117665e081470e962f122e6d109102a07522a3cd0f03a913a65c584e109da13bc5c68b93173629bc0a3821502ce16dc3cb8b991072124c9908b9089cf1b3c3ac83c90e19137e537874924110d9e5c78711173a0d9c74a84ab9d16126e2378e9286cf0d9c75086ed1d3d0d9e1b38ebd07271bbc75c436788de1bb475d42e58e961b0a168c3b9035500fe1e3875906aa08b41f0890311d60ca401f82cb9c961a5470a81c1837a009a09fcca106d104e6291851f1809045e1c98116825f03ec02093c48223236465e40d78c3a0b0a067ce470935009e0138a5709de2b1c0138a57194227f410d8111159a1c6c42a8787019e009c52b8ca101ae27f2067c0cf15921f3c15b8abc8223033c564802714ae32844fe821b027e1d5408887cf157a08a41ad83ff056e2ad405f812f1596465c8dd412f8eaa237c37e88fe8223009c52b811121ae1f3c55e4111819e2b240138a570f9e2af4088812f159504460138a5704520f845508ab9156e1d5409f836705a20adc1de8ab502ae0b2c55d40cf82720b94013c1111592009c56381a5159a1d1410b80cf157a0fcc3fc88570ffa2b02067c1111592009c56381a5159a07040678ac083830ad455a8111159206945668027158e085c30381c0851b1d1425587de8223009c03889fd158e06945668745042e151c42a87870f9e044455e41a5804e2b1c10b828d00e227f40d28acb09b31d2495591ef10aa07a48d841a5834a138c56241a5851a009c56387cf157a19c447f8ab9042e47343cb87db12062aec9248ab706c644640d2428d851a2a82269c63b02021be2255c1e924b1120e0a393de872b08543448d26804f2afc1ca8ab5090627f405f821309c22b140a3802689072a8403885bb15910e5626989fd09062af42708ac5028e4f7c2e6879b15921e1c255839489a7120c55e821509c22b140388ac900b61fd424ec7992399120e15b8ac909da04e21cac4931585077e109874b02834f94942413f957e0e545658483159201c430889fd158604fc52b8141042643a43c2883b26421384562413f8906)) (q (ReplayFast.packedGroup 6 0x189c3028ce50026450c011801b01f617f438e824106e20dcc72586ff061e0be44b581a320021a8471892508c4f3284a498c1f0c8108be2e683c119ca004c8a193e301f617f415082b507ce136c650822f0c4e38549cf869506e20dcc1a08c0d0382392a1e0c71d0b9a0f9c15282a10bfa03ec36885d5056a328439a837106e60f04084931c8e6b173415080fb1c124e7a2eac5d50482259c9cf858f12bd17362e685fc8e5b3c3c7758ef3036e3d3a2e6c71d23ee240c15e44db844217f426d926323ee0f0c89e44db89b6033465085fd2586008411085d50e5a1bfc4ea820902ba13d415289a489b717f40668ca1258608842ea872d13aa0f0c1048ce50b9a136c152896a8e5b08842ea80f924d91c762c58d2485a30f141684701842a0ebc8d488fc8df7010c03946c9843e1fba35dc4630a711ac635887490e96311a358cc790ea2312a32bc7f3064d10a62148e2c8ca713bc252456d98e2316c2f28c7282f711b4041930702f6171423685dd0a3629f229ec0b3139614de27780ce894700f49e2442993923d4a1edc06121550d9ea16881e867303ec2788078859300f4a0942af81f250020cac08f008e436a0a6c6310bfa03e46a9810d80421292085c0711aa103fe3388f088173009c5fe8d910171022e0fe81f503a9017e07f8990808b02f471793cf126d00b615f9415011602244ae801b008a504c02f84c509861a7c08582c9005a152c4ca88e706720cf40a68355021a008404f83671c0e2b641748df11629053604682bf11ce0cf4044866c805b50540229413005a02d415f808b011225740e588e7094a033c60f9460821738ec05a82bf282a0114a0984c50986072c47389cf0e2220043338bea805b13b421484f11aca335468281cb2432071415f805f098a130c34f801f008a165c085814d0da625346bb802d0d6217843e8856c805b007c046802d00d21bea0a6cd65021613142788cd50e2212fc6828509039648640e282bf003e011435986bb032a023401682af06d20534389947a855f01a40ac8aeb04120abc61a41959aca12fc2788d050a1233540e59219038a138c27682bf00be131434f801f008a065404482990fa2036c03486c90e22194c3808536832b359408584c3098a1a7c2cb84bf09e234142848cd5039648640e284ed057e017c00f804504120f6c016819500d2194c3808657094614f232bc6570921128e38884e309da128c15b85368e031c4470a8ad9115d14de57985130b3d0f6e0e5801f057e14dc25280cf07b61242085c4f11a0a072c0e28cd509c60afc00f80451aaa20fc05e8f69011a022408582b30d93505c15e46b1803e1b4c4a684910bc215b62b684a28d3f02d409e82508cfb3fac3758fe88cdb233416346679d4a402c80386eb201119460dd86478072049c89690bc8c8b0a8c15e41ff83f607fc4b6464180e2371c07e86278baa2404147460b8b0a198a08bc8db022d0b3e01982ce8c03174c49f45f58c8a40822ecc30121c9137e5cd8b9709be2e4a2e6c9751201151e3978727118e278a29bc8e7011a0ce457644cf87921d64111813d277619fc267938128b6464443f44e99c9e0b0226ec3a1277512e604d89c506a110de0308922885706dc01343ef81f639820bfc477093d05d60ba90c482e705fc0b943dd811e346a1ecce7913923f8a0b9cca102e50eb602090aa86db06e4013409180260242198c1db004d0246048926082eb05d488940a981021f143bd886b256e02a41d68cde865f025c34f4321839e204469e42c993a607440be8171122509ae5c38b9d172e28544988a6e84d33b9c3998ecc840b11bc74241d988be405a0c3c07b0949057e97692d304d5035e8d0807a80cf0df41f9405186e64c7c1b8402189da076401080511dc61c4202dc63527e601ea028c05b0926019c2a584bd20ea173403881870cda19fc18b81d909de13842608021245a468415e83c928ee076c1b7809d04d201440c880c31f5e0bc45c68823075611bc4b1402183b20cc4010405197a22f7c50e8be101c229e2010c05b00e2014445a80210f1e1304309849328860764033854b0eae057c33481d7242e1f8c0fe8f5505664fcc10280d7117e2f42102c19101863ebc17880d682bf016c01084c100a201c445a84932886057c153832100f5057e02d80210dfa0cbc0288071116a22ac2a5806706da1304309849328860f9c69e897109de057c968834900f5014601084c100ce0814916805109de4682102c02100ce076c655805b00e2007c2a587ef0926075488384c103b2182c0cd81fd0dfa0e84309875707ce191ca2182c90566096c9f988c704da01845e18205081e373476342c980ce076c0c3805b003e124c2a582c90542158427084ef086e468457c436d803e005400e8d0f0fdd0c5e0768d0f05bd061e0ec8757023f1b4497240ed9ce6076a010c05b0c2601c40ec80670a961d5c9fe87110e120f0c36580ed00420b7c732854681db07643ab87090d961b3c9fe8067225641fc00a8dd28043076438883c300b60f9c8ad88a105924ff430980710926510c033854b062e0084159885f03fa01ec0c381d48043076418b89cd0e220f0c02d83e722b6228416487570e12152c03384930d9e03b436593fd00e2510c00f86210dbe4fcc2cb8933224a0dac400811f1eca37140108a711faa365208fc4ef023d0c5e02d849303b2) (ReplayFast.packedGroup 6 0x1a2c3f487eb0fce1f740f78863066a01fc2e18266800f01541868007139244ac74583151d2e013c01c82e3029618ec41a8e92800f272418a804f02960154003809104d20b8c080912b05a509a689582e30c7615fc3768a7300721ccc14282690c1606b46ff8881008e201c97b91ad1cc1001e02a912b009e052c08089c901220c3418a831305c60b4c376829b0e66001c198429b835a0a6c8b042d39d423aec4ee85810ca10156895814b13920244027830d062a3af474a8e9f00aa399c1da83930e65015618a809113923af4027912b1d3e052c1868e9505c60ddc02a8e691c221f5c023879310b206b416991ad1d5d0ed60d681b70536384217dc46d218d001e376857f02962724048804f061a0bec17182851cba0ed4003429b808e35b2134c031036e134a11dc4730411052e17d831507b20244186871104763fac33e8fe922563f94237814a84770bec18a83d9012208ec37786ed200508ee17d804f01220c541ec823b062644ac14d90031fe606ec238846304d206547fe429ba256122c234846f053606547f7448b894e3b94023848b10ce3fc2245c4a71dca11940ca8ffa84770c3404883150e220bec1ec823b20061bb40a5423b85f60c541ec830d01221c44377814b98ca08ec649836306b20d9427684e318aa30e454d8c91190e052c985423b8b7a2d8a003c23b0e66134c31d80070cc63a7c74d8873050a171472e85550b3a0a2c726447f93722d6222ac103159d0f9e31d918e847b06ec0db8f1684131bb42bf8840840f0f842a9866a80ab06dc01881010c760ddc02a81268323076c085d161004d02460859143002208f42c7809122560c541898d51194217ec2e985d125ea17f46f582bf0056371c4ab873f040e1d5c06784f5277e524a0bac5d31a45013e0ba804f06262724715404f861a464418981db06260bec18689c90b1e46448a180110026005402780910322354401584db26d2387a0c8c2bf130a354431880fd01de00ac7b48d1b09b6371c2d692a3041217f40ed81ab095234ca0bac315062610a417181750dda0f9c22a819107c315fc33191831145064618982fb03223b0c18a842902ea0f841428ec087c30bec1f0830d0915115622a912b07c205d418a831308520c3417d847f0917344ca1c8f1488ff0a14798445586260bec8958f3887cf064418a8313085205d4376857f05f6154c31d86391d86129c79f85ef10de201c45184bb1e710f860c88315062610a40ba86ed0afe178c17d912b13120f842a9863b0bde3b0c79e8f3910de00d440392f687c30c4c2f181912256262418a842902ea1bb42bf82e30cc6220443e880710d617bc2e28ecb11463d7a0c8c30d062a065418981752602178c38884290dda06445f543b58bbe32e46ed4175939205d214bc063215505d618683131c3d03ce0798174845b0cf44db41a5876a009a075d3110f9902ae5f8914d1709028e28f802680572f8c015847e807f2e3c1da8bea80570ad40388495005603ac116803f228a028c05586b90e2102ae051822d007e4514055849501f2328427a93bb06de1c442608f051bed028e0158495056a178c051403f892a00ac01f82b500e203ae47d80a3994201c45eb8a7717b221dc5bf403f874200ac0558495056a32840388ee3078e0ef45eb8bb114ee2e345ec81a5032604843a6851f052d00ae038898b007e02ac24a80f9014603ac1fa835d06c60f9c1f0851f00560cc21f3c0710b7630021f0c07107c2085c2a088530f3247cc5d440eb815600fc07c80fb01d50f8665080710b762a02075ce871c0611d474240a3856a01c406e83e7163a2c7c051874d255236dc428867722023b440758d7128ee0e841de8027161e048428f927281d70fd49de403f80e217f42f1849501f60ad4051803f07ea0f1c8e5939f25a6122c207403f856a12542f180a301d600fa051c07101ba0f9c58e8b0910ee2c7a01fc22d00e217f48a28759034603bc07c80fb056a03741f0848b12b6123ca4985d300de3c742c784551da2028c1aa81ad02ae00fa247c0710bfa1cdc6f58879194a163c22a8ed0891701c43148601292503ae24582b525a608b403885fd228a1d642d880ab092a03e407d83e1091e2d14084898b0b76163c063867706ba2e6470a8afb005603aa247cca100e23ca44e18ca488ff13b406740ab81562c52075c2e300e20b9c0759185091d03ae075847e853f181c14f43e587ca1a9c4504123824606c42e7870e8e7b21cc4544739866e2fd239ac003049d1c7619689068d430c1423d464181f21a7a169c2f5020218ec16946278c5a129230bd09b106e1ef4442417b8b0605ea0ffc1fd03fd05ce15f81728277036409d45a9845216a2302c7570a85019603294548bf30ef489045d588262d7a2e6ca2f0a7e24aa203c40714b10a1e30b8286834701c40d1421d843a14fc52d8ca11db109c69c082708b9313c44e8423f847e2de212cc58104b1159e15f891283ef159c0fb44db80e2068c84691690bf10f9e52e8ca114050f0636883c310850b2e72b8b1c854b009c7778a02848313842e4422f8416083410789f2812302448a141a39316068c2e682b509da125a0d1c5fd0b9a0a8415283e709b61c7407d83c127c6339400991430346175437f82ca834717341e08ce50026450c07d82a1273e08bc2e682b509b60f042f18ca114b60f9c15282a11e2a))) (q (q (ReplayFast.packedGroup 6 0x170c32b8a3f149a179452546578a66195c6438c850dd616ec6f68d6728164c1a32bc0a115ee179457a45c3a0ce08949fb45798a6214cc5f98e7509c215e22c7c80f1066212ca0680771bd915e6130912b0a6214bc6448c75187611d42718c9f09ca2a7c2de8ddf0af2204c40787bd10664c1ca068d628af3078c0f584870f3a49da25ac249104e12d46e7940d1062212403b8dd0896b04546e482490002209c2998dd10dd611d4a04884b10da4c246c485011a26181425a8c86822b209c124846d0a6a2cb440d884b281204546e845018a6214cc2979433190504562368535165a206c42594091066503408a44878a6a14cc97c4249800209246ea84c31a8a00c46f981b90002130c6a28827225612ec6b58def05ee10e66a7940c82331354242843915e204642a585c28493209c00082491bde50344198805285e37ca124c0011be6000441385310a5e50bc23888051096149c0dc84bf1a8901de23a940880030924000882700ee20ec68084871a6237442359407103620cc25f9418800301dc41385850f5601dc243883b104e33b40008d14889f03ec653400180021ffc416940d097e3442000c4630b0a14d4298890b217a33c400084fb089e33f440d86ef109620fa03bc077104e20ec68582491b92121c69c8de5285e1ffc416940d097e378a243c24900ee20ec41385310a5e14042bc8dc91bca50bc23884868af3209c41d8077049215e428087ab0b1e206ca03846b1ba1163e28085790f56212c6e885310a5e11aca0145019a02342c28088050d763452280c631109617f436f883f1a29121e40281b9284d092648b82490b1a4b546564249907601dc2c692d5194e14c42978cd319ba11aca144115897637b203bc827107605d42c7858d049218c42fe86f7199603ec19784a5256a2eec413883b02ea163c124858d0dee18c46e88d011aae01dc6e785fd0a6603ec19784a5093e4ad42a58021090e122428084bf0dc2045477d81771a6213849aa82f703720d1c32b8ad680ef18c4a06883719961ef41ef8da71b7a0fd403b46f78dee210c683884119e1210e01a87d91ab63774a068833100a03a46ef46f78c6217f436f8531097e17543ec8d071bbe34d423886f6908300ec3ec47ab88ce1eaca0347d988821f62216d0cd085920ee07c883a907f14c429784630a4920ee318883b013a178c6a987218bfa1c8429881e303da1c642978021276a32748978a4e907718c46a485fd016a139c1634839888210b241ac035060d0f6e02083da860f1604183444d88ca1132413cce9139236e2197c093065d20961a4834100f5059619491ed02c9208e2998c4f0a5e138462940eb81d6227a1c1c38322c90fbe040808307dd204673e91b51c69056e87a856102b50eee0ce83bb03ad056e87a897b02b50b36166807a8ffb05dc03d42bf857e26c20b5c21310a621543cc878702d607a419447f387c21b3c39947ef80d2198a3f5c2a905851c2638487108eeb3ecc0dc8f2287b326ac3ba842905d60f623bac2ed10b516662c185988e133be438440559c56015470845998afe3e5a107c027041e083450c45938b2616644e4814d12864e1c4d884710d05164e3f58595116e010407d91a1062622c40c187ef0ab2164c452877508bd1fbe6cf87ea8f53010c07d91a1103a248c3d484ef0626156402e8627019e124483383788fd7272435a938708ea22dc34142bf8d6a11cc341422d857e08b2091c2bf02451fa615f893c8fcf0afc99340ff857e03fa190c2bf06410cbe15f832e809b0afc02647e5857e24021bfc2bf06fd1f7e15f8e3282230afc08841c7857e071a3edc2bf1df91f5e15f88f48b4b0afc2d24117857e045a3eac2bf1a8502c615f80b0871f0afc1c747d1857e266a3e6c2bf1ca9183615f860c8e870afc3a147c5857e2632062c2bf018916ae15f85aa8f670afc7114271857e09c236cc2bf0db1056e15f815a8f1f0afc49d478b857e397a3bdc2bf1b051d4615f8de88e9f0afc6954113857e044a3a6c2bf1e511cfe15f8d3c8baf0afc2eb4733857e308a36bc2bf0dad1c3e15f8d088dcb0afc65246e1857e25aa0d3c2bf034d1a8e15f86a28d170afc4c845c9857e17220bbc2bf02ed19f615f89688cd70afc4c34663857e267a330c2bf12ed194615f89668c8f0afc4db4629857e2502034c2bf00d1181e15f88dc8bf70afc48640f7857e03da2f7c2bf1209173e15f88ce8b870afc41f45b1857e222a2d6c2bf0b9d062e15f818a8aab0afc476453d857e23a226dc2bf11cd134e15f88e2894f0afc46d4115857e0452184c2bf0611123e15f88d689170afc4504443857e23421f0c2bf0e7d0ed615f899c847f385c11f4393856e4b4a1c5c5b716410ca610980e6864b09bc15e414982920a5486e802708862a4a191cb31169e2d1a18ac0cf0c4e124214bc043052d0c4e15f8ca10312238a103c2f508e61bb4103430d800e095a169c329000e0c9214dcf451392387a079c2bf01e50a163308ca114ed09a67968b8c83ff0afc150838b057a0fdc1fc81ff1cbd099e15e802b0581092e00391ca845f001c12841ef9c0214f20d7c22f13fe27b20a5c5890076092c3dd8807114504964138f2a81230c0c959407f86460484570405583723ae2027c039080618ec080847307c2228c09286470dca1b843ff8805041606bc3e98873120e39a4952814523f2) (ReplayFast.packedGroup 6 0x4acc38186fd048613bc0678627094a07ac4d787cd0bc20d1424487fc830f192c18282dd257e4834383818703420a220c3c4c10ce2192c18282dd257e008c1de83c303ba4acc38386590466083c0c389b517822e8c5db8be884670b74113c0fd01de044a0c3c2430c9619ec2af81eb060a4afc1de906d09824acc38186fd02aa089c385867d0a9608cc2e48177118e061a144c0b502ab0c941e583c30e061bf41e481550fae0b1c325824315610556325832507960f0c16f8d0f02a9098e151828882ab0c941e1830b0c960f2c16f8015003a090c36482db02aa0f2433d8263068a0b1c6548351898201ea131c64b048607ac1a882630fd50c9633d832186f21d5408f832127764afa190c3790eaa047c185894f28ca192c121921702460c84338837b0ef6087c1b9832486f70bfc192c32506a10de616383218c96088c3ac83ff0bf20bfc90c82de8613053438384c503b503d66e380f505790b2621a80ce809f0da41378dc68003000402742b180022a32124c00110c107b6000885c83d71c0c37e83e083c7077c5e441cb8da244320b2c2b10f1501a60348278825313b48984119a04a3e4c1768fde81eb1f441b84077929a1c3a039c2bd082a0da2037c11705cd000e0e48320800301dc00081cb000601bc65a80f5098a32b448587ff105a4e9c25e8cd680df03cc0374003800601bc66280731b5503d60018ccf19ba01bc0b2846307ba334a03bc0011ad201ba039c0f50945000e00084bd00e601dc00184411b9d01ce001807700e6373c03780010232378c0f181291ad2358a0f1c06f01f202746f78d530c621c82094c465089a205c8644119800601cc037808f218a335a039c4bd0001000e03b8003000207ac00193a7105e20340398ccb031a369a039c4871af201bc6d48cca8007000c3ff880b1071000e298853300e612bc25680030a9e110420d4073905e203441c406f8232072c298852f00e611c40f1806f0372149c42588050a7101be0948d3500de32b20f1c119039611c40f640738252072c6a08cdd00de01cc6ef406f80de078c24284e106f507b60e5857b023200d4220842d0831078e1848129023200040f184bd0491078e0e581190af61eaa037c5310a5e01bc0e58119191211c403785310a5e14cc64d8cdd09ca4682037c06f0232078c038852f06f101be29a852f0592320429782c9191a078c577800100de14042838d330e9a44440f6406f8a5e0b240f18aef0002115c242806f03da49e4299852f1906271c00085010cf617c40fd853a85930004184806f05910de63798be483db04a408c8d45037237ca0f1c0cf025214c40f181ed0e3214bc0ed8ff907420de41648c89033e3c9c3f381d51532290c111882307e21fe43c4832886f304a40ed80010a6214bc2c587070bfe276c2e991c906f110ce31983e086f33224184c1cb0232119c2388de48593072c08c847308e237ca124c5310a5e379469c94051bc5072e00084c1039507ae2628d308397332c4e48da682eb067c268412d85e232ba094c4c5000104660008119098a33b208cc00102321ffc41693a7097a344208cc0771a0200e468a8cf31a2e046468580010b1605d208ccd15000201dc68080390232345c2c586311a4a33d4a10881b1096362c41f407789820002039c441085a36ea000c077000201cc09484bb1a2104a603b8001025a33b4413812903d633c2094d12b00e5000603984bb025a000441385310a5e072c6568d451a76350407a940d0dd604a441882c91a71072e039912b039603d41248073097644ac00088270a6214bc6b18d6b1ace503437581291062357c164c84906f206b4294424981ea01cc25d8001104e0b246f782491bd90b2617b80370a6210e422a81ad02c24452124c0f500e612ec0248827025207aca098de283d714c430b41cb80e6209c298941f0c2e32d2096c4c300e710cc03b8001104e01cc6808dd51ba2332c09482c91b9104a6234922880e707ac219801f000201cc6f98cdd0252350434f8d67007604646f2808f02de07140e5812d061104a60008df3086600e408c82c91bc901ce0f58001104e092401c812919c610cc01e8827007204a400087d91bc2018c039818d1b6909260f58433089e00ec124869f195a2724694444f8002209c09487d91a8a338c4498de0849300044138d6b1a3e32d41248d9725fe211c0318d4b1016121c6ad41eb904e01dc0008d171a2a11bc6fa81eb00725042219c0f900ee113a094c58502510926237940883d7209c2c280770002345c68a812988de04a4a04416599ba11bc6714119889a205c97b4115910a0bdc3c64077904e09242bf8115006a11cc8ce90bd100a212c03b8ded022a209c12480350afe11cc85e8805109601dc40487bd0ffe202c84487ab1bca04648ca83df05c60bb46e18d9d21b2243c1ba92b71b1d046608c8ddf1ace121c66e83db1afd045625a84bb022a092441381651bc65034418884900ee37920b2c4b50492209c29885330a5e39d4895858f0af205940f58c8308ea37b46b38617283907ae89581eb281a20dc41887bd109201dc2618d67110a35020f5c4e51bba14d4299859b0866335c02980fb0df5059627080010c0a44ac12488270a6a14c40f181eb03da14cc2878c7f193211d42f28c971bda359c03884ef0c2e29240b28a9c8a1f44ac73a809d0a66143c24984950ada)) (q (ReplayFast.packedGroup 6 0x199c3888595128a0cac5ce40d79d1200f4812912b1f2e00dc4a190270b32010c07d8e9d1f9a4e340b687b50f761efc3be80d7203639d4a0990151dee0b5c08381b905264aec04c8fd681af250c813912b0b323e5c07d8e9d271a05b43db886b08d2037c86380d70c42194a06fcef7037211ac2ee403d9c3a05fc7a8803d1d8a08fc7a3803501be04bc183880310d620144398f4f1b46439421482e3210a08ec31d824281bf387407d80df1e9e00f4762823f1e8e11c4252807909e6300a06fc0df1e923d3c01e8ec5047e3d1c23888cb1e3618843188f5104ea38743b88071024a16f403c93f3017a0e4c24984eb0d3109d678d91b504b204942e28f5d1e95037e11f8f47088200f4762823f1e9e3d1c2388e1d01f63c6c1448f5104ea162486487ff1006422443580df024909d67518f4e847f05fc01e8ec5047e387203bc7bb0efa1ed4845844500ed05fe1448e1c80ef11ac975807702fd037e1448f51007a3b1406f8f2f03fe083e396833081bf42ec3b590b2807b053406f80f9053a3d1c70e803d278a36047a4844104e9037e14e8f471e9e3d442378581025e35a49d5829d1e8e04bc7a881951e9617147a7846f08521bac06f8621041e0942097c4411c3a04bc7a4420f85c63d447a784290dd60a740ca8f4b0b8a083c7a3846f0b02105c40288730c16197c31d86ab1e6a0c04388847e841f0a747a38f4f08de16041288d6905c610a4375820f01be16ec2dc91ae841f21bc436880710e6083c20b42a3811e012486d429d8f523872144d1a109e218c44c542759e36049497742439e8a176479a423f9ea2165411f8437024908fe2ca8f1b25aa164421488cb0aee339c3dc887309763d3c7a68475125a1bac31c865d0b6e2f420f7c29304cd071e11183ba8333097444f871f0669056e13a8647286e2352056cea71c6901b61109219005202b403681da829f0f2c31893ba823f051c109839e814f0bcc2c38639286213e443d8883105a1ef439a84b280ef03741f780a680bf13bc06784e500ee05e40c6821f0c6618b403888ab0f1e071c023811f091a169421e805f0e7e23bc3e09126823f01c4316863309ca22ac0e384ef019e087c03b817909b606140c6806b023e1cfc77d84910f821a2c3f1845f0f8a06644888cd0823f01dc27780cf03fa03640c2821f1e4a075a03bc21f09de18cc316806b00e2047c09984e5019e01dc20e915512364f340a781c700f602f40988491118e056c27f8f710be234ba0e3c04903dd04c67d4818e823f01c408f84a309ca26f405e8557232601ea08fc4ef019e04c431993e10c5a007c4e58077130201244c1407780e222d2039ce71237501ae276806b04a218c403b80710486032c95686b30d721d6c00f84f1005a033c31389cb023e0adc3898073038d047e1288d0f057a3c9447f93bd07c60b9c13540cb8092504c05984ed01120c5203bc07104861d6c03b8049098202cc27682330d7901de03888b5115601ec5298071116a1d6c318806b04a2343c05a824300ee032c15e8d7d0386074435086c3081e2e341cd897c81970adc03888b5048613b44c1407780e222ac3ad8077116a01ea035c67900d6090c3ad8071003e032c27680cf09e2272c03c88ab016601dc024807a80d713b43ad8071016a22ac1b18243003e033c31389cb057a02cc095871300921ae435986511ee21d3a02fce210c5a18c4121805f00e200b43aa82bd00d6011426a84d709ca13241f0867b1c2e01c403d866d166e253a035c11f15fa01ac144405f9c421d543188071005a18b402f8021048651dc1fd83f50726133c90b871128ca253c32c811106de139411f8b2114060b2c58c42898c8a2bf439f9216847f08fc318862d0eaa01c445580b50042033c246802d00be047c144866d15fa1cbc26b85a4851301c405a8755023e38540d688ab16a201ec33786df003e18841f482b707f60fd426792af03ae0c5c72586f50ae6171c01785e910de21c440387ed19e60edc1bb8e6e847f18c43aa80bd20e20f9411f867b0b2d090e12180710059099623783aa848701c445584ed019e123427180bd00e2128c3ad85a5087a155c2b08563232601ec05a824304ca0a2433683911bb50a2603d86b905a609441738cea84cb1ae427183fb0331090e3ad82431ed20f8403883f5053a19b415e81fd03ea03643ef80ce84c718b41f042438e5e1a6c2d242338e6e272c067422787ea0be4356420f8b7a197a0eec05d0921071e1f085b50e9d06863dc85530ed903c601b80f0830f09943bc8d7281e315443dd87930f6a20b417b8d992136146c85040d7a22600f49ba90e101e2123a04dd281172d01fe50a8b9716f6086c8fe91ba803b00740c3864b060a4acc38187070dfa0e84121802b01f6089c07c80fd01de11ec4648efb0faa0f0c1a384bd02ba32842fd807f265613d203fc14306ea328403880dd092a0e9c26088a5013600bc2668b8d00fe2a3a028c1c7093d0076028801d034213040c381dd03d60d1406b82c683bb18b4163405183421c1c0aa801d060a0f3432592b30d72014200ec3f50c964ca400e8023002a0c141de939b0e0e0a240c3824307ee044c7a1826303ba0d1415391ab03d5077638381dc8343061c3258305256606841de932904520d6c185801506264f320eec67b097106863838155060a1dcc1e6867b0e0e13040c3864b060a) (ReplayFast.packedGroup 6 0x1f94026923683030af40c085c1194213a20bfcbf91506289c5ed811f17dd05ee26191a1031a037a0b6c9c90c9904be31882be80c7018c0ee412d90520922093c36f06e200ac6a841258142009a082c21d08022b7a081cbd10b7a2fa207bc6310c0103c6263803c81bb463c1f385f481a703e401640cba20e0894334910903a500e601c80371c71031e3a98542818b08fc49082f701ad029e5cd8121152d021e5b08a6303be2d22041c0f9116a0142037c3e1070e14f2029c2e300de2512028cd5300a212ec151850880a3130426184bb1aa606b48c985750aae44ac02480510106014c0438e3f1d763acc4a38e28810f38549518e848107130c0418d5280a3130c6a9805101075194024800301f2032c3c780b3044a087c119933280a3464c2ac90f50006130426184bb1aa6020c2ad912b0092073c0298203014e021c07c894900a20fd40e3877b07b101461e78051070e3332053c05321ea0efc1e28ddb0dba014610180f9062a03e427084ef0a92031405383e10c5a014416140a784060d243364087972a2e3c28b8b9c8107464c2ac87c70092376438890750042014c87a820300ef124406740538d46073c3c74003898244ac00184c300ee01243e391930aae15d4960805301060a5c75e8e951c56390401b8d9b1d71014e03b87c70976000c0294077801e163440e8011002e021c03b40a59aa20c9a043c9db010e18bc60c40878b4a135c2d886910c1901de03b800f2256130c4a190590976130404380a5014e031c2c394311b36220c3de83df1bf1031e214823d02060bc409387910f7204b470940a7898244ac261800f128601dc25d8087014a076c2c6881d00220a6c053836d1dfd029e89582f701e239ec725895720e209dc05e862b09c21394271852106e6031c3d640a583b602942f58026814b02940e08ebe814b06ec01340878b1a002c40e4077801e163440e89430976130400580770976003c4a18e0c80ef130c0078087004e06e40de80770535021e26181db001e01de097848d0c62328c49f85fd09ae1c142d6400f8976000c0078053852e3ad2007c0032256003c0b68e41098644ac00184c1001e05b425d80bd16a20492007c003052e3844260912b0006003c26184cb052e39047158ebd05ee040c31c84b11211003e0018eb91392408a001c2972256130425d84c300ee01248c985572582000c007805308523ee473a812f1f6211dc23484f91132206c425808312fe3e7a029c003225638fc73a84bb00ee000c00791930aea44ac211812f08ee014c71e4083a53e181c07b843b016602d4069873e801f464c2ba8049225613047da8fb30dd639d40978fab08ee11a407c921f1efa4bac84588692121000e03b91930aae0124007929f0005014e23480a480074b0400180f70169003e26084bb098601dc09784771cea178c3888083020a014c3bb82d3001e05fa041c4c10976130c03b812f08ee39d404380832039021e2f18711010e05ec8124087a2560cac4a2800f9cea464c2ba800f0dd630bc2348e251d1e00dc6cd4053898212ec2618077232604bc23b8e750aea44ac082817f001e014c14d80a71c49014e01b8d9b01e2442c725400f9cea10a47588037020608d402485c509f2226440d8833095e132c7008053001e021c06e8d871fb105fe75d817b8c723a4c45488830f7a221471441059d66020e041842920a240ec06ec03705e24bea041c6eb01063aac71380371a41020e17b82f31eb101de03b817f2256130c82c84c11cea04bc23b808301ba041421481030372061c7584105884615fc37580a51c7a36fc71240dd8bc644ac211893901ba3b540528eda81bb44ac70985e31272108c05281d90475029637586390b8a13e444c881b211621cc419884b10d2353425984ad0a4a14ac2f38689020a084479040839c1e38fc75d8083232a4c1c44282ed1c2a3a148858f4081071ed48458b2d1d5901de26184bb2256130403b8f131ede415c7d988851cea04bc3da904f08ee33ba03bc4bb00ee39d47554077898212ec261817f2256383404185c50bc63b2482c80771f6a1dd4375812f08ee114440f881b21161dfc4258869014a14b406e853f094a18842f3412f8c6a033a03bc17b04fa394475b812f1c4e50ac442862100ee398a0bfc4bb02fe090c23484751cea3c2a121cf1308da39d4827417f898244ac261817f08d211d411d824303b239d476a41d983b203c2121ce751e2108ee73a8eca83b31a549f984851c1505fe707846d1cea3ab20b6d2d50aae35d2097c02510e20a5c3de88851c4d049675a8e2b1d7a03c475c41158ea209e2083c647033e16aa07dc0bf01ce468c90840df81be03ec3d4912b1d9d03ee07d88b5097600f412280df01f63a743418ef31de203c497180d681bf12ec07d8e9d128600f4083912b25aa164406b80df1f2a11d47c940df928644ac08a80df203d045696a855908ea049480e4107a5c6041c06b857f007a00c404e80fb1d3a44ac96a85590ab604543e181251f2624847ba8f8b0dd6009c11b859d1852114c17183d91f1e4acc73a832f1a32117c8df84d1129a4cbc30a41258c72040c2bf803105ee22143cf8d610f6a1eec3db81610372422c416877d10d6444c3d38cff09ee076208ac09d125e04547c8410781f63a744a1803d203e4b8c06b912b01bf1ad481180f11f29035e744894301ae)))) (q (q (q (ReplayFast.packedGroup 6 0x18c4277825f00420adc038807b0156072403587431a5e035c20793ee80ab01c405a84930c62016c02a80ab9d0a054c3614055a246124c3188071016a0adc00b84c3018a03849cf8e8504b6009c291805508d202aa062c4c12246130c00b863100e202d430283c71d0a009c28c80c51729038615280e10491029612b90e5118201ea028c0e100a202941e4947702e2008458d85111639029607080510042125a047d3b3019d01460ac80e11646145c0e8817d09de13b43b18b2109c201e43a0808f27c20d5445e83c5024e0a8c0cf938100a2030c5068a6516821bbc979408f827a071c27784e109da2c84111823b096e067c0ba866904a202945858279025212f4284808f11ee124c1fa8db712f909e61fa83d884771d0413c413d89c213b4277813d098608ec0168cd5224508ee590874109de08ec3d18279941a299459c8b6b0426196c847423b87ea027c3b441d183a205f60be8b2283a305641638b2302b22c4c24984e109da2c843a084ef03a227bc5028a09141608549908425107a221c3fd86ef07e107462778a5d092613842768b210e82084c0e88b4b16ca3094377908e83a313842768b212682077c5a641718446067c3d1802d03ad056607081710a26067c0e88b73194229ac10b807116ee05646db8d93056a2ca20acc15915a907460b8817d8a3a2c720b8c07109da11fc07084ed164200ac65080710a2e08ec191817109c2067c0ac8b130b6e30945b6417182fa2d5a0acc2210742075c09e869681c30384528815900e205c42918aa709da2c120b8c0e114a2056403884ed08fd05660708a5102b2047c0b8415981c22944291815909da2c8408f8b53238e30942778a6a82e32a942778a5509da05c40da8b2081c3028c58e80e100e22c4c2768bb882fb16dc5b840e182fa14640e880e1009602d413c863107ea0a5213cc6310c0a13043b440e1858e09e45028b47148213bc2708a5f169a03842498b4a84f309e42778a5c84f313842768b2104f206d4505427989da077c59041d1941a02845ab81d109262dc4276838a83a328345ab84ef14ca2d9c07084e116d5071614a83110c0905f60518aad02fa07140388ae6838b2a9c2778a5513f61384555821316421cac9928aaf09262aa20bec0a309da2ab20b8c4e1155505662708b6e8033122c36880570c1e006209fcca102fa05c42b340b3879a02cc1eb402d805a04f40e881c500da181c0ac802b027d053e1b2836109de125c2de86988167456c02b408984a238840a79191260201c402380b30112023c71088ab243e0944003825f0d3e35a4878866d0aae0abc13c8479059a20049098e7a859b094400380711c4222ac8788557008e02cc044825f243e19b413c82af011e0c0440090ad137a1b0a116c1fb04590a76397829c8523175c148408d80260232077c3c301dd07762ea81dc818f19c40634155861205520f8c1fd03e10b2e1d08f3a8017010c00542bfa7062dd2158c62505610a8e0cf87c4853b1c9c1bf42978ea6266213bc1510d4909d630d86748163328405841f183e20e3a130c3e3068a01ba12ec4ef19421292124c3f51de5090e12b8baf04520adc18c90e50599056e0ab815a847f27bc0508a54823f0a942778a5d02c201e405a823f056e124c124824316261384707811f0de21bac7028e131e4a130402d89a8849318c411f424382c201e4708423f80f217f46db8e10823f28445b4811f16dd08f636787228477299c53485b714c107868e5922d0e21065e8928e9881df497c0388155032d035e03c83f51d1102966598316802f005c052849316b62d540388a0709de1384531811f16b9005e00b8102814b18b40388017002203bc0f0912b01ae010c40e807921563a742ac8189270e134c067863300c602948338ab30b7a16fa06bd12b0982130c25d862100223a1406b8e871d0602b440c41e18982130c56883a1225608ea077c4c30976000c00b80ef162a0adc895939f0c1209841cb84f481df1d8425d862d00e21884008804325aa01e485580cf11620c4c05285591c9e018c833845f25124b2c1718b3e814b4b5449180cf116215642c889bb00c5005e19c84c109da020c89584c3002212ec00b894d27b606441a18327129a1b4c3ae88ff22fa129c0f080270a16213c7424017898613048958011010613b427184f1129a4f6c0c883a1015a30bc6138c2b150e1d140a3801723e228aa00bcc2b237200ac60e40118c62163440e8017002600440018e3101de129424f8549014a38bc389861d0ba6117c96b86cf076902962c680ef094a13b440e8015098244ac2618943047e08f4052832b0d2217f499482c2847f03bc161858d01de12942a4881d002e13041fa8c48847b0b0c8918bd10bfa1a449948ccd173616dc61640ef8696300c06780ef09c6328a11dc94506562cca119c3f516550236011808d0ca903ae12e80ea844b1cbc4d6834f06061b620f2c4ed0949077653a8ed300623c7a0ecc6130c1e18445be936481ff1d4c07f41c18e8a07040f2802703b200ac0c382e3140607741ae85bd144d07763a281871406077411285bb144908963b082b70386057a0eec745241228820ecc1c100561d140c39335142d07063a281870a7e07040e9c5bb092d07066d981bb979601c450c418782d64a020c0cba723722e7a026cdfd05420af40c08e7b067a0cfc19b83fd07f6) (ReplayFast.packedGroup 6 0xb40b740af9eba256a03ec16d1c950036006807d218602ba06fc201043e015403886310436037c0ce848f019e21342089065091205da06fc23b00aa086c0678611041601c403a8201026607c406f86330a7a459411e884d027908f61008611043e018c24784e5054508ee10d80711d3a360409e421b84360adc02a820b03e9086e100805500e22e045f28a1d017e01c450e821b01ce102c3c38bc110aa393c1e4871b17d507c610084f104be015436041898b7a2f32020c201030606241ed804100e2082c6d18d9f21ca44ac45880752156134c2ab85590ab601740f891650bb2393c11d41f180e207c43368e4f05a21d8431687a10a0613220f8c1f113aa0b4a11dc3ad1b3e439400d805d0ab2168c147866c8447245468942218986037a10bd3871629082e278820180e201e20fdc5f718c506ee0dd8bcf01c6086c83d91fe83eb2f045f493b917c9079e502916b141d038685f80e10f72154c39e41e1861e421a0e9c217043627d20e8c0a12449073611680951df5072e05f80c11821070e85689d709e9038637680e08357420c26441a794f22fac0e08be483470ae40ce89f8833f16ec06b4185906a380a015c19f00563d8c0388184816f3a1c73e80b71c05067e0158f63092d061606b85bb111d05f69088bd282f3476c30c919e82cf160c1274159866e0fec1fe82e080030bbc000405b91f616dc02d41539f5a3edc2368ed6828711cc60b413f9dc204f61448768827701d426988b1035504d60169346821b177c2b240ff83f607f41c440f98036004c96e40f583ce2192070c583040103360038372818b485c24540b787a23962055c7891239023e2fe8309016901b6016813f1341013e1df80c4805318c4014849f009e4bd4348801f09c201b42c594251a4a04ec160406d811e013c318802900da027c0108d5109c203fc1b9849f25ea02dc26483f5015502de1b982310eae0fd41608bbb0df203642e7408f89da013a036c4ef009f18c401484a4808b2dfc5eb8a7714362f7405f8217232e1c6a01cc4f500064a72014c071131601c404780f50072379c038808f0072068c015802900da03d465084ed09c601142fe86d101c1011603892f480731d34330402980e2068c015808f057a03d40148ca106e6013c0d3804501ea00ac12580710346023c6e38ca106d20cdc03682cb05360b9c15e804f065a0dcc01491a10ca21744314858d099200e4254895b15a63a4c0dc80f9016d011603881a300560af40478ca11b8e0da419b837300da03d412591a11342194426184e309da0114086895b019a1b3c2fe410d87521b4415c40cd84d23a4c36a905f0fc211c44b0406d844201c40d1802b011e371c15e80cd01ea17f497a802125463bec0cd819f256a033ca4a813b059201b2047c10d0056023a086c7310e6e03d403885fd0dca3ba207ac02b021a01c40d18ca10bfa1c1437f86e10d6603d2086c02b00e2180c1d085e301ae47545df85bb1621038643c84f5134e038465d40ff830a131469b80ff094a00ac06b81d3089103fe2fe84ed06e600ac481849f19ca17f416083f502762eec95a40ed821a0056338801f0c62435414b871107920e8436793fd22b61d4c0e5806b0c5a0084771801501da047409986d90b9a1abc07f826f224a0d4c13f8f150286130c4528a7902ce1b8c3cb8c51070230fa07fc671126a130c2cb40ed802a18c4338871101fe435414b91cf07921b2c9fe806b004203b468140158c6219c438890d5052e1b3c3168319002903fe338863121aa0a5c8e7871107921b2c36793fd0ea6072c316802103ea073409a8d03002b44ac6b7801501fd04d629e8d8d0046495c3364129823e005a093c1fd240d047e0c2805f82f232841fa91cf0322017c65082290f1d017e65091cf00bd040e0818b1480bf328408f805f016901fe03f8b9a823f0fd409a8190822b27a41e94107894a189c21940fd963a29745858b2303822c4a070c6cf01fa04546e340dd86921fba06bc25d1502041c5fb80dd01ae2894276802b180e06d45e540d781ae2f9c12e8a81020e2fdc241879b0f0e247206ec25d1502035c105810717ee300406e8c091602127442940dd81c22e6460080d7020e2fdc12e8a810416047c603849d01b9047e0708b991802035c5f3851f023e0974540820b0cee28940b5854081c3300406b8be70a3e041c5fb825d1502051c090889681af2f9c0138129180e035c5e5822322fa2e640708c09004219c42739477079230045ff835d0a220f0490c81e105b2167a070c0270252301c06b8bcb22fa2e6427681271801035e0948c0701ae038460440d7804e008406b40e181c213b460041298d56262a093c25d150207045ec4123838e00b46e0411f99b22f2a083c10709ca2a02083c107144a138c60384e11802042610b84d8820f041c0158bca820f138406b40e191222f9a06ec7f510a643bc13d8bcb047a2ffa06bc7cf1801031689e802d081102ae01487590e221c3436581090b1a048a02dd26f17d1005e277805b2246005c15b80a5060244ac0448db100e21d8c03c807b124e45fc31887690205016e89182b7002e02941e283c700e2047a00bc01700ab01c490a401780aa1d8c0e1825f004208c415b862d0c62016c00b84c30982020c0ea8e6509763cdc82c81ad273e041c19680ad187a037401e405ba24608c402a849300b6)) (q (ReplayFast.packedGroup 6 0x289c4b78bab1506038c0a287850f021e643ee816d02c61ebc01b92da812b0a840528547058a2e6c1fd875d06ba191c2d380948173506c72d40a58542151c162835507f60ff415685a7039901e62be91411c0901c60418e8a803b02e403c82b7003a19fc052401d80f2007405c8077098a083a00ec2b7017201e400e8071018a09dc8d040c5856e02e400e807900e20f1c1de815f0dfa15ac1fb801700ee1d5431884c100f6231c262813128ee009c26f8769007a048453c407187ee0adc03c947701721d540ab8351017219c4318801d078e0adc03c801728ee01dc36f80710c424684260818300fe0774013897d124204fc01e854d1dbd01e605c811f018a037405583f507f601c403b807901ca009c262916081cb19ec03b8071003e18c419089d904e206c206ec6710171031633f80b9817213c405c811f28ee435c7278243025208a415b8631182a1d5400f80c502b605442a187b30ea2155c2b081f70386063c4918cbe818b009c36f863100e2188406284e501ba4e7c35a8593027600bc021854d136103765878b2116362c745858427163103163aa86310a8502e61008631056e1d542a187111e4a0f2400b80b91d0901de31880dd13b2031436790f500ee38840109477010620045de407780e202d406e802d129e5194318871100e20554010867300d6276436780c521ea485c072867f056e02ac1a992d300ed039631880dd0e22276436880c51bb601c40aa806b003e0af49dd81970155037603880b501ba01ac0108ee3039e07241e583c901560dcc48c80d981b2033a06ec07101ba037c05a40dd87421d5403886311c7602d40448d0f01de008477181cf03920f2c1e480830c2601ec29e82a70e7e037486a83d901ca0d3440089be81bb1bf406e81ea81cb18c486a85970d9a1b3c70b90f50e2502ae1b7811f06d5015e70d8e6e8033173434c8f01123e13640f140158056005424984ef00320adc02b8a351522072c10980e70f0a1e648e6823c80af005401584ef00ae29e4519821321d21e143cc91cd09c2316a02bc01509de29dc0158a1b0032005415b8493065a072c02b8b270426039c3c287810f321f2c41091cd02f1015e10980150926006415b81cb002e0d5427780e70f0a1e043cc87cb1042015c12d919f239a13846094057802e0adc0158079092618c41fa805716a241fc895822f04a6004c5da856e80af00ac03c84930c62015c0be844508da15bc895869480af00ac2498d0f026a02d4334931302f9006600c8bbe802b00645df8057002a047c1344015802a01160728bd6802b015c015801509e20adc0224057815613c402b80ab06ba00ac34e82b726560112055cbd7004e02ac072c02b143629dc0848bda8157084402b802b02c20adc05588550f0e286c5bf80bf050a039207ac15103fe0e0c2aa40ab99c21d245ed40578032311c56e805701561e1c42a84f10d623382055c01915ba00ac0558a2c80af00ac00c8add145a015c055c91d1889015e00c8a8b15ba311c3c287870f32215458092ab189a312c4d385a11835006601583e90f9e015c0e8822b035e006451c8ae502e61e1c3fb83eb07e60ebc3588359184100661f4802b03a208ac0d780570926019c00c80ab01ea1e1c3fb83eb19f229ec1ac81be81eb24748748ae28033019c24983e90056074411581af00ae03d434e835903f600641f587f90f1224740a340198c620e8400c85f283f70fa401581af0c622b8c56990e90f0e1fdc1f583a100320e8a07ac0670926074407a82e515d103d602b822b0926019c0fd863107d20dcc0e280f50a3231a42fb8c7683f707ec62c40f58c62015c11583e906e6019c01581d1035e137407a41d183a208ae27787cf17ad07463e78bd70926008403384ed037e1d2c94280670926008427681bf01822a440da823c815731644d98c6480cf00ac50d40578f9e00ac02b874b015609a40338a1b0aba086467c87f50f32124c0608a91239a0922033c02b14720df454a806704ae4a12055c7cf01562f5c249853682e72b9448e8c5e81571f3c5eb805707d200ac0d78cf90ff21e2424980ab1466051e8748c58815700ac03c86311d0e3a1423784751cfa029e0418e0280af1f3c0158057147613b451c40578f9e00ac10c805704d2029c63c8a95002a31eca48874704bd029e02b8493004213b40df40578432029c3e780ab028e31e4574849303a206fc316878700ae1fdc62183a507d5051e05387cf0eb6051c35e84ed1b49051e2768a9515ca138c380814718dd02ae278863102e5029e3e7863100561a740538269049602ac0b9cc7900aa08ac0b98c62849709a43188a3900aa08ac519817382e6130c3b440ab814e09a43e78219049633e424987f918be02ac572426982a209a2125c537014f00ac053869d0d4e13d424981bf0e96092c03c86850c6209bc4fa8a3716760e52137c02b00f2086459d8d26837f00ac51d8c7d136631aa053c3e90d3a1a9c27a872f0d0a18c401081af22b606fc32c84c51a4e00f40538ae884d3037c20e424b849628f20e8cae918c60744635425f87e6095e0f491dc8497092c3e78c7a8497124c94280c118d905f60be8b7e8493124c11ec4e118cd08ee92f83c302aa1c4210dc02b058d07c601584a482df0d54323416d828a1a3c0f686430665013604e8e93032205b40268e5a82db351c2628e96827b) (ReplayFast.packedGroup 6 0x2460258761002a0adc8d0809125a6103c26088ff00710246976807b09ea13044ac404b802e012a024c0910d4e057485692ed021e02f43b1823122460124181816501b20e140af40bd8122138c04892ed017a12641c981f0817b07c4048815d0d4e049c0248106812302f400b814f09ea02442618183081e00520a7c0bd0d3a131423e40bd809607c2048c0bd0452474c8b28727053a193c04883fe8293510477d40e7817e039c3c287810fba1f2c0cc40ed842643a2014c0ed029200a433887530e110526276808d0ce20a5a063c21b018e1d4c318867101da0b8c38440c789da01b6036813b07422e345cb8b0b23722e2c00e819e80db03b409d83c700da02341d08027134e13c4063891f030204c45fd816b17922f1c28a8540827719c4388863102f901263928048806f18c401b413380520712096c1f30459049e08f8e4e810f021c06e410d87420522000c57f00010336066894a80931cc4112400b8092002a082c583232a06848e1408b86c2086c007c00f0266076c03b812c80bf18cc131400f8266087c277814f020a01dc0ea819b00be13c40c68755019e18441b58e651dc609d4821808b011a13942e7810d0982003c86a86cd024d04361b58ee30116023426481eb02760cfc08688a51779053e27783cb029d063609984ef011a087c0cb84090209053e082813300be053c10f804f063a06348218bd517110636017812d8266017c082814f043e013c18e89c900090416099805f020a0e840d1840c820b0414099821f00be0f3c0ce802f03a904160c6800481df01ac015406d825a0874036810480df0fe403740d987f20aa4130408d8c6207c2036c21900d9015e10182a712f100be6a981c900ae062c01780d91e49015e077806b0c6600bc79283f51aa60dcc1b88057054e089c27a405781de3c9430983f50e7e0cf41a08056805f03bc7928613186204d407983f51aa600b40d684ef09261d7c04192d100d60dcc1b882e305f20054017873f067a209402bc16d011a1f6a017c32d04060a9c14c843f005e261475483e700ad00ae00a80aa803300ac00c4197805608ea09ec02b02790036015800c832300ac0e940ff8056079a00fc01f01fd05fe015823e80ff00ac03f41078056041a0bec02b03c903b601580ec82f300ac0bf4105805604120b9c02b054905be01586268257007c095416d805619b203ac02b00e9059e015826a82c700ac39d4161803e14320adc02b0b99055e01588ba82ab00ac7f6414d805629020a3c02b1dd904ee00f8e98826b00ac455413180563c02096c02b080104a601594428243007c2b9411b80561922084c02b09a50406015935e81df00ac66140db8056036a074c02b058503960158a0281c700ac50540dd8056281a06bc02b145103160158a14817700ac51140b9805627c205ac02b143102c60158a26814b00ac50b409b8056284a047c02b143d02160158a3280f300ac521407180562912036c02b1401016e01584a0809b00ac50e40418572001201dd1a1031a010412e4005800a00ec74584c3032100ee002803b097e064201dce7b007638dc20981ab1cf600ec6d78e36807709140028e05007639ec7258029009a3a5201dc00500f21eec4038e0501d23a4a002c14d1d2a021471b802b000a0b8c05a8d0f00760a6c17b82eb1cf63a5c73692910e7211ec7458e4b033a075c74981c70a9611bc568403b800a0b8c0368e7a800b00140a68e95007600ac05a84a50042016c06b40058c420214002814d1d2a38dc58980711cb6171c8c08083095501c6038802b010a00140a68e951c6e25246bd8e8b1d1e11941264085845e39ea01dc03b045e021400282e31c6e00ec35c8e9705ee0bb414d8e6d005a4de2042ce37007600a474a80831d263a8c745403b80d6199201bc02b011d001671b8e7b1c9600a474a8005006e021414982a11cb64474702808300523a542be8e8b007635644d187bb1d1e201c057841a810b00a474a8e370afa00ac2a380851c0a46543db886b05f63a3c16086330c5a0a4415e809587f605ba042d2d300e200a474a80831d16126c1c640719d1a020c05d4037800a39ec0148e371c9600ac01b82c11c9638dc73d8029000a00dc13e802b142a2dec15e80bf023e29bc10980e70f021e1c3e58855113e467c38b8b910926026a01bce9500560a4c1508e5b223a381406b806b056e2e6c50a8b8b0eca0fb2002ce7b00523a5471b857d1c9600ac31085b30b72025472d80b904ce0a4c1548037173602140528071047200147478403080a3a2c73a8e8c814b00a474a86250c4615f466381ed0d7e198474b89530c6e0ac44c98004810b00ac3c080e3142901c631f863d1cda046c74840379cf6392c71b857d0c4216ec0148e950c4618942d985b904ce0a4c01580950172381472d803706b241c4746840500e200162e382350f621ebc3da87c9000a059a038c071010a39b2038c2fd05fe0a6c74b88f900e1021631d86791d2d00de149802b00523a5431080950172381472d85c7198e0294042832d066e39b405880370c8618fc0f6403784723a3c09e829b006e04046ae824e816300ac3c087f101c61a1c518408580523a542e38235198e41c41b88e8d080a02c43da908910161ec41418281112a002404286c7086210bc346812d090102c60148e9502ce00dc058829a814b08d4015835506c2))) (q (q (ReplayFast.packedGroup 6 0x1174009809301f21e8c221810a802f076400b876107f60adc2a3812d0bae0a440a4401783b217b415e801723420dcc1b4875b0d3a0afc36d87f313f20f3c002401783b218c400b836b0eb600b404b88150a0a06a488386d709e64f6c05988d30752009c2a281391d2500b615e82a70315005e15e82a7067e017c230818a800f005c00389ea802f44ac008807b13d627042f680090c62033c3af8017005a1ca40868115001218c40578d0d17a100b6004817506324372008c009002200b402189c9027e082c081402da156018401d91a1001218840bd8055019e18440168633005e082c01b82b7003a049c11480490212009c01e83b9008204bc4aa80bc80832c840b980e500e62c7201ec03b1b0a01d4965807f07c6117c4568cd1023100de8558055019e00b402e91a1006e088c0bb4037a1560174030816c805f015406790ab00ba00b403091a10fd2047c111816c805b18440314011a342003c06f4009805a0024008402d81e60046016803700d6004400083fb003100b601b806b002213d4041800100ee034c0168761056e00bc0b78d53026a00f41b7924302ba07e40b8894f02462794088403d802200b409a82b700020d541398d53005e00dc035808900ee02743188171007a3854a3e85af02ae111c8b78c0a807b2c845918741026d00b601b801100d60062008c0890a960004017849300d6020c01b80770c6200446a9802d129e032c334946511b200f415b8087244e030a01ecb1500a22c0a008c001005e00f409e80111aa500f62a5803d000200bc002806b006e01dc02083731aa6013c2de89e117990106000802f0ebe020c03b8631056e354c09a802d0cd2048c4f28b5128fa38541328bea807b0004017875f00d600dc03b801501de0dc400382b71aa604d40168669009e27945898bd51c2900de6a9800f000100d66fd846d1c7900ce1eb804080631984668402582760ae2008c493019500369f9935d0565002606f8d528003000473e80091d0e1f1c0088e0301ee3a042358e848013000473e8009225638d2004c035048a00247448031007a22143dc8873015a00947018033006e396400680050dda03842dc865e806f3a24018803d110a1edc43580251c064c2474240318002130c73e40258002020c73e4009800239f405380251cb24c1c3dd87b70efa21ac74285c7000239f423a88a7001203c474440258062380c01280358002130473e40318002375c73e40259d1209142f180011cfa130c7428b3b015a11d4082400d83fe4e62004c1b900624aea000c0090002027c743400980123a2474280011d0e023429f84130dbe00840068e03027e50bc4028873109614b42928c95037a13dc01e800509f638d444d8e6b0606090474184f91d02174c2778d3708bd00360008e87011a00846a940099d0a002400080371d0d00260008e870b1615ec701876f10121dfc402884b0012131401e4009882604fc70180011d0e023429f8c9503721b7c69683991cb100060048e8900020c7c0234009801a380c01a8e8519e6200c435880510e60004023846f114e00942a983191a9a00142db8008808f104c006806f1c69003606980008013104c2f18e45001a38d44088009273d003620985e31c8a0614401886b00020c7c744880510e634fc10440018826016c000800d0826011a006c28b0095000602d803d00023a240068e031b620014916831b0855000602d803d1cfa330403480050102380c025827f000239ac1808bed04a5020673e8047840a011a034c03d1cfa081c0068e02808f003402d8047007a39f40408e8921461ffc40288030fa621cc4358091000a4a7c0448255043609442ab83f7060201a438e8e6a81230bd410440819ad2016e71a8e7d00b601be7018009273e052a02dce351cfa372c01e8581001a3a142378cf313ee200c17182f105d621ac0028e6b03fe396485d862104ce086c15380d907ee044a006c00d273e38d473e8ea31d090036724859d00f608dc73e85810806190402382510436065401e8dcb1ad20b8c7408e8908ca171497b87ff1012422c3d887950c7600347358451060211dc891805a809701bc73e8e031cb2171c02580810b02178c72288a31dba1d9c05b81430ffe200c31281b7036606e4844886b2166337c05f86c50f0501be0258e891cfa178c722803d063e38d400493990ee1012e0258e591cfa380c6a38081006a16042f18e4511461d9c05b81430ffe200c0c99089015242cc05f87a48097380c72c85c70bc6391473e90a31dba1ffc310908903de42ca004c5e31c8a380c025862104b639f401a858100de10643ff88092112202c3bf80911cb20a84a1581ff01d239fc002912301ea3324004888d08ee016a07ac1bd1d09024685982cf073202fc14f820d11c101be2dd8367081e3d749f98cfb1d01012e2f18e451c0639f40258e35164a3964a1581ff000a01bc4948e8480df39f44378807081e4322025ce7d006a16041458e590b8e42ec12c8869211242cc14992d3081d012602581f10092012c0468621003a1d8406782b70c220244114815104d2063c09380f51aa600ec03a8221083e09dc01384a709ca01bc1a28107077216a42448845114a22b410b410784d20f54350868102c24942037c22902a2063c13b808d23a60f8403791d1135a0c148938f71080e419405ecbe517d601344a886931765) (ReplayFast.packedGroup 5 0x124c00880090c62008c014801d023e0adc1fd83f501fa059c04c8117000a00bc0d38c3d006600c405d8b83174e084c0164031838200c406b4033932e2a14a1a81a480630a340c38b85175a1c5438b814501d500be5eb8067174229dc5bf8191005b05140734029801a001c249802306d2003c0128011005a00a2012c3a1004900a6013862117822f240a3851f005206ea016c02d237200a4602402d8dbe00ca011c35d06be04c4014891f19d63ccc1468bc929220ec40f486e280370fac3fc87890f9e1b8c9258078803316f40098b9b066e3332006c0070926006c0068019003a22cc06480230162061c5414023804616f40724023830e16f452e400d800e124c08f81f5000e003c013811f0036124c006818913ce1ba200dc00709262f5c5e880450036003c051401b808a047c8c64017801201445908e0f02fe05340ef81b501c5004e004863114fd003602893ac800f000400b8445000e01345ef80c1001a29e408f8365178215745f4400d809a2f7c060832904261e0407d8821170212040948717250a2f02003c001002e11140038067011e0394006809b24221b9c41580a50ff60d541ac8357016a02c427e80b8800f001c0178bd2800f033c3af8011001218c400680230026006c003845927861564335881d0895001e0068023012e033c0088001002e001c2228009057a3c9404a90dd004e049410686950059008e067875f0002005c22e85610ad2175c15e836306aa1384354400d819e004400080170bda002431886130046117422d85610ab204cc006844b084205d4013823322c1008e30980cf002200042f680090c62004c011865527e6112c40e85572546152c478402f819e1d7c0008017088a2c4c00a8ba10dce2dfc094802f00624f0c22d801b0cc500c65df80c1026652445ee402f819e17b409486131626004400b8007001205b484f82870d2a3d0c06a8155025605d200bc01700030044000402d81ca2c5c07d8b08802f17b400b802d005e184c84f85db00be1c9c01b84ef005a00bc30985ed002e427c2ed805f0e4e00dc15980d108b607f40038031007602ac19d86db092e15c41d4807c807717b4016802f0c26005c84f85db00be1c9c27880378d6e0dca018c009208500be15e802d888a0fec1fa811f056e00ec316811f003a1d84003802d0e5e490c01b8031005e07f440a81a9220e399402985ef05d2001201dca6f16f62e44062821301f500be00e802d0e5e047c921803700621d8400385ed073a1f5c017845b0076058c06d817111860b9c44e800480773bec1a086b3015500de22e88e5005f006c0118093166a3bea016c11f0ec2002439985d70522)) (q (ReplayFast.packedGroup 4 0x7a012c001000a0fd41b880390a9612ec270801b092600548d08dad067e0cf40128efb004e3c94002800106e2005400d826d02f204842de8016804f05e42de80510015009602b80650202172a002c01b09da001400380090c62229400ec02f057900460098028800b000406780110d72001c0048631003a047c1fa835d06c6303c2b78005061a00b40b3861f01f9006e000801b023e13bc5de401b94f2006c249802502d21e6c3c3804d01da2f7a012c03100020fd40128027001204740ed403180660094013801b004229e45e082150062514c0a0403389da006e00d8a79009a00cc1468be4806700745f5401b9782056c53c800100660dcc3e7801b18560e841d8813b192100ce5e08a79000200cc1ac87cf191e077c03c403380020b8c5e0815b14f20dc403687cf186e0aec648402594f2000408d810300662f0401282e306b21f3c01a801b00da0ecc648403585560002012c0331782040c08d81ad14f20094276801a8067040c000801d07ea0d8c01f8011000900c606e80710b7a0212017c00700061c4c067402d801218c401a8e40800f001c00040298926014400880090047383c0a6805101fe46e40508aac801b05cc7074007801a008c1b2836306b2001c2498131018e247c799828d1792291c5d34023800e184400684890eb6) (q (ReplayFast.packedGroup 3 0x272400180090986416431880070016076c17184c105a60034388800500a213bc0a98371019a091c19682d51ca61ed455187bf00b240c2006c00100120adc0ac80130019003e00580090986076c00d84c1000227241868005015600ac00c800d80a20032005c00b09de002c000800f07ea27241d0830d0036033c00884c100020fd4002801706d6005400583a1061a36849fa8b9b0b7a2cba00bc00100160d5c00d801709de00044e4830d005e1824009401780020fd400589c901160e8400d800900a213bc011400b800246841868009000a07841fa83711b5a006c001803909c212ec012801300a2005c01084d10016) (ReplayFast.packedGroup 2 0xc27680011315000e0f88001800e18c40048001114a006a000c001000a003c0178003015600e408f82bc8007002400584c30006001c316800f019e124464584c100022724186801b05a6003400e800f898200044e4830d0012130c00580050036076c00782d3001a004400984ef0199004600d8001061a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29426 : (runProg 6 (evenMask 217) (s29426,get4 s29426 0) p29426).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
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
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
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
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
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
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h4 h22 h28 h52 h84 h86 h88 h100 h102 h104 h106 h108 h110
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u116 := (R u52 Z2647 52)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29426 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3633,(R Z7619 u110 110),(R u1 Z4 1)⟩,⟨(R u79 Z750 79),Z4764,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1659,(R (R Z5412 u22 22) u86 86),Z1659,Z1659⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6718 u4 4),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z200 1),Z3848,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1045 u22 22),(R (R Z4949 u22 22) u86 86),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2001 u40 40),(R Z5792 u102 102),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u106 Z3011 106),(R (R Z6821 u4 4) u28 28),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4152 u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1319,Z5188,Z1319,Z1319⟩,⟨Z2339,Z6063,Z2339,Z2339⟩,⟨Z3214,Z6993,Z3214,Z3214⟩⟩,⟨⟨Z605,Z4356,Z605,Z605⟩,⟨Z1471,(R (R (R Z5318 u22 22) u86 86) u102 102),Z1471,Z1471⟩,⟨(R u49 Z2547 49),Z6286,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3392,Z7216,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3680,(R Z7677 u28 28),(R u65 Z27 65)⟩,⟨(R u79 Z786 79),(R (R Z4793 u22 22) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5547 u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2859,(R Z6738 u4 4),Z2859,Z2859⟩⟩,⟨⟨Z262,Z3882,Z262,Z262⟩,⟨(R u88 Z1156 88),(R (R (R Z5057 u22 22) u84 84) u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5865,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u127 Z3057 127),(R Z6847 u4 4),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z471,(R Z4206 u84 84),Z471,Z471⟩,⟨Z1335,(R (R (R Z5206 u22 22) u84 84) u86 86),Z1335,Z1335⟩,⟨Z2364,Z6106,Z2364,Z2364⟩,⟨(R u63 Z3244 63),Z7044,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4462,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1500,(R (R (R Z5342 u22 22) u86 86) u100 100),Z1500,Z1500⟩,⟨(R u49 Z2608 49),Z6446,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3451,Z7249,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3735,Z7733,(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4871 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u52 Z1821 52),(R (R Z5663 u100 100) u102 102),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u49 Z2929 49),(R Z6762 u4 4),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4016 u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R (R Z5079 u22 22) u86 86) u102 102),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u108 (R u106 Z2176 106) 108),(R (R Z5981 u4 4) u28 28),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u63 Z3125 63),Z6886,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z506,(R (R Z4262 u22 22) u86 86),Z506,Z506⟩,⟨Z1377,(R Z5242 u84 84),Z1377,Z1377⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6155 u110 110),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u63 Z3265 63),(R Z7103 u110 110),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z694,(R Z4592 u102 102),Z694,Z694⟩,⟨Z1533,(R (R (R Z5364 u22 22) u86 86) u102 102),Z1533,Z1533⟩,⟨Z2700,(R Z6518 u110 110),Z2700,Z2700⟩,⟨Z3505,Z7321,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3771,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z934,(R (R Z4927 u84 84) u100 100),Z934,Z934⟩,⟨Z1923,(R (R Z5758 u100 100) u102 102),Z1923,Z1923⟩,⟨(R Z2989 u42 42),(R Z6785 u4 4),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R (R Z375 u4 4) u40 40),(R Z4088 u102 102),(R (R Z375 u4 4) u40 40),(R (R Z375 u4 4) u40 40)⟩,⟨Z1287,(R (R Z5148 u100 100) u102 102),Z1287,Z1287⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z6022 u4 4),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3182,Z6960,Z3182,Z3182⟩⟩,⟨⟨Z565,(R (R Z4294 u22 22) u86 86),Z565,Z565⟩,⟨Z1432,(R (R Z5283 u84 84) u102 102),Z1432,Z1432⟩,⟨(R u113 Z2530 113),Z6210,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3299 127),(R Z7133 u110 110),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4708,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5384 u22 22) u86 86) u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2750,Z6595,Z2750,Z2750⟩,⟨Z3578,(R Z7576 u28 28),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3641,(R Z7641 u28 28),(R u1 Z8 1)⟩,⟨(R u79 Z757 79),(R Z4776 u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5416 u22 22) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2824 63),(R Z6722 u4 4),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3859,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1070 u86 86),(R Z4981 u100 100),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u104 Z2007 104),(R Z5807 u102 102),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z3024 63),(R (R Z6828 u4 4) u28 28),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4172,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1323,(R (R (R Z5193 u22 22) u84 84) u86 86),Z1323,Z1323⟩,⟨(R Z2343 u110 110),Z6070,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R Z3224 u110 110),(R Z7005 u110 110),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u108 Z609 108),Z4392,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1481,(R (R Z5328 u22 22) u86 86),Z1481,Z1481⟩,⟨(R u49 Z2551 49),Z6311,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3397,Z7226,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3686,Z7689,(R u65 Z31 65)⟩,⟨(R u79 Z790 79),(R (R Z4798 u22 22) u86 86),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1774,(R Z5554 u102 102),Z1774,Z1774⟩,⟨(R u104 Z2888 104),(R (R Z6744 u4 4) u110 110),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R Z272 u22 22),Z3886,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u88 Z1162 88),(R Z5065 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2095,(R Z5957 u4 4),Z2095,Z2095⟩,⟨Z3068,(R Z6855 u4 4),Z3068,Z3068⟩⟩,⟨⟨(R Z485 u42 42),(R Z4224 u84 84),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1339,(R Z5221 u84 84),Z1339,Z1339⟩,⟨(R Z2371 u42 42),(R Z6123 u28 28),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u127 Z3250 127),Z7055,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4492,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1506,(R (R Z5349 u22 22) u86 86),Z1506,Z1506⟩,⟨(R u113 Z2634 113),(R Z6458 u28 28),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3458,Z7264,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3745,Z7768,(R u65 Z68 65)⟩,⟨(R Z886 u22 22),Z4877,(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1879,(R Z5714 u100 100),Z1879,Z1879⟩,⟨(R u113 Z2943 113),(R (R Z6767 u4 4) u28 28),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4036,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1235,(R (R Z5085 u22 22) u86 86),Z1235,Z1235⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z5990 u4 4),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u63 Z3140 63),Z6891,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4270 u22 22) u86 86),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1387,(R (R Z5259 u84 84) u102 102),Z1387,Z1387⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6170,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨(R u63 Z3270 63),(R Z7109 u28 28),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z705,(R Z4616 u102 102),Z705,Z705⟩,⟨Z1542,(R (R Z5369 u22 22) u86 86),Z1542,Z1542⟩,⟨(R u49 Z2712 49),Z6539,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3525,(R (R Z7339 u28 28) u110 110),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3810,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z940,(R Z4935 u84 84),Z940,Z940⟩,⟨Z1932,(R Z5763 u100 100),Z1932,Z1932⟩,⟨(R u106 Z2994 106),(R Z6792 u4 4),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R (R (R Z379 u4 4) u24 24) u40 40),Z4104,(R (R (R Z379 u4 4) u24 24) u40 40),(R (R (R Z379 u4 4) u24 24) u40 40)⟩,⟨Z1295,(R Z5155 u100 100),Z1295,Z1295⟩,⟨(R u108 Z2275 108),(R Z6027 u4 4),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3190,Z6970,Z3190,Z3190⟩⟩,⟨⟨(R (R (R Z589 u4 4) u28 28) u44 44),(R (R Z4302 u22 22) u86 86),(R (R (R Z589 u4 4) u28 28) u44 44),(R (R (R Z589 u4 4) u28 28) u44 44)⟩,⟨(R Z1441 u84 84),(R Z5291 u84 84),(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R u113 Z2534 113),Z6226,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3320,Z7144,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z735 15),Z4728,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1606,(R (R (R Z5388 u22 22) u86 86) u102 102),Z1606,Z1606⟩,⟨(R Z2775 u22 22),Z6626,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3593,(R Z7584 u110 110),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3649,(R Z7650 u28 28),(R u65 Z19 65)⟩,⟨(R u15 Z762 15),(R Z4783 u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5465 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2840 127),(R Z6729 u4 4),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3864,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1075,(R Z5013 u100 100),Z1075,Z1075⟩,⟨Z2029,(R Z5813 u102 102),Z2029,Z2029⟩,⟨(R u63 Z3035 63),(R Z6833 u4 4),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4188,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1327,(R (R (R Z5197 u22 22) u84 84) u86 86),Z1327,Z1327⟩,⟨Z2350,Z6079,Z2350,Z2350⟩,⟨(R Z3228 u110 110),Z7015,(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨Z618,Z4412,Z618,Z618⟩,⟨Z1491,(R (R Z5332 u22 22) u86 86),Z1491,Z1491⟩,⟨(R u113 Z2575 113),Z6346,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3417,(R Z7232 u28 28),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3701,(R Z7701 u110 110),(R u1 Z40 1)⟩,⟨(R u79 Z794 79),Z4857,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1789,(R Z5589 u102 102),Z1789,Z1789⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6749 u4 4),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R Z295 u102 102),Z3980,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1174,(R Z5071 u84 84),Z1174,Z1174⟩,⟨(R Z2107 u42 42),(R Z5961 u4 4),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3101,(R Z6862 u4 4),Z3101,Z3101⟩⟩,⟨⟨Z497,(R Z4244 u84 84),Z497,Z497⟩,⟨Z1356,(R (R Z5225 u84 84) u100 100),Z1356,Z1356⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6131,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3254 127),Z7072,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z679,(R (R Z4556 u100 100) u102 102),Z679,Z679⟩,⟨Z1513,(R (R (R Z5353 u22 22) u86 86) u100 100),Z1513,Z1513⟩,⟨(R u52 Z2652 52),(R (R Z6478 u28 28) u110 110),(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3465,Z7271,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z87,Z3759,Z7807,Z87⟩,⟨(R (R Z911 u84 84) u86 86),Z4897,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1894,(R Z5720 u102 102),Z1894,Z1894⟩,⟨(R u113 Z2955 113),(R Z6773 u4 4),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4060 u22 22) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1259,Z5104,Z1259,Z1259⟩,⟨(R Z2212 u44 44),(R Z5998 u4 4),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3154 127),Z6906,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z544 79),(R (R (R Z4277 u22 22) u86 86) u102 102),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1392,(R Z5266 u84 84),Z1392,Z1392⟩,⟨(R u49 Z2517 49),(R Z6186 u28 28),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3274 63),(R Z7116 u28 28),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z714,Z4636,Z714,Z714⟩,⟨Z1549,(R (R (R (R Z5373 u22 22) u86 86) u100 100) u102 102),Z1549,Z1549⟩,⟨(R u113 Z2731 113),(R Z6555 u110 110),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3542,Z7352,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3817,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z963,(R (R Z4939 u22 22) u86 86),Z963,Z963⟩,⟨Z1942,(R Z5776 u100 100),Z1942,Z1942⟩,⟨(R u106 Z3003 106),(R Z6809 u4 4),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z390,Z4120,Z390,Z390⟩,⟨Z1305,(R Z5163 u102 102),Z1305,Z1305⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6035,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3197,(R Z6976 u28 28),Z3197,Z3197⟩⟩,⟨⟨Z594,(R (R Z4308 u22 22) u86 86),Z594,Z594⟩,⟨(R Z1445 u84 84),(R Z5304 u84 84),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u113 Z2538 113),Z6242,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3326,(R Z7168 u110 110),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4735 u22 22) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1630 u24 24),(R (R Z5396 u22 22) u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2779 u22 22),Z6670,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3614,(R Z7593 u110 110),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3665,(R Z7665 u28 28),(R u65 Z23 65)⟩,⟨(R u15 Z766 15),(R (R Z4788 u22 22) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1735,(R Z5522 u100 100),Z1735,Z1735⟩,⟨(R u127 Z2849 127),(R Z6733 u4 4),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3876,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1145,(R Z5025 u102 102),Z1145,Z1145⟩,⟨(R u104 Z2076 104),Z5827,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z3049 127),(R Z6839 u4 4),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4192 u22 22) u84 84) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1331,(R (R (R Z5202 u22 22) u84 84) u86 86),Z1331,Z1331⟩,⟨Z2357,Z6096,Z2357,Z2357⟩,⟨(R u63 Z3235 63),Z7040,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4432 u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1495,(R (R Z5337 u22 22) u86 86),Z1495,Z1495⟩,⟨Z2594,Z6426,Z2594,Z2594⟩,⟨Z3434,Z7238,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,(R Z7719 u110 110),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4864 u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1813 u100 100),(R Z5624 u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2920 49),(R Z6754 u4 4),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3992,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u88 Z1218 88),(R (R Z5075 u22 22) u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2135,(R Z5967 u4 4),Z2135,Z2135⟩,⟨(R u108 Z3113 108),(R (R Z6879 u4 4) u110 110),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z502,(R (R Z4254 u22 22) u86 86),Z502,Z502⟩,⟨Z1370,(R Z5230 u84 84),Z1370,Z1370⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6139,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3259 127),Z7097,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z689,(R Z4576 u100 100),Z689,Z689⟩,⟨Z1527,(R (R Z5360 u22 22) u86 86),Z1527,Z1527⟩,⟨(R u52 Z2665 52),(R Z6491 u28 28),(R u52 Z2665 52),(R u52 Z2665 52)⟩,⟨Z3493,(R Z7289 u110 110),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3763,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z915 u86 86),Z4910,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R Z1918 u102 102),(R (R Z5753 u100 100) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2965,(R (R Z6781 u4 4) u28 28),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z346 79),Z4074,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1282,Z5110,Z1282,Z1282⟩,⟨(R u108 Z2224 108),(R (R Z6013 u4 4) u110 110),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3165 127),Z6915,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4282 u22 22) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1424,(R (R Z5276 u84 84) u100 100),Z1424,Z1424⟩,⟨(R u113 Z2526 113),Z6198,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3294 127),Z7122,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z721 u110 110),Z4684,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5379 u22 22) u86 86) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2739 113),Z6566,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3561,Z7443,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z3832,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R Z967 u84 84),(R (R (R Z4943 u22 22) u86 86) u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1989,(R Z5784 u100 100),Z1989,Z1989⟩,⟨(R u106 Z3007 106),(R Z6817 u4 4),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4132,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1315,Z5183,Z1315,Z1315⟩,⟨Z2300,(R Z6054 u28 28),Z2300,Z2300⟩,⟨Z3203,Z6982,Z3203,Z3203⟩⟩,⟨⟨(R u108 Z601 108),Z4320,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1456,(R Z5312 u84 84),Z1456,Z1456⟩,⟨(R u52 (R u49 Z2543 49) 52),Z6255,(R u52 (R u49 Z2543 49) 52),(R u52 (R u49 Z2543 49) 52)⟩,⟨Z3372,Z7187,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z746 79),Z4747,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u88 Z1647 88),(R (R Z5406 u22 22) u86 86),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R Z2801 u86 86),(R Z6713 u4 4),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3618,Z7604,Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,(R Z7628 u110 110),(R u1 Z5 1)⟩,⟨(R u79 Z751 79),(R (R (R Z4768 u22 22) u84 84) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5413 u22 22) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2806,(R (R Z6719 u4 4) u28 28),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z201 1),Z3849,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1046 u22 22),(R (R Z4950 u22 22) u86 86),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2002 u40 40),(R Z5803 u102 102),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3013,(R (R Z6823 u4 4) u28 28),Z3013,Z3013⟩⟩,⟨⟨(R u1 Z415 1),(R Z4156 u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1320,Z5189,Z1320,Z1320⟩,⟨Z2340,Z6064,Z2340,Z2340⟩,⟨Z3216,(R Z6997 u110 110),Z3216,Z3216⟩⟩,⟨⟨(R u108 Z606 108),Z4360,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1478,(R (R Z5323 u22 22) u86 86),Z1478,Z1478⟩,⟨(R u49 Z2548 49),Z6290,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3393,Z7217,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3682,(R (R Z7683 u28 28) u110 110),(R u65 Z28 65)⟩,⟨(R u79 Z787 79),(R (R Z4795 u22 22) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1765,(R Z5548 u100 100),Z1765,Z1765⟩,⟨(R u52 Z2860 52),(R Z6739 u4 4),(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨(R Z268 u22 22),Z3883,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u88 Z1158 88),(R Z5061 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u104 (R Z2081 u100 100) 104),Z5871,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u127 Z3061 127),(R Z6848 u4 4),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4208 u84 84),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1336,(R (R (R Z5207 u22 22) u84 84) u86 86),Z1336,Z1336⟩,⟨Z2368,Z6110,Z2368,Z2368⟩,⟨(R u63 Z3247 63),Z7047,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4468,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1501,(R (R (R Z5343 u22 22) u86 86) u102 102),Z1501,Z1501⟩,⟨(R u49 Z2610 49),(R Z6450 u28 28),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3452,(R Z7253 u110 110),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3739,(R Z7744 u110 110),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4872 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R (R Z1840 u4 4) u40 40) u44 44),(R Z5670 u100 100),(R (R (R Z1840 u4 4) u40 40) u44 44),(R (R (R Z1840 u4 4) u40 40) u44 44)⟩,⟨(R u49 Z2930 49),(R Z6763 u4 4),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z317 15),Z4020,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5080 u22 22) u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R (R Z5982 u4 4) u28 28),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u63 Z3127 63),Z6888,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z512,(R (R Z4264 u22 22) u86 86),Z512,Z512⟩,⟨Z1381,(R Z5247 u84 84),Z1381,Z1381⟩,⟨(R Z2477 u44 44),Z6162,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3266 63),Z7106,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z695,(R Z4600 u102 102),Z695,Z695⟩,⟨Z1536,(R (R Z5365 u22 22) u86 86),Z1536,Z1536⟩,⟨(R u49 Z2701 49),(R Z6519 u110 110),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3517,Z7331,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3773,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z935,(R (R Z4928 u84 84) u102 102),Z935,Z935⟩,⟨Z1929,(R (R Z5759 u100 100) u102 102),Z1929,Z1929⟩,⟨(R Z2990 u42 42),(R Z6787 u4 4),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R (R (R Z376 u4 4) u24 24) u40 40),Z4092,(R (R (R Z376 u4 4) u24 24) u40 40),(R (R (R Z376 u4 4) u24 24) u40 40)⟩,⟨Z1288,(R Z5149 u100 100),Z1288,Z1288⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z6023 u4 4),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3186,Z6961,Z3186,Z3186⟩⟩,⟨⟨(R (R Z586 u4 4) u28 28),(R (R Z4296 u22 22) u86 86),(R (R Z586 u4 4) u28 28),(R (R Z586 u4 4) u28 28)⟩,⟨Z1433,(R (R Z5284 u84 84) u102 102),Z1433,Z1433⟩,⟨(R u113 Z2531 113),Z6211,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3300 127),Z7135,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4716,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5385 u22 22) u86 86) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2753,Z6607,Z2753,Z2753⟩,⟨Z3579,(R Z7577 u28 28),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3642,(R Z7642 u28 28),(R u1 Z9 1)⟩,⟨(R u15 Z759 15),(R Z4778 u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5417 u22 22) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 Z2826 63),(R Z6723 u4 4),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z225 65),Z3860,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1071 u86 86),(R Z5002 u100 100),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 Z2009 104),(R Z5810 u102 102),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z3025 63),(R Z6829 u4 4),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4176,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1324,(R (R (R Z5194 u22 22) u84 84) u86 86),Z1324,Z1324⟩,⟨(R Z2344 u110 110),Z6071,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3225,Z7010,Z3225,Z3225⟩⟩,⟨⟨(R u108 Z610 108),Z4400,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1482,(R (R Z5329 u22 22) u86 86),Z1482,Z1482⟩,⟨(R u113 Z2572 113),Z6326,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3399,(R Z7227 u28 28),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3688,(R Z7693 u110 110),(R u65 Z32 65)⟩,⟨(R u79 Z791 79),(R Z4817 u102 102),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1785,(R Z5555 u102 102),Z1785,Z1785⟩,⟨(R u88 Z2889 88),(R Z6746 u4 4),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z275,(R Z3934 u100 100),Z275,Z275⟩,⟨(R u88 Z1165 88),(R Z5067 u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2096,(R Z5958 u4 4),Z2096,Z2096⟩,⟨Z3071,(R Z6857 u4 4),Z3071,Z3071⟩⟩,⟨⟨Z491,(R Z4232 u84 84),Z491,Z491⟩,⟨Z1340,(R Z5222 u84 84),Z1340,Z1340⟩,⟨(R Z2373 u42 42),Z6125,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u127 Z3251 127),(R Z7056 u28 28),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z669,Z4496,Z669,Z669⟩,⟨Z1507,(R (R Z5350 u22 22) u86 86),Z1507,Z1507⟩,⟨(R u113 Z2635 113),(R Z6459 u28 28),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3460,Z7266,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3746,(R Z7772 u110 110),(R u65 Z69 65)⟩,⟨(R Z887 u22 22),Z4891,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1880,(R Z5715 u100 100),Z1880,Z1880⟩,⟨(R u113 Z2947 113),(R Z6768 u4 4),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4052,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1236,(R (R Z5086 u22 22) u86 86),Z1236,Z1236⟩,⟨Z2189,(R Z5991 u4 4),Z2189,Z2189⟩,⟨(R u127 Z3151 127),Z6893,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4272 u22 22) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1388,(R Z5260 u84 84),Z1388,Z1388⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6171,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨(R u63 Z3271 63),(R Z7110 u28 28),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z708,(R Z4620 u102 102),Z708,Z708⟩,⟨Z1545,(R (R Z5370 u22 22) u86 86),Z1545,Z1545⟩,⟨(R u49 Z2717 49),Z6540,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3536,(R Z7341 u28 28),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3813,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z941,(R Z4936 u84 84),Z941,Z941⟩,⟨Z1933,(R Z5766 u100 100),Z1933,Z1933⟩,⟨Z2995,(R (R Z6806 u4 4) u28 28),Z2995,Z2995⟩⟩,⟨⟨(R u88 Z382 88),Z4108,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1296,(R Z5156 u100 100),Z1296,Z1296⟩,⟨(R u108 Z2278 108),Z6030,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3194,(R Z6971 u28 28),Z3194,Z3194⟩⟩,⟨⟨(R (R (R Z590 u4 4) u28 28) u44 44),(R (R Z4304 u22 22) u86 86),(R (R (R Z590 u4 4) u28 28) u44 44),(R (R (R Z590 u4 4) u28 28) u44 44)⟩,⟨(R Z1442 u84 84),(R Z5298 u84 84),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2535 113),Z6227,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3321,(R Z7148 u110 110),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z737 15),Z4732,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1627 u24 24) u28 28),(R (R (R Z5389 u22 22) u86 86) u102 102),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R Z2776 u22 22),(R Z6658 u110 110),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3595,Z7586,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3651,(R Z7651 u28 28),(R u65 Z20 65)⟩,⟨(R u15 Z763 15),(R (R Z4784 u22 22) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1712,(R Z5467 u100 100),Z1712,Z1712⟩,⟨(R u127 Z2841 127),(R Z6730 u4 4),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3866,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1129,(R Z5015 u100 100),Z1129,Z1129⟩,⟨(R u104 Z2064 104),(R Z5816 u102 102),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u63 Z3036 63),(R (R Z6835 u4 4) u110 110),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4189 u22 22) u84 84) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1328,(R (R (R (R Z5198 u22 22) u84 84) u86 86) u100 100),Z1328,Z1328⟩,⟨Z2351,(R Z6086 u110 110),Z2351,Z2351⟩,⟨(R Z3229 u110 110),(R Z7023 u110 110),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u15 Z621 15),Z4419,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1492,(R (R Z5334 u22 22) u86 86),Z1492,Z1492⟩,⟨(R u113 Z2576 113),(R Z6402 u28 28),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3418,(R (R Z7234 u28 28) u110 110),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3703,(R Z7708 u110 110),(R u1 Z41 1)⟩,⟨Z810,(R (R Z4859 u100 100) u102 102),Z810,Z810⟩,⟨Z1791,(R (R Z5608 u100 100) u102 102),Z1791,Z1791⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6751 u4 4),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z3984 u84 84),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1181,(R Z5072 u84 84),Z1181,Z1181⟩,⟨(R Z2108 u42 42),(R Z5962 u4 4),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u108 Z3107 108),(R (R Z6870 u4 4) u110 110),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4246 u84 84),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R Z1364 u28 28),(R (R Z5226 u84 84) u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6134,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3255 127),(R Z7078 u110 110),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z682,(R Z4560 u100 100),Z682,Z682⟩,⟨Z1516,(R (R (R Z5354 u22 22) u86 86) u102 102),Z1516,Z1516⟩,⟨(R u52 Z2654 52),(R Z6486 u28 28),(R u52 Z2654 52),(R u52 Z2654 52)⟩,⟨Z3467,(R Z7279 u110 110),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z88,Z3760,(R Z7813 u110 110),Z88⟩,⟨(R (R Z912 u84 84) u86 86),Z4900,(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1896,(R Z5721 u102 102),Z1896,Z1896⟩,⟨(R u113 Z2956 113),(R (R Z6775 u4 4) u110 110),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4064,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1260,(R Z5105 u100 100),Z1260,Z1260⟩,⟨(R Z2214 u44 44),(R Z5999 u4 4),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3162 127),Z6907,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z545 79),(R (R (R Z4278 u22 22) u86 86) u102 102),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1393,(R Z5267 u84 84),Z1393,Z1393⟩,⟨(R u49 Z2518 49),Z6190,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3291 127),(R Z7117 u28 28),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z718,Z4648,Z718,Z718⟩,⟨(R Z1550 u86 86),(R (R (R Z5374 u22 22) u86 86) u100 100),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2732 113),Z6562,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3553,(R Z7419 u110 110),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3823,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z964 u84 84),(R (R Z4940 u22 22) u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1943,(R Z5778 u100 100),Z1943,Z1943⟩,⟨Z3004,(R Z6810 u4 4),Z3004,Z3004⟩⟩,⟨⟨(R u88 Z391 88),(R Z4124 u84 84),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1306,(R Z5164 u102 102),Z1306,Z1306⟩,⟨(R u108 Z2287 108),Z6038,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3198,(R (R Z6978 u28 28) u110 110),Z3198,Z3198⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4310 u22 22) u86 86),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1446 u84 84),(R Z5309 u84 84),(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u113 Z2540 113),(R Z6246 u28 28),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3327,Z7175,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z743 79),Z4740,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1631 u24 24) u28 28),(R (R Z5403 u22 22) u86 86),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨Z2781,(R Z6695 u110 110),Z2781,Z2781⟩,⟨Z3615,Z7595,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3666,(R Z7666 u28 28),(R u65 Z24 65)⟩,⟨(R u15 Z767 15),(R (R (R Z4789 u22 22) u86 86) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1736 u42 42),(R Z5532 u100 100),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u127 Z2850 127),(R Z6735 u4 4),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z244,Z3878,Z244,Z244⟩,⟨(R Z1151 u24 24),(R Z5028 u102 102),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),Z5853,(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨(R u127 Z3050 127),(R Z6840 u4 4),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4196 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1332,(R (R (R Z5203 u22 22) u84 84) u86 86),Z1332,Z1332⟩,⟨Z2358,Z6098,Z2358,Z2358⟩,⟨(R u63 Z3237 63),(R Z7041 u28 28),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4452,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1496,(R (R Z5338 u22 22) u86 86),Z1496,Z1496⟩,⟨(R u52 (R u49 Z2597 49) 52),(R Z6434 u110 110),(R u52 (R u49 Z2597 49) 52),(R u52 (R u49 Z2597 49) 52)⟩,⟨Z3436,Z7240,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3719,Z7722,(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4866 u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1814 u100 100),Z5643,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2921 49),(R Z6755 u4 4),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z300,Z3996,Z300,Z300⟩,⟨(R u88 Z1228 88),(R (R Z5076 u22 22) u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5970 u4 4),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u108 Z3116 108),(R (R Z6880 u4 4) u110 110),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4256 u22 22) u86 86),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1371,(R Z5231 u84 84),Z1371,Z1371⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6147,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3260 127),Z7098,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z690,(R Z4580 u100 100),Z690,Z690⟩,⟨Z1529,(R (R Z5361 u22 22) u86 86),Z1529,Z1529⟩,⟨(R u52 Z2666 52),Z6494,(R u52 Z2666 52),(R u52 Z2666 52)⟩,⟨Z3495,Z7292,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3764,(R Z113 u4 4),(R Z113 u4 4)⟩,⟨Z917,Z4917,Z917,Z917⟩,⟨(R Z1919 u102 102),(R (R Z5755 u100 100) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2978,(R Z6782 u4 4),Z2978,Z2978⟩⟩,⟨⟨Z349,Z4076,Z349,Z349⟩,⟨Z1283,(R Z5128 u100 100),Z1283,Z1283⟩,⟨(R u108 Z2225 108),(R (R Z6014 u4 4) u110 110),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3166 127),Z6916,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4284 u22 22) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1426,(R (R Z5277 u84 84) u102 102),Z1426,Z1426⟩,⟨(R u113 Z2527 113),Z6199,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3295 127),(R Z7124 u110 110),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z722 u110 110),Z4692,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5380 u22 22) u86 86) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2743 113),Z6578,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3572,(R Z7567 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z193 u84 84) u100 100),Z3842,(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨Z969,(R (R Z4944 u22 22) u86 86),Z969,Z969⟩,⟨Z1990,(R Z5785 u100 100),Z1990,Z1990⟩,⟨(R u106 Z3008 106),(R (R Z6818 u4 4) u28 28),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4136,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1316,Z5184,Z1316,Z1316⟩,⟨Z2313,Z6058,Z2313,Z2313⟩,⟨Z3208,(R Z6988 u110 110),Z3208,Z3208⟩⟩,⟨⟨Z602,Z4324,Z602,Z602⟩,⟨Z1464,(R (R Z5313 u22 22) u86 86),Z1464,Z1464⟩,⟨(R u52 (R u49 Z2544 49) 52),Z6270,(R u52 (R u49 Z2544 49) 52),(R u52 (R u49 Z2544 49) 52)⟩,⟨Z3375,Z7191,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z747 79),(R Z4751 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u88 Z1649 88),(R (R Z5407 u22 22) u86 86),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6714 u4 4),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3619,(R Z7608 u110 110),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3637,(R Z7629 u110 110),(R u1 Z6 1)⟩,⟨(R u79 Z752 79),(R Z4773 u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5414 u22 22) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2814 63),(R Z6720 u4 4),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z206 1),Z3854,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1048 u22 22),(R (R Z4951 u22 22) u86 86),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u104 Z2004 104),(R Z5804 u102 102),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z3018,(R (R (R Z6825 u4 4) u28 28) u110 110),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z421 1),Z4160,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1321,Z5190,Z1321,Z1321⟩,⟨Z2341,Z6066,Z2341,Z2341⟩,⟨Z3218,Z6999,Z3218,Z3218⟩⟩,⟨⟨(R u108 Z607 108),Z4376,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1479,(R (R Z5326 u22 22) u86 86),Z1479,Z1479⟩,⟨(R u49 Z2549 49),(R Z6302 u28 28),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3394,Z7218,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3683,(R (R Z7684 u28 28) u110 110),(R u65 Z29 65)⟩,⟨(R u79 Z788 79),(R (R Z4796 u22 22) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1770,(R Z5550 u100 100),Z1770,Z1770⟩,⟨(R u52 Z2870 52),(R Z6740 u4 4),(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨Z269,Z3884,Z269,Z269⟩,⟨(R u88 Z1159 88),(R Z5062 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),(R Z5954 u4 4),(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨(R u127 Z3062 127),(R (R Z6852 u4 4) u110 110),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4216 u84 84) u100 100),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1337,(R Z5208 u84 84),Z1337,Z1337⟩,⟨(R Z2369 u42 42),Z6118,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u127 Z3248 127),(R Z7049 u110 110),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4470,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1503,(R (R Z5346 u22 22) u86 86),Z1503,Z1503⟩,⟨(R u113 Z2632 113),(R Z6454 u28 28),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3455,Z7255,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3741,Z7746,(R u65 Z66 65)⟩,⟨Z864,(R Z4874 u102 102),Z864,Z864⟩,⟨Z1871,(R (R Z5708 u100 100) u102 102),Z1871,Z1871⟩,⟨(R u49 Z2932 49),(R Z6764 u4 4),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z318 15),Z4028,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5082 u22 22) u86 86),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R (R Z5983 u4 4) u28 28),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u63 Z3128 63),(R Z6889 u28 28),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4266 u22 22) u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1382,(R Z5257 u84 84),Z1382,Z1382⟩,⟨(R Z2478 u40 40),Z6163,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3267 63),(R Z7107 u28 28),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z702,(R Z4604 u102 102),Z702,Z702⟩,⟨Z1538,(R (R Z5367 u22 22) u86 86),Z1538,Z1538⟩,⟨(R u49 Z2706 49),Z6530,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3521,(R Z7332 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3774,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z936,(R Z4932 u84 84),Z936,Z936⟩,⟨Z1930,(R (R Z5760 u100 100) u102 102),Z1930,Z1930⟩,⟨(R Z2991 u42 42),(R (R Z6789 u4 4) u110 110),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4098,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1293,(R Z5153 u100 100),Z1293,Z1293⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z6025 u4 4),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3188,(R Z6967 u110 110),Z3188,Z3188⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),(R (R Z4298 u22 22) u86 86),(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨Z1436,(R Z5286 u84 84),Z1436,Z1436⟩,⟨(R u113 Z2532 113),(R Z6218 u110 110),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3317,Z7136,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z731 15),Z4720,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5386 u22 22) u86 86) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2767,(R Z6615 u110 110),Z2767,Z2767⟩,⟨Z3589,Z7578,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3644,(R Z7644 u28 28),(R u1 Z12 1)⟩,⟨(R u15 Z760 15),(R Z4779 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5419,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2834 127),(R Z6725 u4 4),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3861,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1072 u86 86),Z5008,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 Z2010 104),(R Z5811 u102 102),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z3030 63),(R Z6830 u4 4),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4180,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1325,(R (R (R Z5195 u22 22) u84 84) u86 86),Z1325,Z1325⟩,⟨(R Z2345 u110 110),Z6072,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3226 u110 110),(R Z7012 u110 110),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u108 Z611 108),Z4404,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1483,(R (R (R Z5330 u22 22) u86 86) u100 100),Z1483,Z1483⟩,⟨(R u113 Z2573 113),(R Z6334 u110 110),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3412,(R Z7228 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3697,Z7695,(R u65 Z34 65)⟩,⟨(R u79 Z792 79),(R Z4849 u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1786,(R Z5556 u102 102),Z1786,Z1786⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6747 u4 4),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z284,Z3942,Z284,Z284⟩,⟨Z1167,(R Z5069 u84 84),Z1167,Z1167⟩,⟨(R Z2104 u42 42),(R Z5959 u4 4),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R (R Z3094 u28 28) u44 44),(R (R Z6859 u4 4) u110 110),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4236 u84 84),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1341,(R Z5223 u84 84),Z1341,Z1341⟩,⟨(R Z2374 u42 42),Z6126,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R u127 Z3252 127),Z7057,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z671,Z4506,Z671,Z671⟩,⟨Z1510,(R (R Z5351 u22 22) u86 86),Z1510,Z1510⟩,⟨(R u113 Z2636 113),(R Z6462 u28 28),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3463,(R Z7268 u110 110),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,(R Z7792 u110 110),(R u65 Z70 65)⟩,⟨Z888,Z4893,Z888,Z888⟩,⟨Z1892,(R Z5716 u100 100),Z1892,Z1892⟩,⟨(R u113 Z2952 113),(R Z6769 u4 4),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4056 u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1239,(R (R Z5087 u22 22) u86 86),Z1239,Z1239⟩,⟨Z2203,(R Z5994 u4 4),Z2203,Z2203⟩,⟨(R u127 Z3152 127),Z6899,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z539 79),(R (R (R Z4274 u22 22) u86 86) u100 100),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1389,(R Z5262 u84 84),Z1389,Z1389⟩,⟨(R u49 Z2510 49),Z6174,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3272 63),(R Z7112 u28 28),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z709,Z4628,Z709,Z709⟩,⟨(R Z1547 u86 86),(R (R Z5371 u22 22) u86 86),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u49 Z2719 49),Z6546,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3539,(R Z7342 u28 28),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3814,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z960,(R (R Z4937 u22 22) u86 86),Z960,Z960⟩,⟨Z1934,(R Z5767 u100 100),Z1934,Z1934⟩,⟨(R u106 Z2997 106),(R Z6807 u4 4),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u104 Z383 104),Z4112,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1297,(R Z5160 u102 102),Z1297,Z1297⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6031,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3195,(R Z6972 u28 28),Z3195,Z3195⟩⟩,⟨⟨(R (R (R Z591 u4 4) u28 28) u44 44),(R (R Z4306 u22 22) u86 86),(R (R (R Z591 u4 4) u28 28) u44 44),(R (R (R Z591 u4 4) u28 28) u44 44)⟩,⟨Z1443,(R Z5300 u84 84),Z1443,Z1443⟩,⟨(R u113 Z2536 113),Z6230,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3324,Z7150,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z739 15),Z4733,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R Z1628 u24 24) u28 28),(R (R Z5393 u22 22) u86 86),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R Z2777 u22 22),(R Z6659 u110 110),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3604,Z7587,Z3604,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3654,(R Z7659 u28 28),(R u65 Z21 65)⟩,⟨(R u15 Z764 15),(R (R Z4785 u22 22) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1724,Z5509,Z1724,Z1724⟩,⟨(R u127 Z2846 127),(R Z6731 u4 4),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3874,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1141,(R Z5017 u100 100),Z1141,Z1141⟩,⟨(R u104 Z2065 104),Z5824,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u63 Z3037 63),(R Z6837 u4 4),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4190 u22 22) u84 84) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1329,(R (R (R (R Z5199 u22 22) u84 84) u86 86) u102 102),Z1329,Z1329⟩,⟨Z2352,(R Z6087 u110 110),Z2352,Z2352⟩,⟨(R u63 Z3233 63),(R Z7032 u110 110),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4422,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1493,(R (R Z5335 u22 22) u86 86),Z1493,Z1493⟩,⟨(R u113 Z2577 113),Z6406,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3420,(R Z7236 u28 28),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3704,Z7710,(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4860 u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1809,(R Z5611 u100 100),Z1809,Z1809⟩,⟨Z2912,(R (R Z6752 u4 4) u28 28),Z2912,Z2912⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z3986 u22 22) u86 86),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u88 Z1216 88),(R (R Z5073 u22 22) u86 86),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u106 Z2110 106),(R Z5963 u4 4),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u108 Z3109 108),(R Z6872 u4 4),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4248 u84 84),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R Z1366 u28 28),(R Z5227 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6135,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3256 127),(R Z7095 u28 28),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z685,(R Z4568 u100 100),Z685,Z685⟩,⟨Z1519,(R (R Z5355 u22 22) u86 86),Z1519,Z1519⟩,⟨(R u52 Z2658 52),(R Z6487 u28 28),(R u52 Z2658 52),(R u52 Z2658 52)⟩,⟨Z3488,Z7282,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3761,(R Z7838 u110 110),(R u1 Z101 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z4904 u84 84),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1897,(R Z5724 u102 102),Z1897,Z1897⟩,⟨(R u113 Z2958 113),(R Z6777 u4 4),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4068,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1262,(R Z5106 u102 102),Z1262,Z1262⟩,⟨(R u108 Z2217 108),(R Z6006 u4 4),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3163 127),Z6909,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4279 u22 22) u86 86) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1421,(R (R (R Z5268 u84 84) u100 100) u102 102),Z1421,Z1421⟩,⟨(R u49 Z2524 49),Z6194,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3292 127),Z7119,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z719 u110 110),Z4676,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R Z1551 u86 86),(R (R (R Z5377 u22 22) u86 86) u100 100),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u113 Z2733 113),Z6563,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3557,(R Z7426 u28 28),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3830,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z965 u84 84),(R (R Z4941 u22 22) u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1944,(R Z5779 u100 100),Z1944,Z1944⟩,⟨(R u106 Z3005 106),(R (R Z6814 u4 4) u110 110),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4126 u22 22) u86 86),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1307,Z5180,Z1307,Z1307⟩,⟨(R u108 (R Z2293 u100 100) 108),Z6043,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨Z3200,(R Z6980 u28 28),Z3200,Z3200⟩⟩,⟨⟨Z599,(R (R Z4312 u22 22) u86 86),Z599,Z599⟩,⟨Z1447,(R Z5310 u84 84),Z1447,Z1447⟩,⟨Z2541,Z6250,Z2541,Z2541⟩,⟨Z3342,(R Z7176 u28 28),Z3342,Z3342⟩⟩,⟨⟨(R u79 Z744 79),(R Z4741 u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u88 Z1643 88),(R (R Z5404 u22 22) u86 86),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2790,(R Z6698 u110 110),Z2790,Z2790⟩,⟨Z3616,Z7596,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3668,(R (R Z7674 u28 28) u110 110),(R u65 Z25 65)⟩,⟨(R u15 Z768 15),(R (R (R Z4790 u22 22) u86 86) u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1737 u42 42),(R Z5533 u102 102),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u127 Z2852 127),(R (R Z6736 u4 4) u28 28),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z247,Z3880,Z247,Z247⟩,⟨(R Z1153 u24 24),Z5030,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),Z5863,(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R u127 Z3051 127),(R (R Z6844 u4 4) u110 110),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z459,(R Z4200 u84 84),Z459,Z459⟩,⟨Z1333,(R (R (R Z5204 u22 22) u84 84) u86 86),Z1333,Z1333⟩,⟨Z2362,Z6102,Z2362,Z2362⟩,⟨(R u63 Z3238 63),Z7042,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4456,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1497,(R (R Z5339 u22 22) u86 86),Z1497,Z1497⟩,⟨(R u52 (R u49 Z2598 49) 52),(R Z6435 u110 110),(R u52 (R u49 Z2598 49) 52),(R u52 (R u49 Z2598 49) 52)⟩,⟨Z3437,(R Z7244 u110 110),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3724,(R Z7728 u110 110),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4867 u100 100),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1815 u100 100),(R Z5653 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2926 49),(R Z6756 u4 4),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z305 15),Z4000,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R Z5077 u22 22) u86 86),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z5978 u4 4),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R Z3119 u116 116),(R Z6883 u4 4),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z4258 u22 22) u86 86),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1375,(R Z5232 u84 84),Z1375,Z1375⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6153 u110 110),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3261 127),Z7099,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z691,(R Z4584 u100 100),Z691,Z691⟩,⟨Z1530,(R (R Z5362 u22 22) u86 86),Z1530,Z1530⟩,⟨(R u52 Z2667 52),Z6495,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3496,Z7296,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3765,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z922,(R (R (R Z4921 u22 22) u84 84) u86 86),Z922,Z922⟩,⟨(R Z1920 u102 102),(R (R Z5756 u100 100) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2986 u42 42),(R Z6783 u4 4),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z353,(R Z4084 u100 100),Z353,Z353⟩,⟨Z1285,(R Z5138 u100 100),Z1285,Z1285⟩,⟨Z2235,(R (R Z6015 u4 4) u110 110),Z2235,Z2235⟩,⟨Z3175,(R Z6920 u28 28),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4290 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1427,(R (R Z5279 u84 84) u102 102),Z1427,Z1427⟩,⟨(R u113 Z2528 113),Z6202,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3297 127),Z7127,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z723 u110 110),Z4696,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5381 u22 22) u86 86) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2744 113),Z6579,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3575,(R Z7568 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z194,Z3845,Z194,Z194⟩,⟨(R u52 Z974 52),(R (R Z4946 u22 22) u86 86),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1996,(R Z5788 u100 100),Z1996,Z1996⟩,⟨Z3009,(R (R Z6819 u4 4) u28 28),Z3009,Z3009⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4140,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1317,Z5186,Z1317,Z1317⟩,⟨Z2319,Z6059,Z2319,Z2319⟩,⟨Z3210,Z6990,Z3210,Z3210⟩⟩,⟨⟨Z603,(R Z4332 u100 100),Z603,Z603⟩,⟨Z1465,(R (R Z5316 u22 22) u86 86),Z1465,Z1465⟩,⟨(R u52 (R u49 Z2545 49) 52),(R Z6278 u110 110),(R u52 (R u49 Z2545 49) 52),(R u52 (R u49 Z2545 49) 52)⟩,⟨Z3378,Z7196,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4752 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u88 Z1650 88),(R (R Z5408 u22 22) u86 86),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6715 u4 4),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3620,Z7610,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3639,(R (R Z7639 u28 28) u110 110),(R u1 Z7 1)⟩,⟨(R u79 Z753 79),(R (R Z4775 u84 84) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5415 u22 22) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z2815 63),(R Z6721 u4 4),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3858,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1065,(R Z4970 u102 102),Z1065,Z1065⟩,⟨(R u104 Z2006 104),(R Z5806 u102 102),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z3023 63),(R (R Z6827 u4 4) u28 28),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4168,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1322,Z5192,Z1322,Z1322⟩,⟨(R Z2342 u110 110),Z6067,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3221,Z7001,Z3221,Z3221⟩⟩,⟨⟨Z608,(R Z4384 u100 100),Z608,Z608⟩,⟨Z1480,(R (R Z5327 u22 22) u86 86),Z1480,Z1480⟩,⟨(R u49 Z2550 49),Z6310,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3395,(R Z7223 u110 110),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3684,(R Z7687 u28 28),(R u65 Z30 65)⟩,⟨(R u79 Z789 79),(R (R Z4797 u22 22) u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1773,(R Z5553 u102 102),Z1773,Z1773⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6742 u4 4),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R Z270 u22 22),Z3885,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u88 Z1161 88),(R (R Z5063 u84 84) u100 100),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2083,(R Z5955 u4 4),Z2083,Z2083⟩,⟨(R u127 Z3063 127),(R Z6854 u4 4),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4220 u84 84) u102 102),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1338,(R (R Z5212 u84 84) u100 100),Z1338,Z1338⟩,⟨(R Z2370 u42 42),(R Z6122 u28 28),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u127 Z3249 127),Z7052,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4484,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1504,(R (R Z5348 u22 22) u86 86),Z1504,Z1504⟩,⟨(R u113 Z2633 113),(R Z6455 u28 28),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3456,Z7256,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3742,(R Z7764 u110 110),(R u65 Z67 65)⟩,⟨(R Z885 u22 22),(R Z4875 u102 102),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1873,(R Z5713 u100 100),Z1873,Z1873⟩,⟨(R u113 Z2940 113),(R Z6766 u4 4),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4032,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z5084 u22 22) u86 86),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R u106 Z2182 106),(R Z5985 u4 4),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3137 63),Z6890,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4268 u22 22) u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1383,(R (R Z5258 u84 84) u100 100),Z1383,Z1383⟩,⟨(R (R Z2479 u40 40) u44 44),Z6166,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3268 63),(R Z7108 u28 28),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z703,(R Z4606 u102 102),Z703,Z703⟩,⟨Z1539,(R (R Z5368 u22 22) u86 86),Z1539,Z1539⟩,⟨(R u49 Z2707 49),Z6538,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3524,(R Z7333 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3794,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z937,(R Z4934 u84 84),Z937,Z937⟩,⟨Z1931,(R Z5762 u100 100),Z1931,Z1931⟩,⟨Z2992,(R Z6791 u4 4),Z2992,Z2992⟩⟩,⟨⟨(R (R (R Z378 u4 4) u24 24) u40 40),Z4100,(R (R (R Z378 u4 4) u24 24) u40 40),(R (R (R Z378 u4 4) u24 24) u40 40)⟩,⟨Z1294,(R Z5154 u100 100),Z1294,Z1294⟩,⟨(R u108 Z2274 108),(R Z6026 u4 4),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3189,Z6969,Z3189,Z3189⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R (R Z4300 u22 22) u86 86),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z1439,(R Z5287 u84 84),Z1439,Z1439⟩,⟨(R u113 Z2533 113),(R Z6219 u110 110),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3318,(R Z7141 u110 110),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z732 15),Z4724,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5387 u22 22) u86 86) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2774,Z6624,Z2774,Z2774⟩,⟨Z3591,Z7580,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3647,(R (R Z7648 u28 28) u110 110),(R u1 Z18 1)⟩,⟨(R u15 Z761 15),(R Z4780 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5463,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2837 127),(R (R Z6727 u4 4) u110 110),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3863,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1074 u86 86),(R (R Z5012 u100 100) u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 Z2013 104),(R Z5812 u102 102),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u63 Z3031 63),(R Z6831 u4 4),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4184,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1326,(R (R (R Z5196 u22 22) u84 84) u86 86),Z1326,Z1326⟩,⟨Z2347,Z6078,Z2347,Z2347⟩,⟨(R Z3227 u110 110),Z7014,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨Z612,Z4408,Z612,Z612⟩,⟨Z1490,(R (R (R Z5331 u22 22) u86 86) u102 102),Z1490,Z1490⟩,⟨(R u113 Z2574 113),(R Z6335 u110 110),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3415,(R Z7230 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z35,Z3699,Z7696,Z35⟩,⟨(R u79 Z793 79),Z4855,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1788,(R Z5558 u102 102),Z1788,Z1788⟩,⟨(R u88 Z2900 88),(R Z6748 u4 4),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R Z294 u86 86),Z3976,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1171,(R Z5070 u84 84),Z1171,Z1171⟩,⟨(R Z2105 u42 42),(R Z5960 u4 4),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u108 Z3100 108),(R Z6861 u4 4),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4240 u84 84),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1355,(R Z5224 u84 84),Z1355,Z1355⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6130,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3253 127),(R Z7070 u28 28),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z676,Z4508,Z676,Z676⟩,⟨Z1512,(R (R Z5352 u22 22) u86 86),Z1512,Z1512⟩,⟨(R Z2645 u116 116),(R Z6470 u28 28),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3464,Z7270,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3758,(R Z7804 u110 110),(R u65 Z71 65)⟩,⟨(R Z889 u22 22),Z4894,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1893,(R Z5719 u102 102),Z1893,Z1893⟩,⟨(R u113 Z2953 113),(R Z6770 u4 4),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4058 u22 22) u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1242,Z5102,Z1242,Z1242⟩,⟨Z2204,(R Z5995 u4 4),Z2204,Z2204⟩,⟨(R u127 Z3153 127),(R Z6905 u28 28),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z543 79),(R (R (R Z4276 u22 22) u86 86) u100 100),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1390,(R Z5265 u84 84),Z1390,Z1390⟩,⟨(R u49 Z2511 49),Z6182,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3273 63),(R (R Z7114 u28 28) u110 110),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z711,Z4632,Z711,Z711⟩,⟨(R Z1548 u86 86),(R (R Z5372 u22 22) u86 86),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u113 Z2727 113),Z6547,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3540,(R Z7349 u110 110),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z139,Z3816,Z139,Z139⟩,⟨Z961,(R (R Z4938 u22 22) u86 86),Z961,Z961⟩,⟨Z1941,(R Z5775 u100 100),Z1941,Z1941⟩,⟨Z3002,(R Z6808 u4 4),Z3002,Z3002⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4116,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1298,(R Z5161 u102 102),Z1298,Z1298⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6034,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3196,(R Z6974 u28 28),Z3196,Z3196⟩⟩,⟨⟨Z593,(R (R Z4307 u22 22) u86 86),Z593,Z593⟩,⟨(R Z1444 u84 84),(R Z5302 u84 84),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u113 Z2537 113),Z6234,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3325,(R Z7159 u110 110),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z741 15),(R Z4734 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1629 u28 28),(R (R Z5395 u22 22) u86 86),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R Z2778 u22 22),Z6667,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3613,Z7589,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3661,(R (R Z7663 u28 28) u110 110),(R u65 Z22 65)⟩,⟨(R u15 Z765 15),(R (R Z4786 u22 22) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1733 u42 42),Z5510,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u127 Z2847 127),(R Z6732 u4 4),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3875,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1142,(R Z5019 u100 100),Z1142,Z1142⟩,⟨(R u104 Z2066 104),Z5825,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z3045 127),(R Z6838 u4 4),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4191 u22 22) u84 84) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1330,(R (R (R Z5200 u22 22) u84 84) u86 86),Z1330,Z1330⟩,⟨Z2356,Z6095,Z2356,Z2356⟩,⟨(R u63 Z3234 63),(R Z7033 u110 110),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4424,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1494,(R (R Z5336 u22 22) u86 86),Z1494,Z1494⟩,⟨(R Z2593 u116 116),Z6410,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3432,(R Z7237 u28 28),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3706,Z7711,(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4862 u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1812 u100 100),(R Z5621 u102 102),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2917 49),(R Z6753 u4 4),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z3988 u22 22) u86 86),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u88 Z1217 88),(R (R Z5074 u22 22) u86 86),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u106 Z2115 106),(R Z5964 u4 4),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3110,(R Z6873 u4 4),Z3110,Z3110⟩⟩,⟨⟨(R u106 Z501 106),(R Z4252 u84 84),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1369,(R Z5229 u84 84),Z1369,Z1369⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6138,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3257 127),Z7096,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z688,(R Z4572 u100 100),Z688,Z688⟩,⟨(R Z1524 u22 22),(R (R Z5359 u22 22) u86 86),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u52 Z2664 52),(R Z6490 u28 28),(R u52 Z2664 52),(R u52 Z2664 52)⟩,⟨Z3491,(R Z7288 u110 110),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3762,(R Z7839 u110 110),(R u1 Z102 1)⟩,⟨(R Z914 u84 84),(R (R Z4905 u22 22) u86 86),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1911,Z5750,Z1911,Z1911⟩,⟨Z2961,(R Z6778 u4 4),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z344 79),Z4072,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1273,Z5109,Z1273,Z1273⟩,⟨(R u108 Z2223 108),(R Z6007 u4 4),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3164 127),(R Z6913 u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4280 u22 22) u86 86) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1423,(R (R Z5272 u84 84) u100 100),Z1423,Z1423⟩,⟨(R u113 Z2525 113),Z6195,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3293 127),Z7120,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z720 u110 110),Z4680,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R Z1552 u86 86),(R (R (R Z5378 u22 22) u86 86) u100 100),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u113 Z2738 113),Z6564,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3560,(R Z7433 u28 28),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z3831,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R Z966 u84 84),(R (R (R Z4942 u22 22) u86 86) u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1977,(R Z5781 u100 100),Z1977,Z1977⟩,⟨Z3006,(R Z6816 u4 4),Z3006,Z3006⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4128 u22 22) u86 86),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1308,Z5182,Z1308,Z1308⟩,⟨Z2295,Z6050,Z2295,Z2295⟩,⟨Z3201,(R Z6981 u28 28),Z3201,Z3201⟩⟩,⟨⟨(R u108 Z600 108),Z4316,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1452,(R Z5311 u84 84),Z1452,Z1452⟩,⟨(R u52 (R u49 Z2542 49) 52),Z6254,(R u52 (R u49 Z2542 49) 52),(R u52 (R u49 Z2542 49) 52)⟩,⟨Z3345,Z7177,Z3345,Z3345⟩⟩,⟨⟨(R u79 Z745 79),(R Z4742 u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u88 Z1646 88),(R (R Z5405 u22 22) u86 86),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R Z2800 u102 102),Z6710,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3617,(R Z7601 u110 110),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3670,(R Z7676 u28 28),(R u65 Z26 65)⟩,⟨(R u79 Z785 79),(R (R Z4791 u22 22) u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u106 Z1758 106),(R Z5546 u100 100),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2855,(R Z6737 u4 4),Z2855,Z2855⟩⟩,⟨⟨Z256,Z3881,Z256,Z256⟩,⟨(R Z1154 u24 24),Z5047,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),Z5864,(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u127 Z3056 127),(R Z6846 u4 4),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z460,(R Z4204 u84 84),Z460,Z460⟩,⟨Z1334,(R (R (R Z5205 u22 22) u84 84) u86 86),Z1334,Z1334⟩,⟨Z2363,Z6103,Z2363,Z2363⟩,⟨(R u63 Z3241 63),Z7043,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4460,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1499,(R (R Z5341 u22 22) u86 86),Z1499,Z1499⟩,⟨(R u49 Z2606 49),Z6442,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3439,Z7247,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3733,(R Z7729 u110 110),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4870 u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1817,(R Z5654 u102 102),Z1817,Z1817⟩,⟨(R u49 Z2927 49),(R (R Z6760 u4 4) u110 110),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4012 u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R (R Z5078 u22 22) u86 86) u100 100),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5979 u4 4),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3124,Z6884,Z3124,Z3124⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z4260 u22 22) u86 86),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1376,(R Z5234 u84 84),Z1376,Z1376⟩,⟨Z2454,(R Z6154 u110 110),Z2454,Z2454⟩,⟨(R u127 Z3263 127),Z7101,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z693,(R Z4588 u100 100),Z693,Z693⟩,⟨Z1532,(R (R (R Z5363 u22 22) u86 86) u100 100),Z1532,Z1532⟩,⟨(R u52 Z2670 52),Z6510,(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z3498,(R Z7320 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3769,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z927,(R Z4926 u84 84),Z927,Z927⟩,⟨(R Z1922 u102 102),(R (R Z5757 u100 100) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2988 u42 42),(R Z6784 u4 4),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),(R Z4086 u102 102),(R (R Z374 u4 4) u24 24),(R (R Z374 u4 4) u24 24)⟩,⟨Z1286,Z5144,Z1286,Z1286⟩,⟨Z2241,(R (R Z6016 u4 4) u110 110),Z2241,Z2241⟩,⟨Z3177,Z6921,Z3177,Z3177⟩⟩,⟨⟨Z562,(R (R Z4292 u22 22) u86 86),Z562,Z562⟩,⟨Z1430,(R (R Z5281 u84 84) u102 102),Z1430,Z1430⟩,⟨(R u113 Z2529 113),Z6203,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3298 127),Z7129,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4704,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5382 u22 22) u86 86) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2745 113),(R Z6587 u110 110),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3577,(R (R Z7574 u28 28) u110 110),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3847,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1023,(R (R Z4948 u22 22) u86 86),Z1023,Z1023⟩,⟨(R Z1999 u40 40),(R Z5790 u102 102),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u106 Z3010 106),(R (R Z6820 u4 4) u28 28),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z406,Z4144,Z406,Z406⟩,⟨Z1318,Z5187,Z1318,Z1318⟩,⟨Z2338,Z6062,Z2338,Z2338⟩,⟨Z3212,Z6991,Z3212,Z3212⟩⟩,⟨⟨(R u108 Z604 108),Z4352,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1470,(R (R (R Z5317 u22 22) u86 86) u100 100),Z1470,Z1470⟩,⟨(R u49 Z2546 49),(R Z6279 u110 110),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3380,(R Z7215 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z749 79),Z4757,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1655,(R (R Z5409 u22 22) u86 86),Z1655,Z1655⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6716 u4 4),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3632,Z7611,Z3632,Z3632⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29426 ok29426)
