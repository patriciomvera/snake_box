import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s34108 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342663) (lf 1098979471933243428) (lf 57349)) (node (lf 12953329821) (lf 12214255640) (lf 12953329821) (lf 12953329821)) (node (lf 11806208975238779502624) (lf 7822284280641524072506) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1990891) (lf 1044943972181205062) (lf 1990891) (lf 1990891))) (node (node (lf 756683911430455428) (lf 3473785) (lf 7674692304856976687146) (lf 756683911430455428)) (node (lf 3959808043) (lf 1008892084880834588) (lf 3959808043) (lf 3959808043)) (node (lf 51132727140421) (lf 119861129461846) (lf 51132727140421) (lf 51132727140421)) (node (lf 110016824881924623630630988) (lf 6936741458422261956616) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 720655664502898824) (lf 14631067738) (lf 9002839868166017318962) (lf 720655664502898824)) (node (lf 32439284441139) (lf 9298023796645367906344) (lf 32439284441139) (lf 32439284441139)) (node (lf 7852433491) (lf 9150593984532266614870) (lf 7852433491) (lf 7852433491)) (node (lf 136905574121656) (lf 9002776796880513089548) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 14698111123) (lf 117657408552976) (lf 9003002015344788996178) (lf 14698111123)) (node (lf 66524816023577) (lf 12214255668) (lf 66524816023577) (lf 66524816023577)) (node (lf 120960977617050) (lf 111057050353700) (lf 120960977617050) (lf 120960977617050)) (node (lf 3178773) (lf 7674647256766074994708) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335435) (lf 3293523) (lf 1098987168514752548) (lf 1335435)) (node (lf 56628003266567) (lf 1135012667535654936) (lf 56628003266567) (lf 56628003266567)) (node (lf 11953940565910645915652) (lf 963875879145537600) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906709733) (lf 1098993765584724050) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476885643) (lf 89619861962768) (lf 891813885987192880) (lf 11476885643)) (node (lf 2885984269) (lf 136349911810076) (lf 2885984269) (lf 2885984269)) (node (lf 114912858267791) (lf 963883575726948428) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577312605488510795824) (lf 9002812823478508863496) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12013723795) (lf 79168327057424) (lf 7674755362948341383224) (lf 12013723795)) (node (lf 64325524299827) (lf 8265069178910537269288) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327672045589) (lf 74771018940424) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980484317) (lf 7453313345080875483148) (lf 16980484317) (lf 16980484317))) (node (node (lf 121506572230805) (lf 954842293356625936) (lf 121506572230805) (lf 121506572230805)) (node (lf 94905178124558541550600218) (lf 1135012667535654964) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555702301) (lf 909820589593149482) (lf 53332555702301) (lf 53332555702301)) (node (lf 3211559) (lf 9002947938064399990804) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221568645) (lf 3514795) (lf 846767993437683750) (lf 13221568645)) (node (lf 26940786663461) (lf 136347495530520) (lf 26940786663461) (lf 26940786663461)) (node (lf 127008023109831) (lf 9150548936441364922432) (lf 127008023109831) (lf 127008023109831)) (node (lf 15503777959) (lf 8559919828922833928200) (lf 15503777959) (lf 15503777959))) (node (node (lf 79174300680324) (lf 864783498371137576) (lf 891820483057057840) (lf 79174300680324)) (node (lf 11068532865974057385996) (lf 1008892085954936860) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 62128917192721) (lf 1135024762163740748) (lf 62128917192721) (lf 62128917192721)) (node (lf 66528306044981) (lf 8707773004689676255240) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 83418980840616371656237060) (lf 92368640737296) (lf 8707755018878469062716) (lf 83418980840616371656237060)) (node (lf 1499191) (lf 11677368366) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 76972189679628) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2072769) (lf 8707773006888699510796) (lf 2072769) (lf 2072769))) (node (node (lf 8117414157133615939724) (lf 92362466721816) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723570860085) (lf 981901273039798324) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709890928797) (lf 134148203995184) (lf 123709890928797) (lf 123709890928797)) (node (lf 3375413) (lf 93461709930532) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13356032135) (lf 3375473) (lf 828755793683021866) (lf 13356032135)) (node (lf 31339370061833) (lf 1135026961187029016) (lf 31339370061833) (lf 31339370061833)) (node (lf 120410416439435) (lf 917580) (lf 120410416439435) (lf 120410416439435)) (node (lf 136355080077480) (lf 846751500763168776) (lf 136355080077480) (lf 136355080077480))) (node (node (lf 9346855575561) (lf 864793393975787578) (lf 990906273405468720) (lf 9346855575561)) (node (lf 35737416622121) (lf 7084369471799921393704) (lf 35737416622121) (lf 35737416622121)) (node (lf 102158438020456222074355730) (lf 963883577471844430) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1117027414004498644) (lf 76969035464716) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 14429905047) (lf 864770297587728400) (lf 8117504248913009967172) (lf 14429905047)) (node (lf 31339772813337) (lf 11677564974) (lf 31339772813337) (lf 31339772813337)) (node (lf 8120967253) (lf 828743701672427540) (lf 8120967253) (lf 8120967253)) (node (lf 3227913) (lf 1098959680723779604) (lf 3227913) (lf 3227913))) (node (node (lf 1269911) (lf 95662612267032) (lf 1269911) (lf 1269911)) (node (lf 139100906021021) (lf 9150449851752004452406) (lf 139100906021021) (lf 139100906021021)) (node (lf 123709890896033) (lf 990895278490615868) (lf 123709890896033) (lf 123709890896033)) (node (lf 3440961) (lf 127550328537124) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 90119) (lf 3260747) (lf 936852081955274788) (lf 90119)) (node (lf 303139) (lf 100063074762776) (lf 303139) (lf 303139)) (node (lf 565315) (lf 1135009369001164858) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 945866978798223434) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1138699) (lf 3375485) (lf 9003074050948594499626) (lf 1138699)) (node (lf 129204361715851) (lf 105563585773596) (lf 129204361715851) (lf 129204361715851)) (node (lf 51132727140365) (lf 138552827412566) (lf 51132727140365) (lf 51132727140365)) (node (lf 16913375466) (lf 9002776794681489833992) (lf 16913375466) (lf 16913375466))) (node (node (lf 936836693155233928) (lf 16644333688) (lf 9002947954557074407474) (lf 936836693155233928)) (node (lf 133603213631667) (lf 117659019165736) (lf 133603213631667) (lf 133603213631667)) (node (lf 51132995624981) (lf 9298276023513268551766) (lf 51132995624981) (lf 51132995624981)) (node (lf 2072701) (lf 882782497342357516) (lf 2072701) (lf 2072701))) (node (node (lf 1286173) (lf 136349106503696) (lf 1286173) (lf 1286173)) (node (lf 106115288719529) (lf 100063074762804) (lf 106115288719529) (lf 106115288719529)) (node (lf 53332555817045) (lf 127550328922148) (lf 53332555817045) (lf 53332555817045)) (node (lf 3326229) (lf 7674674278363839266836) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1089541) (lf 3227993) (lf 990906273405468708) (lf 1089541)) (node (lf 88859811120682653817520134) (lf 14362001432) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 116561454579844) (lf 1116998268757835840) (lf 116561454579844) (lf 116561454579844)) (node (lf 15906676933) (lf 1062977062656868447) (lf 15906676933) (lf 15906676933))) (node (node (lf 1155085) (lf 105564055535640) (lf 990893079265738800) (lf 1155085)) (node (lf 7315218445) (lf 981870486714155036) (lf 7315218445) (lf 7315218445)) (node (lf 114363102478478) (lf 1117005965339246668) (lf 114363102478478) (lf 114363102478478)) (node (lf 7852679219) (lf 8560117987306438590472) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161436819) (lf 9663873040) (lf 8560226100085774745656) (lf 14161436819)) (node (lf 33538930286629) (lf 954855487496159272) (lf 33538930286629) (lf 33538930286629)) (node (lf 121510330785941) (lf 882780300131205128) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104664527037) (lf 7231970430594467725324) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 88521223348365) (lf 1008885488885170192) (lf 88521223348365) (lf 88521223348365)) (node (lf 102816351084699) (lf 14362001460) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718556701) (lf 1062942977796333610) (lf 68725718556701) (lf 68725718556701)) (node (lf 3326251) (lf 8707854076080038838292) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1105927) (lf 3309923) (lf 1062940778772693030) (lf 1105927)) (node (lf 31339370061863) (lf 981897974504865816) (lf 31339370061863) (lf 31339370061863)) (node (lf 1035941177349128326) (lf 9298140903429819285568) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13282196226605860044900) (lf 6272559592575707807752) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 3154255887) (lf 1134999476013858856) (lf 1044942872669356080) (lf 3154255887)) (node (lf 91277957943850287122169870) (lf 95668786282536) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12396716473473078771728) (lf 123152819290188) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 112434676557187077582258228) (lf 8560280116893024223240) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 954848892909928580) (lf 8043537100045640073232) (lf 8707800054874742849596) (lf 954848892909928580)) (node (lf 93696104730989123407757334) (lf 95665028235310) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 118211661586583) (lf 909804096918732812) (lf 118211661586583) (lf 118211661586583)) (node (lf 138555109933248) (lf 8707908114877520871436) (lf 138555109933248) (lf 138555109933248))) (node (node (lf 270359) (lf 92364077334552) (lf 270359) (lf 270359)) (node (lf 4362575925) (lf 1008923970718318644) (lf 4362575925) (lf 4362575925)) (node (lf 1008927827197329564) (lf 1044932977064927282) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3506487) (lf 936842186350477348) (lf 3506487) (lf 3506487)))) (node (node (node (lf 22541129293831) (lf 3482023) (lf 909820588183650346) (lf 22541129293831)) (node (lf 89464347826477860678582280) (lf 136347495825432) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1053955576127045770) (lf 117661569302606) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7181262891) (lf 990866690986508296) (lf 7181262891) (lf 7181262891))) (node (node (lf 44533509398541) (lf 1135009371618508858) (lf 990907372917112880) (lf 44533509398541)) (node (lf 62125695688721) (lf 7822239234749645635624) (lf 62125695688721) (lf 62125695688721)) (node (lf 133605361361107) (lf 9150566958536455831630) (lf 133605361361107) (lf 133605361361107)) (node (lf 7986667575) (lf 891789696731217932) (lf 7986667575) (lf 7986667575))) (node (node (lf 1677893641) (lf 1008885487811067920) (lf 9002956971651933814852) (lf 1677893641)) (node (lf 66524816023607) (lf 123156980039726) (lf 66524816023607) (lf 66524816023607)) (node (lf 1549304248956272724) (lf 936830092729516052) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 3440907) (lf 828743699055116308) (lf 3440907) (lf 3440907))) (node (node (lf 1318945) (lf 1135002771930857496) (lf 1318945) (lf 1318945)) (node (lf 1135012671898730652) (lf 123157516910646) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 876647) (lf 891820484734795844) (lf 876647) (lf 876647)) (node (lf 3547567) (lf 846774590507466788) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3211601) (lf 1062952873400696868) (lf 1106053)) (node (lf 1368227) (lf 12885426200) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 117660629778496) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 1098989367538212938) (lf 7047258181) (lf 7047258181))) (node (node (lf 5033517067) (lf 3359103) (lf 909824986230177840) (lf 5033517067)) (node (lf 1053937981793255562) (lf 9150449837458353291292) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 59928551661581) (lf 138553095848026) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584210991) (lf 882780298319101960) (lf 7584210991) (lf 7584210991))) (node (node (lf 5570207763) (lf 138549404860492) (lf 9002857885863061717048) (lf 5570207763)) (node (lf 1089971177395601554) (lf 136350717116456) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6241820741) (lf 1117015860944175200) (lf 6241820741) (lf 6241820741)) (node (lf 68727329235005) (lf 945832893065068556) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 51131384569869) (lf 1008885487811264528) (lf 51131384569869) (lf 51131384569869)) (node (lf 105565532897448) (lf 954865381221548084) (lf 105565532897448) (lf 105565532897448)) (node (lf 51133398294605) (lf 945847187588923430) (lf 51133398294605) (lf 51133398294605)) (node (lf 3522845) (lf 8707709960891962720276) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630585349) (lf 3178845) (lf 1062964968028782628) (lf 4630585349)) (node (lf 127005338443943) (lf 16643981336) (lf 127005338443943) (lf 127005338443943)) (node (lf 1630279) (lf 9150512907644345892928) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 630578717038575624) (lf 7449944167) (lf 7449944167))) (node (node (lf 42333143965709) (lf 123156241842200) (lf 882808885621522480) (lf 42333143965709)) (node (lf 4094042125) (lf 8043708243428550230044) (lf 4094042125) (lf 4094042125)) (node (lf 53331750412365) (lf 1008922871206674508) (lf 53331750412365) (lf 53331750412365)) (node (lf 16443662547) (lf 8117414143935113560072) (lf 16443662547) (lf 16443662547))) (node (node (lf 46731190542357) (lf 6420169578360718196752) (lf 8707854095871248138296) (lf 46731190542357)) (node (lf 64325255864357) (lf 8265123222106065813544) (lf 64325255864357) (lf 64325255864357)) (node (lf 134705007206597) (lf 945830694914506760) (lf 134705007206597) (lf 134705007206597)) (node (lf 1007735) (lf 8707709956493916209164) (lf 1007735) (lf 1007735))) (node (node (lf 121506840682637) (lf 85765396856856) (lf 121506840682637) (lf 121506840682637)) (node (lf 103366643761306) (lf 16912449588) (lf 103366643761306) (lf 103366643761306)) (node (lf 105181121531399715726983196) (lf 111057050353712) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 3359023) (lf 765703198936973348) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9597689991) (lf 3178857) (lf 8560118003799113007142) (lf 9597689991)) (node (lf 57728185999399) (lf 1008922871206674456) (lf 57728185999399) (lf 57728185999399)) (node (lf 50033081294923) (lf 1116998268758130752) (lf 50033081294923) (lf 50033081294923)) (node (lf 13282196226605860028456) (lf 7674512142180183867400) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 11745239183) (lf 102265520603188) (lf 1044943972181000240) (lf 11745239183)) (node (lf 11745444006) (lf 819747494782468136) (lf 11745444006) (lf 11745444006)) (node (lf 123159329751184) (lf 138546787516492) (lf 123159329751184) (lf 123159329751184)) (node (lf 139104933028083) (lf 9003074032256896827400) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 116558702747780) (lf 783705503489703952) (lf 8707854098070271393852) (lf 116558702747780)) (node (lf 100617327796375) (lf 837765195719196718) (lf 100617327796375) (lf 100617327796375)) (node (lf 14430027926) (lf 1044912086343999500) (lf 14430027926) (lf 14430027926)) (node (lf 3219847) (lf 801722100888141844) (lf 3219847) (lf 3219847))) (node (node (lf 221199) (lf 1008898681950502936) (lf 221199) (lf 221199)) (node (lf 8389140541) (lf 123152819290164) (lf 8389140541) (lf 8389140541)) (node (lf 794719) (lf 990893079467360312) (lf 794719) (lf 794719)) (node (lf 3359035) (lf 101158828245028) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9740061023700435124228) (lf 3195253) (lf 1062942977795948586) (lf 9740061023700435124228)) (node (lf 128105521160329) (lf 7822203199355556839452) (lf 128105521160329) (lf 128105521160329)) (node (lf 59928820162635) (lf 136353267253326) (lf 59928820162635) (lf 59928820162635)) (node (lf 1941613) (lf 6272640657369000624136) (lf 1941613) (lf 1941613))) (node (node (lf 82209907429036952849072136) (lf 105564055928896) (lf 1062970465587003440) (lf 82209907429036952849072136)) (node (lf 4362477585) (lf 864783492532666408) (lf 4362477585) (lf 4362477585)) (node (lf 8929206034056162730178) (lf 8265105231896812109908) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 66528306077753) (lf 1098955282677268492) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3959660571) (lf 9150404794865009737744) (lf 9003074065242245660740) (lf 3959660571)) (node (lf 35737953542185) (lf 8265069182209072152622) (lf 35737953542185) (lf 35737953542185)) (node (lf 1549304248956272664) (lf 1062930883168428052) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 3408145) (lf 936830091722620948) (lf 3408145) (lf 3408145))) (node (node (lf 6509830173) (lf 5100699672) (lf 6509830173) (lf 6509830173)) (node (lf 532543) (lf 1116992771199696950) (lf 532543) (lf 532543)) (node (lf 1892581) (lf 990899676537126980) (lf 1892581) (lf 1892581)) (node (lf 3260741) (lf 990889780730806308) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1138823) (lf 3162451) (lf 1044942872669356068) (lf 1138823)) (node (lf 88255274414891845003001860) (lf 981890277923356696) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 136352327729216) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 1062963868517261392) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476770955) (lf 89619861766160) (lf 1062947375842476080) (lf 11476770955)) (node (lf 4094042155) (lf 117658213859356) (lf 4094042155) (lf 4094042155)) (node (lf 61028331806795) (lf 16643981424) (lf 61028331806795) (lf 61028331806795)) (node (lf 62129722695729) (lf 1044909887320358920) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10134659219) (lf 123156241973344) (lf 8117450199120411656248) (lf 10134659219)) (node (lf 31339638579221) (lf 1008898681950797864) (lf 31339638579221) (lf 31339638579221)) (node (lf 5704818709) (lf 630578720997998600) (lf 5704818709) (lf 5704818709)) (node (lf 14020088509751603462204) (lf 1098955282677366796) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 85837127663780156267462668) (lf 7896134284241535614992) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 136352328261800) (lf 954868679756480564) (lf 136352328261800) (lf 136352328261800)) (node (lf 53332555767885) (lf 1098969576328912934) (lf 53332555767885) (lf 53332555767885)) (node (lf 3260709) (lf 8707745989688981749780) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630683653) (lf 3318163) (lf 1062977062656868388) (lf 4630683653)) (node (lf 8486285992611741450374) (lf 117653516156952) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12027664488512300269574) (lf 9150539929242110165056) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 6912794663) (lf 7231754255613330292744) (lf 6912794663) (lf 6912794663))) (node (node (lf 86321394720907) (lf 927831143905607708) (lf 990895278289027120) (lf 86321394720907)) (node (lf 7315365925) (lf 9150539909450900865052) (lf 7315365925) (lf 7315365925)) (node (lf 62127843434513) (lf 981902372551442508) (lf 62127843434513) (lf 62127843434513)) (node (lf 2007157) (lf 8117450172732132589576) (lf 2007157) (lf 2007157))) (node (node (lf 83418980732527781374738436) (lf 702640714223419408) (lf 8117450201319434911804) (lf 83418980732527781374738436)) (node (lf 64325524299797) (lf 9298167911833444024360) (lf 64325524299797) (lf 64325524299797)) (node (lf 1098999269653364932) (lf 1098953083654496264) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 909407) (lf 8117450174931155845132) (lf 909407) (lf 909407))) (node (node (lf 121508719730829) (lf 954848888546885656) (lf 121508719730829) (lf 121508719730829)) (node (lf 4362575931) (lf 123151745384500) (lf 4362575931) (lf 4362575931)) (node (lf 139103053766869) (lf 120952655151152) (lf 139103053766869) (lf 139103053766869)) (node (lf 3326257) (lf 882796790993436708) (lf 3326257) (lf 3326257)))) (node (node (node (lf 11208351879) (lf 3309929) (lf 8560226090190170095654) (lf 11208351879)) (node (lf 57727649128485) (lf 117655261069336) (lf 57727649128485) (lf 57727649128485)) (node (lf 99740291179273090748661770) (lf 14227767372) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1117020816129425576) (lf 765686706262540296) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 11745222791) (lf 10939662388) (lf 1044946171204288560) (lf 11745222791)) (node (lf 3288719401) (lf 963862685005807656) (lf 3288719401) (lf 3288719401)) (node (lf 102158438020456222141603906) (lf 8265096221399022469198) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104664461525) (lf 8707529812508821061644) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12282159251) (lf 783705507516235792) (lf 8707755023276515573828) (lf 12282159251)) (node (lf 100617260679318) (lf 8265006131814288850990) (lf 100617260679318) (lf 100617260679318)) (node (lf 5839167513) (lf 747678908379611156) (lf 5839167513) (lf 5839167513)) (node (lf 3326211) (lf 909808493555646484) (lf 3326211) (lf 3326211))) (node (node (lf 86441664369572614215221262) (lf 95661001654296) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 68723570810909) (lf 864791189114060854) (lf 68723570810909) (lf 68723570810909)) (node (lf 1843297) (lf 882808887433527356) (lf 1843297) (lf 1843297)) (node (lf 3522875) (lf 111055640854564) (lf 3522875) (lf 3522875)))) (node (node (node (lf 92918464454791) (lf 3252619) (lf 8707691958588081111082) (lf 92918464454791)) (node (lf 1044936279962468488) (lf 10469408796) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 42336231399437) (lf 123159530176596) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930637) (lf 8560036922513145774088) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 88520417976457) (lf 1335372) (lf 1099008059235991600) (lf 88520417976457)) (node (lf 62126769446953) (lf 8043645199630836695080) (lf 62126769446953) (lf 62126769446953)) (node (lf 8929206034056095482002) (lf 9298167936022699835476) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712114409) (lf 6789167508031340363788) (lf 16712114409) (lf 16712114409))) (node (node (lf 10537361547) (lf 864770300809052176) (lf 8707800062571324244042) (lf 10537361547)) (node (lf 66524279119913) (lf 9298167915131978907694) (lf 66524279119913) (lf 66524279119913)) (node (lf 121510733439131) (lf 97862910623780) (lf 121510733439131) (lf 121510733439131)) (node (lf 3522833) (lf 1062930883168043028) (lf 3522833) (lf 3522833))) (node (node (lf 4362346513) (lf 7516618776) (lf 4362346513) (lf 4362346513)) (node (lf 1581121) (lf 9150539923744552026166) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 909835982755938374) (lf 1876131) (lf 1876131)) (node (lf 3211591) (lf 882806686598234148) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 90117) (lf 3162443) (lf 882808885621522468) (lf 90117)) (node (lf 15100813469) (lf 100060658843672) (lf 15100813469) (lf 15100813469)) (node (lf 11806208975238511067168) (lf 12482871354) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1925283) (lf 1062958370959122502) (lf 1925283) (lf 1925283))) (node (node (lf 92368171745412) (lf 3539321) (lf 8560136020396645777450) (lf 92368171745412)) (node (lf 90068884532267569981440010) (lf 85769423585308) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 59928820162629) (lf 123159664394326) (lf 59928820162629) (lf 59928820162629)) (node (lf 138554371817700) (lf 7305676339897124077576) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 7674566190327676371080) (lf 15033720928) (lf 8117414167024857743410) (lf 7674566190327676371080)) (node (lf 92487031301390908245950482) (lf 11274911784) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5704933397) (lf 9298167937122211463254) (lf 5704933397) (lf 5704933397)) (node (lf 8389615707) (lf 801717702841729036) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550627467) (lf 119856431841296) (lf 8707908158857985982556) (lf 12550627467)) (node (lf 66524279021593) (lf 100060658843700) (lf 66524279021593) (lf 66524279021593)) (node (lf 120960977551514) (lf 114355585286180) (lf 120960977551514) (lf 120960977551514)) (node (lf 3195157) (lf 8707664924895688933396) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597579) (lf 3342675) (lf 990902974870536228) (lf 1597579)) (node (lf 56628540137479) (lf 622616) (lf 56628540137479) (lf 56628540137479)) (node (lf 97926681115943859833552900) (lf 981890277923455040) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443580645) (lf 1044956066809110620) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624369291) (lf 1008895936393117712) (lf 909828284765110320) (lf 13624369291)) (node (lf 7315218469) (lf 138548935098396) (lf 7315218469) (lf 7315218469)) (node (lf 113813078204559) (lf 981897974504865868) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577312605488242360368) (lf 7231952413996934955016) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14161207443) (lf 819734300642705424) (lf 8117477220718175928376) (lf 14161207443)) (node (lf 29140480991253) (lf 927833889731887144) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135043605) (lf 74773166424072) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980484285) (lf 7674674273965792755724) (lf 16980484285) (lf 16980484285))) (node (node (lf 103914386186381) (lf 963849492611383312) (lf 103914386186381) (lf 103914386186381)) (node (lf 103916399648939) (lf 622644) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725987057693) (lf 936842187357421610) (lf 68725987057693) (lf 68725987057693)) (node (lf 3309863) (lf 8117513229723985657876) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000375941) (lf 3539297) (lf 909818389160394790) (lf 10000375941)) (node (lf 31338833174565) (lf 138546787221528) (lf 31338833174565) (lf 31338833174565)) (node (lf 118211393151111) (lf 9298122889031309770816) (lf 118211393151111) (lf 118211393151111)) (node (lf 1908841) (lf 8707493781512778776584) (lf 1908841) (lf 1908841))) (node (node (lf 85771571798154) (lf 11275624488) (lf 909834881834975280) (lf 85771571798154)) (node (lf 11068532865973654683660) (lf 9298167905236374257692) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 12396716473473078771788) (lf 1008926169741606988) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 66528305913909) (lf 9002920909869565952008) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 117108525670547) (lf 756683907336044560) (lf 8117477222917199183932) (lf 117108525670547)) (node (lf 31339772796967) (lf 95662612316206) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098999269653250196) (lf 828739303625916428) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2040033) (lf 8117504218126684389388) (lf 2040033) (lf 2040033))) (node (node (lf 8117414155484147122316) (lf 819747494782369816) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094124061) (lf 1008922871206674484) (lf 4094124061) (lf 4094124061)) (node (lf 139103322218653) (lf 882803389875388466) (lf 139103322218653) (lf 139103322218653)) (node (lf 3359031) (lf 828755793682972708) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7305658333200028598407) (lf 3408241) (lf 846770192460939306) (lf 7305658333200028598407)) (node (lf 57728186064937) (lf 123152819290136) (lf 57728186064937) (lf 57728186064937)) (node (lf 129206509461643) (lf 16643981388) (lf 129206509461643) (lf 129206509461643)) (node (lf 1925227) (lf 891787497707962376) (lf 1925227) (lf 1925227))) (node (node (lf 18143082815497) (lf 102265520750650) (lf 1044949469739221040) (lf 18143082815497)) (node (lf 62125695688745) (lf 100066832859176) (lf 62125695688745) (lf 62125695688745)) (node (lf 120410953392339) (lf 9150548944137946316878) (lf 120410953392339) (lf 120410953392339)) (node (lf 1135041812513980628) (lf 801717702841630732) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 963870385950048390) (lf 9664102416) (lf 8707800059272789360708) (lf 963870385950048390)) (node (lf 66524279136309) (lf 113261375242286) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510256153) (lf 882786897200971796) (lf 6510256153) (lf 6510256153)) (node (lf 3293449) (lf 747678905225494548) (lf 3293449) (lf 3293449))) (node (node (lf 1269903) (lf 1008901980485435416) (lf 1269903) (lf 1269903)) (node (lf 139101174472861) (lf 9298023804341949300790) (lf 139101174472861) (lf 139101174472861)) (node (lf 123709823778976) (lf 1044938474623066172) (lf 123709823778976) (lf 123709823778976)) (node (lf 3473729) (lf 129749620228132) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 155655) (lf 3293515) (lf 945859281344233508) (lf 155655)) (node (lf 319523) (lf 1116992771199516696) (lf 319523) (lf 319523)) (node (lf 581699) (lf 12885524544) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 990902975072010314) (lf 1876069) (lf 1876069))) (node (node (lf 1812045835) (lf 3391869) (lf 828760191729549360) (lf 1812045835)) (node (lf 129205167022219) (lf 864776895462899740) (lf 129205167022219) (lf 129205167022219)) (node (lf 59928820162573) (lf 123159932829786) (lf 59928820162573) (lf 59928820162573)) (node (lf 138554371817700) (lf 801715503818473480) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 936836693155217544) (lf 16644595832) (lf 9003001997752602951730) (lf 936836693155217544)) (node (lf 133603213598867) (lf 119858042454056) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327135158341) (lf 1008926170815397978) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727732084829) (lf 891789696731316236) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 33537050976269) (lf 927820693310636048) (lf 33537050976269) (lf 33537050976269)) (node (lf 136902151184567) (lf 1116992771199516724) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332555817037) (lf 129749620613156) (lf 53332555817037) (lf 53332555817037)) (node (lf 3424537) (lf 8707691946493453205524) (lf 3424537) (lf 3424537)))) (node (node (node (lf 872488965) (lf 3277145) (lf 1044949469739221028) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 14630469656) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125357547602052) (lf 1135012667535753280) (lf 125357547602052) (lf 125357547602052)) (node (lf 16443547845) (lf 1099005860212703327) (lf 16443547845) (lf 16443547845))) (node (node (lf 1140957195) (lf 1335320) (lf 1044936275599491120) (lf 1140957195)) (node (lf 4094042149) (lf 1008892084881031196) (lf 4094042149) (lf 4094042149)) (node (lf 114363102445710) (lf 1135020364117164108) (lf 114363102445710) (lf 114363102445710)) (node (lf 7986896947) (lf 8707691939896383438856) (lf 7986896947) (lf 7986896947))) (node (node (lf 7748434236364146507923) (lf 79169937670160) (lf 8707800052675719594040) (lf 7748434236364146507923)) (node (lf 33538930286613) (lf 9150539916047970631720) (lf 33538930286613) (lf 33538930286613)) (node (lf 134704470319301) (lf 891787499385962504) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664395965) (lf 7453331359479384997900) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 103914654638229) (lf 1116971880479064080) (lf 103914654638229) (lf 103914654638229)) (node (lf 846779546229620890) (lf 15033172020) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 68725718491165) (lf 1098971775352168490) (lf 68725718491165) (lf 68725718491165)) (node (lf 3375405) (lf 9003001981259928535060) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2617319431) (lf 3342691) (lf 1098969576328527910) (lf 2617319431)) (node (lf 26940786663433) (lf 1008919572671741976) (lf 26940786663433) (lf 26940786663433)) (node (lf 1035945575395639430) (lf 1008911877164236864) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13282160193960349040680) (lf 666607514862911496) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 5301985295) (lf 95668450787374) (lf 1062957271447273520) (lf 5301985295)) (node (lf 91277957943850287122137102) (lf 783718699239850024) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 123709085573265) (lf 1117015860944044108) (lf 123709085573265) (lf 123709085573265)) (node (lf 112434528969722038816768052) (lf 8707854069482969071624) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 116558702747794) (lf 8264898028930557345808) (lf 8707809062073997606972) (lf 116558702747794)) (node (lf 101717107957927) (lf 1135002771930906670) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430126278) (lf 936825694683004940) (lf 14430126278) (lf 14430126278)) (node (lf 3162371) (lf 9003074034455920082956) (lf 3162371) (lf 3162371))) (node (node (lf 270351) (lf 927833887449874456) (lf 270351) (lf 270351)) (node (lf 35738221977629) (lf 1135024762163740724) (lf 35738221977629) (lf 35738221977629)) (node (lf 1135030266232520860) (lf 1062947375842844722) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3522871) (lf 1044928579017981988) (lf 3522871) (lf 3522871)))) (node (node (node (lf 22541666230281) (lf 3506545) (lf 936842186350526506) (lf 22541666230281)) (node (lf 101716168335497) (lf 138546787516440) (lf 101716168335497) (lf 101716168335497)) (node (lf 1053962173196812426) (lf 119860592590926) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15906726091) (lf 1044909887320260616) (lf 15906726091) (lf 15906726091))) (node (node (lf 44533509398537) (lf 12886237248) (lf 1062964968028782640) (lf 44533509398537)) (node (lf 4362477609) (lf 819747498674798632) (lf 4362477609) (lf 4362477609)) (node (lf 133605361377491) (lf 9298140911126400680014) (lf 133605361377491) (lf 133605361377491)) (node (lf 2039929) (lf 936825693676011532) (lf 2039929) (lf 2039929))) (node (node (lf 3825410069) (lf 79172353818640) (lf 8707854102468317904964) (lf 3825410069)) (node (lf 31339772715033) (lf 11677859886) (lf 31339772715033) (lf 31339772715033)) (node (lf 1549291054145634328) (lf 945837291984273428) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 3490059) (lf 846758097833033748) (lf 3490059) (lf 3490059))) (node (node (lf 2214830105) (lf 100059182432280) (lf 2214830105) (lf 2214830105)) (node (lf 1135012671898730652) (lf 12214730806) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 942183) (lf 909834883244310596) (lf 942183) (lf 942183)) (node (lf 3178821) (lf 891810587452260388) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138821) (lf 3244369) (lf 1098981670956531748) (lf 1138821)) (node (lf 1400995) (lf 105558217064472) (lf 1400995) (lf 1400995)) (node (lf 1630403) (lf 119859653066816) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 945870277333106768) (lf 7047258149) (lf 7047258149))) (node (node (lf 80396297311661228071944203) (lf 3383707) (lf 936846584397054000) (lf 80396297311661228071944203)) (node (lf 1053944578863022218) (lf 10469605404) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 59929625468941) (lf 15033303136) (lf 59929625468941) (lf 59929625468941)) (node (lf 7449731119) (lf 909801896485978120) (lf 7449731119) (lf 7449731119))) (node (node (lf 3422773267) (lf 954876381639639118) (lf 7453367412465659838520) (lf 3422773267)) (node (lf 1089973376418857106) (lf 138549740404776) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 7852499029) (lf 1135030259722092640) (lf 7852499029) (lf 7852499029)) (node (lf 14020088513050675347516) (lf 990868890009862156) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 85835946946058649289785356) (lf 79172354015248) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 136352328261814) (lf 102262098051124) (lf 136352328261814) (lf 136352328261814)) (node (lf 68725718605901) (lf 990883183862710310) (lf 68725718605901) (lf 68725718605901)) (node (lf 3490079) (lf 9002857866071852417044) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1409392645) (lf 3244381) (lf 1044956066809085988) (lf 1409392645)) (node (lf 100616656707719) (lf 16912449560) (lf 100616656707719) (lf 100616656707719)) (node (lf 56630151012359) (lf 7896161332227578953792) (lf 56630151012359) (lf 56630151012359)) (node (lf 7986815079) (lf 630578717843881992) (lf 7986815079) (lf 7986815079))) (node (node (lf 5167521805) (lf 10939662360) (lf 891816085010481200) (lf 5167521805)) (node (lf 7315365937) (lf 9298086840443081441308) (lf 7315365937) (lf 7315365937)) (node (lf 62127843434573) (lf 116555749425228) (lf 62127843434573) (lf 62127843434573)) (node (lf 16443662515) (lf 8560136001704948105224) (lf 16443662515) (lf 16443662515))) (node (node (lf 46732801155093) (lf 85771570872336) (lf 8707908139066776682552) (lf 46732801155093)) (node (lf 64325255864341) (lf 981877085260431400) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510330671253) (lf 990866691188293640) (lf 121510330671253) (lf 121510330671253)) (node (lf 1007727) (lf 9002857861673805905932) (lf 1007727) (lf 1007727))) (node (node (lf 103914386137229) (lf 864776894657298456) (lf 103914386137229) (lf 103914386137229)) (node (lf 102816283967642) (lf 116553870311476) (lf 102816283967642) (lf 102816283967642)) (node (lf 123709890978005) (lf 114354578513968) (lf 123709890978005) (lf 123709890978005)) (node (lf 3408175) (lf 91262686642212) (lf 3408175) (lf 3408175)))) (node (node (node (lf 10134560903) (lf 3211625) (lf 9002839861568947552294) (lf 10134560903)) (node (lf 57727112241161) (lf 116555749425176) (lf 57727112241161) (lf 57727112241161)) (node (lf 58829174317131) (lf 1135012667536048192) (lf 58829174317131) (lf 58829174317131)) (node (lf 136904835915945) (lf 8707529810309797806088) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 13892722831) (lf 105564055535668) (lf 1062958370958917680) (lf 13892722831)) (node (lf 11745443982) (lf 864783491727261736) (lf 11745443982) (lf 11745443982)) (node (lf 123159329751184) (lf 1135043453861691468) (lf 123159329751184) (lf 123159329751184)) (node (lf 139104664576213) (lf 666609713080860684) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3691192343) (lf 6715398548333900709904) (lf 9003002003250161090620) (lf 3691192343)) (node (lf 101167352135846) (lf 105564793733166) (lf 101167352135846) (lf 101167352135846)) (node (lf 118211594469526) (lf 1062926485121916940) (lf 118211594469526) (lf 118211594469526)) (node (lf 3260675) (lf 828743699055018004) (lf 3260675) (lf 3260675))) (node (node (lf 778267) (lf 92366493253656) (lf 778267) (lf 778267)) (node (lf 68723839311901) (lf 1135030259721961524) (lf 68723839311901) (lf 68723839311901)) (node (lf 778331) (lf 1044936275599810616) (lf 778331) (lf 778331)) (node (lf 3391803) (lf 103358119936036) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9740061028098481635332) (lf 3277173) (lf 1098971775351783466) (lf 9740061028098481635332)) (node (lf 101166412513416) (lf 8264925057125391384604) (lf 101166412513416) (lf 101166412513416)) (node (lf 44535388921869) (lf 138552290541646) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129722712141) (lf 747672308155727880) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 79724190736521) (lf 1116998271643877440) (lf 1098999263142838320) (lf 79724190736521)) (node (lf 7583834161) (lf 7600923341861002149928) (lf 7583834161) (lf 7583834161)) (node (lf 8043744303020015894674) (lf 9150548947436481200212) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121131065) (lf 747674507178983436) (lf 8121131065) (lf 8121131065))) (node (node (lf 6107144219) (lf 837748703044780048) (lf 8707800060372300988486) (lf 6107144219)) (node (lf 35737953542169) (lf 927837188266770478) (lf 35737953542169) (lf 35737953542169)) (node (lf 1794139) (lf 1098959680724262932) (lf 1794139) (lf 1794139)) (node (lf 3440913) (lf 945837291111579668) (lf 3440913) (lf 3440913))) (node (node (lf 2214797329) (lf 116553870114840) (lf 2214797329) (lf 2214797329)) (node (lf 516155) (lf 7822347328837284118582) (lf 516155) (lf 516155)) (node (lf 1925349) (lf 1044942872669577284) (lf 1925349) (lf 1925349)) (node (lf 3293509) (lf 1062947375842476068) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204359) (lf 3195219) (lf 1062957271447273508) (lf 1204359)) (node (lf 1368103) (lf 1008911876090232856) (lf 1368103) (lf 1368103)) (node (lf 11953940565911115702338) (lf 138551351017536) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7852564549) (lf 990907373118521426) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624254603) (lf 819744752043212816) (lf 1098976173398310960) (lf 13624254603)) (node (lf 3288686605) (lf 119857237147676) (lf 3288686605) (lf 3288686605)) (node (lf 100949364644900102929465358) (lf 16912449648) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722499121) (lf 1062924286098276360) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10403094675) (lf 136350381572208) (lf 8560172056890246201400) (lf 10403094675)) (node (lf 64325255864371) (lf 92366493548584) (lf 64325255864371) (lf 64325255864371)) (node (lf 7852433429) (lf 666607518017028104) (lf 7852433429) (lf 7852433429)) (node (lf 16980549869) (lf 9002812825677532119052) (lf 16980549869) (lf 16980549869))) (node (node (lf 85837127663781805736230924) (lf 8043708236831480463376) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1531963) (lf 1008911876090232884) (lf 1531963) (lf 1531963)) (node (lf 68725987057749) (lf 93464864096298) (lf 68725987057749) (lf 68725987057749)) (node (lf 3309861) (lf 9002893894868871446548) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630814725) (lf 3408225) (lf 1099008059235991588) (lf 4630814725)) (node (lf 8486322021408760414342) (lf 119852807847960) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12027736546106338197510) (lf 9298113881832055013440) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 108203214782563847118569510) (lf 7305541231908302716936) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 86321394720901) (lf 1134996726765027356) (lf 1044938474622779440) (lf 86321394720901)) (node (lf 7315169293) (lf 9298113862040845713436) (lf 7315169293) (lf 7315169293)) (node (lf 62128917192781) (lf 1008923970718318668) (lf 62128917192781) (lf 62128917192781)) (node (lf 66528306159669) (lf 8707745983091911983112) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 83418980840616371656237074) (lf 6420223621556246741008) (lf 8707746011679214305340) (lf 83418980840616371656237074)) (node (lf 64324987297813) (lf 1116985074618597416) (lf 64324987297813) (lf 64324987297813)) (node (lf 990909030104334484) (lf 666609717040283660) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 14093861976347205419070) (lf 8707745985290935238668) (lf 14093861976347205419070) (lf 14093861976347205419070))) (node (node (lf 6936696433977169445004) (lf 1008892084880637976) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 35738222026781) (lf 7516815412) (lf 35738222026781) (lf 35738222026781)) (node (lf 121510733455517) (lf 127550328922160) (lf 121510733455517) (lf 121510733455517)) (node (lf 3162419) (lf 936839987327189028) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13355835527) (lf 3342697) (lf 8707908129171172032550) (lf 13355835527)) (node (lf 31338833158153) (lf 1117010363385823256) (lf 31338833158153) (lf 31338833158153)) (node (lf 99740291233316286277107722) (lf 14362001484) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 128108541542568) (lf 74770012209160) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 13892706439) (lf 138549404860468) (lf 1062960569982206000) (lf 13892706439)) (node (lf 4362477615) (lf 1008898681950601256) (lf 4362477615) (lf 4362477615)) (node (lf 102157552558725185994768402) (lf 954876378217087054) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9298276040563618513108) (lf 9002677717688710758412) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14429642899) (lf 9150368766067990708240) (lf 7674755369545411149892) (lf 14429642899)) (node (lf 1515577) (lf 864786793483468846) (lf 1515577) (lf 1515577)) (node (lf 8120967255) (lf 765693306889125908) (lf 8120967255) (lf 8120967255)) (node (lf 3350935) (lf 936830091722522644) (lf 3350935) (lf 3350935))) (node (node (lf 1319067) (lf 837765192095219736) (lf 1319067) (lf 1319067)) (node (lf 8389107741) (lf 7600923349557583544374) (lf 8389107741) (lf 8389107741)) (node (lf 6510321745) (lf 891816086688284732) (lf 6510321745) (lf 6510321745)) (node (lf 3350935) (lf 114354578391076) (lf 3350935) (lf 3350935)))) (node (node (node (lf 92918464454789) (lf 3375481) (lf 9002839863767970807850) (lf 92918464454789)) (node (lf 1044936279962468488) (lf 85767007666204) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 59929625469003) (lf 14227996756) (lf 59929625469003) (lf 59929625469003)) (node (lf 8389533805) (lf 765686706665242632) (lf 8389533805) (lf 8389533805))) (node (node (lf 114908697043081) (lf 14227767331) (lf 6936804531906789441586) (lf 114908697043081)) (node (lf 62125695639569) (lf 8265006128515753967656) (lf 62125695639569) (lf 62125695639569)) (node (lf 1744981) (lf 1135023662652325972) (lf 1744981) (lf 1744981)) (node (lf 16712114361) (lf 6936741460621285212172) (lf 16712114361) (lf 16712114361))) (node (node (lf 12550643867) (lf 9150449830861283524624) (lf 8707854105766852788298) (lf 12550643867)) (node (lf 66524279119897) (lf 1116988373153480750) (lf 66524279119897) (lf 66524279119897)) (node (lf 121510733373595) (lf 103360468844580) (lf 121510733373595) (lf 121510733373595)) (node (lf 3424531) (lf 1098959680723877908) (lf 3424531) (lf 3424531))) (node (node (lf 6509830161) (lf 136347495333912) (lf 6509830161) (lf 6509830161)) (node (lf 35738222010417) (lf 9298113876334496874550) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925351) (lf 936857580520210502) (lf 1925351) (lf 1925351)) (node (lf 3227975) (lf 936849882931986468) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 155653) (lf 3195211) (lf 891816085010481188) (lf 155653)) (node (lf 12953329809) (lf 954863182198259736) (lf 12953329809) (lf 12953329809)) (node (lf 12953559225) (lf 12483166266) (lf 12953559225) (lf 12953559225)) (node (lf 1990851) (lf 1098987168514957382) (lf 1990851) (lf 1990851))) (node (node (lf 92368641532038) (lf 3187075) (lf 8707709972986590625834) (lf 92368641532038)) (node (lf 102816082649227) (lf 1134992876326256668) (lf 102816082649227) (lf 102816082649227)) (node (lf 44535388872717) (lf 14362214486) (lf 44535388872717) (lf 44535388872717)) (node (lf 138554371817700) (lf 8560054936911655288840) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 936828446616682632) (lf 15033983072) (lf 8707709977384637136946) (lf 936828446616682632)) (node (lf 92487031319405306755432466) (lf 113260972589096) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51132995625029) (lf 1117010363386036310) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389615675) (lf 828739301008605196) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698111115) (lf 123154966773776) (lf 9003074085033454960744) (lf 14698111115)) (node (lf 94298575369917379513745432) (lf 954863182198259764) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 120410617757850) (lf 115455096930340) (lf 120410617757850) (lf 120410617757850)) (node (lf 3277077) (lf 9002812830075578630164) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335443) (lf 3178841) (lf 1062960569982205988) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 13825064984) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125908377182341) (lf 1008911876090331200) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638241477) (lf 1062970465587028060) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624500363) (lf 89619862257680) (lf 936849882931986480) (lf 13624500363)) (node (lf 4093992973) (lf 954848888547278876) (lf 4093992973) (lf 4093992973)) (node (lf 114363102478534) (lf 1008919572671742028) (lf 114363102478534) (lf 114363102478534)) (node (lf 1990771) (lf 7674674271766769500168) (lf 1990771) (lf 1990771))) (node (node (lf 12013756563) (lf 837748699420622864) (lf 8707773031077955321912) (lf 12013756563)) (node (lf 64324987412517) (lf 7896161319033439420456) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510330785989) (lf 801715506838388744) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980353213) (lf 8560117989505461846028) (lf 16980353213) (lf 16980353213))) (node (node (lf 121506572230797) (lf 9150548910053085855760) (lf 121506572230797) (lf 121506572230797)) (node (lf 103916399648923) (lf 13825065012) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725718556749) (lf 945849386612178986) (lf 68725718556749) (lf 68725718556749)) (node (lf 3326247) (lf 8707809040083765051412) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221601413) (lf 3162467) (lf 936839987327270950) (lf 13221601413)) (node (lf 22542605918217) (lf 954876376337989656) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035945575865442498) (lf 8265123235300205346880) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 66527500754985) (lf 9002641686692668473352) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 85771370446980) (lf 92369916395560) (lf 936856480001851440) (lf 85771370446980)) (node (lf 1433647) (lf 1134992876326748188) (lf 1433647) (lf 1433647)) (node (lf 12396644407632502292496) (lf 119854284357708) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 68727329169461) (lf 8560226073697495678984) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 117108525670533) (lf 7600815242275805528080) (lf 8707773033276978577468) (lf 117108525670533)) (node (lf 93696104730989123407855654) (lf 954858784151732270) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1761367) (lf 846753702135431180) (lf 1761367) (lf 1761367)) (node (lf 2040001) (lf 8707800028486463782924) (lf 2040001) (lf 2040001))) (node (node (lf 8117414157133615890572) (lf 864783491727163416) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8389107771) (lf 116555749425204) (lf 8389107771) (lf 8389107771)) (node (lf 139103053717661) (lf 936846585403932722) (lf 139103053717661) (lf 139103053717661)) (node (lf 3408183) (lf 846770192460890148) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1122313) (lf 3441009) (lf 882798990016774186) (lf 1122313)) (node (lf 57727649128457) (lf 1117015860944044056) (lf 57727649128457) (lf 57727649128457)) (node (lf 1053962173398212802) (lf 16912449612) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7315742795) (lf 909801896485879816) (lf 7315742795) (lf 7315742795))) (node (node (lf 26939175837705) (lf 1008908582051905594) (lf 1062963868517138480) (lf 26939175837705)) (node (lf 35737416622097) (lf 819747496258879528) (lf 35737416622097) (lf 35737416622097)) (node (lf 133605092925651) (lf 9298122896727891165262) (lf 133605092925651) (lf 133605092925651)) (node (lf 1135043461982748884) (lf 828739301008506892) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 18143619751945) (lf 79169937899536) (lf 8117513256112264724548) (lf 18143619751945)) (node (lf 35737953558569) (lf 116559910174766) (lf 35737953558569) (lf 35737953558569)) (node (lf 8120868889) (lf 891794096455729172) (lf 8120868889) (lf 8120868889)) (node (lf 3326217) (lf 8707628896098669903892) (lf 3326217) (lf 3326217))) (node (node (lf 1237135) (lf 95665028186136) (lf 1237135) (lf 1237135)) (node (lf 105565801365660) (lf 12214435894) (lf 105565801365660) (lf 105565801365660)) (node (lf 843877) (lf 1062952873400983612) (lf 843877) (lf 843877)) (node (lf 3506497) (lf 134148203610148) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 155659) (lf 3490127) (lf 990895278289027108) (lf 155659)) (node (lf 352291) (lf 1135007169977434136) (lf 352291) (lf 352291)) (node (lf 614467) (lf 113262583201856) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 1044946171204460618) (lf 7315726437) (lf 7315726437))) (node (node (lf 2885787659) (lf 3416479) (lf 846774590507466800) (lf 2885787659)) (node (lf 837765199679471754) (lf 7822284264148849655836) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 59929625468997) (lf 14630649946) (lf 59929625468997) (lf 59929625468997)) (node (lf 16913375460) (lf 828737101985349640) (lf 16913375460) (lf 16913375460))) (node (node (lf 1204243) (lf 123156241842252) (lf 9003074055346641010738) (lf 1204243)) (node (lf 837769598262853778) (lf 123156577386536) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 46734814781461) (lf 1135026961187209306) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727329366109) (lf 909804095509233676) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51129237020685) (lf 954842291477512208) (lf 51129237020685) (lf 51129237020685)) (node (lf 136901614297257) (lf 1135007169977434164) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725987057755) (lf 134148203995172) (lf 68725987057755) (lf 68725987057755)) (node (lf 3391773) (lf 9002839851673342902292) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409359877) (lf 3293529) (lf 1062963868517138468) (lf 1409359877)) (node (lf 100617059377319) (lf 15033171992) (lf 100617059377319) (lf 100617059377319)) (node (lf 1026937276495052932) (lf 7896134310629814681664) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1099008067021611204) (lf 1099008059235991647) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 1946263563) (lf 1597464) (lf 1062950674377408560) (lf 1946263563)) (node (lf 3288637453) (lf 1134992876326453276) (lf 3288637453) (lf 3288637453)) (node (lf 113813011087502) (lf 963886874261880908) (lf 113813011087502) (lf 113813011087502)) (node (lf 8255332403) (lf 9002839845076273135624) (lf 8255332403) (lf 8255332403))) (node (node (lf 1220629) (lf 79172353589264) (lf 9002947957855609290808) (lf 1220629)) (node (lf 64325524332597) (lf 8265105207707556298792) (lf 64325524332597) (lf 64325524332597)) (node (lf 117112149942421) (lf 909801897895477256) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104127525053) (lf 7674692288364302270476) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 121506840682645) (lf 1134986279256981520) (lf 121506840682645) (lf 121506840682645)) (node (lf 103366643826858) (lf 917556) (lf 103366643826858) (lf 103366643826858)) (node (lf 105181121531399715726983244) (lf 107758515421232) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 3391789) (lf 8707908119275567382548) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4764803079) (lf 3506535) (lf 6789203551122010554406) (lf 4764803079)) (node (lf 57727649128487) (lf 113257214492696) (lf 57727649128487) (lf 57727649128487)) (node (lf 8486466157489704943750) (lf 9150593972437638709312) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196222757368004648) (lf 6567707497755597504520) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 9731956875) (lf 11678277678) (lf 1098986069003108400) (lf 9731956875)) (node (lf 96218744414351) (lf 8264925063722461151272) (lf 96218744414351) (lf 96218744414351)) (node (lf 15034097870) (lf 1135030259721961548) (lf 15034097870) (lf 15034097870)) (node (lf 112434676543674628493180980) (lf 9003001974662858768392) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 116558232961156) (lf 756683909751963664) (lf 9002956967253887303740) (lf 116558232961156)) (node (lf 101717107957911) (lf 819750794793762862) (lf 101717107957911) (lf 101717107957911)) (node (lf 118211594469526) (lf 945832893937762316) (lf 118211594469526) (lf 118211594469526)) (node (lf 3187075) (lf 765693303332306964) (lf 3187075) (lf 3187075))) (node (node (lf 778273) (lf 954855485616750616) (lf 778273) (lf 778273)) (node (lf 68723839311925) (lf 1008926169741606964) (lf 68723839311925) (lf 68723839311925)) (node (lf 1135028616763703452) (lf 1098976173398679602) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3277113) (lf 1062942977795899428) (lf 3277113) (lf 3277113)))) (node (node (node (lf 79790579942186610048679940) (lf 3539313) (lf 990885382684278826) (lf 79790579942186610048679940)) (node (lf 128105521160359) (lf 1135043453861691416) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535388921925) (lf 123159127523406) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906726059) (lf 1062924286098178056) (lf 15906726059) (lf 15906726059))) (node (node (lf 82208726765350394861289480) (lf 927847087293972544) (lf 1098993765584617520) (lf 82208726765350394861289480)) (node (lf 3288670225) (lf 9150404808059149271080) (lf 3288670225) (lf 3288670225)) (node (lf 133605092909203) (lf 9150593980134220103758) (lf 133605092909203) (lf 133605092909203)) (node (lf 66528440393833) (lf 1044912086343516172) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3825410057) (lf 7084369458605781860368) (lf 9003002007648207601732) (lf 3825410057)) (node (lf 66524279136297) (lf 136351119769646) (lf 66524279136297) (lf 66524279136297)) (node (lf 12691900407449786155032) (lf 990873288258060308) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 3326221) (lf 882786895388868628) (lf 3326221) (lf 3326221))) (node (node (lf 2214830097) (lf 105557411659800) (lf 2214830097) (lf 2214830097)) (node (lf 138551150198940) (lf 136351656640566) (lf 138551150198940) (lf 138551150198940)) (node (lf 942187) (lf 936856481008582724) (lf 942187) (lf 942187)) (node (lf 3195205) (lf 909824986230177828) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204357) (lf 3293521) (lf 909834881834975268) (lf 1204357)) (node (lf 1466531) (lf 927847081589604376) (lf 1466531) (lf 1466531)) (node (lf 1663171) (lf 123158187999296) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 990906273606893648) (lf 7852630117) (lf 7852630117))) (node (node (lf 9597722763) (lf 3539327) (lf 990889780730806320) (lf 9597722763)) (node (lf 8633913991695749628042) (lf 113260167282716) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1695823) (lf 136354475212896) (lf 1695823) (lf 1695823)) (node (lf 62129856946281) (lf 936823494652854280) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5570453523) (lf 963883580894396494) (lf 7674728341350577111096) (lf 5570453523)) (node (lf 33538930286643) (lf 954855485617045544) (lf 33538930286643) (lf 33538930286643)) (node (lf 6241820693) (lf 9298276029010826690656) (lf 6241820693) (lf 6241820693)) (node (lf 14020088513050675216444) (lf 1044912086343614476) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 85837127663781805736280084) (lf 1116971880478769168) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 136351858475176) (lf 12885426228) (lf 136351858475176) (lf 136351858475176)) (node (lf 51133398229021) (lf 1044926379995160614) (lf 51133398229021) (lf 51133398229021)) (node (lf 3178789) (lf 7748515297854340235284) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630618117) (lf 3277149) (lf 1062970465587003428) (lf 4630618117)) (node (lf 100617059360903) (lf 113254932774936) (lf 100617059360903) (lf 100617059360903)) (node (lf 56630687883271) (lf 8265096213702441074752) (lf 56630687883271) (lf 56630687883271)) (node (lf 7047274567) (lf 6789032397843495747592) (lf 7047274567) (lf 7047274567))) (node (node (lf 5167620109) (lf 89620667072540) (lf 909830483788398640) (lf 5167620109)) (node (lf 7315267597) (lf 8265096193911231774748) (lf 7315267597) (lf 7315267597)) (node (lf 62128917192783) (lf 1117009263874179148) (lf 62128917192783) (lf 62128917192783)) (node (lf 16309182643) (lf 8707709954294892953608) (lf 16309182643) (lf 16309182643))) (node (node (lf 46732801187861) (lf 7822122127965194256400) (lf 9003074058645175894072) (lf 46732801187861)) (node (lf 33538661720085) (lf 9298140890235679752232) (lf 33538661720085) (lf 33538661720085)) (node (lf 134705007206549) (lf 1044909887320743944) (lf 134705007206549) (lf 134705007206549)) (node (lf 1007711) (lf 7453367388276404027404) (lf 1007711) (lf 1007711))) (node (node (lf 121506572181645) (lf 10469212184) (lf 121506572181645) (lf 121506572181645)) (node (lf 1548349) (lf 117653516156980) (lf 1548349) (lf 1548349)) (node (lf 139103322218715) (lf 114355585286192) (lf 139103322218715) (lf 139103322218715)) (node (lf 3440943) (lf 828753594659684388) (lf 3440943) (lf 3440943)))) (node (node (node (lf 11208302727) (lf 3228009) (lf 8707709970787567370278) (lf 11208302727)) (node (lf 31339370061861) (lf 1135023662652096536) (lf 31339370061861) (lf 31339370061861)) (node (lf 99740291233317385855918146) (lf 9298276011418640646208) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 136904835899561) (lf 9002677715489687502856) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11745222795) (lf 10939367476) (lf 936859778536783920) (lf 11745222795)) (node (lf 11745411214) (lf 11274715176) (lf 11745411214) (lf 11745411214)) (node (lf 15034097808) (lf 7896161339924160348238) (lf 15034097808) (lf 15034097808)) (node (lf 139104933028069) (lf 666609713886167052) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3691175955) (lf 6862972500923845558288) (lf 8707908141265799938108) (lf 3691175955)) (node (lf 101167352135830) (lf 864786791067549742) (lf 101167352135830) (lf 101167352135830)) (node (lf 6510272597) (lf 1098955282677751820) (lf 6510272597) (lf 6510272597)) (node (lf 3285391) (lf 846758097832935444) (lf 3285391) (lf 3285391))) (node (node (lf 778263) (lf 1116985074618007576) (lf 778263) (lf 778263)) (node (lf 4094074909) (lf 138546787516468) (lf 4094074909) (lf 4094074909)) (node (lf 778327) (lf 1062950674377728056) (lf 778327) (lf 778327)) (node (lf 3440955) (lf 107756703318052) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9740061028098951421958) (lf 3309941) (lf 6789203553321033809962) (lf 9740061028098951421958)) (node (lf 127555698237606) (lf 783712104586002460) (lf 127555698237606) (lf 127555698237606)) (node (lf 51132458688581) (lf 117661971955796) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584194667) (lf 6789149491433807593480) (lf 7584194667) (lf 7584194667))) (node (node (lf 114908697059469) (lf 1135012670153392192) (lf 1062977062656868400) (lf 114908697059469)) (node (lf 7583703057) (lf 7822284270745919422504) (lf 7583703057) (lf 7583703057)) (node (lf 8929188018558074372242) (lf 1008922872280514644) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121032761) (lf 8560036924712169029644) (lf 8121032761) (lf 8121032761))) (node (node (lf 6107389979) (lf 105562780467216) (lf 8707854103567829532742) (lf 6107389979)) (node (lf 66524816023605) (lf 8265123225404600696878) (lf 66524816023605) (lf 66524816023605)) (node (lf 51133398278219) (lf 93464864047140) (lf 51133398278219) (lf 51133398278219)) (node (lf 3457297) (lf 990873288056373268) (lf 3457297) (lf 3457297))) (node (node (lf 4362346521) (lf 117653515960344) (lf 4362346521) (lf 4362346521)) (node (lf 516151) (lf 8265096208204882935862) (lf 516151) (lf 516151)) (node (lf 1990885) (lf 1062957271447494724) (lf 1990885) (lf 1990885)) (node (lf 3342661) (lf 1098976173398310948) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335431) (lf 3227987) (lf 1098986069003108388) (lf 1335431)) (node (lf 30239724216359) (lf 105560632983576) (lf 30239724216359) (lf 30239724216359)) (node (lf 11953868503918561476612) (lf 927847081589702720) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7852564517) (lf 1044950569250971730) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476787339) (lf 864780748316999696) (lf 846777889042399280) (lf 11476787339)) (node (lf 7315267627) (lf 123155772080156) (lf 7315267627) (lf 7315267627)) (node (lf 114912858300615) (lf 138555109113976) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129454063665) (lf 6936777487219280986120) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013707411) (lf 756683904919994384) (lf 8707746009480191049784) (lf 12013707411)) (node (lf 33538661834789) (lf 1116985074618302504) (lf 33538661834789) (lf 33538661834789)) (node (lf 64327672045637) (lf 74773166325768) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980549853) (lf 6936804511016068513804) (lf 16980549853) (lf 16980549853))) (node (node (lf 86322065875085) (lf 927820695592353808) (lf 86322065875085) (lf 86322065875085)) (node (lf 94905178124558541550665770) (lf 105560632983604) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332555767837) (lf 882798991828877354) (lf 53332555767837) (lf 53332555767837)) (node (lf 3326245) (lf 8707754996888236507156) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9463472261) (lf 3473761) (lf 765703199339659302) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 123151745384472) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027736550504384708614) (lf 8265105220901695832128) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257863) (lf 7453115184498247565320) (lf 15638257863) (lf 15638257863))) (node (node (lf 702640716170477700) (lf 92369915904040) (lf 1062952873400696880) (lf 702640716170477700)) (node (lf 7315365901) (lf 8265105201110486532124) (lf 7315365901) (lf 7315365901)) (node (lf 53331750395921) (lf 117655261069388) (lf 53331750395921) (lf 53331750395921)) (node (lf 68727597867093) (lf 8707754990291166740488) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 83418980840614172431630340) (lf 6715371526736136437776) (lf 9002893916859104002108) (lf 83418980840614172431630340)) (node (lf 93091568025198314593337380) (lf 819750793317351470) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098999269653364884) (lf 76972189581324) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2072825) (lf 7674755338759085572108) (lf 2072825) (lf 2072825))) (node (node (lf 8117288054694580748428) (lf 85769423388696) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 68723839311931) (lf 138546787221556) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103053766813) (lf 129749620351024) (lf 139103053766813) (lf 139103053766813)) (node (lf 3309875) (lf 1044926379994693668) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11208417415) (lf 3244397) (lf 9003074048749571244070) (lf 11208417415)) (node (lf 57728185999397) (lf 1135024762163740696) (lf 57728185999397) (lf 57728185999397)) (node (lf 99740291233317385788735498) (lf 14630469708) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1117020816129425576) (lf 801715503818375176) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 13892968591) (lf 864791194952532022) (lf 1098989367538040880) (lf 13892968591)) (node (lf 3288719377) (lf 92366493351976) (lf 3288719377) (lf 3288719377)) (node (lf 102158438002440724053245970) (lf 9298113889528636407886) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135043461982863588) (lf 747674506507878412) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12282159239) (lf 9297942718657935556624) (lf 8117477227315245695044) (lf 12282159239)) (node (lf 35737953558581) (lf 9150449847353957941294) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510272537) (lf 81370236190740) (lf 6510272537) (lf 6510272537)) (node (lf 3178761) (lf 1044916484390027284) (lf 3178761) (lf 3178761))) (node (node (lf 1319063) (lf 864786790262095896) (lf 1319063) (lf 1319063)) (node (lf 106115557187741) (lf 7822284278442500816950) (lf 106115557187741) (lf 106115557187741)) (node (lf 12986944728738600452128) (lf 936852082962071612) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3375425) (lf 115454224236580) (lf 3375425) (lf 3375425)))) (node (node (node (lf 756683911430455428) (lf 3424633) (lf 7305757423382114566186) (lf 756683911430455428)) (node (lf 127555698237576) (lf 954848888547082268) (lf 127555698237576) (lf 127555698237576)) (node (lf 51132458688525) (lf 136353669906516) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584194637) (lf 6567806576947399835656) (lf 7584194637) (lf 7584194637))) (node (node (lf 114909770817677) (lf 14362632278) (lf 7674674294856513683506) (lf 114909770817677)) (node (lf 62126769446929) (lf 864783494948585512) (lf 62126769446929) (lf 62126769446929)) (node (lf 6241820755) (lf 981902374027870294) (lf 6241820755) (lf 6241820755)) (node (lf 136905641238713) (lf 7674611223571009454092) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14698127515) (lf 9664299024) (lf 8707908152260916215888) (lf 14698127515)) (node (lf 35737953443865) (lf 1135002771931398190) (lf 35737953443865) (lf 35737953443865)) (node (lf 120410684874907) (lf 107758515421220) (lf 120410684874907) (lf 120410684874907)) (node (lf 3490067) (lf 6789203541226405904404) (lf 3490067) (lf 3490067))) (node (node (lf 6510092321) (lf 138546787024920) (lf 6510092321) (lf 6510092321)) (node (lf 11806208975238779568176) (lf 8265105215404137693238) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990887) (lf 945864779774967878) (lf 1990887) (lf 1990887)) (node (lf 3260743) (lf 1044936275599491108) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 548869) (lf 3244363) (lf 909830483788398628) (lf 548869)) (node (lf 15100813457) (lf 1008906378532012056) (lf 15100813457) (lf 15100813457)) (node (lf 106115490054304) (lf 8265105217603160948794) (lf 106115490054304) (lf 106115490054304)) (node (lf 1990819) (lf 936859779543466058) (lf 1990819) (lf 1990819))) (node (node (lf 92368641532036) (lf 3219847) (lf 8707800044979138199594) (lf 92368641532036)) (node (lf 129205167055019) (lf 7822239228152575868956) (lf 129205167055019) (lf 129205167055019)) (node (lf 59929625501773) (lf 136353804124246) (lf 59929625501773) (lf 59929625501773)) (node (lf 15906717924) (lf 8707628889501600137224) (lf 15906717924) (lf 15906717924))) (node (node (lf 936836693155233932) (lf 1335408) (lf 9002857882564526833714) (lf 936836693155233932)) (node (lf 102816619585683) (lf 116559507521576) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327672045651) (lf 1135024762163953750) (lf 64327672045651) (lf 64327672045651)) (node (lf 8255135803) (lf 846753699786522636) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698373275) (lf 9664593936) (lf 14698373275) (lf 14698373275)) (node (lf 94300641405253634983526424) (lf 1008906378532012084) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1810525) (lf 120952655151140) (lf 1810525) (lf 1810525)) (node (lf 3293461) (lf 6936804515414115024916) (lf 3293461) (lf 3293461)))) (node (node (node (lf 7158066364012550996100) (lf 3211609) (lf 1098989367538040868) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 14227767320) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125358554259650) (lf 105560633081920) (lf 125358554259650) (lf 125358554259650)) (node (lf 16443613413) (lf 1098999263142862940) (lf 16443613413) (lf 16443613413))) (node (node (lf 7453250302387237781643) (lf 100066497314840) (lf 945857082320945200) (lf 7453250302387237781643)) (node (lf 7315365931) (lf 963856087936237596) (lf 7315365931) (lf 7315365931)) (node (lf 936862535504150670) (lf 113257214492748) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7852679251) (lf 8117396129536604045320) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161240211) (lf 864770297587499024) (lf 7748569360841078079544) (lf 14161240211)) (node (lf 64324987412501) (lf 8265096200508301541416) (lf 64324987412501) (lf 64324987412501)) (node (lf 134705007206611) (lf 828737104602660872) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104664527069) (lf 8707691942095406694412) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121508719730843) (lf 9298122862643030704144) (lf 121508719730843) (lf 121508719730843)) (node (lf 103916399583387) (lf 14227767348) (lf 103916399583387) (lf 103916399583387)) (node (lf 51132995575837) (lf 1044928579018416170) (lf 51132995575837) (lf 51132995575837)) (node (lf 3424553) (lf 9002956945263654748180) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13221666949) (lf 3260771) (lf 1044926379994775590) (lf 13221666949)) (node (lf 57727112241189) (lf 963883575726948376) (lf 57727112241189) (lf 57727112241189)) (node (lf 963883583311200390) (lf 981890279399964736) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 66528037642281) (lf 666607514057605128) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 85771571798148) (lf 92366493474856) (lf 990899676335603760) (lf 85771571798148)) (node (lf 26941189349415) (lf 7084333443002902364200) (lf 26941189349415) (lf 26941189349415)) (node (lf 12396716465226540220432) (lf 1135026961187029068) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 112434676557187077582389332) (lf 8707800026287440527368) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 85771907383428) (lf 7895963147455695224848) (lf 8560226102284798001212) (lf 85771907383428)) (node (lf 93696104730989123407855638) (lf 1008901980485484590) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5839151175) (lf 882782499154460684) (lf 5839151175) (lf 5839151175)) (node (lf 1843393) (lf 8707854071681992327180) (lf 1843393) (lf 1843393))) (node (node (lf 270363) (lf 11274616856) (lf 270363) (lf 270363)) (node (lf 68723570860061) (lf 1135023662652096564) (lf 68723570860061) (lf 68723570860061)) (node (lf 1135030266232520916) (lf 990889780932476978) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3424567) (lf 891806189405683748) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13745036271623) (lf 3457393) (lf 891806189405732906) (lf 13745036271623)) (node (lf 57728185999369) (lf 1135030259721961496) (lf 57728185999369) (lf 57728185999369)) (node (lf 981897982089117834) (lf 116562057658446) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315742763) (lf 936823494652755976) (lf 7315742763) (lf 7315742763))) (node (node (lf 44531361882121) (lf 102265521045562) (lf 1098992666072973360) (lf 44531361882121)) (node (lf 62126769446959) (lf 7600878305864728363048) (lf 62126769446959) (lf 62126769446959)) (node (lf 118211795902611) (lf 981897975981359182) (lf 118211795902611) (lf 118211795902611)) (node (lf 8121147447) (lf 846753699786424332) (lf 8121147447) (lf 8121147447))) (node (node (lf 31337759285257) (lf 954842291477315600) (lf 8707809066472044118084) (lf 31337759285257)) (node (lf 35737953558553) (lf 117659421818926) (lf 35737953558553) (lf 35737953558553)) (node (lf 8120967193) (lf 909808494965243924) (lf 8120967193) (lf 8120967193)) (node (lf 3391755) (lf 801722100888240148) (lf 3391755) (lf 3391755))) (node (node (lf 87971266216078) (lf 1116988373152940056) (lf 87971266216078) (lf 87971266216078)) (node (lf 138551351550138) (lf 116560447045686) (lf 138551351550138) (lf 138551351550138)) (node (lf 942181) (lf 1098981670956818492) (lf 942181) (lf 942181)) (node (lf 3522881) (lf 828760191729549348) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178833) (lf 1044938474622779428) (lf 77978150488493595035746308)) (node (lf 417827) (lf 102262098051096) (lf 417827) (lf 417827)) (node (lf 680003) (lf 116561118134336) (lf 680003) (lf 680003)) (node (lf 7852597349) (lf 1062960569982378058) (lf 7852597349) (lf 7852597349))) (node (node (lf 5033271307) (lf 3539325) (lf 882803388063301680) (lf 5033271307)) (node (lf 1053944579064422562) (lf 8265006121918684200988) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 51132458639373) (lf 136354072559706) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584211023) (lf 846751500763267080) (lf 7584211023) (lf 7584211023))) (node (node (lf 3422724115) (lf 10939662412) (lf 8707709980683172020280) (lf 3422724115)) (node (lf 1089973376620322978) (lf 11275206696) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327135158293) (lf 9298276025712291807322) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329366077) (lf 936825693676109836) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 51131384569877) (lf 963849490866470928) (lf 51131384569877) (lf 51131384569877)) (node (lf 136902151184553) (lf 12482723892) (lf 136902151184553) (lf 136902151184553)) (node (lf 53332555816989) (lf 882796792805621798) (lf 53332555816989) (lf 53332555816989)) (node (lf 3490077) (lf 7231970434992514236436) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483101701) (lf 3342681) (lf 1098992666072973348) (lf 2483101701)) (node (lf 96218610196615) (lf 917528) (lf 96218610196615) (lf 96218610196615)) (node (lf 1026937276495052932) (lf 8043708263219759530048) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892455) (lf 5460866824533992112136) (lf 1892455) (lf 1892455))) (node (node (lf 1946296333) (lf 113260637044760) (lf 1098979471933243440) (lf 1946296333)) (node (lf 7315267621) (lf 7896134290838605381660) (lf 7315267621) (lf 7315267621)) (node (lf 1712209) (lf 981901273039798348) (lf 1712209) (lf 1712209)) (node (lf 7718199347) (lf 7231970428395444469768) (lf 7718199347) (lf 7718199347))) (node (node (lf 29139004497941) (lf 1116971880478343184) (lf 9002956965054864048184) (lf 29139004497941)) (node (lf 31339638464533) (lf 963862686750916648) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470319253) (lf 936823495659749384) (lf 134704470319253) (lf 134704470319253)) (node (lf 1139544861982818492) (lf 8560136003903971360780) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 103914654638221) (lf 783712100156669976) (lf 103914654638221) (lf 103914654638221)) (node (lf 103366643826842) (lf 16643981364) (lf 103366643826842) (lf 103366643826842)) (node (lf 105180088500219139439820828) (lf 108858027065392) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3457325) (lf 9003074038853966594068) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4765048839) (lf 3539303) (lf 7674674288259443916838) (lf 4765048839)) (node (lf 31338833174537) (lf 1117005965339246616) (lf 31338833174537) (lf 31338833174537)) (node (lf 1663051) (lf 9298167925027583557696) (lf 1663051) (lf 1663051)) (node (lf 13282196226605860044840) (lf 6936642379230459625480) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 9731956871) (lf 100066497314868) (lf 936857579513495600) (lf 9731956871)) (node (lf 96218677297294) (lf 783718701655769128) (lf 96218677297294) (lf 96218677297294)) (node (lf 14027440272) (lf 136347495825484) (lf 14027440272) (lf 14027440272)) (node (lf 112434676557187076642734132) (lf 8707908112678497615880) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 954848892909928580) (lf 9150341744470226436112) (lf 8560280145480326545468) (lf 954848892909928580)) (node (lf 101717107859607) (lf 819750797209681966) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430126230) (lf 990868890211549196) (lf 14430126230) (lf 14430126230)) (node (lf 3195139) (lf 81367081975828) (lf 3195139) (lf 3195139))) (node (node (lf 221207) (lf 963862685005709336) (lf 221207) (lf 221207)) (node (lf 4362575901) (lf 1135026961187029044) (lf 4362575901) (lf 4362575901)) (node (lf 1135030266232471708) (lf 882806688410271800) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3309881) (lf 97859890708516) (lf 3309881) (lf 3309881)))) (node (node (node (lf 9739988966106397196292) (lf 3178869) (lf 1044928579018031146) (lf 9739988966106397196292)) (node (lf 128104447402121) (lf 92369446043676) (lf 128104447402121) (lf 128104447402121)) (node (lf 51132727140427) (lf 13825343566) (lf 51132727140427) (lf 51132727140427)) (node (lf 15772246187) (lf 1098953083654012936) (lf 15772246187) (lf 15772246187))) (node (node (lf 82209907429036952849072140) (lf 1008911880586788928) (lf 1044956066809086000) (lf 82209907429036952849072140)) (node (lf 7583703081) (lf 105564391079976) (lf 7583703081) (lf 7583703081)) (node (lf 133605361344659) (lf 1117005965339525198) (lf 133605361344659) (lf 133605361344659)) (node (lf 8121131113) (lf 1062926485121433612) (lf 8121131113) (lf 8121131113))) (node (node (lf 84626873552489231146975240) (lf 819734304535265296) (lf 8707908145663846449220) (lf 84626873552489231146975240)) (node (lf 66524279136281) (lf 95665028431918) (lf 66524279136281) (lf 66524279136281)) (node (lf 1549304248285167640) (lf 1044916484390510612) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 3375377) (lf 909808493555744788) (lf 3375377) (lf 3375377))) (node (node (lf 4362346525) (lf 426008) (lf 4362346525) (lf 4362346525)) (node (lf 138551351550108) (lf 100063074943030) (lf 138551351550108) (lf 138551351550108)) (node (lf 106994141370981130044981282) (lf 945863680263340100) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227973) (lf 936846584397053988) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335429) (lf 3342673) (lf 990899676335603748) (lf 1335429)) (node (lf 3557105701) (lf 963875879145439256) (lf 3557105701) (lf 3557105701)) (node (lf 1728707) (lf 12885819456) (lf 1728707) (lf 1728707)) (node (lf 7315693637) (lf 1044949469739343952) (lf 7315693637) (lf 7315693637))) (node (node (lf 10403029131) (lf 756694357259911184) (lf 1044932977064558640) (lf 10403029131)) (node (lf 3288686629) (lf 116558702215196) (lf 3288686629) (lf 3288686629)) (node (lf 44535523139655) (lf 138553498501216) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129722695761) (lf 990866690986606600) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 82814444134824463330082835) (lf 1135020366734786638) (lf 7748515317645549535288) (lf 82814444134824463330082835)) (node (lf 31339638579237) (lf 981877083783921704) (lf 31339638579237) (lf 31339638579237)) (node (lf 7852433477) (lf 1135043453861691504) (lf 7852433477) (lf 7852433477)) (node (lf 14020088513050138345532) (lf 1062926485121531916) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 85837127663781805736280076) (lf 7822347307946563190800) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1116998273120780456) (lf 105558217064500) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 68725718605853) (lf 1062940778773078054) (lf 68725718605853) (lf 68725718605853)) (node (lf 3195173) (lf 8117450179329202356244) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483200005) (lf 3293533) (lf 1098999263142838308) (lf 2483200005)) (node (lf 6715398561535624495238) (lf 116553870311448) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12027736550504854511682) (lf 954868681635692608) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7047274535) (lf 6936606350433440595976) (lf 7047274535) (lf 7047274535))) (node (node (lf 81000833945388945089052676) (lf 864780749122306076) (lf 936852081955274800) (lf 81000833945388945089052676)) (node (lf 4093943821) (lf 954848890426392604) (lf 4093943821) (lf 4093943821)) (node (lf 53331750412305) (lf 1135023662652096588) (lf 53331750412305) (lf 53331750412305)) (node (lf 134156727763122) (lf 9002857859474782650376) (lf 134156727763122) (lf 134156727763122))) (node (node (lf 83417800140907063963435012) (lf 7895909104260166680592) (lf 7453367414664683094076) (lf 83417800140907063963435012)) (node (lf 64325524299813) (lf 1008898683024703528) (lf 64325524299813) (lf 64325524299813)) (node (lf 134704470204565) (lf 1062924286098661384) (lf 134704470204565) (lf 134704470204565)) (node (lf 974943) (lf 7674728317161321299980) (lf 974943) (lf 974943))) (node (node (lf 121508719730837) (lf 85767007469592) (lf 121508719730837) (lf 121508719730837)) (node (lf 35738222026805) (lf 119852807847988) (lf 35738222026805) (lf 35738222026805)) (node (lf 123709890977949) (lf 115455096930352) (lf 123709890977949) (lf 123709890977949)) (node (lf 3522863) (lf 846767993437601828) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13355786375) (lf 3260777) (lf 8560172046994641551398) (lf 13355786375)) (node (lf 26940786647049) (lf 1008923970718318616) (lf 26940786647049) (lf 26940786647049)) (node (lf 99739700883462732043010058) (lf 13825065036) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136355080093924) (lf 747672307484622856) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 13892706443) (lf 123156241842228) (lf 990902974870536240) (lf 13892706443)) (node (lf 96218677297294) (lf 954855485616848936) (lf 96218677297294) (lf 96218677297294)) (node (lf 1728595) (lf 8043735292514105196622) (lf 1728595) (lf 1728595)) (node (lf 139104933028053) (lf 8559955859918876213260) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 5838921751) (lf 7084333429808762830864) (lf 9003074060844199149628) (lf 5838921751)) (node (lf 101167352037526) (lf 7600923345159537033262) (lf 101167352037526) (lf 101167352037526)) (node (lf 8120885333) (lf 81370236092436) (lf 8120885333) (lf 8120885333)) (node (lf 3318163) (lf 891794094777729044) (lf 3318163) (lf 3318163))) (node (node (lf 778255) (lf 1134999473395925016) (lf 778255) (lf 778255)) (node (lf 8389107765) (lf 105565330604086) (lf 8389107765) (lf 8389107765)) (node (lf 778319) (lf 1098979471933562936) (lf 778319) (lf 778319)) (node (lf 3506491) (lf 108856349163556) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9740061028098951421956) (lf 3342709) (lf 6936804527508742930474) (lf 9740061028098951421956)) (node (lf 127554691580040) (lf 864776894657495068) (lf 127554691580040) (lf 127554691580040)) (node (lf 59928551710789) (lf 119860995244116) (lf 59928551710789) (lf 59928551710789)) (node (lf 8389501035) (lf 7674593206973476683784) (lf 8389501035) (lf 8389501035))) (node (node (lf 114908697059465) (lf 622627) (lf 1099005860212703280) (lf 114908697059465)) (node (lf 35737416572945) (lf 7896071247040891846696) (lf 35737416572945) (lf 35737416572945)) (node (lf 8929206032956583854226) (lf 9150593983432754987092) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13872496543863466164280) (lf 765688905688498188) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10537361555) (lf 7822284257551779889168) (lf 8117504252211544850506) (lf 10537361555)) (node (lf 31339638497305) (lf 1008901981559586862) (lf 31339638497305) (lf 31339638497305)) (node (lf 121510733439179) (lf 6375735332) (lf 121510733439179) (lf 121510733439179)) (node (lf 3490065) (lf 1044916484390125588) (lf 3490065) (lf 3490065))) (node (node (lf 6509830169) (lf 123151745187864) (lf 6509830169) (lf 6509830169)) (node (lf 516143) (lf 954863184077553718) (lf 516143) (lf 516143)) (node (lf 1876163) (lf 1098986069003329604) (lf 1876163) (lf 1876163)) (node (lf 3162439) (lf 846777889042399268) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204363) (lf 3277139) (lf 1062958370958917668) (lf 1204363)) (node (lf 56627600613383) (lf 1116998268757737496) (lf 56627600613383) (lf 56627600613383)) (node (lf 11953940561512599404548) (lf 954868679756578880) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6778560549) (lf 1062964968028889170) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624270987) (lf 10939924496) (lf 882806686598234160) (lf 13624270987)) (node (lf 4093992997) (lf 10469900316) (lf 4093992997) (lf 4093992997)) (node (lf 114912858300559) (lf 954876376337989708) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577312605488510992432) (lf 8707664918298619166728) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14161191059) (lf 783705503086870544) (lf 9002893914660080746552) (lf 14161191059)) (node (lf 33538661834773) (lf 1134999473396219944) (lf 33538661834773) (lf 33538661834773)) (node (lf 51132995510293) (lf 747672311309844488) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980549821) (lf 7231952416195958210572) (lf 16980549821) (lf 16980549821))) (node (node (lf 103914386186389) (lf 8265096187314162008080) (lf 103914386186389) (lf 103914386186389)) (node (lf 94905178124558541550665754) (lf 1116998268757737524) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057741) (lf 891806191083634730) (lf 68725987057741) (lf 68725987057741)) (node (lf 3162407) (lf 8707773011286746021908) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000343173) (lf 3490145) (lf 828753594659766310) (lf 10000343173)) (node (lf 1384489) (lf 7516815384) (lf 1384489) (lf 1384489)) (node (lf 98531217821735768159698950) (lf 963875880890449984) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638257831) (lf 8117197971152999383048) (lf 15638257831) (lf 15638257831))) (node (node (lf 702640716170477700) (lf 837761900606865448) (lf 1098981670956531760) (lf 702640716170477700)) (node (lf 11068316686594471133196) (lf 9298140883638609985564) (lf 11068316686594471133196) (lf 11068316686594471133196)) (node (lf 62127843418129) (lf 1117010363385823308) (lf 62127843418129) (lf 62127843418129)) (node (lf 68727597867061) (lf 8560199052099731406856) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 83418980840616371454885892) (lf 7084306408210998558736) (lf 8117459208518689669180) (lf 83418980840616371454885892)) (node (lf 93091568025198314593337364) (lf 864786790262145070) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098995421161226388) (lf 765688908842614796) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2072801) (lf 8117477196528920117260) (lf 2072801) (lf 2072801))) (node (node (lf 8117414157133615939732) (lf 1116978477548142616) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4094124085) (lf 963886874261880884) (lf 4094124085) (lf 4094124085)) (node (lf 139103322218709) (lf 129749620613168) (lf 139103322218709) (lf 139103322218709)) (node (lf 3326259) (lf 1062940778772611108) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13355901063) (lf 3285391) (lf 801734195516145706) (lf 13355901063)) (node (lf 57727112224777) (lf 1008926169741606936) (lf 57727112224777) (lf 57727112224777)) (node (lf 129207314800843) (lf 15033172044) (lf 129207314800843) (lf 129207314800843)) (node (lf 136355080093864) (lf 828737101985251336) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 1187857) (lf 100066497790006) (lf 945870276460675120) (lf 1187857)) (node (lf 7583703087) (lf 1134999473396023336) (lf 7583703087) (lf 7583703087)) (node (lf 102158438020455122562727954) (lf 8265105228598277226574) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1135043461982863572) (lf 765688905285795852) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 14429642887) (lf 819734300642934800) (lf 8707773037675025088580) (lf 14429642887)) (node (lf 31339772813353) (lf 9298023799943902789678) (lf 31339772813353) (lf 31339772813353)) (node (lf 8120885273) (lf 801722103908155412) (lf 8120885273) (lf 8120885273)) (node (lf 3211529) (lf 1062930883167944724) (lf 3211529) (lf 3211529))) (node (node (lf 1319055) (lf 11677319192) (lf 1319055) (lf 1319055)) (node (lf 139101174472891) (lf 8265006136212335362102) (lf 139101174472891) (lf 139101174472891)) (node (lf 15101305041) (lf 945859282216828988) (lf 15101305041) (lf 15101305041)) (node (lf 3408193) (lf 120952453464100) (lf 3408193) (lf 3408193)))) (node (node (node (lf 79174032212100) (lf 3449251) (lf 7453331375972059414570) (lf 79174032212100)) (node (lf 1400875) (lf 981870486713958428) (lf 1400875) (lf 1400875)) (node (lf 59928551710733) (lf 138552693194836) (lf 59928551710733) (lf 59928551710733)) (node (lf 8389501005) (lf 6789167505832317108232) (lf 8389501005) (lf 8389501005))) (node (node (lf 114909770817673) (lf 14362894422) (lf 8707691962986127622194) (lf 114909770817673)) (node (lf 91882494649641645491159056) (lf 9150449844055423057960) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 5704933445) (lf 1008923971792142422) (lf 5704933445) (lf 5704933445)) (node (lf 16712016057) (lf 8707628891700623392780) (lf 16712016057) (lf 16712016057))) (node (node (lf 12550627475) (lf 116557896908816) (lf 9003056057440805912656) (lf 12550627475)) (node (lf 66524816023593) (lf 864791188308672564) (lf 66524816023593) (lf 66524816023593)) (node (lf 120960977617098) (lf 108858027065380) (lf 120960977617098) (lf 120960977617098)) (node (lf 3522835) (lf 6936777493816350752788) (lf 3522835) (lf 3522835))) (node (node (lf 10805813393) (lf 864791188308672536) (lf 10805813393) (lf 10805813393)) (node (lf 11806208975238779568160) (lf 1116992771199991862) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892515) (lf 990900776048754758) (lf 1892515) (lf 1892515)) (node (lf 3293511) (lf 1062950674377408548) (lf 3293511) (lf 3293511)))))))
set_option maxRecDepth 524288 in
private def p34108 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18a421752a780c2190422652a581b203540134421881210824c5c4bb131542e67ba90b903163c4a946c2ed05de25e28b2c5010a36145c7ca4ae3a2ca4a344e3836715c54a361be928ca2cb28445eb836b15dd13d620b84f495c3034416a4a578a1e45924ffc1f1108606543c8c7e90f2110b6020842c938715942b0855714ad21f643f887c86db0db44ff89c506d2270a4ffc38106de2b821b6c38306da0dfc4ff52a38c7e1962950c055007e01f294fcf9b0a0645a28b6cfab22da14348c05299881200e409e9273084113d635a84f495ff2bfc94c514d9f264534286913ca53b43347bd850d21d913d609484f4a5371054337860897c3015403e47a98fb61ea257fcaff06fa0d9c5764aff95fe0dac5f05299941627541b28a1ea52f047c27b529580aa08ea181c20f06054a4e15982bd1dc14a4620b811f09e94a3e20b84f4a51b28041b28a10a51718d4026864d00e64a2642c876390721d8a943c5ef04521d6c425528582f60702941c66f014a0a4a940c5c309a949fe1008406854f0a9c77f8efb053a3cc277fd18b05323bfa153cef71e0e0a9c78b527d8c2219322b7c5470add1076204841ca4f725f40578a92973f157c2ae8c9497172e2c5cf8f3908ee3d1a5cfcb8b173e11d479d51c18c2210825cfc47b17173d0479f848d1e692dfe244848508e645724fdcf6902d23a324f5d1c113d627ec5bf8381171527ee1b3836f173d27ae8e089fb13d60da44f64cc5998a33442c68cc8a2d711f423c916aa4f300d493bc61708451fce41c87f28f0f20e43c352758c4e1ca436e52738fea1e263ed8788a4e312342478e42a39319048e4526f899649b606984a8a4d71a441fb82e901920b22934c7030cf2164c38b86a124cf222c4468862a4cb034408352638d22498633d86a0a4bf174426085dca4bb10242418617083d496e3dd8780a4b3081c920525782d2146c09e47bb910a1eea085c67b0cfa3332082c10b03be041292ac1691ed945c60698102a03b407430e861922e1407680d86152039494e30486d10d05494609484f8868f0fd41a3524f8ebe1fb2916c3f124594936018841ea4970d2c8e452498136119a923c17d02f2119a922c68d004e05dc0f3498b898212d44c547b191261ec23c6c88d0f19490e102924181a20422063cfdb208a091474a40c38186004c0634239842208e291fc09b08d1472610891c8a2f3439423b90d4a2c745e48b1923f22b545e68bc847908ee3d128bcd17909223cf291fc47f08ee3cda91ec0dd095148ee04d846aa47313a42c052378c4248d63358686a46717440fe922d0bba48c63f2883f908220fa917c205021148b60fe8402a457010c8f080268857011c21552298d6a04a4188522781a2071610281008387070c0ed81c4a44b0c9c291810f027d488e1be836b17b148863098218a43f18e4027843ca43b01c490dc7970ebf221c3af52198086051a90bc11d242917360c485cca42b010c0d98146a42706e406252118e9a1faa907c72d0d11483638685210d99482e05e819d0352079a42ec87910b948260d7920781f202f2902c33724071c3c366520182c20d52401c803110a1faa8ffc019002601fa011c023002610aa8fec019002647ee07d807ea3f3186c01c8523084547de2878111027d47d60b0854ea3e7103c353811109bd47c609f91ef8f321e1642f8784a3db0114215415183be0b520a5c151002a052a8f5d1eb055e0ab472151eb9c620ad47364087813202f2042c08700220212003c471000d1d5e20a8756a3d318fc136834f00ba08ea8f3d1e1028d1d5e33780a508d11d46307875f0ec61d443ab887110b21b2c2f5864ca3c3046c08c81e6a3af1eec442886e8f3f47843cf51b1882218a421547a5842a46c2003c0070006475a3adc75b0f4947963d187ff90721ffa3fbc88510051d363a687f6a3c71fdc8f0c88510a1474e20891d2a3bf1fe4402481f88f6431a3aac755103d4776003800123b718d421d48538ea2214a8ecc64d0bd61b1a3fcc7510ff1475e33284588f43221c3d051d38c56474a8eac4110c4a10aa8e9c53708594746208842a90171d5c40551cf910a1e7a41ec6370c991dd641e88690ee91a360ad815f004d1a2634685f30d1147360ae8159004d472e0be8580a393018411d51c78fa2224c444440187e210028e2c11d0621470e03c807b004d1b9605780ec8dbf1b942fa86dea38346fc8e0837b06c627fa8e0d1bf17c20d8450f51bf86ea0d741b98a0aa37b46ec77b82bb20e146ee15782ad052e3bfa8dccee11fc60aa47e051b7a0763f9415a8ef0a36b0aec1578f1894b7158c2b0855514b530061df8c00a3671a7434d9132a36304743598310a35f07740f081c0a35b2904665855d197d46ae0bc817d08d546a62489136a34b077c0f181c0a3430d2c1c95101842217f4184823c862b0c548d091a520260c5c8834315a2020cb418a83291fe9468e8d1832d06523f928d3c17b075d469618d83311fd146868d09101a2020c8419b8fe6a203400418e9100a3473f4419b90aea3433fdc87d83252221467e8cf869b0d2e42ea8cfd0bd0d3a45528cdd19b232e467662f84c112f9466e6309199992612f44c35197897612cc636519580b201740f35193830e16028c8c045085d463e021814ea31b102428c841ca3170af415982a71ded462615382b305723f028c3c1fd07fd) (ReplayFast.packedGroup 6 0x223a330c8452621197e32f85f10cc103be3ba80eea6c300f405e535f89c6153a9aec04b04514d6e17486a0a6b30c4c35a8580a6af00fc03f535582ee050c0de5353823a0c329a8c1610aa14d3e16a822f046a0e52935c0dd05a9223e140926b111e0e829a6d23d25064ce29a5c1850b054d2600d8146a68f160c0f184a8a68b0e2499f488f8fa61eca0b8c1710e0a223c0cb53438086021a3c8c7910e294d0611682d0a67f08b416a81e506ad4bee0c392fb23254cf627191f4a67708741af903ea673037416953378c9a4cd642987ec84f7086c321827aa66701142085331807e476c013532f83c60422996c04108514cae33784a8a53f07f494f5329823a05328bcd17921894c9e2f986010dc14c96148828d0cde4b2a991c401032e4c863c787e4a63f4bb4210531da1ca0ae47ed531b846a0c1c013531982ee05e48e153178176491298ac17702f2009a989c17f03cd4c4643086a0a61f05ec1d8530d82ee050c0df530b8502418a984c47921954c1e34982c8a60b080494253038c9a214c3cb530180ae01fa97fc5a308794bf60b8870507414bee91483aea5f319b414752f7855a3bf297ac40125e71c5c978c8490fbd4b1e0fc82f101664b1a977c04508514bb63ce87f4a5d747341ab47798ef203ba974c5850b06138c2e752e79dd63bf414b8f0ea5cb17d418842e585ca032496352e3808602fa963c401258e03ba970c0cf02114b7e34882e725bb4b2496dc86d0d41223e38b87918f22223a96cc055047140f6151903ca5af167c33f920ba41610f296ac63f04714b4e3148426a5a305f42c1449b8d1e126a967c64108954b363948542a4a71c149318691050221843d887d124a60b22965c1870b0506560988194a59307bc20052c78eee1f92962c4e325814ace06882d2a53f1004918d23108794a7642586a2a52705c40cb528da18e12147895279807a49de04d80c4a4af120c784486d8fce21b2929c1d1074149368ed8080a46710f441f886aa44b459494e52218c4a109a906c7550fe1482e38b883b909220ea904c2531fc14816856906105523c128edc05100a6079a8ecc0ef0d421de63bc886ca383006403e518d8c364aca8c3cfd50c363f928b5c1290d6a0c4a77fc8490e312bfe0548104912b010c90548938c4e494a448c60f23b122368b2929e91170ac477f4887805a495a442c615241921fe30e92048dcb0fc491941ed83da1b9243cc2eb251921ce23f916a90d3124493c48678062470242fc2b925250db61b68afe909f102493b484d88124932420c40b23b520e610492208bbb00f49044403807248921fbc3f108050b261fb82c885070834141445d881a117221ec5d10bb910de205843687eb102c21e434987ea0d22114c20b0451089e1058226844b082c112422b841608aa165c3f7059511662068458868b0fd41a2439d87e60e7210cc20904310c161078304901b0fc48c343ff87e20ffa1fec3f107f9107e204841e8fd300e48c6441b8812106a211c4090845137620784dc8873102c21c443b881610ea21fc40b087d136620784d889c3103c27044db881e136a24dc5d709351da63f487688fcf1fa43f347d98fd21f623e5c7e90f951ede3f487b68ef31fa43bc41d99082076208bc841022d024e42080928f1f21043c747db908220323bbc8410eed003e3ed800e8f731f6c3dc479d8fb61e723b6c7db0ed91d963ed87648f7f1f6c3df4837907220da416c8391059205641c8814904320e4410484b90d2219a3d7c8690f5d1dae43f876a8eb322343ac4849911a222a3e9c88d0fa51eb644687ac908b224c42247d191261f423e1c8930f85211e42f8872906b217c41a482b90be20aa3e6c85f0f9920ce43c8832902721e4409480790f2201a413c887104d204644388108eff22143bf474b910a1d2a40cc88510311cee44a873a908b224439d463b909e18ea3c9c84d0c7517be42385ee8eff21142f7477d909617ba3bdc8490bdd07663c981d8822f1df408b476b8ef6045a3b4c77f022d024e3b580928ecf1da404947598ece024a007c759001d1d4e3a9800e8e9f1d3c007474b8e96003a954c0470a6610ba1cfc3f3073d0e861f983a088af103422b445b881a116a22ac40d08a9137e20784de88231044954442d882210b294ac211252946462089190a537084c94d5297882e4a5a925c6412495497e0fd925ea58708149325247882a491a924c4152491494635a9250a477105491d51f9881247e291fc415247d487e205921e8857104421551ed882247b2960c5bd23950a36109828c8523084c148428f84260a3a214c411085110be208842e884f10442134467882a119a232c41508c9471610a91c489e3105c278423b842208ea11ec21104790a4e1098292861b08541864311842a0c4227cc41709f113ce20b84f2846f084411b444b8826112a187c215061d0c4e10a8312852b084c14a444d88261132224c413089111162098444888f104c2234469882a11a2235c41508d513de20b84f6a35710548d552a788264a9a941c213250548a610a9228a57f01148ea51e9842247a28e9c04723a54af631186dc80b3042402c82388f1721fc3c552bb823e053a95cc03908414ade9398420a56b17f436e47a790fe1e9a3e3c87f0f8d475e8eb8302a55f4abc36552b38d964ac621092af8fe621d2956c10f25314aae3c38874a553)) (q (ReplayFast.packedGroup 6 0xd043ad8e4520ba0d2c7ff8ff705520e8c7e1505d9f7e0aa47db83a31f613c6e35393fe8f430cec5d347838f421e0a774c25f04321e6c443c787110d1e8620786a70f422e9a771c34b0475391631b935c8f430cec19c833306220c4c7778ee71dca0d041a583a31dba3b7c105863704a6012c33392868f071e0c193833b1dc51e0e3c1826504be3b823c1c6a7022205a409e87810f061e1440c875f0f32137441c854508965114774408d8bea182c0148015011a3bc4722825f0f4250b478d4f018c6a19323d0c1111de2097c7a587a1283a0862420c4cb08911e8619a83131e660e8c1518f00811b04442fa8029002a103c420903b1da2082412f9413226a52848868ba7066a0c44189915706820d2c1d1905d211218dc025808d04521e843a754a184be00a4a1648419082409e15d8e6e9083004c15d8840a04311fc62c4841a93e04442f98c59205e11fc813846b08d2525c2b984952042151c0268841284e136aa4fc48b18b1527623f8458a9370d2c1884ed78cf231ea720ce411dad3eb64118f5d8f1204f276bcfad1eba0aec76b4e41944e05a47678e6b05763902a4cc491083d525e2f985f1093a112400c8468a92b007c0625493a41a108aa48c577252d523e01d93a4a91b1874354821906061eec3ca532383de4c8aa45c03d0189522608a86af09bd521e39386270dc552161748226a7d7189c9f548838fce220aa41c48d109d520624e809b0aee119aa3fc75b0fe951f62f58302a8f700640605479807a503aa3bc01528eb007c05f5473802a007c06054718e5a1a2aa37c6210cad480e28786a7240551b6365946b8abe137298fd31f107151a62ba845aa3bf01348ef54678d2e192aa31c63528c5519603892890c95518e34e864aa3bf125c21d51dd82d604f21d0c2db0741001e24b800723be4772a30c2dd05e22d6aa2fc6350c95267624b899ca8bb477c22c5433a8660862a2dc1b3018951665eb836f1831515e1988218a8ab18843435453806210849278070a8a3186c1989437807650daa27c76500e551362fd8682a897189c36d86010d055126335923ea88f189c39386daa7834f0456852ad8a464ab2a1cc03b28720862a22c04d00e54f669ec8b94a88700dc0b3825b275d5106341943f8c021b72a1ec6b1023e14bc947543b8022006c0a654398f2e214c9ef5437a63e0862a1ac30f061a17f400d823ca8671e6c3f9841e852b19bc0528294a833506426e5383805e0c9441c51ada35a32ec9c18a38a607184c12e832f260550c63348458a85f2904a14d42917e150b60b493e4a35b15148d6855b0abe28f2a15c5fb08d150a61b3836f1851506e30783272835509e3aa87fca84b184c981d3031071508e30e8325043150864918369124d507e0b48072a7cb043c19193e4a83b1e6c3c381690279506e35493fea83320843cd54178eba02cc03854158c82018411e5413806e0cbc0b393e4a8231894215540f80fe503600c80bea81705b403954098c4a4aa2a03c49d0ead501631a8436a80715dc91d540180ae112a9ffc6ef0a361b2a9fec62b0a6246429fdc66b0d054fe631293caa7ef04f495586caa7eb14d49f9c1b502954fc600f814ca7df188c37053ed836a463a9f5c6b10e4e1b8a9f4c6ef175d4f9e04c828ca7cb04f48f78838a7c718d402683f4a7c300dc09e91ef04314f7e31a927ca7bb18f422553db8d5e045426e53d996820b9c5d653d7807e4f5629793d3823e05329e8cb8113de0d9c5ca53cf8d964f364238798a79701048e853c98c5610b29e3c6a90d954f16312842ca7871ac494b53c1a7820d941b589eca78327041b38ad2a77f015411b535b8d224d6a9dec3cd07fd4eee3e187dc878f29e45d883c7171d4ee6109821105a11c5e3828716a76f3e24896833b1ff54ed631591eca767077c25453b18cda1a0a9d7c0732437486c10c53ada49e1072374c0cd019e009a0abc6e902ae0d2297ec3db05024bf29d5d0111d6a095c85e53a9a1ea3b3c12b9038a74f096c7f053a58c3e108241dc83b0e3105c61e38170a7474e8c131825520714e8e7f1825d21e94e869d093a31ffa095c85553a384ca097c7e853a19d1a3aa412c8e5ea73f159c2ae8d08a73b1a342a8539b80220312915c099042648aa9ccc09901894e5e373836f0ded4e5675581691f154e4e25a8a9ea7230dbc0a986e706914e3e9c782bb056a3f829c7cf15055e3bb29c6d38d1e0a0abc772538d85760ad47e8538b9e4e0ab47ff4f49a07243d41568f488217042c689867f199146169c591330de646129c5c6ef0dea44d29c4c0b51e2d2e7e5168b9f19054dd69ba8a30a70f19ec38c53858e06482a8bdd17b190e159c514517b8ab61574518515d971621cc8ae849122f54e0e2b391aca703049c09181e6957f167c2d0858b157d4dfe0208082a6f34de433e8a6aa6fb138c2a5537b895a13329bcc67f0cf628fa9bbc56318f94dd62b08a269577167c2d0859915754dce008801901894dc6136865ca6db07d49b6536f840617042f1536d879a0dcc1ff536b82f6079a995d32b052133be6778d10a6d3037425553679fa63c1c15090628e0f06ac8f043a185020ee4383817508020e843e987dea6cb02649b15337a66e107a9b1c66d05214c46148809d0132041a987c3e1261d223e4478d11232e332a447c88f19df333c2588cee911f12ec63147758e0e) (ReplayFast.packedGroup 6 0x137475b85471cc618f4735839b8c1e4ffa182c08d28e1088602080471c8e023401487871c7a47dc730818d28e239a2107c2bb060a00a410788871c8613ec11082b7067602b4353808d0082004c1cd861d10ea1b34384868b1d123ba475a439b8d4e13ec3c38821050647dc09e84dd016a1574631874318bd0c16014820f110e187472184fb04420adc19d80ad0d4e023402080470026004426b82bb054215b429e86cb086a21bc43a87bb10321e1c18284df09ba47dc09e839b0ae615142a38189016a1574149846b1d0649ec62f926f088d15b630e84fb056e0cec35384d70a7a0a0c3de88750d9a1c2421a868b060a3a241cd8292886b3a7474f8edb1cf90a0e3c3882128d604f2111c04f044d08860208047055a392a107c0ad0082011c00981150222083c726421f8c7e3b8a107c2b70542393c7748e48815b010402380ad0222083a056c041008e02b4107ce470576394c150866d1c9102b672188870cee17ec35384fb011a0104014840f015a083c193821f1cca023c75b913510461d5440c8e690f121efc007886f1c7a04f41818e6102d6506c72f8e6b04421854736872d204d08862fd86630bde1b2c11186eb26e2395a10fc2bb00820a841568e9b008219b473d40ad808223ec11082b7043e02b475a82a10cda3a0210fc2210c3a0cec02088fb1d4219dc2fd86630d4e13ec0468029081e208c43b877d09ba1b2c375821f0c6a10d41418219054208fc32e8ecf0cda3a12141c5fb0f2a1d2c0478ec128de3afa10fc0110bf6151422580411d7a19b41508e82815b00a4110861d09f60cec02088fb1d42198c353840f0f121e748fb813d0432063415082ad015a003c10f85ef108e1d54a36421f847e17ec04680410022087c0b582830f5219b42b68eca8f5339f47718e708adb3b6c74d42839d4e39fc76d8eaa8443010447d8ea10cee17ec33186a709f6023401480150022103c7368e651cba19b40478e591d6e208c40d881d10421e243d4800f104e201c71e8e611d8639a472a856d0ef6088472f833323b90886300866306260c441cd834b0506088472b456d8e5a17ec27d860f1cd63b342b9856d02d6397c360c6ff0cad15b609e81390d8206242b685d90b953b362fd866308ba12547c18e67204e133472f85b302d628aa761c08f08fa51a275bc4fb0082004472a84dc9d4308241068e6d0cda396247dc2a90052185447d86010082005415d8e591cba1e8473047d38fa60e7a33bc677008219ac3378e8985760a847434677808219bc33586769cab15142a38e549cdf39bc19283271c8d39be726833b1cb919de33b8e6c9cab112c7314887808239bc44382bb1da1221e0208ecd1d8639bc72184fb002619ac2358573110e2064a448ea1056e3a22443ce430026010473780471caa044404680291d6e1e0427d813f031a221a766c041008e39547378e4309f6023401490211da2417489a8887910e3b3289ac08f0222063423e8575027e1e043fb881908b644362f684dea0bb010473780471caa004c75bc323066a3a84744ce891d6d409e34185fb0dfe51ba810c041204d3a2615d82a11da23a247f6c66d1dd13fae31e84489f8f0e8c9414f9d888e398a7c1c495092e3d662248e629eaf0e6c1d18e5d064e0c1278dc3a306960c32774c3a305253b6e39693b09c8702342134e418dde15a271ec339031647da657c575195d38ee3368686910f0a84443866d1d1138be3358468910f0adc345872d1d6d114e14884518bf608e2212c66f08d502360228041008e18ac31484250c4a023428184508117022c3a5445188a61142322c5c702fa173a229c4530a023eba229c2bb0a023d82228c5011db50236014801500260044720808d08a2114c76c8ed3055e3b52229c5f50be6182c2f8840f0c8a3ebc7af86a70412097c4438f9d009a3164a0b86350e9a1dfc8448453092a11a47cf48878896151471788871f0538be12f86a7022a50649c14887856e0a847c88f650f430e8c18946458be6527c15d8f611eb619147ab949720423d62322c6a718b211fc7ac846b08d215cc24a90890ffa1d542a384d88b9b023c332949c88a3394c72382bb1c5d02362fa85f30c1617c4014801500260044088808d0d4e11442e68e6d1c6223ec7308645103221bc78d8785864e39741898783874619de1548e588c8b137c2b9846b204239922e6c6a70222103c104833b0f06390c32284dd09be15142b9844b08d638ec71e86350cca15d42f78e3f108e1e1436691f70e121732322c33b0412208c3aa88190f3a21bc41c86cd0d96191433b85ee8f070cec3c188230f1247dc05a8c588f070aec353811109ba151422585471d79114608885f50c1617c43c184510f420cec77447a18d4e044430587a11fd60c9c4438fc69fd7527c2f98fef20ba206c3fc8c5908fe3fb4234849d092a3fac844c635009a10ea82ec4df0ae611ac8108fec9f8f21d478d47a18d4e3fcc19387a110ea4ffa3d0c111110d19ce31a91de88a317c43d08451047e099c12986731ffe3b8c7df46738bea182c47d92e50626094c133867291f70ce4901818b10ea1e1c8fb4673a0ba0d2c9d044518be2182c3d086a7022217d42f9840f174e0ce4199831106264224400882310b6137426f85450ae6112c2358fc70c6a013421d864b11f63164228877d0ce640927e3d005203e0e8c1548fc6a113))) (q (q (ReplayFast.packedGroup 6 0x159c4f7550783fe13340845505840e1332a81c0130032020aa80c05500a60d62a06c011281953fe1d1946aa9fb068c05e50178086405a3ffc7a30ffe487aa7dc34f047553dea7d869b29ed53ee81c869d205953e604b81a3018953de34c902aa9eb0134a2954f38abe487a9ddd39127760ffa1fac74d07e953c60db814aa9df18dc325547583ca0402811d28900e1405e0d99475028d4056811901708f64052811c477091a408aa74c03129d153b602b8feaa9d70bc41768afca9d301c4a73d24f109953961fd832d1729538e06882cea9c35384a71837506e629a2a71cbaf070227e2a70cc51173a0dec50e54dfa0261bc47fb54dd87ae306a795cf2b08ee3ca2a6dc0d129b307fc08454d788f23cc2a6ac0990181534e0ed81e3020153460908310a50f00c40258f57250e01c2a67c0fb299b00f406054cb83fe06eaa64c8530dde1942a63c0570891083e107841ea98b531415982b11ddd531677382b52021530e0ff81008ea7012c3f587f50fda473c3b288530ea5523600c8290a66f184499b534f81b24d3a98dc21526354b3e30892cea8cf1834a335443806a5262901c339240550e6192948ca70b16349c253e5806e4f929c7c6112871494e19794429e934e3c7a44a5b878a494a172c1f905c9270e28b94b083f7270c52d40ef83f603baa34c58f28d14dc63099370a21b00dc8864e6f806a39ba8ebc611257138f619391d6806700cc71e4e4d806a39329bbc56726ed498e16f9262a90b187ca6153eb8a4e4faa0aec15d290939161298e44844318ac11052ff83e24bfa434c40910d1219e2048866a78714bc9e154c38076107aa60c1db03c6041aa5fc2ab052e4202a5ec215042652ee1f383ef02f60ecaa5cc611109952de02292769d0b143c74254b5a74209541318e6aa967146421054b18c361082a57c57708d552b616a828c829f47840a754a78b76529aa55c6e7068d52a604c809505a5529e27191caa94b007c00a80fd036202faa51c2030bc552860f081dd0379527e1388084a93b016c0f3548584660d5aa38c4bd098231829d3c26104ce4e9aa36c1ff019e079a8a1c10f23e144268a18323067644228a1cfa1064a3e0289cc0d303cd44de3758b9e9a03340424684772285340689c847b226d2ae64df81331571296e52d8a6514b61564680433f86020cfa92fc66f014a16f423540ef85d2032426080ef24bd51ae04c8292a8d305cc0f881969d0b00dc19d8e84a89b151c9ed534383664d0aa16c10f06464a62a0ec05500fd03c617d80f0a8331acca4d54178d661b728f8c03723e20862886c32f0431336e66d8cf5096e2682761c575221a3b0aa09c00108414ffe3158531085d475e08786a923ae506a9e6c7ff0f354ef63159190a75f097c309832f2826002ca21539383664b8a8eec1110a0647729c1c50f0d954dc612f8218a63f4f3410c5307978615745df52e5806e04f2967c03b263d4aae12f9382a53b09ac94a5287a39e1d7293dc099052149460d9918ea3ef1d944004caf8a0a11d465749f580964eba3c0c9f50f0227da4fac55b0ace27d28efc34b061d44d631491eca0bb125c63750218a0233ca363c6ef0d8d343e2c58d0e9f3b4cd493e4f83803e053a7aec01f028d3d6608e81468877125c21d4eb79d6e1fb27abc6370096094c1134ee98cda0a4a771c6b30a6a521a768c72b0dc53b3e01f8ecd84d63b0602a80829d7f011c2084ebd8aea522275bc8530c913a863598e9f823a0c4a3d0c6b30f413a7631593ca8877013c31c843a9d1331d42ae8c789d0b1a9c72491f69d07159c6714e818aea1c346634e7f8be2513273ecbb914f6163c5db4e718c524aa2737c4790845399630084f89cc73d743fa4e5d8d660c4a72ac4b1096a28fa526ca3509762932727d2f10e25393624784229c934aac36640cb81964c1a47dd273027123de2b58887904e1fb243bc3f710434a743f1480b813219b434483df05251efe0fe87030b1a0f349de87a9a5e21c523c2c34107291e0e16382268f03157c5e4477d882e49423bdc33b04311d4e325948500e119de33584648bdf015c223456d830e0ec221aced51ede11e47b64433842209d2207c061259d0c169c98a94844314ac216420fa66a192a056c6f504a21932046c20f0082011c72388871c8602b411083331cbe0ce47308e6f011a004c26b853d060a399423585bb0b72103c3c1868b1cd9103e20283e8860b01040238e4704420ccc72f83391cc239bc08886a7011a00a400a8011081e023c1828823103a1d543df880728e239b430a86650b9a10cc105820d1cae39641a58f57061910ce24a800f086617ba182c041008e391c11083391cc20444353808d002a3adc2fe878528e239b2110c041008e391c08886a709f6004c00882211cda0c14410880b09be13742b9854508d639942e68547092a3e72182c041044239b430a80471c8e044435384fb0052004c008840f10ea221436586cd1cd20e6c73583051cca10d426e8eb70a8e18f4731443588fe1994047881d0eaa201c2e6849511ee1d4c3bd84338c5e10cc7ac430582221a9c27d846b0ae616cc26f88230f1204f42b38c5f0cf2324a110c041008e391c08886a709f60234014801304423994235857309be208c3c491f7031a39a42dc86828443088443a8041008e391c08886a709f600a489a8e69060a398471e87811032) (ReplayFast.packedGroup 6 0x7c40fb89b2ab972ec4ae58baaabc715942af8c74abc3289c51485571461577e89c84ccabbb4d445cf547583ba51d2031c01d0032004411991cd00c543ee8888f87064e43ea9cecb9f2b524e72adfc1dd2b7d07ae50d81eb151d45ee2a88b9fa2f62e7a67bca111832159c60a41fb83f64dd467b55c587020dd44f754bf8d6652fa990cc6105ce2d820cdc3cb2b8a4c840cd55db982e305425a84bb183957662d585971985575e30b94e8ab6307bcad8550b812e02540f349419282542aaeac05b08913a1e7438e6caba7034456355d18142079aae7c19d0189573630384f6ab7b26ec09a89f6a65f076c997558b8a76150c35886dca97f569c29f52fda97e402414c8fc88faf0f541ed8ba08e2f0774ade43c38b464bf438b87d7056a1e3c1e151c7ab160b7417889dc8e2f0f6c97e91c70e2d572e2cf858d176d2cf61b78b3c9e9b3d3414e8f5e96af12d45ab55c980a6058aae3c2af055a3b627d7cf61055e3ebaad9c67b0cfa2ef252cc55b14b14e2e14e8fc49ecb4e349c549ab855e0a5c7b248f18b7656ca44ec89d114a0bc4478489d85e60bd444e494f929e26aa73bce7704ae3eeaae2c1ef07960ffaae1c21104e557060c18290ab7f079408455bd83ca041aaddc4e50a9d56e60f08580ab6f084410a8352ab6b45ac8fa54d7a28a535c89d4fa59f4a13fc7cc55b389d2472aad8c5a70d7a19e4ad7c3d30e3256b697883feab57153c2a5815f089156a620b84130a95569e10a84170d6a18220a8c22d02a156961b08baeab4700f404154e384260844a7155a18d621b82a8fc72b0dbd52d6a5a82612741421e843951e92c32cfc16e8960a46307f41e59230ab3f19fc41d559d86e62eba949c5512526152aacdc09d0521566664e8c7f0d862ec2acbccd30d862ef264ad37518f2159464a55958d8a2ebaac9c1ff018956462b38b1ca10f0a5c1579086ab1f16943628718aae302d4ab852d984b2090473c5059ab1e40ac120905880b34b6402c558f84b209347dd558d84ca092c12b8fbc9d0f0a5c743558b923e0b6c493419982620662ac4c5bd25a1561e1d1828ea3770a3c5bed1bb16f94bfe0b0835890771afc2d192ff07b220eaac2d5872b0a2a0aac3c12f02622f12ac2c133156d251e2af894693ff27fc21e495185be0bd44a85583845a09d24d4c2ed1351253e177894ea213159c55a4ef9a21240bc7ad83271fdd2cee02693e323ee01c24d5cb3b05da26aa53aca751dca0a5c77c4a75855a0a6c7e1493992720b7453a495b85be0bd44ad495385be0bd44a955818e821a22abfc2f513092ae60978ab8aafb159463d5377a6ee324aabdc1ff227116fe2df8542aaf31cfc3445577872609d2949c15b09ed3b16762826504b2399a3afc15329551d3e038875f0e9d0f0e0f883c325253b1681582571d8948c62d0880da4622032abac2f3172955ce13b822d072609f2ab8c12f0331486e90d8a2eaadf55bc16f82f313b955be50e82db13c9486e1798a1080db486c036556d8c6a5092ab5c03b084555a60269567a046517aab2cc1706ce2faaab1cbeb182e0da464c55618752079aaafc5671831557609281e69dff3bfc3ef555b845a0e4aaacc639087d555e23b884eaaab061c0bf84f6aaa705841ab555180760862aa7c01b00fd088e31c8222aa9b0c441d75515824a5452a82c1012a0a04120ccc199038e066aaa5c001083d34466888a690aba34124afc95f05ea2e22aa4ca2318160e0463155478c72013c3ff8226aa8b30641798c98aa87305c5f58367145d550617982f512ed54fe14e8fc2aa7b05fc8e1553b83720fbaa90c03d2a7600f4a6a82ce97ff098c1248fbc96f72dec16e89aa92bf2ffc4af892106c6248a4afc36f06f6257a5ffc971175e0d84497494f929e0bd459d49319262247c097895097132ffc5d78b8906de27e25ffcbff06f60d8c5044bff97fe0d845344945929a25144bcc4b51295255e4bc82f305ea0b7c4ab51b3a36644ac34c9128aa1b0e0c50e4afd80ba08ea575c9d315fa0d9c5754eef84c2092472b4b7daa423bba4d6cb7d05ba26b24bac9752a1953f604b94fca9d7026c060495982f2060c1f6493f93a62cec2af8b2e9277256417a82df05de24ea43cd4eb10f20bcc17a893eaa7703540605461a05a0ad47754b6d96da0b7ca874b53a8c20bcc16f8b52aa7319ec6154b5b8cf619f46324ac796b60bcc16f82ef158d2b2616f82ef159154ae9219527aa4e54aaa9bcc851926157451755358aba3212a99c04529f154c664d867f18c1405680a9025203611d481a4b5b96b62bf416d8aceaa5f018411c552d9cae0934735552b961e0bac60b5529a49e01daa7dc05d29f5549e17782f315dd549602280c4aa47159c6494f57809653a2777cfcd05363bba4a0c2ef05ea25024bac2f505e625d23cfc6371eae1e7c3254e59853a3962a90c2b5053a3b7a9ddc1f52775547e816829d1f91547633e94e8987f312c50e855d187d546e0f182d492b3546c4a682d912b1546e16e82ed159d546649682dd13c92d264b582dd1691545e4c382dd16d554561d28312aa2728bc9bbc56719314dd69bb9374a8c3305c16d8b6a92f351844bc82db12b154461c7950f9932324c2b38a2eaa1b261c1788c1696b70bac16c8b5aaa17261c1768b0ea9d753ac43c894ca26f138c29c4b6d96d2277c2b38b6c99ef44dc67b55099756)) (q (ReplayFast.packedGroup 6 0x13c24bbc2730c7e195a178c97705e255024bbc9a112ed300660083c907722e42600cc011731268617989a0aa83550461b54dda9ba2e541e88bb0a9bb0f24a6e5663acc6431c87985231ee90206040805100ae12aab02d0ab2c0a3f423e2c047085107261e687a926d9071e0e481c70f89073e3f087dd0f8e1f440e78346ad03171439755b5ab6a4802b3fd19f216d4b6e96d83fcacfb187c286811127c105060208ec082770504002813aacf718f432d56798c4217ec37f8658aacf013434c860d04ca559ab1dc18d03223daa5abc2e316ad2dde5bb963aacef432478a847921b152ce01694b29d0b187474254438c2e510a901c61524050e860fe83a094b70b7c52d518b96fa462ab2bc61f2cad591e0da9646ac4b19c4b12475f86de1d7a4e1c03113854dc60179370aa5f1904a97567587c2469a141c111050559ce3109026ace3411c1218fe0acb3324c646858f153d5816123903e95970be41738acaabc742b484f84911e09458eb028cce9e77458c79d8483091611c479a4b1d963a5964af18c28acb30dfc1c18a129e4f3c9c895d12b0906122c78f512b9e46124488a4f27a25644742428f26ac0b581466456498de61bd487b55e386fa29028dec0150036020a15ec2bd2bc546e6240846f2185462e8dc9659237a0a8478b515fa07a41227a0d6490a2e14647bd42bda3160af279dcf3b08e612148af4f3b9e7611b47a042bd857a3b9c1518efa857b0aec15e5661961e2c3425d8b02a0b34164b30566f802e0074041516583ea21b2446c88d22ca146427f8fa69c7b43bc87990951c7a3dd25b7c2e116dd59b631493caacd716b4419c8330fdd3cf623a8f3cacd3402c2859012a1030a8484054338c3e00eca1956678c3600e429192b10d9d5996244848f2189598eb318f7b0a3a3db2b31c5210a3e4332b30cfdb21c6091c8224b7385c22dcab2fca95153e12cc549563d840e132c8b8561181a20402436c86d07ed2ddeb1e82e105f22dda919d6111899482691986a09f7b3ef490455df820a534ca3a95deac7758ec57d565da5b60fda597c9d30aba2cba596c5591659596e309804d24392b964e48af106ce2b92b2cd1b9054646f2b28d60f27510af615482bd1f89583e74d825f1fc556365828b0d096a2c3a436c86d0d3d54b696d8400a863583c63052d9812250c28c0c5030a2a46027d1c51b0a2614047d15299a00611e48034fbdab1a4b64a964ea98aba338258ec9c9163a0e045784e7984b639ca735c1110a1a4a6272bc61d21f1099e1338e791cd6395c1288e5e9cf33aa412e82431cf13aa6b288ea884cf5964133824f04b63ef2b2cd6591f6a094c7fe565984be091482856578c2e184481c56558c26186430f916eaca743e42918f78aca3091c73a564f848e5092b26c0312319461e8c3861d0c3e4332943c253250d58b6122962cac971aa436655d78906575ab24d0cd0a363db2b23c0430a524aea904d2091d32591c72d5209ac9248247d9564984be091482354f59d32097472d4f6f9fae53d47ea4caf9ede3dd47b68caf1ee5525600a9494ac8f097c1238e72ac8b1a9c3664e7b9d36396c1518e7aac8731ec63384b518f1590687282a320d558fe310865aac7b312c1718b58ac772cdc1738accac7356fc997810922725752b1bcc830ab228b2b09d61318bd23e647c89030976241ab1acb11161a156c584563398160df45115631896231ba5c5cb8b18c558be5888b0d0ace271ab16c04b243958ae0b49528a43b00bc90e8218aa5321340189528ac5300e4291918c92f71ad44bd56278c320862b12c6172039588e75a9155202244ec01894b925da4dc2a30d461055e3d141569460ac433f6cb0fc2bb1e1d55f6511856518c5462664c957d145d418e8c49062ac3b302c33e8c16a0df3f8483782a321e9586e23884832185419683282a31fa9419e7eb82a320cd46268c49071053e3f8a4ddc2a5231641c20f5c9bb03d5418e83190bd05463f4ab0ccc171816585e25d8c14a593208496455e58f62032a0f5d5e503d5578e798908505424042279d38109e5578600b80210189321eaf095e318fa1564643561583fa07d45165613a32e324a0f7c1f503de26d27cbcfa30a163e5a9bad375192a28b2b08cc3d0abe286ab07c4b518ad58361b48381140557060879438a2bb1a7c4368400a2430eb4ae083ae820707740f281029717159c51149bbabca07d40f789ba8fb34d7c2e544e989d2173a3e5c47922411f163e294aa87e70fcc373836306021cec3e587d9073f52ac0e7c1cf073d21ce5c5915d10e6124c247915eac17159c612560980fe09dab03c04f04511f4e1a5827c832b16a40ca47c58fa61f12b02c567147d580e2db92d0ac031e2442d419b825e066aaffc27d069e09daafcc96d04ed44b689486ef22595566a3b9218a84357e4508497b825213da4b8c04f2ab125b601e807e925f24bca10838106de25b2497c97b125e0d9c4b855fd8a7e150c27185caabf7047c29c55f986f62e52afbc6270d0557d68998f250922446aa9ec1832a7957ce10380d30996041aaf8c5b9143157be1aa826b06b122ae48488ab0ace240aaf6c215024a470a990c161173d34469908c0a94b33444af68a5914c557b62b3855f19fd451e8a48699228d57ae1a58276a41719e490555e98d660c42253c0d3094d13be27786b6abcf13ec2e755e583fa) (q (ReplayFast.packedGroup 6 0x206441a843908aa389c0768dfd1bf237fc0cb80aa845714a494b41ed8112120c30581ed0fd6145c20d41ed9c224d5c05541978a525242055c0890906175c2e880ab1aae47e43f6881109861a6c6bb40ed8ba617446b940ab8112120cb5c969d0d3600eca4287f505721fc441a88470f12473c032860b0e72174c0e981cd03ae174415d80ed0ee61dbc3b887a70f8e1ec43c682a3059219ec05594331aba148cb3385ad0d9a065c2f586a9027e04ec3af800b070608ac13440ab86763572044ce1100ca182c39c85d70ba607340eb8e21007649dc90396b9290a5a743f587f50fee1e243a68de30c42387cb5d80891ae20bd434f886b0eee03b40f680ab05420adc20184571b5237946e58fc71c1d02262fc85f70bae174c01f811f004e022422b8e0f013602946a982a11b515aee2eb85d50092015c21c8e029bc73884a4287eb0e9a1fd43c487f700ca175c2ea8de31ade5aec024805708723802b5dc60b007649dc70e803f290a1fac3fb96bb1c4652143f888351056174c2ea85d10a2e15a42d686bf00fa08fca194de38e72175c2e981cd03ae0bd434f886b0eee03b40f682a101560adc2018da708ae378c6e483a325063832b5dc5f90bee17d42eb85d3007e14a408f9297004e15dc04484571c19481e2409206a4ef142c93b4e219c423622708c5171c21481e242846d240d384606f860b0fde1214240848308da384490392778842483471352078be638b43108d511c463834a018e1c9c5b38946a98e0f2806387a713c5d30baa1a9c26c4e1180763844710c6211b151fbe2eb85d1098a1fbc20d4e1180763622702c03d2476128c04d857b240e079a6fbc1b50372358c9018dd89b331a9c2e985d51b31379e6e1924b1b1d375e04d80269b33140426c4d8d8132009a6aac69b1b59213e2e985d50a161a9c6aa884e9ae71c342d64d55a41a136269ccd9924ee35cc2e985d51a7237dc01c84850902120c2368d551c4e38b4708866b28063884088850d09b61d543f884210c3e363269cd2771ae6375c31293f91a724afc6aa8de72d75375e93b8d731bae34e4b5a8e211c0a47b46f38d549c0b38146cc56bb9c425ad62ea85d102d2140c2b596cb1c5720644124e058be618a4716848b090e11c46aa8e27280638426f3cd99091611cc2448e2d1c22389c3358525295e004c2174dd7a79638ac6cc85d10be618a4716848b090e11c434b8d551c4e384491d932d0b66324a6cccd991bae379c7158e0504c637026f3d6c51bee379c9fc8d38a93f20ac3fe4e05ad8a37dc6f38d39008236646eb92771ae6175c2e891b11c5a1a5c30684c3102e1e748868d8c9bcf175c2e896b51b32375c93b8d7302ce205c3b28dc101d6098403a4dab812a026c2544d999b56366222ac5d70ba6199422a4dcd82d215aa6cccd992d8e38aa6d5cd991c5649dc6b9949f1a72205c3ce8dc11b1a0ab414b93711aaa36ac15782ab064602647168de71fda37326ccd2771ae6527c69c802d0bae1744702823f04da37046cc80eb009613140388765102d3816a4f8d390bae174470287fb10265ad6b5a84c49c0b5b146fb86252da2196c31e8e04a93f5b146fb8041293e4754715549fa93e203c3a696bb102a21643dd96c51bee010493b8d73280a38148d88e2d0d2e1834b6b864b047e020ab6bc5eb0c6e366413591c924960d046e68d8d021e0c8c18154058bae1754a02549f8bae174426280df2d8e527c71556d5905615aab69c25d22195b1693b8d730bae17542e885190fd21fac3f887ed0e9a20ac408856b098a05a406f8d392d7625b46c696c51aa95b462eb85d5086e10e490f862f009a366432d826f1a715b3e0478456ad9b13ec21456cb8ba6175408884daad931fdc41856c78bae1744261869d1b815b161568dc0ad83047c01356b780ae020a93bd6c124ee37dc71696b7008e47443128e2b0d2e3182b61c04d08715b0693b8df72d7b18a421556b7ad7a355493b8df72d6e49dc6fb96bf8a661f12b5ed2771bee122c2448e2d1ce2389ab5bce27090e44d471648559026215293bcd8d2d6e34e493b96b52d7149de242848108da35547138e11008649dab5cc5d70ba25ae2b5dc5d70baa012402b84391c095ade6c685d70ba23704b5b8d55090a03a4b5cd4850fde1312b5bcdc11b1a175c2e896b7290a5a743f6881105ea1312b5bc03f0902120c2368e271c5a38440da866b013648fc05f80d301f2478490c569d8bae1744b4e5277836a49dab5ac0eb1b815ace3578302ad6300ac038480d83fa2032212c0a508495abe2a49138ad4f0184b5353b3a766178ab56c01700420302b55d19504795aa64f7806b12c55a9e3208448ab335664aca8ba70d7e31f27cfcfa91f3211d47cf55958d7a5652b52d0f121ae11fc78956a3996e2ecc35f8cb4ad430354169569f8a4a4b4ab4ed4850fde130aaeacfeb0c7a575403082d48fdf204c3f7569b85423c62b4cc26d25455a5e91d866f07615a563998712ad2713549a6569183ca12aab47c46109595a360ff94cb0e5a06f2b45c02108d55a2606994d880ef152402f844a80eb01dc0008074ace317ec30084f700361122b02d0f30a224332128d6052ce209741288fb2ad0f1a3c96d568592ee197a5b1c68f0d222d8ab41c40f05a955069dc8027254a015416a50518482095482851ef83f254b209bc037043247bc09b49a18d62) (ReplayFast.packedGroup 6 0x146c6b642698b0e122496982690a790d1e335860884d3174c2ea87b2822f1e7422b40ab8126003c05593cb1a6d02ae69c85d50ba2045c71285130dde15a404988251032389c70f800f105e1e74055852d1ae2115c6c540ab885e10b401480471b1634dc0558d70822f024c0078d390baa17449548d710dde146c2b4882510321d9c21340ab84be0cec41c40939a72183c04983470126045c69c8d530156142c713881b104e1f22055c60f015609a470740ab8c1e19d42278e1f0c1e389471685770c0208ac6b8803901551e5e713881b104e1dca08bcd39001e045c23692350c1e02ac01d8d80822f34e430781168ed7175c2e980910cd21172049cd391afa205c694809326e24aac19b833b1b8637646b1811d242a1daa049c79710a635f412f8d390c1e1bbc0498650902f34e46be86ef0c86205c3808dad0d3a326240bc8151ac61bbc3078ecf1b1e18dc123864d10b220b43b985130a0237c46f796470ed52056307851b006e0cec3b98825105e209c3a6879d10e25014b698219283637a46e7823f048e379a407c5fb0d0d20161568dbe8edf1154b6480ec8993175c2e8847108aa130c112c8111009003e1128d39001e205c34b8c611a72182c2f9800f044a1dbc40b84c90d2e121c2388db11b7248ec40785b325dd203e2e88c9289930abc34b80450bae174437788551a3a203c26184c9090e11c406f8d871b02026c91d9403017e16ec6c285b70a0233d2407c80f102a1d3442c94050ca235fc11f96b690ab175c2e880eb04ca132442a8650902f1dbc314860b1b1636fc34e82590dde1f2432887ef9056215a3e4c7730a26140428d8e250f6b387c3d3d6471ae11dce2ea85d11c811dbe314876f1b1634f434b848b18c11dbe314860b0ede354c34b87a70852011c0208d3b1a320cec12f877326e11e9e3148d530ba6175427d87a71032389c6a685251a9e121c3d9cc5b09c631723d3c4fb0baa17444128e408edf18a415682bb1b7d1d9e27d85251c4e387a3a5c5b72945089600786251b1218a471482af1b75003e2f98d390bae174400782250e961dbc6fa848b08e2351c6f594031bde366440d8819102221bc3b38d5509911e4e15c8dd88ee753243cb474b844a003c3a5876fa41e37646be82ab1b591dae6a38769855a36b23acc25d28ad1d2e112800f1a72175c2e88df50e961d644078d5509851d9e06f85f3280637bc6fb80c28eb317cc3fb881908aa37aca018d991bdd1d2e0078d47001e1aee6fa869f857635f2112c00f044a37cc3108df51afa0abc6d64225801e37c469c8d7d0c1617542e886ef0a2615a441588571b5a1a7412c865081271a746d6400f9a72003c04982248ceb120408b463b9032389a2fbc483022d089630582250902361c01d80ab8baa174428b86ef01561082262c1890185115e19d93708127003c69c860b01260d1e24281168127024c0078d390c1634f41a3850b24ee389c01480310072206c3aa87f90fe2501420d846d0bf217dc2f98d1d1aae35fc6c08057036a026c91f8027023238121a3cd39001e024c69e85f30c163614a018d8104d311b408b40038ff61d3440387eb08ae000c20f42258c16045e2ea85d10a2e1bbc20d80ab910e15a2049c00f0c8634e431680930d1202ac236803b0c16175c2e8872d022e037c112869d04b2132440b8811102a1e743f68859107210843618650844b182c01d92771b620894305803b24ee17cca018db6822f182c01d92770bea045c6a48e09018651cc2de85c509ed045e305803b24ee17cc08b82259a9a35142bb8425053e34fa08bd40324764b0406140abad725a7406f869d0d1202ac0618d408157174c2e885bd0e7e330a049c60b007649dc242841f2d721fac07487f7056e01a46d8920f0ba6377c044c57718b901a62eb85d32d9d003e69c85f3011202ac310876f0fd61a7c3fb800f1a6e347424184550076213c6968d3128060aec68c400f8fda20443f587f70be6182c2eb85d1006249dc134848308aa131426180e701d6003c69e8d8528063602007c0df0fd61fdc22a860b006249dc2fa85f3001e01a4a1982a30676024c6a687a71a75024e08b8d67280635aa007c7f1105617542e8800f0a460ceca19806b0ad5003e3f5860b0fe220ac3fa800f01261dca08bc78d013602646d040938f6a17543a685d7087208243fb8455006249dc8e784090e721cdc0e981d503ae17440359433054619d419883250ece0b243a581170ed21f241a382250a2e15a431d86bb0efd003e2ea874d0bae10e410487f708aa182c0189277239e102439c873703a607540eb85d10f8e1dcc0359433054619d419883250ed60d1c28b8569001e1aec3ac80930efe1ecc3c982c904491e9e0cb8d488f1b06d497147738a2e17542e8856a8ee3148c19d813a8edf182c3b78031109a49dc92e92068edf34dc68e803b24b91a7e3f888350d3e34dc69984830a3a03b234fc5170fe220d4305869f090603b43f780eb1b711a7e305803124ee09a671092072d7203ac6df40ab8c1634d40558e23090214743f780eb1b7502ae305803124ee38742fa85d50ba202ac1158d6f0a4610840f6c7f110563732055c5d70ba617442bb8e0d08da21343f587ed0fee204422a8457098a38a404780df1aa2030c2de8688811334e404484830bea182c2eb85d503da012402b851708361fac3f8874d0fee))))) (q (q (q (ReplayFast.packedGroup 6 0x269a42cd5f7001d1396007871d09ca21642ea85d119fe340c67886b10bea180465d86450d0619e4302858490b3003c38e87430dbd18162618e1f23a6140c6b844e5801e1c742c386b10bea17f439a81cd095e216427284a9099218143a187470b6e4fec32b889318b231ec54b8c7f181e10b41e98e290d3a4bd2449c00f0992130cabe842d2311181600784c90e3a181c30286010bfa174436f889318f2324c64b8c7518bd216642c84aa9c2304bc5e149a7934e381654e8bab025e28b26fbc60908be160a6f3c5651471378e35891ca9a731b7c0074ce3820631d633c84c2934f003c6b8848b090634ec9fe8d629347061c1d749999c3e14346fa419b86e6066a0cac3d30329260e31e9400926f12146a9488387ee220c37b490d8206317a40bc5f90c0e1b6a35ec6750d791e464a584bf166d1af66f884831c4906562d48791032919d624084871be913263158426882b13ec6fa851909fe35c494b8e1e868f10543138346898737d427f85111c3e15dc712442d89061a5c6f94103801e189c31581031c1e11b46fa410388e2120c6f5400f895e132408186750126003c39f87431a72175c40b8c66812716cc9af81dd0bc5003e33a81030992003c049842b084e16cc271853c812719d408184c9012616cc89b4093895e003c33a842d02061d0c32b8092885b11042614093801e040c264873f0d7a4fec2578d39012619d43a1842d1c5220b663f8ed718b11af62578d39001e024c264867502061d0c21693b3094a16cc22084270cae20b462c442d89f610b42528441084e195c4864675820613240078d390bae175425786750e861cfc6718d091a0a32fc25f8679134a081c93785e30aee4fec2d990211c3d19d669c89370d7a040c264800f0bae175439f8ce5198219d4937842d885a260a49bc4af020613242eb85d5126e33542d985e3040e33844cc84bf194124de08184c9001e17542578c750b661cfca5185e3268e081c9fd8c5b0baa24dc25f8c84926f17544d389a3126e19e42d58e2498eb175463a46758dd61af433a84bf1a0d377e28d8d6e885b13ec21780470a2610b42bb851b0a0235aa6e5c181004d335e289842c9307145c28985011be215dc6f7490180263d72081c5d70ba2040c636441789d656aa081c4c9001e17442578103082e1d9c275863b9206130c220860908be12a40698985192612fc62f44c3895607942a841038baa174464184c9095e153c0f284a908c2056c2a584430826024c0078d390c7638742618e270eaa1fc408180931a7217446f989030c36108401480268c7712bc2a5854f03ca12a422091f5001e17445168be918be195c649873d0dfe1d14b0b8c9727f60d9c48041038ba2317c5168427085647b49e594a702062a744c280b11a7605a468c44e583c6128c2c244c98ba617446458d730e7e1394049800f1a7212bc31d84fb19ae1d0c26484410cae130a31dc73f095e1d1c2728d390e6a175c2e981cd0a9e07742f187430b0e18ec2e08983185e2ac45248ce919d6339c651838107a619e46dcd2f307fd260e25784e50a9e1d0c0f295a90a961cfc049800f1a72174c22084a91306195c70e8e270eaa1fc49fd8e291b72180c231868d0052372c8f693cb2c79372e049925d1be536e691d95f28c77174c31d4d99ad1618226b9c5d30baa320266bc7430e7e1544b488cd6920319e46ea44e59b3235546b984170126003c2eb85d30baa12bc3a1873f130632046358901191a324462e84e524de12ac33c84410cae18243358e289b33355469c85d31b3131de2e98c77191e15945154983991a260c62e4d998e861cfc31d4cd78bae174c2648cd69ae7175c2e98d7318d631740698983897e260a6b9c5d3191935562e985d11915243628b8df2898713ec261485983ca154a42ac4bf121920b6706846d1be513262eb85d3099120a6b238e08902f31c435e8c72902b18742838711066e5912409c0d309551f26023842e8f2f509c21c47698c3649da3b3c5d50ba2320a33ac9a70d7a269231dcc7719221af46474149802e00940a445f780263e0a264cce90d7a33aa261ce1d084e142c6f940939a72024c2fb86970bae17542e884c90c761da433a84870dde144c26187670ad118ee2ea85d11bde1bbc280863b0ad11da6264800f1a721da428d8501255235aa3b4cd390dde024c34b860f001e1dcc412882b104e206442b88711c4e19242f592a90d9635ac19d8d848ceb386c28086748993024c34b8c6101261a5c2648d390bee121c24587691bd637c46a38577280618041158d63102a35f23b4c0930916121c00787691a9e14942134769801e47b22fbc60f0bed000e2eb85d300051d463b48d7c84d3144c6f840ab80d2063440488350b5d024e69c860f001e024c05582690f2e10bc9998ebf0052010469e8d3b1a320cec12f86ef0a3605a43a8807300164f823cbcd39001e13ec3cb85250ee6209440c8e2723da35323cbc797001e1f24215853c8f9334e427d8773105e1e74007852d23da34ec68c84571a791ece2eb85d50ba2338c3a18cde84d3024c1348797801e4f2a134c093001e10ac1344767902620a233ac7971c3518ee7158e2684d3024c0558d3904d219d427d863b0ee613ec412882f10321e7471387670a4a35b422b8d868ecf35ac22b8d848c7713ec69987730a4a209431d8d308ceb024c96980aa885b) (ReplayFast.packedGroup 6 0xe044f842e1822a5aca10ec2e104391f465098bd906c22e5a3e5c6530caa1822373c6e71e3e3c8c2368f208dcf1b9c88a847322251b9e24287ca85c71b9c5788b5505c6309a373cacb16de2c6a36dc5ff0bf2195a093c74b2946170410186e70db656a43a387430e7e049c0b0815b0e2e02e40dc87d12a82084430182150c0e205c91d929324de0e4ca7683150866233c45e88cb11a62b1c10e4127ab52153c2a88057024e079c89c80f301a21a248c5967126211f56109918a8fa303cc05c81a523b64c5a093c1272b9a4c523e1c37f2a191f0633e867f1a2d1ece2fd85f30cb11d9e30185f90d051cd62f8844a8e0b17ec2f986568dcf02ecaf9874b2946170405d86db0dce0054a6385fd09ee269a373c7170aa11b6e3a194a30b82321a35ed3512a5e554a0acc1592aba0d5234ad315037518ee24e94ec8b6b4784272c03f0299137e7d285190a06459a10ec365043a40fa22fd63b1daa063c7834417954a32dc2d18cb0804717cc01143f38a8e4f8a1cfc099299d0e7630e931f2c890d1604c833f8086516a19ec4bb08790756179867b2d2a4b6a0e7c923124a0c0449041c78222143c35384de82ab18a49fd413986c60c0438286bf073e1f04444833d0e2604e43ea82a3073904e635f870506020d8c1cf88890e261c54373887b0dee18343e0833f067a00dc0e781c707fe0d0437587c7068a1d7ca5582470c6e07540aa83f30d2a04e420b8a630436190c3a39576882f2cdc3a389c4827314542d181392c02192a0e3c3630602071a1cfc7c30fa20e7a0cad52f01ba5a9a049d67502f64a140df80432651003e272800f095e024c0ca84170e7e18ac2f181db0e861604358852b0db5105e049800f09ca06542d984c8832b024c0078195020714c426440938126175c2e9810318d506562eb80930ba612bc2728747185e003c35c8735039a178ca51820714922ac43a1873f133633a46738ceb05fa0e041e9863b07ed040e27287470126003c35c87350bae074c0e6873f032a189c20b845f03b6040c2c086bd0ece138c42c410389ca024c00786b90e6a175c0e981cd0205117e20b800f032a12bc272873f0e8e024c35c87350bae074c0e685e3020716cc42c800f0c4e17cc0498103247e117a20bc4af09ca1d2c04985d71529065625784e50e96024c00785d7082e17f42da8a9509ca1cfc3a38093001e1ae439a85d703a607343b384e318ce31cc606819514491d9e272873f0e8e024c00786b90e6a175c0e685d5185a339452383d30f660e044498ce08c77220c7274417895e13943a5873f0e8e024c00787350bae074c0e685d50c761ac420b8c2d155e1d9c2d98bc88ecf339466a86b91219105e04984168c7712bc272873f0e8e024c00786b90e6a175c0e981cd0baa18ec10185b50ece245448b88b9115e23b4271819512251d9e25785d50bae003c04984e50b6a18ec0ed873f0ece16cc27184150d7a32823b3c00f0ece1392486c195148d216660e8cab146a065464f45b58c76076c2da85810b661d9e3a186da8b6b16d42c0463b8bc61d0c38e85b30db5117e22f89371be906160c28dca8c0b00f46eb44e58ba2175c0498c6c89871804371445f8916120c6a3442d906616ba20ac3470b05024e272800f0c46189c31585f308be024c20a85d11926181462f86bd085a130c63c94a70a6a2162302c4e50126174448644e588be56a42578093082a13942e8863a88bf1d9c049c4150e8e1cfc2ea80930c0a117c65e8c21198226942d98de71959269600786b90e6a07342ea84af294628e4553838107a6224e4418e4f07fd117e20a873f001e12bc44985b3268e178c22f81db2bee160429586bc91271cfc3a18d388c0b024c20a873f0e86139400785d5095e34146848cbf097e19e44d2820724de178c2bb85b3288e18146794093882a1cfc3a184e5001e12bc04986db0992512c4498c7d1932318c6718c9c9127003c272873f0e8612bc20a80930db6512c26487470d721cd40e981cd180e224ca5186bd1825224e007862328961ae439a81d3039a161c2db8c130206224c63f8c0f17fa2a5a609ca9318163194511819518b12ff61e98bfc980f003c272873f0e8612bc20a80930db61d1c007862328961324aa481030d7a15dc8fa889317ce0da4607441598ee105460385d30e8e28ac1c08c1298ef17442e98c07082a297c2e885d306f62f3263ac205080d10562e985d1082a322a33ac6230cad10562e98c8d0e8e1cfc60384e5001e1ae439a85d3039a304c6488c750c56189c31188831bea362c20a8e290c8e4b3c62e83cd0cea2ff2441c00f0d721cdc0e686970d36220a63ac00f09ca1cfc60386eb0db9301e6aa85d30e86323a55ec2070bc513962728abd1ae52ff6ad68714957b2af43a3873f0e86139400786b1095e153c8fa81dd03ca178c2548c770c02003c2e984af0a620e4c4f58c5d2bee48ec8958dd4957b174427285d31915269e38b854e89cb003c35885d50ba213948c985812396076c0f089a717fa301c2a78cf1157a169c70d850309fe35b48e98df0980f2ff400786b109ca16040f085d50ba2153c65d4bfd895e003c35884e5179316040ed85e2934f12bc2f1800f0da61acc2ea85d12b76340c65d8abd1792301c2d583d91b8e378418083e917fa10141aa44e5801e18042e884e50b6614d42dd8c5f10b3003c38e88590ba2)) (q (ReplayFast.packedGroup 6 0x42e217dcf0d2186124486d42f785f60bda8b3c5990dc920864108400a28f3f6c9c790c490f7220c43d4acd80622b3289bd0f1103e435a4cdc1730b2a0f3c4cd4d019a02451489d847522a144be8f18f00a12b17142a04fcb87aa55c253aca751f9540868308fd1054642b27fac37707062eba7e5d0611fa20a847824f2781a22aba72ac74113d538ae23690a29217395428b84ff225d137671584dc920b133426a88ff81a612b2456c8ff115a241247fcf2711fd22b647f88ad0e86242a456c55f115923fead488fe9ea31a449044f278aba22b238ac7030e293af612d8ce49c8700ec30f847529263af26e3c61f2aa133c624b8e4d10061732662c17b075513862ea85d309c13026192918c972748442104acda9ce01ca565c6392c0d09465ff8250956306dc29f4aab845a0c42492c3dd234d210e5658ab083e702f48c540f183e601ac07847e78abe2eba3e1c687231513ae84a90f3064a3f7a228c1e103ba06fa21ec0dd09590ef697787c5037909362d48aaa832b06541de865e832b09340ca82d501a202120cac1950109104e7c890110676455a0cac1952d4e015cad195f32c5e0ef63a29526876f0b6419b8ab085b30b647b083211ea10b6618f83391fe90656126805705b20654b53840f23924ce40b080852b46153c6e383b70e7a0bbc1de8205124a0e648b58cf10f863d921dec3bd0e8224921ded05b22d50ede1778dc705b2103c8e481612d4e021402b95a32be6020c0208195049a0edc1de8c8f01fe079c66488730fb2069c5668bd0877b0214ad195f3258640821dbcdc705b2103c8e481610a9e5a9c04280572b4657cc0418041007e540c1268641032a08442098a2f076e530408384a9258607fc3ec845126be13ac6fb8fcb1c8618b41bb87490df63c9a1dbd6a72be6103c0b084af191e03fc5c9840f02c2079c2a796a72be64dac0be916b06aa0edc0e1840518110ede20781610a9e45ac1aa835b03ee161c21e88430fce0edc3a29512876f0edc1de4c0990e6070c6138cc5076a0df44064b938fb221cc63043bd97262e745ea83bd10190ede60b880d26da0edc6044dc79b8e1a227e5c9f90ac62f126e3c413049a0b6410881950c82103c8e481610a9e371cb53808500ae568caf98083008200fc39e87210a864dd27d8d509175d1f663ec85ce9b8f1ac46b9c627211133c61758c51040a56040f38baf074e2b3610b94c485b3093493582d503c6077c068924d007a01046b98dc7099e0b62493c74709a90b6682c80e9090a25f2126c2d90bb244dcb1780572a06568c678952f1ae60ab414d82b5049a38b216cd52f159a249c16c8b68959b2b34a9789278e8e249a566cb3705be2b324ffc1f10b1e27fa678d1370cbd33ae97485ca97ff33ac5ff8cf0849b4d8c7d8824d1f953bd6a8184689dbb015c9bf4d739dba09046b94edd9dea096476e51378e8a2b1a895c5a32b5d3e0e10385870bc5249e5638ae110f10bee7c182fb05f2249a88fc6b10dc5445e16693131dd14226304866d05a5416e1a89560a0af56144de813513f10bde17b89d2a0a34c540ff81e7020e02e48e6503f8cda4aca810d01918960bbc57d501985d60bcc59b4ffd836a528a7e3c5f3287d0a2614492b29f732c8c25b8b369f4b0cbc7c2c51919c90bde49682f714393e0e48e89c505fa274a7aec4e71e4b056c2a74ce781ae339a791d6552cae406c30690188dab1b4436a86089c8732cc7218a3e92d72f4425e896a9e43081c0834f1f9e3e3e3c28b8f929e3f146428d913c9daf49ac3ab4d079a0e344c2ae8a6a9cf3467c8a349c9963256444e44e55a22e140488f4e4f875e0a32726c485006a107a6c6c21300ae104c01e8d8c9c87158c6644e41823e1392716ce2d049a09647df4e2da072090482d4e21a5621b326f3c5770b95375e2e785cb0aee14fa6e5c53529e1371e6e38fb9049a40626e3c2590482415a6b9c24d1dd934e601c841e9a2f034c06684689a1344a42428f249a0b3b942428ffa99e7184431b820e99e333ac7da824d1ff933ae12c905099d352a406242838a060a0a673c4630951339630f943699c71c9cafb4ce1a452424a66ad0e70a2e431265fce43085126ee336946a91174adc09d42a7876a0a9c44589ba90bf0ed442f82ab2989217e42f8fe3056e3c5a656d09b06463dea056c637015932ae025824f28152dbe2938b6e88a311ac63b8450991f1274b534c77884a4ce42334c2fadaa1ff224fc09f093e119a616c5fd0bea195a610c05504de020a60ec4950ae61192609d497093a4744008801328561122603c49d08911e5e02685470f2e136a5fec74d21112f2624a908896df1ac4578c57709ed2b2e192833706763dfa558cab106460cd48834ab19f260c747c24aaf845a0b5254ac59d0dc929361b382e72cb9130e2f984c2949314dc0a54a41837e4ff40dd46838c421a0a51cc51d1c9928d62bb93c2934f17d434149a58c4e1a1a4cdc0b5264524de2a194af0a7d24960b0920106b2245e1168398922b1a9c08893f6922719f4350490d83fe06fa476c03f2d81233e4678a63147a12cc52548cf9caa2932465c1730b2e4c8a45ec39906ad207e23b881e91735a9c9a848af864e3f923c2c61128a50f06375878482730f0409c4893851a222604e95d09107090c1228e8c90f739e481f4859ad465654acb4817902e5674520481786ea) (q (ReplayFast.packedGroup 6 0x59c48a43538c3e00ec2858e208503188c37e941681931bbc20d80218fe21fb442388531121007600e889906a6007416d80210426005ca4988db0192234c1ef83e3050222d405e80af1ded032646680c905b60ed439f88d711aa12f49634353ad5a1c241d542c7919a085410883530b2e0b1c7da9053064a413244ec4932195226e484855f11f90f161bd836106e60f1244bc59f253d215619d8f7c8f5322a41ae88a68b2f085410990751f860c9483d40f18e06165c3d4401d913e007407842e9a5fe0e4a00ec01d119a2274174891b11661d1c9d94777a126439c1928fda8bff3b8478183251e31007600e889d01e303c416d8215004a084c00b85ff1fca3f047e783271e9e051c0d98ee105523f8c2fc86030d0d17fe2ff9073195a051c0d9969a8bff0c9419d905f1ece051c0d982a11e05007600e8017123201f42fc82110bfe196c7de88c286a708540f9d0af1fa20c9484540f1919a03c416e88cd05be2292078c85505b60ed44668213114603c439481f306a6225c46094ab05c90d4e45185f90bfe196c72141f381e20b6c39483e303e503c64518855119a085410888bf1c8622ec32183532676237c44d869101921a8c435877701e2229a45fc2db076a233410a85f90c06231444b88c90d221a1452d867b03e622fc8f789251181246600e8017071e01fcae148a3803a17e410885ff002e228c32b960891470074108801700fe09dc37e8272914319e4b2e48558c0e17e442a87430e7e1b7242ac855114a246425e890e90ab228426088549143228c25d88a0a6772334108933aa97b138c2a654ab8152462aa4ecf7b1ece0c947a7549385ba2332a48c6230dc5516e02f949ca8af1afc1ba871325e20ff2a25c2f32a590cf62cf833ca87f49140de5437a5ee06f2a0fc0a50cde0a42a0dc17b07c22432474c68f05e623a27f4d013064e3fa2a05c0db004d4fde25d9230a77702eca65538f8e561ac4aaa83aea717138c9af85b92b714cc6a97923d2d4d25e625c8978a6370134075902328c504f6311852f0d621bf437040018002002c09e5319812e573a565c047023e14b40a647ff8ffe2b2a947c6b10a564a3a98bc63f04de196a328c03127c60134400874d0eca2144039856527bd193e32885e50c9d4796016941ea11318e402782c7087e479411148ad915a4222828c8ad20a135ce4568d728dab22b436a48ed915a23b23e5c8ad0f95181645686049b3322b46cc4df7915a37da0c2c8ad03091a564568694a62b22b4aa0530b915a4c5a97bc8ad26294bae45692eaa5e722b4a9e52a5915a4c62031c8ad00c51ba645686e8a45722b49155297915a4c6a922c8ad266147364569244a38722b48e6468d915a1a325bdc8ad2385009e45680268c1322b4304495b92b62dea8dbd1b7052e4bda8dbcfc905363baa7a5cf4b236d31deb508c76a3031e045d74f4b855a0abc7a548af915e3f3a45dc8bb1c8708fc108966f1f793866b578fea883b00d420e4e17842a08441ac48e38bea238a70ac5051c8533c630b8cf0876f0ed41db48cb87a6232a441c24111051d6630987589c2752f416d4a398c3628e26b4c00f1ad136d60078db49bdb003c6f64d2f801e34ba703c00f1c2d37ee0078e149b8b003c6e24da3801e368a6c1c00f1b05352e0078d4a998b003c70c48f5801e381a479c00f1c25239e0078dfa91cb22b416288cd2549238e2fe94be833707d40cd48e184be596a46ec51b230123461b393ba849f21ec7d98fd1049e396a45dc6070bf21bf436e477584260ee6b208fda8757084c94b4281919a0a0446842db8772084c46682db05023f142fc86030d0e22ea0bac1750ee90b6e10a821305b60eb41d5873f11b90eae10a821305b60eb41d5873f11c90eae466821504260eb447383ab11c20b9c34888e3077207f4474c67d2a59237647388e30976239245bcef7053e3b821dcc2db0e820ee21dfc4bf016619f48ec43b9877e085410983ad07720f2446843b987720efe10a8213075a23841df88d2878b23cc9fb88dc87571d0416dc8cd05b60a041e282130ece22dc84242db87564e3c466821311c20b6c3b39062916f084c1e288cd05023f14157867120c50eae1d588b69177421415790628757085410983ab02f6578245bd2f3078b22ec9c7821504260f441ed83c5198a22da45dd38f042a084c47a930b07720f3c4748cc511754c2e466938f11ea0b6c109938b261623a29fbc21504220e341a94ddd801e37729c7c5f90c061a143a28747271e22cc48d93b38ace24629c7c8cd04260b7c831538b842a084c1d641f38042084c00b81f2a68f0ecc1f24fef9fde3fec18c8f5aa6671a3cb2e487783ea0df443b43c591ea0f1447048cda7722332994c6030bf21a1c3ea531f82d24f92840d0811e594c4e9c59010a5e7084c9798efb26233b9c14d8fc49df70a5c1568efaa5e7084c9b3515389762032881d153201a0c9488152b789764ac62d0929ea55319ec38952978ece462a677c8ad01a60584af791392bda025c0834ccb840617040de4ca9999632a425a8ceea52718fc1379294a50b06d493bc09b25c510462988410a4bb325caec8a9ca49b18dc30982470c9948d630f86111fc123ee01c88faa40f2f0c2608966a3c7091c9f248fb91f610823d4c7a907f946e68f191b921ae11b486351e3a1aa438423a90c4a1730f34556445f88be) (ReplayFast.packedGroup 6 0xab415782ab1df63cc4796941f26c602745a98747220212a48cd50238f3e192c16e90229c5b1a24842429b855e0aac0ca893b01e612ac83e941f26ca0a6c8a29149228238b424b919f164541f615782970556421497e908320fa512434e825920fe125c5915101840a041a7dfc34b28293146025863728c909263108e3a82b33144124815912763efc13e82730c7e4404a0791c72989503e880863f055e0ab479891c7a4f617cc4ab87450cad440631f82db26c619b4310801901420a3c3049101075d3efe4ab8fbf049249fc8ff936326c253127e1c03d29a90a6e01e805505353efe0ac8249055e0ab44ab927f23fe4d8c9b08f30995b0ccc809429ba4f602642fd8fc3051909266288cad02b23f1414e901104920a6ca07827c853732b40ac8fc505363efc7734cad98a2056414b82af210a32b412491c7281f09cc31f89570e8a51ba8e3c1591df63efe01e895724fe503a656c159049209f413a805518a225b477d415982b2314663a8b5298631884407865697b7508460c4b5daa1603020acc2b105320aac0ac8edf12ae1f3e93f80c282b305643e789618e7a1a223e7c7cf18ea05649b2866d056232b41fd82ab12c20e14343496196ba0b7c62847cf82b219b49b282b1055632b44ab87410e8a1a144ad83858c42189c77686f11de105660ac8249927631d4563415990be0264146927b0bf632b415582b30492507c1fd815912c2037c63a8fbf04e639b45ed8011008608f47af83410656059c1c287cf0ec601d25edc2b30556409442f83fb1f86033c119806100ba12b480f8bdb26d603125edc0fd205a125c6188bdb06de28527e1c2db004e08f40bf8307075d3efe04c828d24f60b6c01e807925e63efc1d7496190be0264a6689609f7f0a2c4f549619f7e217c04c828d24f617ec15982ab195a0b6c1398e6d12c2471c0b38f5f25c6010c0ce83af232a0a2cb55496190be026415982ab07f607740ef88951ebe0cac4b04fbf90be026415982ab195a49fc97193611ebe39b4195816712420b744ec415982b21d144ab415985660aac42f8cad18ea056437c903b065a3efc736816d2add3efe07d80f30e8612a49d9902c82b331d416d827d01f203ec0798b7b29ee0564aa14249849209849d18fbf1dee39b2656ccad05560a6415982b11f863ffc9b28ee4a0ef04740134cad9fee0a5c15782ad20ee443c9b28f1c915f32b4457511f8c5614ac88f550d83fe05ec0de54f5865e0ccc7f254e7865e3f6a59ecbaf167a2762145c3070516009a8dacfe5236a43e2a64d4612c424392a5fc1850b0152ae7ed8f0f056e42daa4fc7450cbd524e0908162a05f0cbc199902ea8f70b9c8ae4cad867632b2833d06721a541b67ef906d054643c29c6cf650f511dee30e80370ef51ea69c690ac878b0f143d4542da93e15a2a13c82b0ad14fb67a78ed505763de2827cffb214a090482752e796122c342ae89c69f77092412a8fba8773421c1dc51b7a5ce02a48db8fdb054241aa9efd16b25961df287ec335066e3dea7c0d0fd065e0c5c7c050fd9f120c8c87e53b3975a2e9425a8baaa74f05fc013534982ce0984a94533b8a5613225f8c36707022fc2976d46d26e54b1e78490c508e6430a8bcd1792573586c86d846d21954abe0ff936a9fd3210c7f48f548103204c04052ad850a0b4a456c62911594a9e1d1916aa4e7187cab55247893a4a9a8fbc1e30956491a094c1290d6a526a8f7c25f19c920f6307883c8c93184431a93df05de192283ad01123de0c8c882834b20e947be01c84210fd61eec83a834106960b8488251c18c3e50b283dd1570826148c6725075825a09ac83a84130df60e5283ad29322aa09ac02a907526fe44ea83ad0110a32339412c90bc9f57186c95c475384ca18dc3a94fa78a463e9c7c844038a46100c93994b09f4f142c28e914b2c8e45427cdc14f033a079a7cbc53527d93e5601f91e68a0b3e5c2828fa70a3a3e52282c5050a0e3e6a7cbcf971f5541cea979415071a480282fc68d028a52825adcb5b2a61414e2c084669c8f03f49154b2d81f203cc82681e6964f2c9c0b681691ea52c9e72f816b1c8d2c961ad93a7296a53d22aaca1b0aaa285a4e7c9cf165a2c9c2ae8b24965b158c59649cf939a273c2aa89d0a09b06748f34abfa8b611222c7cabf0b1d3df601e8ec09def015413792d496430f4c40649ff89822c821a9c6a706a505ce0b989fe9d8717d432c4e83ac6e15542b18a289cc730442ae8a1093eb00bc12289f497bf186c5ef4e438eca4792370c5fd0dc138868fb88fc99eb00bc9d2924f198f00bc025824500e5087e136821e992f007c1494c2380224d225efc32725592c7e3fb88191d85296e01c8e630fd1293e2a388fd284e4f6a523c36117bd246e48d837706e2284248dc9c706e62bba48cc03f028d242631f865a91b7325c46d8a32911700e444548fd8a8e487a46fc61d064a592a46dc55d1911235e6e3861f25da55aa44cc89919b1235601b964e91a7186c957956a91930b9ca9648c383ea28f22c6cc230b1a30aa460cb1f0b1a2c5a2c7c58f155a163455448bf9486163451d458f8b1e168c66348bb8c0217d434348b58c521a1a459c33b175d229e008947a914b167c37248a389665a1a44fc0132381226625b84b919e9165e286850f22764ff48ab43e387c6293c2ad8a4687c7157474143ab8666)))) (q (q (ReplayFast.packedGroup 6 0xb1403f913b0f3e3ad414d82f5250d1e7e15782ab053a0ab47988297210a001c162859720aa0e7c15582af22aa184c12c8297210a0ab479891490d3a1e7c7e18eb48b2f24ec15782ab052e0a748428007059a45543098259055a3cc404c82db0b2e21e489d8045122e03f4062818923da4bbc9da85f309f651ac0bd91951c8e009c7c88413021a47c248bc0452b26042243cc2cd22aa096443c89169483010c56e487981fa026443c80bb14822b767239319232929067c889251f0a0cbc191910f220a0d2c359830f062204849b54879818a52540218878922f165c75a80df059a455412c809922924cbc08492430d3a07fc48b846d09020314a4a914522a2010c337928328063e4449283af22961acc28693af2936443a48bc4191d6a4554162962329721fd43f687b910a60bfc32783750dd6443c48b83928b2f0b348aa861304b2026416d803d00aa4c5407c810d24564e047c8914b15a644ec062818925ee29040df84130b2e47c2569c50d19ca41d4197910e92770abc155829d055a3cc414b908500fe44ec00382cd22aa09640619473112a21e67c8892510f23e12492d07b1f21225604c8895035201749154879865e0c8c88794192209058e0b181e69087148c19d8ce48b93444419d8f86853b0a74336800710f2034416a8fb7108644d414e89bb000e21e406880df0cda0aac49d80fb0d1203f434389250e8217c43138ad3045e09f472385c91d5e44f47c7877b0f361d8c0b480748b9322ec155873f0b912b4e56981e115fa0d441d7493b90860a744dd800710f2034449d8add265e042413e83af03fe22eca4a949a95bb02644dd82db01f24bcc5bd9117159304841d7493b9efa54aa421c29d0cda515442148ad8c7e2b22421c00710f2034416a82ab055a3cbc12c800710f2034416d8843046224ec71b86890e1222ec4568d731e520084799493b800e21e406888430462184c15682ab05b601ec13591b11e3a3ca401d86890e1222ec6b98f3306621bc43ac8799108e145c36748438d121d04a9345c9847e17241d481e70242526a2e4c3af2cea210c0c38ce509f655542e4893b22992b4e04c936b03ce03141d4804310862b4c1798adc924b096412b8eb290f30a74336892510f23f0ca2a8277128121e6492829d1376001cac08879045a1a2406194732cea22ec188492585560ab4003892524d60a64796815982b2134a492c29d0cda0ab415589251e5e3ede3108fa78c7e1a14564c73d0cad249614e866d055a0aac4928007055a0aac4a0822d046225d43a38ac909aa3cb277dc7410d092b2612c869d130e324c5f58a2f01d612f471b9433253a0d8478e493b8a461412010c6ef0a2e00844e14925916a3ca214ec0072566001c99c84cf25fa0a668cd81598e8e25d206dd03f0d0d027602280c0800f3bec003809d02b2531414e82990566036c7e6429d813a5314003815920220a7406d8fc48ea7188471d8ede80ff0114a6a4007813a056477d94c500fe1d4c14c82b31f9a39b481c927b01320a3413285fb000e249407e8b5312762b22492c92512ad001e04e8efb298a1d4c14c82b31f9a49ec2fd903900fe39b41328099051a0564a7b8007265e0ebc587902304ed1d4e03f809d1df653140ac900f1cc24044306869904ca0a747e2941f24f6401c2f98b53124a037c8f6900308ee00c4a5c95670ea62c3c8028fa71f6d01fe04e8efb298a41fc14c82b31f9a507c93d8099051a40942fd8b5300fe03ec93694f7205a531c82e901ea0ff027477d94c5201e404434c829d1f8a507c93d8099051a17ec5a9807f01f649b480494c7204e31ba03fc03d26c208040bd91db00fd24ee13b8389047a5aac0bd9372924b49ec30085fb01320a3449d8277071208f4008801b010e526c492502386965aac11e81ff2735267613b8b1a800f027477d94f702b2255c49d827707125054003829905663f34736902d203e507c0759025094a2672003cefb013a403c730901120124014075829d2ace3f140039022a0fb0a641598fcca04f401c24b9004841f18441074edfa6220a641588edea047507c8034fa787125052360d00f05623bb214dc04b0c6e09940188611204502760ac82ab052e0abc156809d0536037c36090851e62507c93d91450bf617cc30086ff2d32197482a823f04e23ad402592bf2276187c90e945329d213ec23a93ef22a24fcc2094e2da57e44ea360c09d02b218845a98741204d0a6e04e82ad055e0a5c15581590536421479880dba4f617ec2f986c0813b0abc14b82ab02b2036c04e8e2d01be03ec77d908522aa4eac75a927b0c2617ec2f991ed22762d4c3a0874515920e2413b8fc7047a455c0248fa728a52b265648b0e9df756045a94e2d81b6249c4ab429bab02255a04ec2ad055e0aac0ac8efb1e624d8c336801f013a0284147829b16a608143a081e70d0a17d41d7834d06210a6e15582ad055e3cc477d936312ae00640ac893b07121d048ff8e7f047a09da06dc2af052e0aac83e8b5301b608143a08e2d26ca49ec8a491550bf60964309829b1d6a58e4017931b22810a6e15582af20fa0a5c5a9874701b61d04716936522920814a0f926d24f61d1414d80f300f248ac7e384132765036e5a9874720fa0abc155815912760e2483f941f26ca02648a4919b2656129406d94152bf141fe14b82ab25fa420c34e9516a0fb) (ReplayFast.packedGroup 6 0x13340ab80bb0e7e1ee20abc07f0f46008400380bd01fa034404c805d05b6009c9c08547206102f6010807f0f46026405e803d02ae0302107c01b2629055e0038ae1004202f402a815712d905961378f7c82af008405e803d00fe01740ab8c2129ed055e010803d02ae3b3463a415782ae01740039527182e08b41358a2f17d60d9c7fb415780fe01740ab8741175a0f5c64d41578566549c60b826b07f63ffa05ec165017a055c155800682cb01fc02e9009056640b20abc00715c202f60ab81650c7e001c010807f0f4602644a08975045a09b4203927f03b61d1405e8657002a17cc2fa954d28d505960ab807f00ba53dc4a0897504fa1d1ca884157800e490ca6d815700fe01740039527045a09b40b2901120123fdc34d954282cb549c136822d0566083c3dc8fff05e62844456865528b1055e03f87a3000e0b3408481e929b6490c92c95bf004202a402e94f70436549c649820f182e28bc54f822d04fa2fac1ad83ff0fc21f942b187c70f1e31ec0ab9469190a4d7c646407f8042001c03f8ae12a42059403f800704920b420b2c07f04ee01fc0038ae1128101fe0108007044601fc0b294a9299d01fe03f93392566133a161c1e303be06fa0b2c021044644d433880a900ba001c34494a90e12170c06f80d1207e4acc37887410ea61a1c13f8f551cc2400c807860b0c4e0b0c01c82652a4e404c3d7827d0a4652c43f1835b28a61fd43f887ed009a1d944238853200a01d444896a70ace05941ff84cb1829170e34484d5099e030406182030b864ce406e804308a24dac4dd47538042001ca5482230d120b6c95980fd0e8226ec360829c84471d4c010800729525334a54803d262a03e411192b28f731ee43eb8a888f730f441e78aa28ea71a243a9874112e91d4e010800729521d4c00a88bb207e4acc997924328d60ebc5559526836306c40d281e68f47017483e93128ea70304a6d80c48de303f452046c181a202ec0bd967526d64a5c8ca868d2925192628c8169296623ec3fa800b1c8518be02e8f5f05663d521edc1690fd2493c03a42b1a40e2f12111c9bb222e05fc56440e9a05e3d6a010c0070042034402e80e91dce088c913810103fe0a7610782f315120f545ca4223800e0174a628edf0cda008406882d501d23b9c34386890c4e1d04778952704d6539477240e980ba531476f866d116a001c01080d105aa01fc36080df05620a7473082652006088c8028021000e0174a628edf0cda034407482d500fe1b0414e92270562501c343862925320e1663082f318150a7602e8edf000e03a401080ff05620344a6282db070a0a742568689014a4a0c2128741030e549c89c83af02422dea14ec05d0562001ca628edf004203a41c290052cda400c01a86110cda0a7420f87ed10a619241ed95270b2f1d1c26643db84d62694a6f4385acda501c0ca9299045a09ac5118be518ea3fdc17fc367181503a602e94c50ea6008400380d1020e07fc880805d0d8203a47738eeb0d3a083e54f83cf182d03a602e86c105624024010800701a2041488080df298a03a434e82b100ba184401a84851c9a549c3f6823f10a620441079463098e18bc8028495298d0a6e1d7928280430174a62875300420a6649389748043017401082b11dda3bac34e82991c6203ac4c3429980ba00841588eeb000e0a6c9b482988537017401082b11dd6001c14d82aba4d60a6214dc05d00420ac40ca8eed1dd61a741358021056201747728edf298a19b44ba87411df649fc64d8745070a0f6c55041598bb215a2010c05d0042001c935815924d60a64804407f8c4219b47d3402180ba531476f866d0042188477d89748043017476f94c50cda01fc01088b5200500867308021201d088e30884190056013403894e90eba4a643a68bc90ead0086132866d0d0e1a2431387090042404a03fc05d298a01fc074d66d200501fe02e900f1dbe001c1668ee7298a19b401a807f201203a414d90050c6a056425680a5084a088c4be80b5091e24cc80685bb19c652bcb34897e853b1d5c94c429b806a184420c866d280e0654b539007253209ac24a808f083e3fdc3f587ed0fee214c22c85e90c9a1bc44ba90130c4e3bea111c2f50166083a074c05d1dbe531411f8195200a3b9c01a86110cda4a847aa851908421fb442986490dde2694809407f8c220b1434e80e9090a39343fa87ed0f72214c40884c700fe517c32782ff200a1bac1fc8195045a09ac4978ff680ff125411f81950eae409a02ec00704462b84003822300fe0abc1558297053a42141568f311c5a034406f861f05363ad49d587a301fa21e48a0804d28a613ec2cb80431c8e01747cd45978c3e3e4449292530b2d21e631f80d100c2391c43c47a385364eac75a80d1265e04240ff91490c3e034404c87a3269a12ac03080c500863e441d78fa5043e443a3d1c0df013203143ab8043228a3e44236962a8537187c0688099007a015407c931524564e047c8914b15a6143412a9075221d088e03f82af05560a5c14e9085055a3cc400382c5053649ac82a8241257e44ec01d8fc31d6a57548a082232a8e1e8c3b187f3198e15649d2429b859a18fc14d93ab257e44ec061889510f324943cfc6f90ce9165e37c86232d32443a14dc03d04de2f8203fc0070b2e2b8414e82af0556165c82a800722aa0a5c84282ad1e62)) (q (ReplayFast.packedGroup 6 0x2d4c06891eb2a0a49ac1368f6502da486a555c1672cf91bc614c86f104de2b845a946f195921d0c14c8b5301a22b4c266933924d61bc41368aaa95a70a645a980d124362b4c13682d495a7536c3a9804319d12b265a980d105322b84959826d045e202c103922b1557486c3a9cb27055e1d4c9ca4aa3a4f60ee2534c9ab052e059c1c2480baa8a202c2b3921a93f318f42a8466f8cde224a2eec03d0bb926f62368f3e853326f414c874516a5279e05c930a93cb3d944efc37b127126f614c89bd0e8e2d4a4dec29916d90f0e4de8a0f13ca298c1e18a6a935b298c0978ac08bbb53f48ff896d0bba476a4b9c16b13bd25be979868d03cd0a5e4b79079052e3ffa4b7c2af2a7d021e043809907ba0a324aec62728812556a8580c482ff05fc0f38121076524f649e836112390b761c4941504ed04e609c895512e60b745a8495585ea0b7c4aa495392a625ba4a8c9ad05ea0b7c4ae491faa320bd416f891e927325445a4493192622d24a8c812f127125be4b782dd169d24c617a82df1261276634489ab070a05a441dc83b147e29ac53489f9137a567c531483b85be27844f489e313ce27644d7867d1075294e0ff81bc948317cc8e849ab9d0e0abc72c494183be25024d4c0fd01ea079a4a0d59b0bf65aaa1fdc613026d0a6614c894107f64aca4cbc3dd018524b64cb82ef13510fee14c8a53032a29041fd87450b871d1caee42ed93560bb4177892c87f7294c5208299000e0fec1ee80852a06034414982d50bf64a52107c019041d0fee520874514820a6455183fb072a1d1c2e14aa394a60264a454327a0023f9c1938f5294a7290414c80070e8a10143a394b52c5d291e8ed808292ff3ffc4bf8f8a94830a64a9349d3a92a48624d5c91d05ea274a4cfd01915f5265e4a582f5166d2626914854a8a3f147c29190369277147c28249338a0a148c8b649299736291c50d420f8022083a490c5a314f5156630082928aab15546198c350aba289a2aac5550ac6156461e47af9426582c61447a3932e12d44cf475382da05ac729469997e20dbc5ec43a7874e068c1f542ab986e294c1b38bf685330fec14c82ab0d3209d413e822f12da1d147b286d5a68a257a34cc2ab071e0a643a986990ace1d1cabf93768d3324a417a8a2e8c5f1e8c490438593563d32155c97505330fec317807b00f20e14155862f00f603441fd82c5119a0a644088275046208b449986990daa4a940f387af29424ffc38047afa3c2053429b87008dab2df416288cd000e0fbc1f282870daa1c0234ccf651e9203fca30869d12750a66155862f053220449da8700855718bc03c807b07f60aac1c2d3450e8a08145708231253a1d1c3a083850b871ebc7b24385a566034416288cd000e52a45cf930b0d320a1c1f642ab870a170c13a822d07f60aac7b2493baaca486a2e1c8110c5d0e16959862f01f20fec03c80d1058a2334003809924562dec9c0893b034606e40f38385239604842129015055e3e7c40885c3065e25fe19190fe92770264456493393d63d9214ccae1045a18bc118929d04360fec07d8298915b01ec0624299800e0ed414c921b2a8a46cc456462f84fa001c202862e925f2ebc492c9f30ace2f0a317c27d04ee08b406880070c5e530c1f7873d07250ad6ae38ed3056a3d7a317c277045a09f431789178e860e4a317c277045e08b413e80072952034416288cd0726249407e89170c5d249600394db11f5245e98588fb8e7a0fba456cbeb11a2305a44acebb11c2456243cc66d0c1120461358ae0901730541798c928faf101400347af8f5e2fb4ad28a308f5f54241b1837b14011e8e17a89f88ea7262417a8c988d330b1446682930d1a19ba0b1c7070356067c0b1466f874e079a317c60b05e654da305ce631829170eaba8bac87f70acc00343c7ab0a415c51342d990164aca159c7230d110aae15582f32a850aae5ca829d97ae0d84508429b96f61ba4053413f9c9204fa14cd56305e651645084223a9a6532a0abc7571e7502f604c8e4e80ff0d9c5f7405d83ce470cb5540218aea136a003c007053202f2003c00701a20b5401080bd01fa03ec00380d101be01fc3d1805d02ae4afc14d9527047e08bc136922b0c5e088c7fb8e612022400c0b3802d0c2e01d49a4876508ee12343fa9007201a108433794030a1a402a111c15704460a6e63a826d293d088e01080bd00fe0174159815701fa001c06887a32a4e08bc136922b1ffe18bc1fd832b1729055e01080bd01fa03ec00380d101be01fc3d1809900ba0b6c0ab8e612022403c1328699161e08bc915862f005a559c8028c8f081e401c98580c518c2011423b900282af01fc3d18007004202f407e80fb01a2037c04c805d056639b481c826502ae1d1c3a08745099a1bc43178249046208b41118015008a02ec791901b05560a1c14d84ad203e48ec02692fb2bce514a14dc09901a21bc41558c8f053a0a6a155c293078e0c347e382d885370a1c14d83a92b4e505c2c2903b0b96150cacc429d8be617d4a35831105373fcc1d7831f030e2e8c2e5901484932b541eb8b1282af008405e80fd000e01fc3d1952702ae088c05d829c84470344117822d01320b6c06292f72616079c2079493053612b20abc021017a03ec03f805d056639b43d1800701fa0344a93822f245618bc016903904ca037cb53901f1676) (q (ReplayFast.packedGroup 6 0x2cac57a8381139934166828ff899f309648944ceb86fe314648d8ad4987b4bfc5cf4c37a3ea2e7a619c55f1a0530a6adb92ea98430dcc5184c03a57e09f2503d0ad0906427a494c929180627dc1ae8a0698070d9c1b98b8694034f441ae837314012b0e2d38ac30b4a2ad25fac36717e92fde23b91228af315e44e6436594260d945014bf186fa0d945024bef95aa29bc586923115dd2fb61f5962e97c33a8c2488eaa843b087460549af8106015c4d74bd9a13e121478245a78b4e16ac67c4b7f879a36e255dc68d0a9d069e0d38ceb0a852ab62cd8c2a94af07dc5094933a2da24cc52b85048b3b176455d84170b3616745564afd84ae40ca4decafd16fe26f25ebc59f0b3230ea4cfc99f14452f267f594ed25c12e2e07f80f703cd22be09688ae910721ec7e88e5f04963ed243dc87b1106095c12a8e748147028c2334a69a09e3eec5344b89848e3d8a5bed17923592db605c80bb004d2d4605d92f6969f0fbc95783e6969359b47179676967b057c4f34b2f87de4272592d50d07cd1c4e38992f126d92bf68b08b7f1e712ba611b8307004d2b2616d81c1038600fc97b4ab183c2029c8e1457995ea0d9c574446f891211bc2408f34834f150c29f81a70af2172a1f5cb2527410dfe7fa837f06e20de450f437f86fe2eba1c1c5cb1562171a1bfc38306fe27b20c1c0a725ee060c1f54aaf872e094210ecb61160608745f24a699fb6411412190a4941f3f548668325211d282636b842e80db00bc03649e5a3c24e0429f49df800e40f47d944c78c2600bc26349dba3860e5a4ecc25318a126bea81939c898f097cab4422588e208921d5c02d0755125e30f82451ead089624b84c7044a4b624d6c09b0af6119a334c6690122125ca2e843a9357012c12295d68dab001c36a499f8aba316a4cbd633160525fe2a891ac92e742747e882b92159257e795847f235122e645c92fe80470a3c011828c857b318c35f8c64854f0a9c15e46d58daa432a4adc0071cf5254e7b5833b217d25469b591a70242009a4a7c0071fb60a7c8354939800e52aa45bc007127222dc15b82a51f8122de00388b69273001c9b34931800e24b684e8f05056e3f42491c00710be3f4c78382bb2179247e62e8b6118be302c1d08c02901746e462c475394f216845d546d5800e419234cc007204111b6963848508da3c32317c6110c1a432a2c7c6e929850e1630e91f086032abc1c942ed975e27c42b38bb8856b3c0c15d9098855f186472b42998b1e497214bd42f052e583450942978d3250a20e7c0f9056903a60b5816d1c95021e074902f06623e82003c299010e073c00387450de1036e0f291e905a9021e14b8745052e021c06d82ed129e159c3a380db12590a5ea938087810e1d140e74087810e1d1c0e7c0db12e904e64d68bd0810f001c04384051015021e09c880b01b63d9436a80868273021c06d8299027209bca90413981b6021c405934512be0a5c00394a927261d4c09c862f070a51ac300830f12fe0abc7f381cf06020bd4507438581b6265c003413981b6282417a8922810f036c4ab8745053204e4138838501b60a6409c827112ae001c01e8087052e036c4ad89df123d04e606d89570e8a036c4ab8007080a04e41c2c0db12b6279448f413981b6256c4ab800712e60e2449c901712a6267c1c289310e820f7409c8950933f001c06d90171272256c4ab927b27ce17cc30083dd07be1b7449889510d7e3eba4b9c0db123e036c0038753272602644d5816d052d25be39f83e685e757741c942ef95fa09ca175c2f305d60bbc61f42f385e6267a41dd1c307210bce41d82f3165d20ee4e2855d15ed13a627485ca8faf470c1ca40db85321f5c06d949e8faf036ca93469b9126462a0b8cb8b18bd036e14c80db0e8a1f5c34d800702e20f7414c80070e0a1bc48dd417181b6081414c87450fae1a6c0b88299000e1c143788b7d0522566c00991e68faf001c0b882df8366274a15ac0f323c22dea0b8c0db0e8e0a6406d8171056a09c43eb42b581b61d0434482990e8a05c434d80070e0a2df415a8f652b0e0b7a3ebc2052bbd1a6e564922685bf25cc5cf82df24022e221e1c61b0c3e589481d42d98a7e2234513417181b61f5c06d8745040a0a64003874102e20344a71934525662b84a549293045e0b6495f83c303460f7405d81e728d6009c7e381230a7e22343a98a2687870a640b880db268a1d145709293000e0b64959874107da0e8c9a287470ea628c43a983c32a122d6c4bf43c3aa120d8c500417181b61d1c102874505320f0c03c80f3173e1b6c4f3829901b61d141e180f30e0a49ec00386f1070a03ec843869b0e8e0a5c3a080a902d605c234dc29904de036c3a28747000e08143788b9f2aa60a5c03d8b8905be1a6c4668b3d12de4bcc1978333003e0eccaf4903a8787036c3a38741040a0a6400395c304e618fc1e180b903460f7405d868927ce017453480f501a6233c84343c381b61d1c3a087450d121d4c1e184af10750f0e00380db015208143a0874705321d14344875302e209cc99795bf22722bf41aa83a3119e27620b8c3c3135e0b7c4f189e913b607c42d1867b02e12cde04d84ac935f0f0c16f89ae95fb18fcb554add8e464ec2378d46f0e4639fa06dc6f10532188406d8b5295a7010c98c46f185322d4c3788ac984de2b82378c6f10532) (ReplayFast.packedGroup 6 0x2d5c2424247810a091c38b94c1040a44e43a38af2932b15dc2a742e38e8e0b8a4c9c19f287d26460699100896f2ecc4ca84a6860b1d5c717918a85c712dc4c842478732091c3a19660848f0e643a18247032a0b8a123c39107320214b379503237a530438b846d048e3bb437e83050281262e7448a26860b4fe449b8f4118b1091e1cc8247032a1d0c171c2e326d22bca123c39907220504042966f2a0646f4a60871708da1d0c4c580410dd2091c4c9873d169e248a123c0850e2e5304020808328da3b0476e88132766233c18284a7025e091c7a7498b87321d0c37d898a93ff1bec1cc498b87220214b379503237a530438b846d07321cf4042871729820504579957b1315264e3158a0902a9262e7a08dd70a8628dc5528417176604bc7ba494d93fe22bc72547919e6e11f48ad44b79316264c25b8ca6897b1e4425e84bb1299246ea7a8f4f06623dea261c3391fc9098e1318255205512d6a738f70894f3ca47f0447398a2246c71b8b9488db3b3c572835887c7130cafb436d91be422a0a0c08502823c843a380d1158e02140a087430e8e0e64af9846d08e60db49fc94ed19510db6236808502821d0c3a383990e7e3c8406880cd2982081c8ed81270e2e0f8c02084a7096a0d5c1b687a8896b08449df8ae906a9129e1f4892287c711b4239808502821d0c3a383990e7e2af4af9871707c62c7436f852719e2153c2f7446daaf205060a0874502821cf425a808508da3b7425387172992462c4918ea3169e0f9c9c68051019a03441d1839108a60d6225ad66d08db001c25a80850e2e1544236899e896b12d4042926d29d92b9601f8ae51eb112d6595846d010a2c0c62f8c6120b212d49368c5692a7254c7e94b2b88da021438b93310aa2267a4e4cfd921220c9486e499f933e317a0a0ceb7165605040ca93f913912ffe67c8ffa965702140a081951d6e27243d9871712fe515479d49c9ac5e57741ca8bfe87c70e646524141939205045958141010a272476e84a727f21c5c2a883e2828305044e44eb7810a1c5c998917a9393197c4e44ca9963a33c24e4c46d010a1c5ca608eb71e5e27241029139195127261cc8251139132a64e490591952233c2b38c5e9e5f54bcaee93be9d6f4b0c91e8399163a4294855958d1952191c8b144e989d214fa595d3f91d6e27241ca8250848f091c595904a9e5b3dc419d90e69e570cec9f44f299eee0cec87b4f0d8e4e2572754cbbb12ca13045dc4ced915e5272239cced1d5211cc78b4ea9891611c47864ced9e1e435423f90e488e711cc86d44b189623aa21f1d63514b2416479483e30966191c6764f299e2a11cc86c4f238e664bd278ecf15092243d2783d5dd26a257cc64384670b66150a781c49d2856531a5bbc1df09592dce7708fd508f23f6255bd3cd243d2a3654693091e2d2a3623b8f0294e32a1c54689b9156e29345384b5796ee5634aed8b5709622dca781c47f1e113bee99c928308792bae029805506ae09445754ef1aba63c82776c5fb0be6196a773d5031d8230a2751c8cf2bb60df4ac64ca592f22c7466790ad214a1a5c85542f998f62c1c17c8c0e9323264465284b9199139367b8852121cd0ad68c38e4b1cf639348fc87f1108e4f1c15a8fce93ff3d044ff8f411c9639ec72696290bd6392c72680391c9639ec7268ea3231a599c354867b21313b0e2a8854b02b62dba5f8d41f23152bcea188c5e95cf17f476149cb93962b9c1b38af28af3168c4dc436b8af22fc45ee836b144d2b960ff9244860b0c1454e436586ca2b92659ccb1131a13046594edfac0a145c28990c69da71c8c45b4ecd8c42196c2fd945493ff3f8486490f7212e1aa446943e3896a0f8a4bcd64921561bbc8574945928a3ee44a2897913fd32d67e994332161250e58d894309822c6258acb0318c6191c63049a788063f3a4caccb5162a191c659480f8be2203a4c7c601134d24ae49589950abe263a75bcedd2bb93ace7bb8fe10646425a757d0cd21ba11e478c4ea38c223adc2104e87a1463c1423c909e8517084c1454e7b9e9646d273ac00720d9398e00390669c8f03d472343ab8a1e0eaa474c4b311d129360fa8a4c8d2b0b6c34a4941800e41ba237c4af08dd0b361668940880700e42014e618a4e4e3a3bac0070ee9266e003899a9cbf001c83148e38c02238a72cc00724c10b0600382c0857f001c15f40d581aa4ab272bc5770a4a17cc235801f0bea13da1dfc8ab27390bd617a83be971319ac49b49158a1e2452526c691149907561e881d481270f840494b5785f22d5a0f8c1f12255235631b88d496570cec5c48f768b4f16742d38ab488db11b496390d508f23c3a1bfc37f16553426684911a9ca70cd419b8f8c9c9b3f5486582bb1e11392e00393ec99e33c14852909f214242b467890a28cd33f5c7ec8fb31fb619a47e04e49a092434c47e90ea89f314fc2a185bb09f1390e8668fd506763db2043c087276d0d96911836486430cdc1908ff086ef390c50d8b9b06ee2bea1b8c37106ee2882721ce4306e60dc44e84e4393ee0df456d4e3786fa27ba718c48d21c138b66278c250b4a30d26b9c3552b6e470a4dec46f22ee3d0c23c916088df11bc4de4a11942204bc544493b8a1224ec8b44485890a3c5c92b8f0e890b1214862849121c9121624584852195281e50390a484af3a9412b8ffa9657)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xedc7f442c1858230ac1ec8a8a85830f2c85c421d884a48f2107c48f1e79021605a82c08103285c2ad8a1e80fb01f4ad18053010a00f4596820f0e8601f4ad18057043a4fe4029808501f600f4760855125ce267c04083bf20b10876107874304390efe46791970962584a10ec07d2b46015c0298551010a001c07d80f923b64dcc0d291f72372267a107c20f00fa568c02b803d2a061d1c1df420f843a01f4ad1820f158d087603e865f2b46014c01e8ec1043a4ed445e83970d390876042807d01f2568c8ed805701f600f476091bd2a0633ac47185e301024c544d68399213e3b9c8528e2b0439238e32f95dd155e58ba459c2db0366052244fc9df20911a1631087230d091ece0d781a303cd1a7644e850592f22eba261c5f1256912f62618f4e88db1c6c344436f99ca3f421b5d1e102990c1649985050a4224ea15ac7430e7e1b7a128c7430731020e56a837b138d01f60039503056a46f4042836b2cde01f448c8c75036e0c1203ec07d056a00fc76091bd0106015c1b5836f12321d0c029855104a23bb404280f701fe133402b84ad2356476a128c25125cd0dbe1b582b5237a246403e808501fe00fc041865f19d63c1485591db034242a458a848f0926427cb3690ac86d70ad401f966f06d61d1c3a289ae86d70ad48de891900fa021407b80ff007e020c029936b029a59bc1c8950108da3a8474f916b034217d49e58538856b0ad41b7836b27f23a743804435975627bc2ae8ba886d70dbc25b82b527964dfc2fa91bd2cda12f4a8042b586de1d1421a82b506d61a7462c847315d10dae1b586fb06dd170ea57860115e10dae2e18435056a0dbc7a087b30e8a0dac9c647b38b8612dc1b745c39e820dbc21a82b500fa1d0c2e18f03028231622e1d351131512de3a2839085f74b2c8b542b585f60ad437c836e856b0bec7768435237a13ec1b786eb126e05042e18ced05690bee25b843506de0bec37d87450d3b11ccaf142fb85f60dbc3a1899e85f712dc21a807d05f605042088f031d850bee25b8435237a0dbc03e808501fe03dc34e874505f61af4aa992011cba416c959469d86de1bec25bc36f086a46f437584b70f66050434e47b38a7e150c49b85771cc91a764a685c391c612f61758312896f0dbc380853f0a8610d4375807d010a03fc07b84e30e7a1d0c3a285cb07224d440b08f0326d605048b5894c886b25841b7c36f265a0dbc21a86df0e7e4dd221ac07d0cbe10d43d98f4106de021425b889d0d3a0e5221acf4106de01f404293750996197c25b8e2f16922dcc21a8eaf0676129a1b7c36f1d3a197c8de836f113e57a42e184bc913f01f4042865f06de170c44f84cb0e7e3f1c2348141162a2d6c87a489f80fa197c1b785c31e922c540a08f032bb91ece2538ba31e3a43222e1cf0d0c4e562c3948741073233ac496448babd20486092812103cd0dbe32f848b00823b042e18395113a09445d784a713822b441b790aa8b87122cb368edd0cbe1ecc44e85c307311ece2538f488917197c24587b2913b246c7e88f69067642ba3d9c3950a7e25e49148ced175d129e5d78ad50c8e2eb2245c07d0cbe021424584a70d3b05047818f068917197c5c4848b094f2e8c58a84a6897b0e549c684bd1d661bd434e89d50f530d7c505469d9fea0d8457644bd975e1bd47a44247866a091a245c4351d5e2dcc795967688231044784889d218d1046208848d091e3c5a208d0f109223c4a1b2c75702810bee1b2938c85d7462c1d1892285c7472c1f44247864642320a0ca8d05f501f603e94c92cda05020cac6ff0f6505060a0807d299105060428141220203344c88ae4828305040ca8ac7010a034438b8f210aa20baa0a0c473028201f4852848502ab25841cc414180fa42941cc86ff00fa429403e90e31fb60e641c886eb218a52143f68853249a41141a590931d9e3dc41918ba280fb001c171804127f2091c34e807d298205044a181550e8a2644ac68ff5119d055676e88131d4505060208f051fa2122424590a9215a39c42088f690e0225e445990ae80fb1a74171804127f2091c0a0807d00aa094425e8747113e1ea439f81548d3b0b8c0208edd0d3a53044a188131279250e1038a46927b24f434e82e302823a8c9618741283e05548c5493d85c6091c0a087a90cd622d234ec2e300823b749fc8247028201f402a805104a21a743d4889f0e8e12ac4a2489f85c6091c76e93f9008201f402a825100a2014c57583570956272c9e084b912791a760aa873f12850b8e1718a09028248dc04289930d3a1d1c778469d9326065404288130d3a0b8c44f8ea28d3b264c17182471a0a342434e8259161d264e04282e3048e0504242866b1a2e44042398bd8860b2464100899324fd0b8e58e82e313220212171cb1d02820b8c88080cd06090b8e1718b1d963a2cac0ca9369158d2cae1238b2b08e64e32595c085163a57cc123814116562d5c310967b10252d5e38086270e7a4fea595cceb1fa258bc10b8fb0963b2c743a18af2963b091c0a08ceb0eae29d2574d09f0a323da2572ce2f0281227e0a0889f22020334572489f8282227c572ce2f1413001c2424247848e050404294c10e2e2b945048edd279617cc4098ef495cb1d1c1029139232e58c4b094a098282091ca81808507321d0c5048813048e0e640ca8961090928263ab8e2f2566) (ReplayFast.packedGroup 6 0xce47b44a4d82420c320bcc9f117062e5c5a18a4d1775029e0bc80a694ff39f42c585a114fd30ce74290de98432a7454c855d13692fe672690e097ef54540de4bef9ee2439c7ed833b1ee2439c74a8fdb208a18740b489f497db00b4ae04be1a1d23dd428790f297bb30dc1c94bdb84e201f25ecd2ff190d2ede0d5819f23b52e3e00a954e97132ebc5da855f13e12ae6097910915712e160c285848bef17dc95d8aba970331ec3238c7c837716d40dd4b73876a4b7a302c01d28ee18125aec26b00f92d5e02b896c8e9310143a44b4983c245ea563cac728292d061368908888f5a0c06c80dd088d2cde92a8e9086a7439c862835321bd262e0d4898a965b092c1208e66965703d49bd4b1dabf6150a584d0b721ce0cdc7ed475387761d4a14aced705292bce2b38aa095e3099412c8e6894cb1a445a349e5a9a65aaa4c2ca65233212fc25d898489f3279427c4aeda4d62b84267443da672109421e458fa9a6163ca654aeb84ee0e34a0a44adac262bcc25d9630868f263c73f834709592ba61a59434863f0c7c1238fce8ea72e8c5d68b9517561d4c8a94ae5a432046eaac8119023626a21ddcb8f172a0eec53c4ad9acc22fbc5814ad1881e47d4a0a4ac7a6725a9c1684abf845a09da558cab1251a4382558d6651e1212047874aafa8fe39124e7cfbd139d2ab613b838d2d552a9613b83988b1f050c0a2858e951b3b147ed90e304be3a52545cfdf21de097c74b409f813e38ba53dcc1719360f4c54f4a6d81ae502a532d19d18c12976377846e94b71a4496d4a47835a06840f34a3180264fc250fc73f09a916464f78b41175a2e545268b8086b3470c1ac45898b222edc2c48bb8872f0e5c50bd1f503f5169e2cc8aac882f169c20b45918b3216445e643218642440a505d6790d050c861909037063a442a4b5c12106210f2e75483cb12d528260d48b5c940349c475d84931c710da6500836906ea0d745fc4a0186d22f741b18c38849b16741268ccc86d32ebc5cc836917090c6e500833306363dfa500cf930632441a366c67f0d9927ee93d8e5e93bf516c0f38abf01ae009a337d59b0cdd0a769e88a010539275657d83cd16710bfe17f8be49397124475c49bd97b657146108bae936f025459b49af9d2a3f6c87191ef218926b65f08e34931b07945584979931a26b44bc8a1a935b0dec1b98c4c9327524cab0498d975e2e6c1c089f692f30dd4532494d92f225342468bf69317050c0ce945b004d25e688e913108ea44924b9c72d259925a6139806a8ab72974533855b14d9258e1eb83c9185524b629f85491259253688c847b222509864e3855f1611095612a82611ccd2516741898a928718943e44561975e15842b289f68adb3a940b48f8880d701ac3a1856c81d303a44fd4935928602d4059893492872a94057898c8adb15b4abc806a927727ec4e3456d8ada01ac3a38ceb271915b6003856d0cbe24ec04c806b0e8e197c675833f13f60fac4e3493b87d625044ad893b0d3124f623a90da926f19ec63f456d80d61d1c2b6806b0cbe1d1c003893707d644d46758aef138e2c4484e8fd1213e0f242b28ce4926f24dc035493b8dea05b44ea49378e8e33ac3d4472b8e56173a499c44b2d065232441cad9175e156c56d487b9fb63a5412d90a4849f093c441887b1ddd24c631292a285af037416b492d8fb2150a48dcce51cb50dbe1b7909e91c7002c52d47cf9d36396c15d8e3280df00c403747bf945e191c51841f183e228fa367d539184d1b263f886ef284d1af66198d148d0b47848c744738cfa46b2237c6cf0bce1b2221ac1f507ed085e10b864887b3001c85243798cfa42b2124d19525a907c633d8a4281071cac88f406b80d658bc0358fb100d6085c00380831fa101ae239800700d6161c0f889c7161a07dc39e8b1304920f6438086430e8a2bbc1bc8b0e87b307c44e38b0d0ac62c1c003806b0a6a27ea0f8c00700d6161c0f887010c8624b44f78bab03ee1d1439e8b9529ba2eb45d883798cf621b43998db883e31be41f5406b80d607c45f6408381063fd4518837913dd0d7e8fa91c90a9507c632f806b88e601ac35c835f25ce2b544e38b0d161e158c39e8b070e8a2c4c577867b0f7e07c458594a714dd0d7e1f586f900d508de35e82372a5e057c2a8406b80d60d7cb17892d1f610d7e035835f07b1020e0418b1086bf2e7cb178fb108de3fd41af83791416577490091f52aa65a9c953933880d71c041ec868508e61cf421a87cf11c6258c4f78bb100d624c2471c00712361f3e003873d1626238c58744358e7a11cc1ec87cf086a2eac4f78bb1175a158c33d8ba722621d14ae594a707dd24c67568ea70e1a3aaa496c0071237085c7e848e38cf642b23ffc31b1f9d1a1677686848f9f1d1439e80070e023bb41ec83ef113a06cc8c594c30f230344acd4125824a0ec22e4c5c91fed0f663ff83d91f62001c3c843d98ffe0f6467587cf0ffe31d467548bd82420c4a3ffc70108e63bb4a2a87a9800e25ca3c8d1a3213911ce3a284728adb33ac49844b1a7be507c2b643d987b21d04344892288df2e7cb178fb10d7a3fd41bc87a887b311cc49843cb897e12ec4b443ad875a0ebc14293a685c7464c17143bf8a8e1ffa107c46f137a083c3c840858cfa021209ac135026626da160c2c1172e29ec1e98bbc874b0d341d281e6876f)) (q (ReplayFast.packedGroup 6 0xedc11f8abf27b242347478f6b217e2fb47e948cb982a0f3c54e4841879e2a5a28fcc17153e32344658c9a887b19f462942d78d12037c5ad8e4d05ae39442409433087a147c7af4125824a57ac5504187a44e264a092c841076e2a841c68baf071204944968187157e4f6455c8abb8e421a2255cd6630a862492550c1870d121d044f2c9610725049642081870c5222ec71d89e52bd604924f2c187108222d481f91351a0926d60fb81fd13d9264e4f28276925b55e40c348418566061a050c34d01411f0697f8161014302840f344e9972a2e8c4f78bad174a07d447442f38ace042a16cc7c119a619ec66741f1a6f207c20c3c23f04ee08440c382050e8a0e2417982dd00c219040689611108224b43a094a925662a8455d8129149a04844b58ccd13262db4a0384e9136a14fc16c888d25d22ae40038cae95770844102806129522a841db89b49543034402280c513ce111a4dac0071e822aea179c1870712081413b82f302020e9e166918a85e7061c1c482050e8a03d4496874705e6397c5a48e6885e7061c102892d0e8e03d41c4874504ee4acc17983a6925b10140c3491b8a7a07ea470cdb912363dbc67288e1218122562f8862d2a665aaa2fecaa11532157c4da443da072407c736804d0f090b5e8b788952035061e0c387431d5203f413b8211072657fc11989a92a162d4413b823f018a011400389d51e822e8c5d6867d0ef9061e75480fd01ea09dc1088187087a0e3439e82d700c22bac22394a913ce1ee406280451e3e24b45ad8413174d0b5e07e80f504ee133459585fd26720bcc16b45fda83e397a21ec18704ee46841d3c3b71f610bce6668a4d131246544c941879d5203f407a827704220bcc030840f13ce0fbc39e8ea901fa0bcc13b840f00c203d410889e707de0f941c991a1068257fc00389a90e4a275471e81870b290bce75480fd01ea09dc10882f30bfa08bc959873d07de54ec1d3950716da10f49c085808bfb03f407a873d07de2d3c0d195ff155a17ec2fe873d24f65344a5d4ea992463aa41c6827728ea462c166873d169d3aa613b800713aa2ebc7a486ef1cf513e62a181b10d1a13e2579c00722f205c23a7c9b515e62a72205c40b009a1d3a752cbc5178e19e45d94ea395ce4fba74bd29f172d2ec65d88bad0cf22e8a73bc3a314992cb65968e769d230ebc4494e799cf259fa744cb5b2179399e63d8c0f0dc2399c62c4e8594de2a843238a9e97032e045834e839f124454286912685df0bbc13e4e7d85b6397c37480bd060e4f9a734d27b017a18044b54e679146319a1e1c3c3203939967d691f29ca708440308026950f168c5434899a27e453c44c900c9ca33b2c81a917511c2460a726d1731d8e40b4470917c9c7318ac3e44e378d1e4b72370cc590cfa31ea1d4c5f10dc1028605083a90ab222f2221c44326a138ce54f8a9d09762a4a666c3a9149929fe1e483d5151124864908ccd14fd24865de8921177101be01893ad00dd38b67c08fee8af74e8c856913304b23ffa051c57b01450cb6196886695fb2e6c1e78a8092bf257ca6b4af1895e45c425646c78c1e1b1a542caf115f929fe54285a117a5165653f85949c572a7460a899b1915386643a878725c92f365ff91808b2b2a045e685951771100e86590f92132100c7bc477da19633947f144b18efa12c48b54dd78902432a1b2c00706ca462a68ad2351faa184c8644abb975e36e43778d1489cf007c2738aba9b733f8467290c89a2b43346728fe493134d444c44d09a1c6451c8674d05934622da67cd30713e533c618e8f66983f08b493549a799da269a5ebc611083527568d08cec8b4f38b45eb85a7183d16362c6859f13a9169e2d38e2c848f3dac1238fd29237246c7484a098186010c50449a7934e3f547b69143211d269e67289a71fc9337e1e4944a934f33944d38f4e97ff001c6764bcb979615745e9487ba18a14647b842578ba217542eb8cde84ab21ec12a825684c733c41318bfe99e3438c7ed825d21491c4e35f871295fb2bf47644cdb80860532624cfdb216e0cd47b849d58b1a162c62445cf93aa2b6a274c4e90b9d33362cf85ab150132b65cb880d17710e061c08bae8b37166c5e18bd30b4a2ee22cdccad1766166c5de4cad8b32167c5e343e38e4e0f8a654c531288d329e3b1800b00e5229e97688a68c0b50343024ca587ba4c12628c5352a3d0b360f182cc989b085483b4879842621e20c1c0190305036606c82d48d8302e4360429b80f60a6a3d1ce1927b90176108805c83b7076c82643cd879a515a389c3cd0e25130666d84c10f450c5619591c506292dc63478b7098734584a1990289133238475844c1898222625fed2f703812eee0a28143004d29de101869486a70d4c7ed40c98c1e145c06449a38cda448497c42d7887a268c77d421d843a0b5a4a7c94f216d17260b5816d1ca104961888125061d0a9615285c92101298676b941e91cb0e6403545618ac224ba2e4c2b7053e3bf2152ceeb1f920a9480442d391ca0b4a19cc58b14c10cb65fe87ea86570ce453b832b195a3d52195c32d06563d8219cc5c91ca6400419c8f5297072e0c89643eb87d64a8c1274b838de61bd48bf4b43a4024602199c333168529de197832906623e4a18dc31b21f50cce1998f7b065642fa199c32d06663daa1c0ca77070226c25a1d09d215e) (q (ReplayFast.packedGroup 6 0xb1c03d807901f236ac01386030caa204c93689830e7a0cac3d1857d24750cae16d86070c06084c2a781e107660cac0dc91cb1b310cae1f482da858f08546d58b7a83d3034c01280f92702204c7928982804b01f414b81e9004a204c4c182c709da3c92163c6550ca649b43e5929b0cd6462a0f4c0d3020e07a414b807d04e209bc38b83570e8a190c1638b7b078a0cacaa1938c86570a5c39e807d04e20a5c3a2826f24d61c5c1ab864301a6041c0f482c716f60f1437c807d16f6034c08381ff0e8a24041f787b9065656cc1ef43c599ce5152163c8eb05b61f5433887670cde1ca446c83c5058d19be16d83b5119a1a44a3d429780fa09bc57082970e0a515436d85bf00fa01ec1dd84ad01a619bc8c58e5f01f253e40f38b9f1b561a32337c0d3283e12a21ddcaa329910a5e382945527f216fc03e826f01f613349358007052e2fc40a0429780fa09bc2df80fb0e0a515413883bb271a0a5caa991ac8777001c03e826f0b7e133493580fb0e0a51549fc8c2d04e231d43a08b5b1e2e3f8c1509071051e0a441ee801f257a24641dd45e9916e483c8c545bf8e861c14a2a865f0e0a16fc33782710e8e4fe403d81270bd119be1038f2124ca566c8c545bf8cbe09c43a3826f01f619bc9c682972aa616fa337c4cb01f64fe41b245bf973e197c1388747190e1cfc382868300f64fe42df80fb26de17a693c80c50132001c34c83b9257255222dfc7472be60d942a8d549271912e631e8c0688b331844be84b918ad112e02b9356887b11042a84413aaf213521d7c6cf0cfe10f21d3d475020203444494385aca6432a004c0c912c2032437f8008856706cc5724009875e00241598385074e1cbc0da8104874f00240828385056607fc00480c90e8a0ebc0ce95bf22723ff4256800729ba42da1c2c2b300120ebc0d98104856700241d789d30209002600480c90e8607fc15995de864301c49448f00856700240ff83af008603d40ed80b90366478416d8027028f465413b400981921d141d7823f15ca1d0c1598008808f138c14c4009829613ec37580df099a125439e87b9008e2d6c79891552276455c75a860f006a10843c287eb0fda0024025804d0fee214c82a914124fa323c2f4895f08b24512023c2db1846052c06f8acb008e14cc8e881471eb252fc2f88f5d0532112c1908898856703243a288fa838b26d44fb81f5173503260648c310192104c0e281ff2986033415941c5875e0324209826d15c224040e242b3ac22071638281878522462a064c4130192203c0e282050712061a0e2c0c90d12104c0e282b303fe534c39081c085670ebc48080c907262afc9b181c5082622da0e2c2b301930ebc064814b03fe104caef8413124603243a384132c7a09dc1d794f1076a1f148d081c510e613a462c8c630d8639ea0e2c7570e7e52ea064c0c90826248a064c41328ea534c1d7827704220324a3685bf2985032613b8413075e08fc1d387090e7e19bc44a81c507122afc1a5941f0e4a21cc6888385141e39ec0648f48838b0e4c16681c4912b24042028393157e0a442f9842a8cdf104c8c543a784ee104ca3a94d307de08141c483a703cd16fe0668bba8827104c16d83af0b7e19bc4e98ad30d1202e439f95bf114e2eec9ba466f8b7e104c1d789d3017207fc56980432b7e536c4538c4d1d22397a2dfc41305b60ebc02180f501fa2b940ed81e70172470c34683930e8e2e7a209c2df075f049437f83ae87bf104c9ec90bc875f049461883af1246049438283af04da0f7c570927a87bf1c14a2a8e5e875f04942df83af0cde1d1491383df0e0a1bc4147918a8cdf049433786ff0de119be1d781250b7e09b439f873d2bbe07fc1f2839323160e8c97f8bcc875f04942df94752ce60ebc1028745244e1c14337918a875f04942df947529a60ed41ad8b4f07de077c06981bd2bbe170491083ae8b7f101409286ff024a225437887050b7e4afc9ba85430a7e500c57948958726049436d85bf01ea225405d80b923861eca44ac26d01fa03d41c983e5074a30f22dfd2bf076a0d6c39a85bf075f001c1d745bf8b7e54ec2a14735840e034c265810887774dd4afe8b9e875f3d0473343858e7a0bb216bca2f097628b2092c125020a04941d782d70e7e02ec0ff823f04ee4cbcadf94db02121d0410891390dd204341c2890d0b8a1cf4003827713aa15821c2c73f031206e41f08ae9000e33b49d990e717f23dc41c28fda87631cd48e842d7875e1a240ff812504ee042416b83bb05ae04941d781ff0212536c9978689017639f216bc125265e0ebc0ff95bf2272536c13b8689047e0d6c1da81b907621d141c68aeb112a47b416b8bff02520c142a08595800e399a1d8c3af0372049455e8748875f0ec439e83ae87770b3472f43af8b2a0ec40928277265e1d048d08393075e0edc1dd892c8b2b0ec439e85948ea70264995459587621c8c13b8125265e0ec411f875307120d2c11693470132507c392926d0b061cfc0628007008a33b48bc8595276630e23a9c40507250ec60928753152e264c1c49243245e09dc9979435059a0ec24c9ca970ea6049413b81290f721a245a48e790a7e223463d4753824a264c54b81250f720edc1ad932f125a0e4c3a183af0ea52d26344804515730314550c0991cbd2a5e09283ef13271d1492187472b7e0b748bd492d8682) (ReplayFast.packedGroup 6 0x1e6a4f2c11b231d2786197825b27c104ee0b4813a93b719fcb2249d58b8a16f44bd46cd81f61a749ab450f86761854353850f038e206443786cc8507149497741378f32211c3cd803706761a9c1418136939f14cc0a546c183fe1b0202cc89900b126ee0188caa89cf005427349b5871a01f206bc0d72d1d262e20c91788bef2ab413e41838026060a1f5c23f07d505260a485f685bb0b7413e47678086262a1a3c767068d269e575827c934b07fc4f3496b9da6462a360c2110d81222616d8bfc863f0ed418f43ad85b60eb242cc88905210d9673d836510b1036e147829301b62222373c393157e0e62174d57905d119b6004839085d31a24373874113ca19b44c989a50d121b9c3a088112b364d9403e826b14c2203c1748933895212b2174c07d1022566c1c6826b2bba24cc17489389023204403e46e78d121d044b589a5004a1c044c989a72cda0094336828f13764a0c77495032b0627ac37349a7934a00944b58701137a3ec467b83c9000e42741d181f2934b264c4d246e78dce05c24d2c66d28aa1a244b58105106613b49b29243072d264e0928e3a92db49ac26642e9ab0e0ba24b5c6271c750a9626a82a492bf48dc936488f919e0dcc1bd95db0e8a223a4aed4030aee180424f84f7294a4e02028c0fb00a1254e91c8df6929b321462d8679191124f607d804180824c02496c68d2a69245611f807c91d700f4a7548e3862e1b0a46cc02f00e1230e0038f7a80a325b4a3c805100a606c2460cba306e6288a45fc043018122b6246893c914f2fec1b38c3a867322fc2cf8338914306d439745bfa49a4a24663405592da01542df489981a20b1a44ace971771222e84c83171fc521e643c8b390b262c6243cc58b118120ee00483989067002413e482182d2245209bc6a72705019e0058067026d202e2918faa8f97096c1978aaa8f470d041c347858c3a00bc198825b04311dd637d895c8e4303ec5ab46db8c3e52ca137c26f00f901be471806e8da315dc21246cf82d2146444546c3800e426a34ecc2303b7014400881db0352476a25ec95321fa12f2196d0f51d360cb4869458f85b6163a342c6d10f9519be4a68c58862719bca3983128cdf2fdc0e14655acc6269a329c5d50ba632e2031c39300c60e622f4c967168a2f040bacbc502ea2e422f1c833084516fe13a807c8b2f470c14a445f85b62cf48d74125aaf2049426a4155984a02d454741259576560409285970c4e00240aa41258b2e049431486270bf217d4257867101f603fc07b807d1f2a09ac2a180071dbe117c1c98bd9117a0d349798b8a88bf0e3416a896b14e233b422f8b99178a2dcc5a24597824a189c31084ed01fe03dc7ca8558824b049434443978e7a0e62092c125082617e42cb81250b7e104c0ff872303810496ac084130c4e18842fc868901f602ec05c84ed024a2b4c39e80fb0012276c4d441258c42104c07d84ed0d121cfc2df95810c52189c2fc85f50a8604942f1817d02ee13dc39e83968bc702e405d883b135116fe20986270c4217e42f886890e7e17142df81a501f602ec05c89a909da1a3400494fb139d16fe20985f30b7e0344acd85e88b7f1a2420985c50b7e5a340ff85b5020116fe20981ff0bf2078c2be81008b2f534c2bed2a500f9156600384ef8e021a72276c27d00d5031e59680c687d3098c85284b51a110f7e0da8684878b133c2f1413f8d52043c09f43b38d1e12cc450438380fa01aa1abc66b13490c3603e8104858f01f40844297836a2b9214ac0f503b626a20f4c03f0086534c10294752272165c08240c98e8a1b7c0644179874e462a052d18b05d6325c186407f861a0c3c00f8558804b01f403d82970caa474414a8025014a07a414b87450fa100962df80a5133e0d5c0bc80a503d2009407d84af00fa09bc13886432aa60b1c93583b300fe1a441c1407f80fe28fa1d9cb4d06ce27821c1c00710be20821abc0a5052e1d142df832b8656230c612432b83fa295a0bcc671014a07a401284af00fa0a5c3a285bf04de0a5419584cd1426280c935835d02f10cae14a80a503d20a5c3a282fe8617309451e837317710a5603e826f04e2554c05285bf133d0296052802501f6462c344873d052d06160038140814b01f403d807904de0a5c3298655004a16fc2668295042603fc07d80a50df2260c39e832b10e6061495287a3170a0e0c42f895e830b172c0c292e8852b12e405241e9804a01f413882970caa07a2052c21311fe1be4052929b052a1094013830b09dd0cae4c78878858f00942df84cc83d303ec53a8e3b2719009603e85bf052e00940f486550ca60b1c25691b710f21cf44c742c7895a53220f4c2970df207a4012807d052e16fc13884ad0e8a0b1c19588ad00f90cae1da8901010e13a2163c2c7013212b4003894e858f0b6c03e949516f507a607c80f3004a01f414b85bf04de01e403d84ad03d21cf434482c705b64a948288ae11cd20ee2163c689095a02e419f81b903461dd407980b901f201f45bd9381060a15048298007101507a601285bf095a03cc05c80f900fa09bc03d827118520b1c16a848b06561c6c0f4432bacea4f9c39483b8858f0a5c01285bf00fa09bc13880f30d1202e403e807b185212b407c8745091607a41da833f1c5a13a20f4c0b900fa0b6c9528ae11c9e0ee2012c07d052e1d14329802503d2)))) (q (q (ReplayFast.packedGroup 6 0x46dc7f694c888e34d7c27195b882eb2d140ba896688d33a6c0b38f7888a7001c7f082b921e911362f9862113f6248a21dc9f106ba280a206c5a316410d8e07b8126826b06241b18a37026a27c21b1c12f02622eca183c015060e35ca1aac73f0e7a4dd2095c12b0b06268219fc23f00fa3ef2176c7271cfe0b7637c946e857f04747cb428ba6d2507c2524249804a0412112c0071ed508265968b3a81974f8ca22855f1e0100a653f8b95079e29e2010c007019e03cc06880f5019a037c0148791051a507c0108eed0412032c13986ff001208941d182810e7e1d041c9828b008a45e43d782ed079242f482090b71d1e26ac8584225804200a43c880d101e6033477680cb04e61bfc0048601283e0a3400380f5257a1cfc3a0967507264bfca928b7c819700a43c880211dda0794166826d06aa034406980290f2203340108eed04da0b3411f941f051a001c06780f503be0e8c14587a9080e01148bc80cb2a9242dc65a8743111d082606880290f2203340108eed283e0a3400380f503ca3f6c7f18fd908e20824166826d06aa0e8c0658fd284131e44776800701e6396c7d9804b01ea3f6c068941f1fb211c43c8860101a607940ef80df047e09ccaeb86ff00123f549f793fd0a562f242a6892a819703440f18029019a393c010828d0f22033c0ef8249059a09b414587a9080e02ec3dc80598e7a5522010c0290f2217ec068941f000e033c07980f5019a077c0f180a9044a00847ed8fe31fb23f8434b84710196393c10480590fa60b32104c0f31339032e06680d1019e089413f800701a60ed419f82bf04ee1eac56795e51645008600382130412033406880f3019e00a411287910cc6507c146827f01ea36d406980211a423a6c74c8e951d260ae434b840d1d1e0e8c19f8e8b04ee39cc5678b230c6e53bc065849910a21edc3bf86ad0d561cea109c6190c2643d2010c0290f2217ec00380f301a203d406681df03c6084c1b18021009a012c869904900b20cfc13e85f705ba4684727402181ea001c014821306c6439401780cd01a203cc067822501be01c4010875c86c70344066828d000e03cc07a80df05720d8c85b83a3067e424c822962d147e0c8c3bb90c51ee206cc5244363857200bc3c885fb000e034406681df03c6037c34b89d9098e0d8c72790b3208201647df827c86c7033406880cf044a507c003833f04ee295c821433f8f2217ec06881df03c6016441985f7067d084e06680d101e6033c01482250f2217ec146800701a603d40ef90f521c60ae485d83a30426013402590d1208e113402c907310660cfe38f8fc6844b08fc2298fbc8427425c06f921d2bae3acc19290c90366052c29b90f6804320643a6802f00521e4430085f30bf6198c068941f0426001c06780f301a603d40ef81e301be097c038921d0ec21d9442e87f510b6089402286e9021a0cfc86d867321a611342a28021249a412402c82cd106617dc0c891f4804317cc37586ef21f24ff40c8932721e243ac27d8020867f097c01787910c0217cc33180d1283e001c06780f3019a037c15c869713b2193c19f8681090e11c406290d7037242d219fc6eb000e1c2435f86dd1066114c8254225a2f2521486586970d02193c38486bf0dd61b748664029800e03cc06980d101ea077c06f83b912b600a419f894106c60164a9785fb1cc60134112802f04be131c03886970eba1d34339923f21b5089601480d106c654bc73180f503be01642fd83b9067e250400380d3019a037c7f18fc10d2e08942348fd886c703cc4ad80f507720cfc4a080291cbe001c06f8fbd07b6082c31b804b06c63f8c7e095d70d2e1834a3386670daa231c46289d910a201143bf86e9005a3d3c90b811f1f9e1abc7ee4363809618dc06f802f0c2601c4b16875d0eca473c42d8e450c9a0d043758363072a1a6219fc02901e6256c07a83b9000e034c06880cd03be078c06f824907b6012c5e48e63067e1434017824500e21d743a6843b20d20a8c86d450d9fc63f64238866887b7001c44f433f88d20654035402981e6256c07a83b91cbe001c06980cd01be08fc19f802916361b541ed9179090612042338fe31ef239d430f857721d614343e594530d32012c136904887b708fc0038af300960f6c58c8f4e96374afc014ce5f047e03cc06980f501be09dc4198029037239d4b53895b0772398c02693b5000e345436a848129d100a672f80f312b6250411f800701a207940ef81e301be255458d8029008a398c59d8d150daa0134596d4530aae0c8258dc27d04ee0b747df9346963308fc003861f2a5205b434c826d22bd2bceaeb94e90c3e3f8a575c61d15d30cec4f349f58c3227d2495d1ad157a24aa55fc025019a01f42198b7a9233246451881b70a71293e82490f121d6426486984fd149d2ab678b80e721c9064629595a0831f063c7c88ed903223ea2555c5370dbd20f67cc81691d7503ae02586ef2d624a243c140e581ca03ac7a2478384a620f231cc04d0c72092c3c1418f9556063c0c58f4695573cc40c69150954704447324a9783163c3a538c1691d1d0c8602683208cb3203c32c4a5788e22c6a51fc04b04a600c4a8e89d8947b1cfc25642cb8d220b2a2e1c6b31da110be72b8525085e004c00a85c293b7186440c886f13b5046e0da811b1f2d283e04c921293cf00dc3bd93e1194e) (ReplayFast.packedGroup 6 0xa242358125157618b430d85170c1a353c23a80ab24e634f2055c5d30ba21fac3f887f7106a1dac05585ac8c8f17542e886ef0ad2221c5eb462d8ea2351a314d413087111ae6a58ded0c36145c30642a18c5a0a241b48d49006637ac1508abb1c150a863238d810e1223d409293b105423682215c5d50ba211aa08bc0071a8102ae69f8709276100ce1448369006618b405581171b12515434481c78e7a1c1208bc33b022e1dec11f80071d9a36ea09dc0071b75045e3cc88470f2a1fdc96984fb0c5222d43448e3b0e1211bc37587051c1a1dac6d340ab81565af469d40ab8c5210ac6ab8e3b0542356a019d6bd006602360038d5c80670a241b4862d25a613ec31493cb0ba61744019808d0276045c6c080ab1b0d04ee2e985d11a5a34cc055c47d0155045e19d84fb08ae1e6c3c381171c16063409d41178ba61e543cc88470fee175c047845d0bda0e6a046cd491a7a346422b87950fee1dac71d8d3e80670a241b4862d25a613ec8d886292796183cb4f80331a7a35343338d18806718a414485d3011a19a40e380331046045c6c046698c1e361412f833b02d2279a019c5d3038e208c40e87890f3a201c01984570ed635ec76d8d748ccf04dc22b462d86d218b4156cd4b1b060ab46da46478ba6174451c848f0a3a59aa316c66b024a1a1a046c08d1a61183623c8069100639ba2fbd4b10af34844a02446b8d9252c21eec8370b610da60038db506d248dca2483dd0ba203ec26588331a4636ec6bb825f16190da689a8369088f001c6d6436986d20fa60038db086d30f741f480fb05120da40038d231b361dac3fb87eb13850fa689a88f51bda0a241f4851d0a16148c6fd88f32c8e35a21f4c3691b461dac40488350d121c241f48dfb241e377414f8d8287d3174c2e884750b590f7600384131b690da64c98349800e36d219ec61729310c6e2eb85d52d850b3e23b8454855703ec4754289800e3702120c5d70baa0904844423184620412143c23f00fa0d6c03542858e1a144c46f427b9ff212447ff41bf82f60f740df40d594a2384455a40c981aa032458342318d1205fe0108108819331ec064817f050a08c413d428583fa07d4528427b944e03240bf8c79000e0fdc3f2883f04f631fc39e8c9484f70cf462c417f819203545b2817f04630df4513417f82fe31ec11881f5144d08c600383f70fc6212c633868f0dc2316425986a082ff132c103889881ab03245b280d5000e05fa0c1c9a5298505fe0c1817f0d720fe463d8a27086a1f843ef87c7109208c45f3815304f60e4c37e8ba7079209dc10d83490e624aa439e8c7e84f705fc0c1823117ce289c21a87e110fa1f1c35c828518fa4e4413d9396850b05fc63d92b305d242b439e893684630fe460f8ba70792399a0c1cf2710224f24012817f047e42ac84f861103062b847e8821b00762f9c513842107fa054c46887ed0fc2214c3e3927d0c660d220c1c3c9174d05fe793828681ab2d9406483f9119a05fc11880d50492001c142835b1e4e060a142c0d1050a49ac16784ad05d25322142c10516ba4294256933905d24e3206ac8cd01922d94142800701aa05fc1188ae1045a002414482872c864292144d33905d20a1c91e94b7140e3162142c8cd01922d9457080f91e4e034406a807b029e2d74a548b7b02420a1c1938ba6846303540bf925900f603446748f2082ff035432383f9095e05fc2658231050a3c9c15580070cfa0a240fa836711d22fca144c9b91c6e2912143c60d140a0d744f94285946e0dcc5d9423182fe191c265800707f2399a0bfc64701aa05fc0048b5d12d905fe0bf80d1047e001c9598ae105d208bc9c68fd125de03f4915909f113a33920bfc4af07f23c9c1b485f7000e4a7c39e857881ab034416a817f01aa07fc1fc8231050a536c932934d265a00945ae81b3298e0f9c51e800717060fa2142c22f02fe035406883f9050a530c4d284471df625bca83428582fe035495280fb03fe03440f381ff01a20fe42ac83e70e4a52820c1c70106d105fe57081ff01a2156406a8647045a29340c181bb001205fa0ddc1ff254a03ec0dd418383fe03441168a4d0ab2536c5ae817f86362e9a06ac1ff01a205ec570822f02fe03542ac93bb12a105fe570822f03fe03441fc83e10306530c05c81b916da1a240bf9381050e0b8c2358009045a0fe4601829d0cdd060e0ff80d10ab20f841fc862d051202e414292652a1a060c99c84650b6e1332316c1ff01a2199c570802504622dec090938125660ba4143862d0d6e1822333c07b0851198e00482728c8f2b841fc8c0110820354323864d87920f445e3464783fe03443609675298604845bd460d86ce2f9a2bcc3f90af20d9c54388a68af315e452a45f797ea2942064cb65181e081406885590e8a03222acc36b007e010c08040c9981e289c2fb87410dbe034410285590c1a03241ca8647059e001c05087c1115e1f9c5df46478d120d2c00388af1d4a05a474d460d8e8e24bc003889c8ab31b7c068802505aa2d742ac45f78e821b7cacc88c28b070094004865e8a1b001c33d92088a13191c43b44c797c2131c7b9850711850e7646e8fa311850c9e193839d11860c8c361439d864a21521b6ce8d1fa242bc017861d073a086485387992452211c1b644c797c2142429090ec87573a548738f711fb6437c30e83aa8933)) (q (ReplayFast.packedGroup 6 0x382a150c2890c36108c3f888350fd61fdc01985d30ba214cc2d68e0f0e221dac6f293431b5107b6141816501da00c414481ed00660a246b685331ae105962858283011200cc14485d30ba2351c6fa8df10e1a059441882a082cb02246a38289006637d41418df10e1a142c2e985d102ca0a8626285b082cb0a240198df5050637c41218deb0112351c285883710ea059493b81b30bc50596144874d03a600cc6fa82831be2090c6f5870d01da175c2e88d6302ca37a424e854319b21cfc66e41658bae1754026843f0bd611fc44240ed8a160a0c0448033051203b46a38df51be234a40b2824311d637aa121c47b0edd059607682830b0503b614485170a1e142c00e828300660a240768e251a6605946b68d87007610bc705809b24ee06cc0ce81a90e5e3784922870f066e050c5e3416580660a0c71281d3051200e42178e0b01363c0c6ff85f71c4605946c986c10e9a1fac40540ed8a1e074c019828901da34dc6c5803b085638a40b28bdb0542365c6ea8e0304860cc431d88d708ea383a076c2890c36123407688350fe2106a287c289050602246a7851d0b7200ec69e450b85060a24287850b0c1a178428e86148bc317840e94615811200cc1448d531a32123401286471aa118360e980891a9e03ec699450f8506143c22345e38f2635f22c1c2690511143e28785e28a67186c299450f8512145c01882890baa17444e1850f08561fc40b6882b106a15a437580ed1ba2160c71140ed891a03b22f1c033000e36fa2f0c0fb0a4516e6144861b011200cc6a98d4f0a6712342f180ec8a17074c0448d4701f634a2055c09b013202aa23fc33b1af90a0e1418446852f346c6b88d67063611dc001428388fe0a0c0e9850b052e14cc14485cd0b7234b40f68d668b9b00c401c8d1a8b730a2428b85d50ba210ac3b494b10fe220ac2b486f30b7207b43168d6b1ac2500c00481948a1711fc14185330a1634b494285b98b72346a051c49d0972028c26685e128b516e61448517007210ac69a81d30baa174440587690fd61fc4698874d105615dca018569249217cc37586f3093a349c69586c12d32347a285c1d3051200c44e181ed0fd61da43a6831b0a1616e46b394811ad516e694288288a670a2428b80330a4600c40f6842f0ed21ed2291c0071a45143e28b85d50ba223dc4e1450b9bf24a146b244d78bae17542e8856b104a20ac3a687f10c5111fe0e980510507022401982891aa6351c1418d3b0072148c2178d4908fe1b4469f82a31a7907b629185d50ba207b44e1447f81120a246a38d3b00721da46a6442f859e200caab4283811234f404482831a9a14a40198d53057253c46a24283807602240198d530512142c4278e2713b61d5419887f11a86270c2158d1917b635420e9c28903a6146c6b480891a96074c21782890a02591c47941d3885e02246a58033198a0a240e98ded008a0a0c4798e27103a2064403886f25de14cc6b492031bba283c0dc8da30ed652dc47a4283885e02246a581d3050637b20e9c42f0b0e0a240198cc50c2a02246a585d303a617446c1803b08fe23cc26b84230fd61fdc16782b911ea37742bb81b9000e2aa466193230e8e302a26bc47f11e611dc47a86d10546368a23fc03b0ba6389c427850f13b635a419283371b8a485c6ee442f851200cc6628dfb0d5610bc6f6848d01da20d43f892731b0510be6fd86ab0066331414480891a96011423f8d6908521c342e991ed0be217cc3128e071b060cec26b847b0a1e23d4479923b09c61a6421788e7280234ba26bc70d01da20dc43a8a5c88ff02246a58dfb0d5600cc66282890e1a11fc29688f30d4e389c40c886f0d8e4afc703447f8e1a46443128e071b0610bc9968d2e885f1bbc2ea85d104be15a4415882710ae21c44484089811200cc66282bb1b0502261448681085e00d4248884f01121b0a1f4c5d318b9022614486810d3e10bc01a86150922108c3f888350cde0aec6c382890d021a7c2178615092218341f485d3011110be340847f088e16e435684d7085e1a7c34082890baa1744386849305760aa46ba84250d921cfc2e645b988fe1a042dc86ad857636022dcc44708fe1a7c34082890baa174460986dd0dc21ab4398854b1976124c2dc8dff051214f4a08873a8b7317542e885b90da91cc6609937d0e611ab62ea9221265a32fc70e86ad1a611cc639f87310d011cee34c8e228e6317544a646e18ba6175437086530cfa33f2370cc130a951b763fe8755106a389c337842f857610ba36acd030cf233fa364ccb709c633022e6c5cd1961095e2eb85d104ae138c66c447f8d3e0a24340847f088d17362e985d50ba232ec2718cc288ff175c2e688090eaa389c23f86c9057636142928c588d9311fc2eb85cd101220d407682bb1b0d1a7e14484fb0d561a7c28b8cd70f8a37c234fc6810512145c36496bf0d3d1b2628d82bb1aad1b0e0038db68d83175c2ea89708d5b4f8c6fe46ab8a260a2234cc5d50ba21bbca1694048d0300cc6c58033100919ce29687c8854300cc14482a11c52145c2ea85d129621fac3f8874d10560c6c2b48d370de62f6c6ea466f892603b2333c2651b5918b62ea85d11ade377c6e6442f9b02361c2178d84867b15e419e446b8bae174c2ea8ca11946138c64f43698a2e0a22150c517085502ae6ce876b1bd500ce150803306d2) (q (ReplayFast.packedGroup 6 0x10dc21c85e5282501a600a80331b8a0afc6fd40358016179c5c98438802b090c1a485df00d2045c00a8369006a35b424783e880d30da401a83dd00d2005408b8033031635bc0768d7110d21fac3a683471aca0c6c3608d1b04de35621a3c369006a045c00a8d6d091e01a41a4849d068d062e08b801506d200d46b6848f07ba01a41a485d70baa107462c8d6508e212746344035822e005401a849104860d241a384cb03150d1e1ee8369002a10642eb8c9f08d614ea0c5c117002a00d424883dd00d20d24267849d03160d1c62c418b822e005401a849104861d1c605800706d217543298cbd066e062c55343478ba611c462e403580d200cc20f835707ba045c00a80350ba617441a38e251c520f8c2168088883f0f7403480150066174c2e880ed068e38941f1843c883b00543088117006a15e420f43dd86d2063400a406986d200542138069031b14642888d6c80d3045c213842b031a01a43fb87eb083a00520c6c42708560da400a81170ba617447058d6707ba063421ec5af106a1fc43f444278692177c12143dd86d2005428c8d668487174462f8117016a0f742e88a9c8317045c0078739031a062c6ff824325910f8e1b481171ae2063471243dd8ba20f741f1834718bd0f8e1b483dd038600cc2e985d10c4e1ca4345866b25a211021eec5d30ba2322c01983dd0b760f8a1eec5d11aaa16ec62f8369002a106408b85d108f212447078d710aee266463c436988aa0da41ee8427085600cc08b801508f2124470787270c8a10f49f5858488eb4d5c13e442786d2109a22ac43d07ba00cc29a852f0afd11062158cc2887b174c2e88c8b06d30f7401985d306d214d42158c5d0baa11c462d442b802a045c23c848f1c150da61ee8015022e10ac23c848f06d2382a215c5d318ba0f74b01814a87bb10ac1ee82b50065108e2888dd087bb0d241ee8423068e00cc297843d0bae174c2a5849d08e2328a21ec5d518b510ae1ee8423068e109e2e88c5e88470d5c01943dd8692177c2ea85d119060d241ee849d1d8600ca1eec369099a0d221b4c5df06910d1e00a81170922123c712433d8066174c2ea85350a5e108a156c0250895090e08b8015006a0cf2108c63f042258fca37866b0d0a1a0a00ac2ad0486045c2eb85d30baa174400a8c81190631a42658c5b130202c454c83378b6e05f410181bc802b090c00a8d63022e00cc19b83471be20634549847d092637ac1ab8df4868f0ab42ef8337048600546b185d30baa174454e8c8b068e13ec2718def2d96206c413856b0ad204bca8443478ba200cc00a82431ac6045c54e818b0e56376219bc243002a358c15683370bbe00cc2e985d1191616ec516937502d61bec6e74337802a0ab408b85d70ba237c419b834718da12746f5847d18bd0d1e00a8df1055a090c08b85d70ba6080c0de817d18d6127462e847d1bd50cde00a8df10486045c01985d70ba60cdc39f8203037a078c0be8c6b18ba0d1c2498df4866f005412194a1022e00cc2eb85d30ba2322c63689031bc605f419b86270d750cde21e8df6802b0ab412180330bae174c2ea85d10c56005419b858706d20f746458c6d1906240c6f1817d1bee06f42208b7687bb0054a508203037a05f401985d30baa320499d854e86d300542c394a10066174c2ea8c1306d2080c0de817d19024cec2a64369982600542c394a1006618ac2e985d50ba2109c64594bd19050cde1218033020635b4019862b279634cc99d8336802b005408b43119c063894155c51505050056019862b2796174c2ea8103084e474499d84fb002a0aac1b48d1b1ada35ac1ee8d5f0d6639741888423a32647d464043dd8bae174c08a94890f2e20746b288071826359c23e806886d306346998337ad6a386a155c0330206174c2ea8a9915364df4609857e8543474c6f442898d820c6c6c7826f1a51090e22381eda3a600ca0e9d405063634d20b2c6af022a1382076c66b0e361a0a044c611084101462bc91d68067022408b80ed008a5b340768045085203b40288525054205940e9803305121a6415581ed1ada35c46b282431826359a0f6c2890ee620bc3ce88250fee03b40e9803308ae0cdc6098d811b1607b46c3433785121dcc417879d08ae1a646bf42ab851203b4028852505421a643778165066e0aac6b2433781da014429281d300660a2460983371a6634b41218d36866f03b449e81d28557074c01982890ba617446958dff1c0603ec38682431afe37e419d860508de06241ee8874854305940e980ed257e00cc1448e291ade388c1218e0d1826380414182ab1a690a0e2ea85d102d230bc18d405182ca03b495f82890ba601441418d6f1c3a00b40b48aa306763622141c16505121dcc41288191c4e19a46b5405182ca14f40e9828300a234c2141c1d30512389c40c886f00a20a24353816501da4afc69a8d1b07360cec68e4165850613ec0b24283a5de03b20b2c28301da0a243b988250e9a20647138164850703b495f813a82cb2b2c0b24269ac8e37fa0b2c1d301da1b3495f8033051217546988e1f1c3a4f8c6fe8c132d7e1f147048e1b09f6090a076c289050603b40b2826883db11ec22a416586d203b6076850b050600cc1448165006216e40f683370a66106c70784750541106e02194ea866f0a0c0b280ed006216e428581ed008600cc712842f29d6) (ReplayFast.packedGroup 6 0x17542e8803500a201a400d816d00ae188c002948f0fd61fc43fb8819105615a437b88810dd6212c07680ab0006003c39c85d70ba6175426d84d9001a17b4003845d1b5e36c4351849d18dd03b601986230006017c47340ab9bfa017e31e865680af014401a8015008600cc2eb85d30baa387427f93f5291e4c643f587f71032136c26c8165001a04342f68dc9242a486422e8ea123965a5c706401b806a014402b80ab0035015e02b8015004a03ec7034057802a010c00180331a6a34bc695862301fa03d431e91e10cae196c37e827315a252a4729401b8076000c00a803300ae34d46978d2b0c7a006c25c8d2d085e0b7469b401b8032006a02bc00326ae015c07688e680370074971805f0036010c0ce81a913bd03b600a91fd26c2076c9ab40ab802a13fc28888f31a62387470d802523fa1e32034c0510076005403488f300e213ec2888e1b036a2792038c5d50ba223dca4740698baa174427f80710ad501466c180350006005401985d50ba236246bf8d850c7a13fc0348d1d006201c42b486eb00a251bc3aa93f51b161fc4a418d8680e3174c2ea8825105620643f884d90bce1082034c003002a03ec2258d7e806b00d400a80430d3a0d248fd8014807b001c6d74035802a00cc2e985d5006a34c427f8d1d291e1fac40c84db02ca043401e8d24806b1844018800508421fac40c803500a3005401985d30baa361426d8165021a35e401eccdb1d420cf4af440358c2200c421087ed10a61fc441a87eb103200540548033001e1ce42e981cd03ae17542e8825f000e36dc26d84d9001604342f59453242a48647cb864b03120bd48ec85af05723782002c015006613fc01e40038baa001401a80710006074c3a687eb00a234c470e88670ca2097c6c24051806a000c0e9874d0fd601c400a803300d2381c697805110ce35a4288811f1f2e37ea034c05100d204ec01986b10156521c01a800300e235bc30880ec80a3000c03880350a320a0c0288d348157000c03885cd006a074c3a687eb015618440c684208157000c01a80aa8277000c03885cd006a074c3a687eb006613ec29384210c2202ae6b78d350556388a034c033032e0052001c035027602ac0028033000623cc9eb8d68800701c4a02874d0fd602ac00280150066000c6b58d85291e00f628893f51c35000e03894050e9a1fac0558033000613ec297948f1aad000e0558003002a00f49e98d56800700cc3588071280a1d343f580ab291e14447208d6d00d2521c00180150f4e3892055c071006a14640288d8900e2146402880350c3e523c26b87eb02d61d346e986c116ba3652038c035031600546f68df3280a1fec40380ab00e2533c69440718316005401a8df3280a00146f780712c8e358c4008765009a199c8f24071831600cc0028def002a37c40388d290556358c0cbc04327a901c60c580351be6501400a87fb100e02aca678dec806b00cc01a8071022e3312038c03300e2045e40782dc80e3065c01a80710422045c69b4071831637d40198623002a037c07d8dbf1a6e00c418d804d10021d94038823f049624246cb4211831637d418d874d0fd61fec403801528e60844707876b1b5253540218d8b0db635c2108c431002a00cca758b6f00860c446b84197806a001470f8005032e34c418d87fb100e20043ad88f30066264c6db8da50c721dac6c882111c11065e00288f30066188c00a839f262e36946c28d91048236da01ac0350316065c6f6800311ea005401288ea832f00d408bc02523fe533c00a4069802a359c4ae8d6c806b190c0c580050066045c03484fb006a37bc694852f0506358a01ac1170c2e065c2468034832f13ec0028033032e173421087eb0e9a0c6c69885271a65065e01985350a5e386a08bc18b000a00cc6f688f31a5e185c00186b1063623d43a687eb109a52cc2468d69032e37ea034c6710c86001400a8033006a01a423b848d0c2e090c18d874d0fd6045c70d94b3023635aa08bc005048600c418d874d0fd610844008765022e00cca5980ed1ada364c09e89bb0845090e00a8d311a66257469641178066188c018831b009a20043b2811701be01c411f8908822f0c6c3a687eb000a005408b8e091c3652cc9428d6a822f0c6c3a687eb002a52cc0768e0b083635b2076c01512ba591c14b40698066188c0c580150baa1744694804d063620043fe87fb0eca20ac40380ab00d203b445f8d6323ca05a411f85710dd64a8a076c0330c46037c484823f11b235f2034c18b1a520c6c4008765009a00146f78d8f1a5200cc4b48dad027a092c8f28d62806b0054054800f0e72175c0e681d70ba2317c62b8007099631844be87790d45000e2eb85d50c2e11dc16780030fee10e43f5954a800b001400a803301da13ec27e8503006a045c0b2806923a6046c6f840ed800a0054076881b0ff21b0408b818b1bda358c6c782831a5200f407d941c831700cc31591ed0029045e40d87f9000a00cc8e99405051237ca076c0050bae174c2ea96cb02ca136c26c800b021a17ac352843f10021ff43ad882b002a00cc2ea85d10ad203b408b8d631abe18ac95f8d6f27961bd468d8d612bd2526c1a08e451ab1045e01985371b861e9419e8ea081db005466d8035802a00cc9de8d62800b175c2e985d509fe03b426d84d9000a00d2076c5d70baa206c3aa87f90fe2))))) (q (q (q (ReplayFast.packedGroup 6 0x3c0348bb726ad01a639e800d006a248c034800d03560f8401a918b0e0a036a034c74100b2003401a83e1035609dc1c99573069e1a6a006c7230e7a003cb5e805900d230c413b844b001a1d049ab8b8f00a6291c1c984e5269e57bc9a884b10a71014e029935680d3016439e826d04d6003c3a091a1072655cc1a789a3141222da006d6bd03ca003c504873f09aa2614006809f09460a2c8db400d8e7e003c4c284d503ca282402c823f001a06dc49c400dab12003c39f820f234a001c00690c51fb643842c488d680b733b41a5889c80b301f43a0803d8e7a2392011cfdb1ee230cc873401b9a2a2382007c00f003603d405c80fb03fe1d041aa803d0dae008c0d9819d23c20b6c5b68767232a018c4b4402386aa00f436986d70046003c00d80f5017202ec0ff8741283622f402c83930732016c0f387b302ee0b6c5b6823306b1016e01e80230e3e114202cc00f00360d5401e86d90dae03ec03580fb00a325dc13e403d801e006c3a0803d01f6012201ec01b001e03d401e80230e5e1ecc0d183e1006a02e405d80fb03fe1d0439f80510c0217d4303946b0e7a1a348e192b313d60fac52682ef064e220a028c01b001e03ec028806a80af00dc09f4051803602e401e80bb001e03d40ff803506aa03ec41995c3257e13e201ec35509f6008c007801b0e821cfc38482e9101e22ec2369135099a4ce42a180f5017202ec07d81ff0366067414a82db00ba470c336831505de093c9ec8ae306d9008e39f800f003606e42e280bb05b602e407a81b10d1a1cf40fd401b83fe006c02883e100461714907932d02f1008e02883e1003607fc01194c329a60e9c06780cd037a00f45dd8ebf231500f601181ff00a20f841d3803c8047006cb3687d500fa01e403d801b00a20f840ff87410e7e50dc39e8acb00fa59b40128bdd271a27ac8c59583004501460ff82db00a2006c3a085c524424cb411191d309da012639e883a803707fc39f95df003601240db82db0b8a003c03e80f7037501468d281c10afa530a024c0070092530c007873f01a61332024c07d00f207fc564932900921d04391841100b24e32024c01b03fe01f403c8ac9033e003c07b8707248a079c1f0873f04d61334935804905d2203c45d80a708c604943044049a3162fc414788ff0bf61c7c03b89188037006c52994d3265215f201ec6030bf21f0a00dc1ff0e7e577c03e807b00f21c9434a400f83fe1d0439f801b2982041c06980d1019a00f400781bd29965a342de83e108ce3cec48f400f83fe006c08380cd061a041403d94c123b63134b3a80d10e2e003c024403d83fe006c08380d1061a041403d8717001e00f48d283e10093224c8db403d8b8a10a201ac1b31141006e01e801b05d2008200dc03d0176003c00d80350dd2043407980cf01a21d0439f930f009247547f580512b122d4c06f906b219e431474a820d0062435448f809122f2102c11f8ecc80a3071c68b4049807a033c00d80490892203c0104049807a03cc0078049226a0082024c00721c6433c8628e950092097c7ed40498062184402680df041100f601e80b9003607fc1638109001e00d45bd9381024259d403c80bb20a24a940e7874128d64f9ca5685f304d64f2c7168049076a13a2024c2c5121a1714064829d1d0500f60ff82c7021201e405c80bb001e00d48e692a5039e1cfc01e890d0b8a251201ec1ff058e042405c800f006a2dec090938100f202ec8e681cf0e7e06e41dc966d0e520c142a08ef919f1006e00781ff01a60b1c084801b006b180c2fc93b90d0e0eea007c1ff0e7e003c51e80d3058e042447c801b8066068c0dc807901a602e405d81ff16f647349c084a90b02006a019c07901a602e405d81ff05b6073c95291cd121a12a42de801ba476204c2fd9400802b2754912400f820e034c256400d8e520f8445d800d0e7e2612006c7771fb63a7c796400588f6001c7ee8e811fc9000e00d80351b1200cc01e86fd000618f43118035002a00140068519007217542e88d1d28de05a432e800f0ad608fc024944f105d00f601a8015000a003428c812d0ba617545938d1d2d6a28ac5138a2909c6361201ac0150a460014006851902d201c200dc015000a006c0b48522803700140068519007217542e888f7011100561a480150e42000a007c003000a003428c80391b06362c25c842f1b01000e001803c801b062c2234005802a00cc002800d276a358a006c005001a00540d4800f0065003600280150066003404c89010366474c6be8d9d053e3762006c033001a003e8e98ded15ca0052006c00d002a010c01985d70ba206cc0da82db0ece4f541b581ed1bde37b46f884a109fa0ad466c400d80060a8401940058006005401980050d620234021852f2522003c00d800d2a1600d42a48ddb03664aea006c015008600cc29786b12522003400e811f2876009a01ac015006614bc358929100060264a8585491afe0a7c6cf401b84064aea007c015006614bc08f801b001e06a48c7401b802a00cc29786b12522003400e811f2786010c001809514da009c12b805b0a2209a2007c015006614bc3589291001a010c0078097033a02fa007c015006614bc35892910086000c0f3815f0a9205249158d7f0366367c14f8dda801b047c02192bb116606740d48b6d0dd2057c0f34005811a000c01986b90e6e) (ReplayFast.packedGroup 6 0x70e59281c2830f071c95f862523a21bfc32b81cd0bf65a645768013030d07360e6808d2ce50736344873d038f18949e59684809f013c71091e4838301f41358ef3047e3c2c9fc8f151dc23a7478c80ef0dde3b54926885115961d3447e8f1081cb21e458b80e5166906fe0ff9436837700340a541ad8662238a0d5c00d0d11069626e85688343103c139419fa39e1eeca3e935c80ab59b49c692bf01f601520cbc201037d06360038f68831744bc1f9417987de1ee400386891d1105d6354803b181105963918a0a82bf462c3d98e5e829307fc98682db16da070c0a28888827f39641eb9267270d04ee39a965e824b432c40f90c2821b0ba49594107823a3c6a07ec60f04be2ba2077c6ef006e0cec3bd94250f3217ac423839a81db052c0ff855881cb167c59840dd846e099a06dc3ef124502fe0728aac815743947ed82b92992405c85b40a7865e27ba04fc0070f9d025e4bd8e608127468455240918142122a040c0070822552490240779446318c02bc55f18b500f64df89b306ea26c2006c741001a01f401e403580a642da007cf4f1ef20ae4112400d801a1c6c00687410e7e015c36b80070e3e003c8c08a5900ee0f2423990bc801f003438f89231cbe015c36b86d9001e00743a084e7006a1ea44f593512aa63634320865709d900d602b800f003a139c962800d0e3e397c49186d70da61b6401a8741072647d40b093512786363416180812cea526c13b89f90cad020604c93e7045a52b203bd233010215742b38c4080e342647f183231ef1000e001866080d3000c0ec40598006211202bc057006a003402c806901321c7c0e1406980d2003202cc00d00b201a638f8e5e80b3016400682930e7a4c9a02cc035001a1d04b3a930f07c2024c17580990e7a4c9c148809f267e27ac3d44057806a00343a08a3100ae1cf4993805905260a4404f809280b3462c0d98e5e80af0034007943b26ae09f4139863f0f3d014e003931c806b1c740064023848e0c7c6788f4e802b00548728dd721e1005600a90c5090e431a00ac4831c61003601a8015036a06dc011805700d201c430080530c02005408e8035034206b4011800d00b24c3c18488592b920bba038c1b5036e171474f8923261e28c49b140699a0a248a02bc057006a00540d081ad036a06dc2e28023001a016403480712cea480417785b503ca224c45b4071a3ea4712034c057006a00542e280230c021adc034930f14620a42034d1f526a5015e01a8015036a06dc2de802304562754300967500a70a3c45b4015806a17142de85870046003400787410e7e255c00a872d11760ccc1e5805300ae275427b89a328e60a9202bd2d32449014e5e28b651766259c5e180b301dd005600a800f00461d044ab800d1139005601a801503720ed400780230e82255c2c3800d0e7e0f2c44a80530b8a003c94092210909014e39e8504802b1cfc007800d004600d42e2874112ae014c199873d175e397c49181a5232202f400a892480a711342774035806a003400780230e82255c44e805700a64be439f8069226a0f2c26a91b680d300d4006800f00461d044ab889d00ae014cb31806922d64b0484a8bc1180205d2034c035001e008c3a08957230e016411f81890ca9015e01a8023001a003c3a0873f0e5e1cf41f08957113a015c034916b168501a60068035001e008c3a0872f12ae22741f083b52582131c29e85e880af008c02c872f07c2003439e8057286a0c3c616827480af00d4006800f00461d044ab889d0e7a1c240c489eb215242bc7e88f6921161874290805680a74c3c1f09365038500d60298069006a003c39f84d123365322029c0690e5e01c401f81ab033e003c00e8053171e29b2029c05303cd01c60348035001e0164006873d00461d044ab8071002609f48ea84110aa101c601180690e5e0f8401a828d12d501a6391802300d2003402c800f00e201dc046c73d186101de0468077003211d2046c4ab094a106c8d24077803a09d413e9415081e018447691f480e3003c50f4069801e008c39f8069261e0f849b284d3233624e2034c02325f2003c3a089570e7e13448cd894f036646da011c023001a4cfc02c4023801a003c3a0873f00460f8439e89eb2d26134c8cd83d88047008c397800d001e1d0439f873d13d6104c00390a5213a468c1e54023812201a491e87250b8a16f4007873f0e1206248cd8007216e3f6c49c82b927e651cc8728023117613da034c5bd24be31da006c00f0e7e01c41f0808d001a4d348cd8068801b023403b873d001a01643a08091012e027e0ef8300812f06f4aad951a8123003c940406980d201dca64408d80e21cf43a08393001e255c1f0800d0e7e0234676916b069a153c392891a811b1cf45d7873f2a11005600a966280ef0034007874100e20f840dc808d012a01dc8b58091012e0e741784097813a1502048c07107c201dc8b5808d00d206e439e800d001e1cfc38481890122425404b84d122d60794250855303f5025e8b584c700460ac42608e4301ba4f9c73a84811965024604a809c80ef023404a800f013a00340038071037201a402c823f031201da046c0710e7a00343a0873f0f660e4c0b0834d179901de1e1865480e301a439796810e7a00343a0873f072615841db89d5142d01a639e800d0e7e1c8c00384bd1f61003600680351246)) (q (ReplayFast.packedGroup 6 0x439c2898bdb0ce62d0486280c719ca1ddc58486b5238a05941c686f0822f045c0cfc52d1285045e310818501da43848628511214a3f6c08b945121cd061611f890914d103b60c28621033e03b449c8add236d067e012964702090616294811f1fb6439415c90b724a253220bcc8d7047e01f412a416f946a4354872866513164f0c2b994850fd61fdc22d808f2c8e3c3a090cfdb025a048479640f781ee3a5207cc26301f23dc20b1c6b9218a33540adc0890dde3e72093caaf10cd04867ed812d18920c8c84980ff8e3e0a0207cd0a51fb63e948624073a1260c64087812d047e3a540b38fdb00e6431430f887b27c103dea2290ce80e70d6c13e86251fb63a540b390930632043c11f807327c2146c87386f92d0901ce8498073208a3a541ad827d0c7e03dc1a08fdb0c32187487290e70df2395434440f79fb6059c0168319021e08fca1c90e701ee0864b1385e721ca0c0c17687bd21c21e1c28a92e481ef189411f87990f9a0e1c375865680e7424c18c810f047e0d0c07b8e95005a059c025819f0eba01ca07bd0930686086c18c835b021e08fc13a8fdb006e50e487380f7278a14ac86f82e124b6477207bc3430632043c09690c51b8e1e543cd91cf0f761e1c18185eb045221ec0b5800081e717242b640ed8356030a056d44d241a523a03dc0ad266a022203cca7316b2266c5ba4055800e3c12019c7b9165d00a6014874116b600140148205080e1d1403e8741000e0094219805503a642b47d89375173e139c55f8b7b12b2079c0b0803321f2122c445403386623f8a014c00703a6015400280292c3a01f40128433215a586487284cd01f63c5c03e8c0b053a02d454492a52af605843054029800e001402a81d3004a00a44de90ad215600cc34b8c992a46049a019c02903a626f40038005214a03ec9c64029800e00140e980ed001a0484076800d03a60014014803307ce001c03e80250866015403c807b01e62ec407b84af095a034c828829c81ef27bc1b381c500fa439426680f7170e2f4460f8a652a5903de4f7929f0aba572c2cd829d267a2ea2079c07d254a0034003807b06e60d740f880f3095e133407d8b8b01ee307c8e180f914ce0c2c53189e30d22498ca96926910c2072c52f87b10592118413f898c81f34a7c2c3833908c24b2a07bc9291406225c50640f3801a07c4003812721c900ce003803281db00a4003800503a61cf41f78033a13a42f40f88373176100a60768028800b001402a807d00f201ec01984af095a049c06980f7072603cc0ff905119de226a07bc0f716b60154019800716ba12b493580d3024e12bc00281d300fa01e403d820513221d4c5cf8e5f29f2079c0ad92151ef23ec4455812f134a1d3a07bc00d0e8203ce02a8033024e00140b8937517ba2e7c9bb84bb09c638aa076c00d29b900ce0028b5d00aa074c03e807b006603ec07b80ff231603b43a083930f822e7a076c749124500ce00380ec800b074c03e807b000a001c01980eda1ca03b40068b5a806700145ae805503a612b4935803317e249b2019c06500aa01f41c796192c2a049c4da816302a60d6c00284ad00660ffc3f0878b02de00940e980d316ba49ac07986eb0ea6397c1ed88fb1cbe03e4096800700fa003405c81b916b639d47f185db11aa240c0e780708067074c03e83b529ba00a4019885e82c72f945f584bb17d1049e16b8a2281e725043a98f4881db53249cc83b8800b1cf45ae8055099a49ac4da807d071e1bec0e980fb12460f9c07f80f7231639dc5a783ef17e212bc02a807d00f224140028bb10b21001673d8923000e33b42ff89c9036e058c27592cb0a92020415d800481033f8c192909880ab1d1c02a81d300fa01ec39f83ef1572248a02ac1db001a015410381d300fa01e403d95f306c60204076932d066e29dc1da80f3169e049c1c681610dbe13cc446835b0b29049e48b805481e700343a286df06c902063a3807d00f217040a4874306c657cc006805516ba081c0e9807b03860e4c1f38b4f074a05842f794bb14c201dc8e8862b1596020400396a50382124c52740819cf60af45c4407790e601da02ac17906c6020407995f30eae074c7908127030a1d1c3a189bd00a9049e39f874703a6049c3a19548824f001c090cb5b215903ce0ed8178810305e4079807d004a10cc03c807b024e03dc04080ed0bbe06fa040c747040e03cc03e802508664a94af981d300f201ec2e087431996048414d81d7297e2b2c04041d783a601f403d846514820202090c5c126a903ce39f874700fa0094219820700f203cc0eb81790b822db40a48121297505e639f874702f1075e07980fb0e7e1d1c01281d301da076c1f781d683b703ec09341d78f72089473c83c683a71a2439f868903ae03dc07f80fb03a659b40068f9505d225cc45b41d785d2075c45b807d2cda075cac094c105d2074c344800d00f64d1c7ac897283af1a2439e8689001a01f403d80f912aa075c99081d98e820e4a0ebc689001a0ba403e807b03b607640ef80c51b56075a0efc2e914e9076e4b086890e8226f20ecc0fb14e9075e25683d883a725849ba41cf96f603cc09041cd913a0dba074c18d1fa23a3485780e90a362baa078c0071426290c0788a3a838f16cc238418780fa3a5206dc1870e86061c26a8745099a034c0e6862527964afca61873d01b5) (q (ReplayFast.packedGroup 6 0x18ac0018f712126043c191808301563a54546816926e20fec3cd8763232201d40578f0e8157424c063808380ce13ec03e8fdb009e438c0018f711d2a2a3498f4067815608fc02790e300e6439c029862b00063dc47ed80370c2603dc74a808302d242dc62488390f361d8c8f2807500ce464454b40f78156031e03990e72792014a041cfdb015608fc02790e300e6439c029862b00063dc474a8169015a424c9f285150a06438404190de815b1acc38f86e2815708fc02790e300e6439c029862b00063dc427d852b21be04440558e9502d23f6c13e861327ca4f848498c490e3e1beca0b40ab80e6439c74e8052809f014c02793f91d29013e03990e700a6013c86f862b0df20642027c0650156013c139863f214a000c7ed8f7102d601cc87385030222278430c82dd21c902ae02993f900d6013e029807321ce1bf4027893100a64fe474a807321ce013c0018f7102d23f6c090904513ea439438d8a0a809f000c7b8805327f23a540b4807321ce3f6c37e81210c5608fc1369045198e27d43ae90e50e9a48dc02f90cf243e013c2a290df0d6214ac9478ca909ea13c40c081230255014e0018f71015602b4029816b00fa09c48524053800621ec8628053214a12d405580c71fb5014e7ed80ad00e6439c001887b218a3dc48e0909301fe0a0485b871b00a502b6055800310f643147b88fdb015a424c19180c7922a3392056c00301f23f6c862887b1ee200e487180890fda214c3fa879d015601cc87386b316ba411419f924d10721bac62492750e3e0ee4a648fc729fd02ae0018f71218a00e443d807321ce3a540b480ab21c6219c3088fdb135e2a3407c87f50c9233d48e08c490eca062482290930e3e03dc1a583ed07462b1a055c0031ee23a540b4887b218a01cc8738fdb19ea411405590a5096a3af2055c6230dfa5a62039c0031ee23f6c19d861d00e6431405580ad023a3a54063816901f9047648a80ac81fb2f7c73590930252437a056c073218a000c7b888431fb502ae03990c51fb6000c7b8851b214a51440018f71214a3f6c28d8073218a0cec75e89151d2901ce03980ab27f2438c377807d00063dc47ed833b175e187428d823f071a1dec3cc8137108e437c9e38ce0815701cc00186b927f213ba039cfdb0c3a000c7b8833b0d723a540b480ab214a095488686f313821e641d580730f9a1e8c91440ab80063a5435c8bef00063dc47ed803521c609b405586eb126102ae0018f7102d23f6c30e833b006e146c41090df0252424c0878e19278d00d60b4851b01f9000e00196bd0069000e001803580a60ee4a648345216d000e05690e1218a02ac7ed8035291e1fb442987f1108e00ec08b90e31b6619c423690e702c61bbc31886331122193c3858002815b02ac8628fdb006a045c672948f0fea1e7401d90e3015a04748528759062e439c7719092823b3f6c01a90e3022e4314055948f0fda214c056811f208a339409e877716120474a4d872d131d04f63938774823f431401d8637249a058c3758f0d21cd045e11f80ed80fa2a32056d0c501563f6c6728053299242dc6e592170eed02ae7ed80ab218a335428884ff21c2437c0b780ab19aa431427f90df0a224fac87040ab8156439c289850121c2437c7389647299102ae27d8e38806b00d486f80ab09fe13f408f90c4815700d486f8fdb0156438408b90a5027a02b487386a70c3a1bcc07686cb1d2a21d49fc87f3291e4312056cfdb0156438408b90a5027a00d486f8165212605e486280ad219e3af41568e9482f302ac87085350c461f220b2cfdb0156438408b90a5027a474c77182bf218a12140bc413d86620c5c19490e7212642dc31185350b85045e05590e1022e188c29a86fd0752195a08bc117015643843bb8b09036e047490c89010931047ea0490e0822f02ac8708fdb022e08fc67294092189045e05590e1023e42dc0db89cf0156438408f90b7036e00d486f811721ce1a9c5ed8e951fb6431467283532c9a031c384835f07de1d1c3c0411f9fb602ac870811721ce187401a90df0d4e2f6c74a811f0d9621fc87286210dd6196208fc8750fe6270c8628e7100a5045e29a86fd1d4502ae01a90df1fb6504486281170c4602ac37e813d291e339408f823f216e1964029413d822e02ac7ed9411218a00d486f948f023e42dc18e9093023a0a0400692191271047e3f588190dfa188c07f9093289a017c86740ab822e188c7ed9411218a42940558e951d7a0c5c1949093216e1c7c37c94168157429408b803521be3f6c01f80ab062e0ca484990b7023a1e943d082d3068247d477b8983208a29a41df90ce815700940559237022e188ca0890c50b0e3f6c8dc818511ad045e7ed9411218a161c01a90df21ce1a9c08b90a506621bcc07688d31d2a2ac48dc803f004a53aa08bcbdb006a50442c38539022e1ddc5d341179fb6439c01a90df2822431474a89c30fe2211c40a90b70b0e14e408e925114621262076c61d06621bcc9e78784806b3f6c07690e1022e439409e90a502ca00d487385130de61c3423788750fe6047c0cf90c4823f00eca4140359fb6045c87280350a5e047c928961e82cb0cc419490e7216e14bc358871f292104f608b80ed1fb604f4873819f21c2439428990c5291e1fc442382b9050a0a8c85b9093254e41aa08bc0ed21c23f6c3108117027a) (ReplayFast.packedGroup 6 0x8c00d86ff0cbd008e0118029003602b4b2880738e7e2d6a02ec0731d35008e00d835b001e1d1c26584af161e2c0c33e8aef138e2c140fa93328037003c014806a801f03d41038747005208fc0078c030036017401180071e4e2bb4959863f045e48ac07486751e8227ac0e640e9847e1be414e80e880bb006c3a18c30804700a400782730e86006c00780292d0a113401180bb0e8e1cfc1f74023803618fc1038747004617cc93d805d26e6255411e81e106a24d1c226405d804617cc93d801b0c7e03d410380b900ba07840af4023803600a400787432d09006e014827d001f1d0c26580290012048413b96a7276a02b411f80f50e8e001c1c98093069e03fc007873f169d003e06f8023003627bc0078519166d05965358cfb0ac6344a0b1c74d29e5055e5e589fc81fb07d407e414fa65e49041774025804a198c0908272829b2b141e78c52828f2e6c5e880c1168d050e547812f1735015602a8091800e427a02ac091091e0152048c0072151020e44e9217010500f61c0803d06f6024209ec27b1dc904ce2cf8a22826356f40988133150104ae0b4818c82431bf4311865709861cfc37e86230cae5a6431e84c3173e262497f81d8813f392c0b4809e807f034c10383df029e00fcb1e40adaaf202b409589750242104c056c46d015904de0148104826b18dc99b40ad815a00a4004412b8e8e00144c2812589aa013a056c9610159048e3a38250823f2a145454119800e19ec234405f8c4a017a07dc5db033503b62af8a2281cb260c0d040cf819e44da06cc0ed01ca4fe4012874704de47fca66811901b2001c07d40d992ae03648c5411981ca03b48c5826f24d600948ff82910e861c1206cc4cf01b103ee57682d124d6036606c800281db55e4072c025130a001c08f8002819f22b409240cd83fe078c06680cf177606f200cc011003208d461440d982ae1162063d1850e022c42060c691119102f62c98714810f1674561808680eb02f400680750b4a2c4a03acb0700ea1d1c05e80751626167c060858701ca2b6c4788201018e065c00380ed0cfe1a2403840c791e2252c00e8143018e009c80b927e818f2b6c0be8ca526b2001c33f80b30bfe031c78b407580ea036458940759626164c060874300ea2be40e38b11138a157c57b407581f61d0c5888119024601d44a481c7128d01d60fa86790e8612fc17e965d0e6601d2091c679123a0bdc4e081f9097e0f34399965c82332ccc0e3893e81f71d0c67540c19626030406cc59f1619030606080d90e862c4c2d28b8081b303643a18b1081b303043a386eb162616940648b29139a2bd417c837f0d2219e48b240c19626164c58587431622071c13040bd94de02f42d58b12817b02f439f8b0c817b1684537409bac1e099412c8e6c812b28040914027801a1a240218027018206cc5504027813602540d982db033a06a402180b9135203ec00481ab0232470c3d28027232a036405e8e5e813702540d982db033a010c04d812b1352470c25b87d6825722fc04dc095013602e44938398813702e43a184d4812b013c04a807d026e026a04ac1b3035206d4095930d1ffa0b6c0ce8043027a02548ff9244812b06a40ce81b31ffa04ac09a82db028e02545dd413da61a0b6c0a486e928b612ac256413597b604d409bc1a9035603ca09ac04f01373ff445f8095812a026c499412b80864f4c0a68f251ffa2512091ce3f13963b2a090c9850005025e2938096823f009426a411d84ba3e92087c1dd021d045e38f9416803f007c1834111800e244a087c1e508bd04261738a5a81ff010c14a40fd9e4654b207cc59f241503deb548ad480a7014c54940f382fe0412078c4d50005014e0a5805281db3a7c18940c79cfe1052043c24d082d005e3a18017257e50449fc80db0df2031c079808713e1031e1248984802f1c0431591d326764ed426493cb23a214c400980170e861d1438086d70d72031c13e8996818f06344cf854f08e2417c14c8a9305823a9c0b480f0815b56041cc40ab87ce00341f240a1800a0e4a03dc61100f502663e882ff087502464df83731521020e0f981ad0ffe3f9203acaef138e2b5458987131621019e51785631925014e09a8224800b01d40028745080a019c1ca400580a6020c00281048107014c03a82e9040a0084002810880a71d1c0298643000a09dc03a820507120b34080800901220e3c00384050e823f1c7d8927b28d6008c9a781e90759014e03a82e900a62f6c07d8f4880a70e3c03a82e9001210143a08053185a4af203ad581080a397a039c1691ef1019e1c4807d05d2248c174800705b60e2c1c4865f040a008404c80a10212014c253802303d2165a029c00708a642ea027c0070007019c02780ed00e6439c029862b00ea000c0558c490e3e505c37580830a56437c27d804f21c63f6c30980ad00ce031c74a8edd219e15bc3f78f00818f01cc87380530c5601d400180ab18921c7ca0b86eb096a429402790e31fb6184c7b88037015a019c94590cf249616fc82240ab80063dc403990e700a6020c29590df022213ec02790e31fb6184c05680ab27c102b603380031ee205a40c340ab809e045a041c06700fa01d4033804f00e6439c029862b00063dc4546808321c2145456b80ad1891020e03a807321ce014c31585c3232224e203acfdb009e438c03990e700a6)))) (q (q (ReplayFast.packedGroup 6 0x3449a08151011a11a200cc01f17620144003802300d6003c01484af00ea034403b83d1112e0ddc49489f717a24d0400c815102320236723810080ef007c0288007176201d4035800f00522e6c5ce89ed01de167c0ff9611023206d4878407580a2003c0e284af00ea2e6c5ce8b3f0b3e1a44286407587a2225c0a3401f800e008c035801f00ea19fc8564075803e008c028806b00ea0ebc8564075803e003c25780751a261b940b285870b16028203ac01f004601ac1bc401f80a2003c257801f06e201d41b9835d079207c44eb8a6714d6283494f8f2700ed01d60288371001e12bc1d78c4f1602314c51081f706c22f8c03a855d2412310c07a933d0b1901d662986911e4e2d7a00fc051001e01d41b9808d06ee24a4625801f0d223c9c5ac401f80ea0dcc028800f011a312c49483770046057447783d70cfe12bc93486a1188a21ac431878f1092563c61a801f151e16ac7e5401f804601440358011005216ec0a483e7003e2db40b68094811b01d41b983d70cfe014400784af0b3e07dc2b192d7270a024c399850d2a86311c99e8c3e80eb01440078029095e01d40778a1d11520a1c4e2808d0d1e1a4450a89dd01a60b5411781830c15023650d859f07ae49a409f8a190d8a289ca53860a80eb0f5c33f802300a2003c257889706ee24a4458815d14c601d472c9269289621ac4318a5f039607ac3ed88492b1e29442dd814907ce4b2c00f844f16da126c0e18a4b1776127406b40758d223c9c4f14023801e02f4085800700461bac028806b002200a474d90cb1fc60374090808d21f219b403a851702ea091484c834b20910376003806b001e02f408580230052004c03a86fb001101d6028800f095e173c57d89d1167201d407e8b0e817b02f402883af000e01ac00780dd0b4e43c402880bd01ba003c2aa80ef01d6039207acc3b0ac62882072c00700a2003c2aa85c700d600440149475132a050206ec0bd01de03742dd80e481df01441d7800700d60fbc3dc90bc81cb037402880bd001e182c00785cb000e01ac00880e5028203ae02880f52a7602ec05c81b105b61a32072c00f0b960144035842501ca54ec72f40e5893e07fc014810081bb014405e83af000e01ac06e859f21e103760288c1a817b001c1ad8051001e12bc37288a522ce161c2c580bd01ba0f243dc864d179e011c0ab40dd86b612bc8b380dd0192042463d40dd86b612bc37285a10b1601ac06e8587114a028445180e51922011c9be849d1565039600788da808f014402340a180a2003c25780a0817b001c028800f095e20b433e80a19a0e02846868047a6be138c171810e8047003c02380070052014441d86df0d720e4c1cc835b001e12bc01180e501d60f441fe87df1092075438c80bd1a1616ac56094a714b103ae1ad802900a220ec1cc83930dbe008c072800f182903962578007114a01440078cf68047001c028800f095e03ac0728c550dca008c68740eb80a2003c2578d13189e2f4c1e481091e4e2de2072c051001e12bc2b3800714421b9419c8023a67a008a028c0510052001427640518e8a197c00793750052023402886230e8231d41028011001e03acaef82b30a860acc014808d0022003c0dc8de7034e039459540eb80520234028862318ea0814008800f2bbe0acc29f408d82420022028c029000a0142035c689011a02b4014827d005202b403540e9a886213471a40dd8022161c06740a181420f4494f85a30b3e2a4a050cac5029a4ac4668409398f63d440644087895e1ccc34880f916a901de25781fd018204cc4f44073801a06ac85681f100523a3484e81b30255018e12980ea80b703045b8952c80ab3f8c87c90f501de3de2023c1f105e60b62011c55b273e1af200dd0bd044a29c40f840118022006c37d8011000a02b41ad800f099a036c014800907220e5c02a833f00260d3c02d8047133e182c46d80231841011e8fa87d9008e047a02dc0d3298655ec0038ad300b62ec202ac011000a00a40048391001e133406992e702c2110c70b8183001e0044002802900120d6c56c4047808e021a011c00f095e19e42068c928037004400280291076006c99d800f186d006e05080108027026c9d4401181b600a4276400f895e1d1c0118007001e2d842658c570d2601cc6308c0b144607d4460965c801f1d1c00787431379003e00d8007001e46c400896bd01b6018c01180290e7e39fc13e823904ce24ea007c013000e018c0078e868027006c3a3800700c6003c2658e2f0cd619dc00991b100aa338c2d98577121603a200dc74300ee00a4265800f000e006c38295051a2e050203bc01b0e86018c0078747099600a413e8ceb2bea26b409e825f00ed006e031802901b609f406d874300c6008c3a384cb005212bc675807701ba1cfc00d8a2f0f7e28cc33c91328037001c0498c19193231c400d8c9c8127001c2af8c6916ce304464286930a1101de6758007161e2bbc58289c703ea0ecc39f8b1280c7132c3a38023024600a4049800f0bbe002405687430e7e03fc36f84c31f8e11141f78e13038603340a28aab287a018ca5f846500ed03fe00486df0b1e00247e380ad0bfa2d6c153818f12020a42049c7430052048c00481210e8e132c1c98093117103a663d8a2718ce303c0fa83b30e7e31fa011c00f040e00a4b08401b83ea0eca007c007001e) (ReplayFast.packedGroup 6 0x21243f2878f00524bd438c87330d7221b40048e8500d62e02012c01700521cd400b80050e86288c0fa800700220d6c014800f18ae1a3c43683d1162a002435c8f83004900ce00283f10042005c003801106b6011c01980510092017c5118c5d18ae07d421a87030d1e1f743ef886d00b221241e892a90dda1d0c631405f808e0084019805100920014008835b0966289463581f50b261c0c5bf8ba480a331cc2598c64809300845ad403380ee005a012ceff07f9001600b8011000a011c0148c0b09661cd460640218e7e005e02384ad001e00a408280d30052003ca6c8011000a011cb0c801718be02a40238a230bb6023454940178152004400280ad008e00a425d82d72c2e008400b8045008602ec719867d010e120441e4021801e36aa00bc0c5001e00a4b44401180f2011c0078029095a034ca6c8053002201d403c81eb008e58642568007070600a425d867d11962a7420080b50fca1f743ef878f0f621eb4042827f26722da4348915d0c8609e410d82cb03a238140c94011802e288c00883830052003c082827d004a08b401080d30ea6257c0b6895a804301e40244017870600a40078017040a053a00bc0990023004400b8029070609f4008800f2b7e01e402f897e80230e0c0148011004231d43a286f104f900860088383005209f403c8051000e19c4023800f0c8648dc086926d2bb6233c5b19164802302440088021000e0e0c11f8029001e56fc07987a91fa21ecc102943301061c7c019408d83362e8a043c19b175501e60078abd040e00a455d80f280ef00a439a404180520102033c6232d09014e029805180a2019c63d40538e864624028c05300ee001c029805100e726140784051982e00a40078aff145e01440398a9f00a659640cd8bac80e7011c014800f00a6324c0288c8d03fe12b45788813017602e4039817702f6394c602821d07422daa039c05300e501de3a2950e80b7003c26a405398c21d1c60b8a2f00a2323439f8c9b0e061d0c64c8593175a1afc0e44051945e014c0288c9328e2037c0924051930e01d460b805119361cfc02d40758e820814014800f046101464c38a2f008e01440be800f0e9601ce0ff8a2f008e00a44838c93095a2bc4abd80bb017224b202dca2f192615749c58c8480a307d4003870907f229ec20087e50f1e2a7c028806b18f6016c64980fb175901ae2d4819880b7001c02883f90e12147c029c1c7190a1d0c2af8c9880a302a42578a9f18c202c409b8986809312b4023401180520042023c00f009d00f69a59324803f187c10b86ce803718ac08b40198682049a008c105001f003c00c801b002205c200cc73d0031006e00c873d00790046023801900a200a400f80110092006c003806b001e06341bc81388023007c4e9800700d60044af18051008e006401480488037011c00d8007003201ac00884af0dca48b48b385870fc61cbc4258053163a150c90a841080a712bc63d80c90d220442023c01b000e0064028800f095e01cc36b800d03d6014c02d80470dca459c2d08c7b019229f433e869119bd011e00c8073001a1b5c0a5801b00a2003c023405b80a2003c00c8073001a1b5c0a5801b00ea011e023805b0e3e089203ac053003201cc00686d70036001c257807507920dcc94f92b10b3226e203ac053003201cc00686d70296006c003806b005201d454189b10cfa11a203ac4af079e4ac2029c01900e61b5c028800f1446316402985630615014e00c8073001a2a4c36b8c590036001c028800f095e2a5402d871f00a5016e1e48afc807b006c003801900a2003c0068979102e00f4a70805b256d01ce039800f099a006c003801900d600440b8950f1f6219f41e48075237e42b203ad375173e56d4aee933d23ea127404b871f1a0101ce007801b00320144257835b07260e6400f8f2702e24dd4a878fb1173e1d3c33e93f727160f24084807880b70f3c01e40478262035200dc051001e006c50d801f0286312c003806b184a19f47bc800f00a2006c6258c250cfa007c0aa800700d6274c78b401b8036288c00c80470376011c028801b143a19f400c806b095e003409689ed1366274c1ea85a1016a3d1c0b995f0808f014400d89ed008e007c508404780a2287433e800700d63de200dc0190e7a006a00fc00d0031006e028955e8033001c00c801b00a2302a00dc01b0032230200dc01f003201444b1801900a201ac008802901be006c856909f1d1a00cc0188617031207fc03980e902023c143fa80d105521db483080b7283e023c851401b803e0064028806b008e006c1f3817b00b6008c4d48075042a243c488867b00e101d605c80bb001e1a344cf405b801e0064028832b00d600a425794750faa530cabd80d100b6034451180750b0e03342b18c5880b73094664810b00b501d60078051065612bc40683af1856309c043920880370064511806b001e00a485e810b0ac6006c62c80270b1d011e00c8a23003e014403583ef152604bc11289d31245008e01389d2803f0064028800f095e288c5dc801f1242572c2cd85870aba011c5da401f995a2e5c1e88bbc803301ac011801f000e2ec4856801f1762014400781c5000e008c0358011005212bc00c8ba117a62f544fe837d06ce2b7c5c6815d00ea2d2c34880c102da158c0ab9209076a1ee4500864d01d6052203ac06b0052)) (q (ReplayFast.packedGroup 6 0x42b401c9450801301ec010400380ca006c276801b21ea008c87c86ef000200540078f171fc6084c03280131246462c56590eb0316434c0018c1321b65afc878857500124264083800d04ee2c2a001c02321f2000400789232316006c87a8f17000602fc03180112091008e00a8019a3a6000200ac00f0006006c7f18213005e019400990f50002432ca4289230fd61fd43f6874d0eca214c06590d3003243e40119049004a009ca9789a7002a31448784027845a10144ff40158b0e000400f909923163f8c00a8bf12786436c70a90ea804b0184320823b047a1bec20295728047432c0078f170006006c03280131fc643d40128496803f0bac75040199fc6000c86594850fda214c007801b00ca004c8c58923286643d40008081003200a2007c01b00ca000400e84ec8007006c03280130002003c8e98003004609f406340038002003c8e990f900363f8c109802f00ca004c87a8f17004e43c423e848921b6000c60990d30dde007a013c0012d7e003a00fc0b30641006e00f801b001d007e00f90ad0036432c0328fe304b650cc19890f90df2019a00fc01b219600c400081211fc643e4a4287f50f3a007c84c8081284608fc029401f803a248c8c582eb015601fc74f838907162b9a00ec02700860b7c55c4011820e0204008401ba8220002004c5072556045458f8794800300ac00490f51fc60004090838521f2432c00e8e9b1ef2003c00d8f17013e202c3fa8789067601bc0578770803700ac00490f51fc6007474d8f790002432c09090f910860914824833b078605a43678bdf031242649b9821e8013000400e8e9b001e0004317801d21963de474d8d390fea1e7400490f908ae3f8a004c01d0c8659447f180010c5e00748658f791a721fd43ce802b1d3600b441c80710d66002400d9419292a062400f401b9ef2007474d802d000218bc8658d390fd6473c321802b209209dc09a83c11c89002600480010056007474d8f1705d600948ef90488013000400e90cb00563a6c7bc8fe30136210c87c803300e21acc004800f00360bac8ef40099ef23f8c0198335217a002401540339ef200048658fe3003a3a6c28c91ee80370004317801d0c86432c74d9049067e3d5a000c02b1ef23f8c000833b066a01c487c90bd0df6006a000c037003a3f8c019801321ea3de474d802d10721e6c3c38763006a43e48f280010a2a040c87840359fc6007474d8f79006600d487a4037803a0172019cf79003a3a6c0b48f790056048487c833b055e189400e8e9b01b62d0495f9049017e012c122806c805742b47bc801d1d36059c0538fe2803b3de403e803321ea007402090d30c6a00dc856802b1fc500de7bc807d006643d400e804121a608fc5ae8fe3209200dc01f8071007a20e4ab68557156d00fe5ae90491ef201f4019823f003a01048698055007e0884af490eb06820efa01ecf791fc600dc5ae904900fa00cc87a801d0082434c11f8071213220e4ab691e302c61e5200ecf7900fa00cc11f90cb0a32007402a403384e24fe48568fe30066432a01cc0d90af500ce08e8020805700dc37a93028043036487a401d9ef201f411f801d215a3e947f1401d80fa08fc7bc8039083209c413590f51fc61df48248089066a01c43f690bd10a61c7c92686eb1f8e002417580a5071202aa007d0cb1fc6003c7bc801f2712007c0c4801c801f003c87c802b004245e408d80ce8043010c010402b801e43e42088dcb1245003e8658fe31386145c3f587f50fe21fb43a688190f3a20ac4298785215a008c78b84850282104415b90bd036e00ac87586a7001e43d405190d31c9201342a3826d087213640ca8c1c805714a4024400f8dde00641f9904921a6491c24e854502b2003a014c1072091009631b80e101c6039c015804b041636f431790cb08124cdc4268cf3159a1fac8e78e45044e054c9ad886510d61f1c034875f0226022a00cc6ef0f05005eabc803300b6013a00ad41f0079003617d857e8013001c0148025003a00340d181b9015a0144023805900321b7c7e384c3002e011427d923b0012005424a949716b6015a00cc01d004e00940dc966300b20144014800d0312017c2a08b5b015a432c87a8e9b080604a491480192091017e056882d2b3243e202cc7430009015e19690ca808f02b400e81b9004a033c00bc01d000a00a40dc83b501521d0ca518747002e12bc60582e50dce2d82022c6fb1f8e48fa014c01d004e00940dc81212cc600341da835b000a150c3a194a30e8e31ec32f84af04da2bb45b28691181e20b496d4025800a00740d781a3008a06e41de93b5004e14f48f685f10052011c4db80248053516c1d885491eba00a2002c00500e5014e00280f680a300142ee4049800a24d2004c00912a5011e00283c4807f00145c74033800a2612014c00913bd0096002809c80430014a75401d800a030a00bc00512f900460028964801f00142684009803a0016029801700660024002867914461d0c631856518b2071c02b40098042005c02380290e6a0142002c0170e8600940198017002202b40078abd0e9616cc00295f3007e49bc97780090aee137c5134005802e00cc0078abd0b661d2c02384b3000a00441ad8c712cbe56c46334009800a003c00b80330e9607bc55e85b30b0e011c01480a900120f4c09d4009800e00441ad83f70fbe) (q (ReplayFast.packedGroup 3 0x104869400180063a6c00490cb27f243d400690f90dde000431a800f09f614b487586a700161764002400b8a8e06942b4800b07ea2092007c0092196000c9968e9a801b002400c90ca8013000c74d8001001243e400684ff27ae43aa006c0031d36036400690ad001243e47f1800121ea15ec9678329062e42f484c82df003d003600490f908323f8c0018e9b000204849eb8b5d21ea43ac82484ff291e007400f87eb0fda248c84c881910a6372c9ed924d082203b2004cfe30076000c74d8517001a412400490ad00fa2f6c11f90f50c6e056a004c00d2092145c7f1803b0006002474d400d8a2e3f8c0018e9b16ba) (ReplayFast.packedGroup 0 0x2e001c0008b5b000e1cfc002400180063a6c00490cb0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34108 : (runProg 6 (evenMask 217) (s34108,get4 s34108 0) p34108).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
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
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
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
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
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
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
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
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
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
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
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
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h76 h82 h86 h88 h90 h100 h102 h108 h120 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s34108 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3651,(R Z7237 u82 82),(R u1 Z3 1)⟩,⟨(R u79 Z787 79),(R (R (R Z4981 u36 36) u76 76) u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1630 u64 64),Z5656,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u113 Z2534 113),Z6591,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3862,Z7437,(R Z190 u100 100)⟩,⟨(R u22 Z1025 22),(R Z5111 u90 90),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1935,(R (R Z5774 u36 36) u100 100),Z1935,Z1935⟩,⟨Z2774,Z6782,Z2774,Z2774⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4570 u36 36) u100 100),Z7577,(R Z400 u88 88)⟩,⟨Z1236,Z5267,Z1236,Z1236⟩,⟨(R u44 Z2139 44),Z5858,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R (R Z3121 u108 108) u123 123),Z6945,(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4862 u36 36) u100 100),Z7839,(R u79 Z657 79)⟩,⟨Z1413,(R (R (R Z5511 u36 36) u90 90) u100 100),Z1413,Z1413⟩,⟨(R (R Z2344 u111 111) u125 125),(R Z6203 u82 82),(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,⟨Z3412,Z7100,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3704,(R Z7264 u82 82),(R u65 Z29 65)⟩,⟨Z936,(R Z5011 u76 76),Z936,Z936⟩,⟨(R Z1736 u36 36),(R Z5719 u102 102),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2568 113),Z6671,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4014 u102 102),(R Z7503 u88 88),(R u65 Z237 65)⟩,⟨(R u22 Z1082 22),(R (R Z5155 u36 36) u100 100),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2010,(R Z5790 u102 102),Z2010,Z2010⟩,⟨(R Z2883 u64 64),Z6817,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4737 u76 76) u90 90),Z7660,(R u65 Z446 65)⟩,⟨Z1295,Z5288,Z1295,Z1295⟩,⟨Z2155,(R Z5973 u88 88),Z2155,Z2155⟩,⟨(R u128 Z3217 128),Z6974,(R u128 Z3217 128),(R u128 Z3217 128)⟩⟩,⟨⟨Z704,(R Z4886 u120 120),Z704,Z704⟩,⟨Z1471,(R Z5541 u90 90),Z1471,Z1471⟩,⟨Z2363,Z6319,Z2363,Z2363⟩,⟨Z3500,Z7157,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,(R Z7309 u88 88),(R u65 Z65 65)⟩,⟨Z971,(R (R Z5027 u76 76) u102 102),Z971,Z971⟩,⟨Z1808,Z5741,Z1808,Z1808⟩,⟨(R u113 Z2636 113),Z6728,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4210,(R Z7522 u88 88),(R (R Z296 u86 86) u102 102)⟩,⟨(R u22 Z1100 22),(R Z5187 u120 120),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2050,(R Z5806 u102 102),Z2050,Z2050⟩,⟨Z2980,Z6861,Z2980,Z2980⟩⟩,⟨⟨Z485,(R (R Z4774 u36 36) u100 100),Z7703,Z485⟩,⟨Z1341,(R (R (R Z5421 u36 36) u90 90) u100 100),Z1341,Z1341⟩,⟨Z2187,(R Z6047 u88 88),Z2187,Z2187⟩,⟨(R u128 (R u127 Z3294 127) 128),Z7014,(R u128 (R u127 Z3294 127) 128),(R u128 (R u127 Z3294 127) 128)⟩⟩,⟨⟨Z721,(R (R Z4923 u76 76) u90 90),Z721,Z721⟩,⟨Z1507,(R Z5567 u90 90),Z1507,Z1507⟩,⟨Z2387,(R Z6399 u88 88),Z2387,Z2387⟩,⟨Z3563,(R (R Z7188 u82 82) u88 88),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3826,(R Z7399 u88 88),(R u65 Z130 65)⟩,⟨Z987,(R Z5050 u76 76),Z987,Z987⟩,⟨Z1912,(R (R (R (R Z5758 u36 36) u100 100) u102 102) u120 120),Z1912,Z1912⟩,⟨(R (R Z2699 u100 100) u120 120),(R Z6753 u82 82),(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩⟩,⟨⟨Z354,Z4470,(R Z7548 u88 88),Z354⟩,⟨Z1187,Z5236,Z1187,Z1187⟩,⟨Z2109,(R Z5825 u120 120),Z2109,Z2109⟩,⟨(R Z3015 u90 90),(R (R Z6903 u82 82) u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4815 u90 90),Z7750,(R u79 Z557 79)⟩,⟨Z1397,(R (R (R Z5464 u36 36) u100 100) u102 102),Z1397,Z1397⟩,⟨(R u44 Z2254 44),Z6123,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3353,(R Z7052 u82 82),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4957 u76 76) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1536,Z5606,Z1536,Z1536⟩,⟨Z2495,Z6519,Z2495,Z2495⟩,⟨Z3616,(R (R Z7212 u82 82) u88 88),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3666,(R Z7241 u82 82),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4988 u76 76) u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5706 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2540 113),Z6607,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z194,Z3873,Z7488,Z194⟩,⟨Z1065,(R (R Z5138 u36 36) u100 100),Z1065,Z1065⟩,⟨Z1939,(R (R Z5778 u36 36) u100 100),Z1939,Z1939⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),Z6792,(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4582 u36 36) u100 100),Z7617,(R Z404 u88 88)⟩,⟨Z1274,(R (R Z5271 u36 36) u100 100),Z1274,Z1274⟩,⟨Z2143,Z5862,Z2143,Z2143⟩,⟨Z3177,(R Z6949 u88 88),Z3177,Z3177⟩⟩,⟨⟨Z671,(R (R Z4866 u36 36) u100 100),Z671,Z671⟩,⟨Z1425,(R (R Z5518 u90 90) u120 120),Z1425,Z1425⟩,⟨Z2349,(R Z6223 u82 82),Z2349,Z2349⟩,⟨Z3420,Z7111,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z35,Z3727,(R Z7274 u82 82),Z35⟩,⟨Z941,(R (R (R Z5015 u36 36) u76 76) u100 100),Z941,Z941⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5723 u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2573 113),Z6703,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨Z247,(R Z4078 u76 76),(R Z7508 u88 88),Z247⟩,⟨(R u22 Z1086 22),(R Z5160 u102 102),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R (R Z2027 u111 111) u119 119),(R Z5794 u102 102),(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,⟨(R u49 Z2921 49),Z6826,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4741 u36 36) u76 76) u100 100),Z7670,(R u65 Z452 65)⟩,⟨Z1299,(R Z5295 u120 120),Z1299,Z1299⟩,⟨Z2169,Z5991,Z2169,Z2169⟩,⟨Z3221,Z6982,Z3221,Z3221⟩⟩,⟨⟨Z708,(R Z4898 u120 120),Z708,Z708⟩,⟨Z1490,(R (R (R Z5545 u36 36) u90 90) u100 100),Z1490,Z1490⟩,⟨Z2367,Z6343,Z2367,Z2367⟩,⟨Z3525,Z7168,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z88,Z3773,(R Z7318 u88 88),Z88⟩,⟨Z975,(R Z5031 u76 76),Z975,Z975⟩,⟨(R Z1814 u100 100),Z5746,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2668 u36 36),Z6733,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u15 Z308 15),Z4250,(R Z7528 u88 88),(R u15 Z308 15)⟩,⟨Z1153,(R (R Z5212 u36 36) u100 100),Z1153,Z1153⟩,⟨(R Z2055 u36 36),(R (R Z5811 u102 102) u120 120),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2988,Z6878,Z2988,Z2988⟩⟩,⟨⟨(R Z507 u76 76),Z4779,Z7716,(R Z507 u76 76)⟩,⟨Z1366,(R (R Z5428 u90 90) u120 120),Z1366,Z1366⟩,⟨Z2230,Z6071,Z2230,Z2230⟩,⟨(R u128 (R Z3316 u120 120) 128),Z7034,(R u128 (R Z3316 u120 120) 128),(R u128 (R Z3316 u120 120) 128)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4928 u76 76) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u22 Z1511 22),(R Z5573 u90 90),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R Z2396 u102 102),Z6439,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3578,(R Z7195 u82 82),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z147,Z3830,(R Z7403 u88 88),Z147⟩,⟨Z995,(R (R Z5054 u76 76) u120 120),Z995,Z995⟩,⟨(R Z1920 u102 102),(R (R Z5762 u36 36) u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2719 49),(R Z6760 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z369,Z4510,(R Z7553 u88 88),Z369⟩,⟨Z1192,Z5240,Z1192,Z1192⟩,⟨Z2115,Z5830,Z2115,Z2115⟩,⟨(R u63 Z3037 63),(R Z6908 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4822 u90 90),Z7758,(R u44 Z580 44)⟩,⟨Z1401,(R (R Z5469 u36 36) u100 100),Z1401,Z1401⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6143,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨Z3365,(R Z7083 u88 88),Z3365,Z3365⟩⟩,⟨⟨Z758,(R Z4965 u76 76),Z758,Z758⟩,⟨(R Z1549 u90 90),(R (R Z5613 u36 36) u100 100),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2514 49),Z6535,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3620,(R Z7216 u82 82),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3690,(R Z7246 u82 82),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5002 u36 36) u76 76) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5711 u36 36) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2544 49),Z6627,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3880,(R Z7493 u88 88),(R u1 Z213 1)⟩,⟨(R Z1072 u86 86),Z5146,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1943,(R (R Z5782 u36 36) u100 100),Z1943,Z1943⟩,⟨(R u63 Z2815 63),(R Z6796 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4618 u102 102),Z7642,(R u1 Z415 1)⟩,⟨(R Z1285 u90 90),(R (R Z5275 u36 36) u100 100),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u44 Z2147 44),(R Z5869 u120 120),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3196,(R Z6953 u88 88),Z3196,Z3196⟩⟩,⟨⟨Z691,(R Z4872 u102 102),Z691,Z691⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5525 u90 90),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2353,Z6271,Z2353,Z2353⟩,⟨Z3458,Z7126,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3742,(R Z7281 u82 82),(R u1 Z39 1)⟩,⟨Z950,(R (R (R Z5019 u36 36) u76 76) u100 100),Z950,Z950⟩,⟨Z1765,Z5730,Z1765,Z1765⟩,⟨(R u49 Z2595 49),(R Z6714 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z262,(R Z4106 u76 76),(R Z7512 u88 88),Z262⟩,⟨(R u22 Z1090 22),Z5167,(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z2032,(R Z5798 u102 102),Z2032,Z2032⟩,⟨(R u113 Z2946 113),Z6835,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z472,Z4753,Z7683,Z472⟩,⟨Z1303,Z5303,Z1303,Z1303⟩,⟨Z2179,Z6007,Z2179,Z2179⟩,⟨(R u63 Z3237 63),Z6990,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z712,(R (R Z4907 u76 76) u90 90),Z712,Z712⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R (R Z5550 u36 36) u90 90) u100 100),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨Z2371,(R Z6371 u88 88),Z2371,Z2371⟩,⟨Z3536,(R Z7173 u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3793,Z7340,(R u65 Z115 65)⟩,⟨Z979,(R Z5038 u76 76),Z979,Z979⟩,⟨Z1873,(R Z5750 u120 120),Z1873,Z1873⟩,⟨(R Z2673 u36 36),Z6741,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4374 u90 90),(R Z7536 u88 88),(R u79 Z334 79)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),(R Z5222 u90 90),(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩,⟨(R (R Z2080 u102 102) u120 120),(R (R Z5815 u102 102) u120 120),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨Z2992,Z6883,Z2992,Z2992⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4799 u90 90),Z7728,(R (R Z511 u76 76) u90 90)⟩,⟨Z1381,(R Z5451 u120 120),Z1381,Z1381⟩,⟨(R (R (R Z2240 u108 108) u111 111) u123 123),Z6091,(R (R (R Z2240 u108 108) u111 111) u123 123),(R (R (R Z2240 u108 108) u111 111) u123 123)⟩,⟨Z3320,(R Z7040 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z732 15),(R Z4933 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u22 Z1515 22),(R (R Z5581 u90 90) u120 120),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6479,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3589,(R (R Z7203 u82 82) u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3843,(R Z7409 u88 88),(R Z164 u36 36)⟩,⟨Z1016,Z5095,Z1016,Z1016⟩,⟨Z1927,(R (R Z5766 u36 36) u100 100),Z1927,Z1927⟩,⟨Z2753,Z6764,Z2753,Z2753⟩⟩,⟨⟨Z378,(R Z4542 u120 120),(R Z7562 u88 88),Z378⟩,⟨(R u22 Z1196 22),(R Z5259 u102 102),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2130,Z5839,Z2130,Z2130⟩,⟨Z3086,(R Z6916 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z621 15),Z4836,Z7768,(R u15 Z621 15)⟩,⟨Z1405,Z5484,Z1405,Z1405⟩,⟨(R u44 (R Z2267 u36 36) 44),Z6163,(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨Z3393,(R Z7088 u88 88),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R Z4970 u76 76) u90 90) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5623 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2525 113),Z6555,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3637,(R Z7223 u82 82),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3697,(R Z7254 u82 82),(R u65 Z24 65)⟩,⟨Z888,(R Z5007 u76 76),Z888,Z888⟩,⟨Z1712,(R (R Z5715 u36 36) u100 100),Z1712,Z1712⟩,⟨(R u49 Z2548 49),Z6647,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z3994 u90 90),(R Z7499 u88 88),(R u65 Z226 65)⟩,⟨(R u22 Z1078 22),(R (R Z5151 u36 36) u100 100),(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z1980,(R (R (R Z5786 u36 36) u100 100) u120 120),Z1980,Z1980⟩,⟨Z2872,(R Z6803 u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z434 65),(R Z4710 u120 120),Z7648,(R u65 Z434 65)⟩,⟨Z1291,(R Z5281 u102 102),Z1291,Z1291⟩,⟨(R u44 Z2151 44),Z5955,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z3203 u64 64),(R Z6958 u88 88),(R Z3203 u64 64),(R Z3203 u64 64)⟩⟩,⟨⟨Z696,Z4877,Z696,Z696⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5535 u90 90),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2359,Z6291,Z2359,Z2359⟩,⟨Z3493,Z7135,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,(R Z7290 u82 82),(R u1 Z44 1)⟩,⟨Z966,(R (R Z5023 u76 76) u102 102),Z966,Z966⟩,⟨(R Z1787 u36 36),Z5736,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2610 49),Z6721,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z275,Z4158,(R Z7518 u88 88),Z275⟩,⟨(R u22 Z1094 22),Z5176,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2040,(R Z5802 u102 102),Z2040,Z2040⟩,⟨Z2965,Z6844,Z2965,Z2965⟩⟩,⟨⟨Z481,(R Z4765 u120 120),Z7693,Z481⟩,⟨Z1307,Z5309,Z1307,Z1307⟩,⟨(R Z2183 u108 108),Z6027,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 Z3244 63),Z6997,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z717,(R Z4914 u76 76),Z717,Z717⟩,⟨(R u22 Z1502 22),(R (R Z5555 u90 90) u102 102),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2380,(R Z6387 u88 88),Z2380,Z2380⟩,⟨Z3551,(R Z7178 u82 82),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3799,Z7380,(R u65 Z126 65)⟩,⟨Z983,(R (R Z5044 u76 76) u120 120),Z983,Z983⟩,⟨Z1894,(R (R (R Z5754 u36 36) u100 100) u102 102),Z1894,Z1894⟩,⟨(R Z2695 u120 120),(R Z6749 u82 82),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4410 u90 90) u120 120),(R Z7543 u88 88),(R u79 Z343 79)⟩,⟨(R u22 Z1183 22),(R Z5229 u90 90),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2104,Z5819,Z2104,Z2104⟩,⟨Z3008,Z6899,Z3008,Z3008⟩⟩,⟨⟨(R u79 Z550 79),(R Z4810 u120 120),Z7739,(R u79 Z550 79)⟩,⟨(R (R Z1393 u95 95) u123 123),Z5460,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u44 Z2246 44),Z6107,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3327,(R Z7045 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4952 u76 76) u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1519,(R Z5599 u102 102),Z1519,Z1519⟩,⟨Z2454,Z6495,Z2454,Z2454⟩,⟨Z3596,(R (R Z7207 u82 82) u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z173,Z3854,Z7432,Z173⟩,⟨(R Z1020 u82 82),(R (R (R Z5105 u36 36) u90 90) u100 100),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z1931,(R (R Z5770 u36 36) u100 100),Z1931,Z1931⟩,⟨Z2767,Z6776,Z2767,Z2767⟩⟩,⟨⟨Z390,(R (R (R Z4554 u36 36) u100 100) u102 102),(R Z7566 u88 88),Z390⟩,⟨Z1200,Z5263,Z1200,Z1200⟩,⟨Z2135,Z5849,Z2135,Z2135⟩,⟨(R u128 Z3108 128),Z6934,(R u128 Z3108 128),(R u128 Z3108 128)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4856 u120 120),Z7801,(R u79 Z646 79)⟩,⟨Z1409,Z5505,Z1409,Z1409⟩,⟨Z2328,(R Z6183 u82 82),Z2328,Z2328⟩,⟨Z3399,(R Z7093 u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z766 15),(R (R (R Z4976 u76 76) u90 90) u120 120),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1606,Z5636,Z1606,Z1606⟩,⟨(R u113 Z2529 113),Z6571,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3644,(R Z7228 u82 82),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3661,(R Z7238 u82 82),(R u1 Z4 1)⟩,⟨(R u79 Z788 79),(R (R Z4982 u76 76) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1631 u64 64),(R (R (R Z5663 u36 36) u100 100) u102 102),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u113 Z2536 113),Z6595,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3864,Z7441,(R (R Z191 u76 76) u100 100)⟩,⟨Z1049,(R (R Z5112 u90 90) u120 120),Z1049,Z1049⟩,⟨Z1936,(R (R Z5775 u36 36) u100 100),Z1936,Z1936⟩,⟨(R (R Z2800 u102 102) u120 120),Z6784,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z401,(R (R Z4574 u36 36) u100 100),Z7584,Z401⟩,⟨Z1259,(R (R (R Z5268 u36 36) u100 100) u102 102),Z1259,Z1259⟩,⟨(R u44 Z2140 44),Z5859,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u63 Z3127 63),(R Z6946 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4863 u36 36) u100 100),Z7849,(R u79 Z658 79)⟩,⟨Z1414,(R (R Z5512 u90 90) u102 102),Z1414,Z1414⟩,⟨(R (R Z2345 u111 111) u125 125),(R Z6207 u82 82),(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,⟨Z3413,Z7105,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3706,(R Z7268 u82 82),(R u65 Z30 65)⟩,⟨Z937,(R (R (R (R Z5012 u36 36) u76 76) u100 100) u102 102),Z937,Z937⟩,⟨Z1737,(R Z5720 u102 102),Z1737,Z1737⟩,⟨(R u113 Z2569 113),Z6691,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u65 Z238 65),Z4034,(R Z7504 u88 88),(R u65 Z238 65)⟩,⟨(R u22 Z1083 22),(R (R Z5156 u36 36) u100 100),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2016,(R Z5791 u102 102),Z2016,Z2016⟩,⟨(R Z2884 u64 64),Z6819,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4738 u76 76),Z7663,(R u65 Z447 65)⟩,⟨Z1296,(R Z5289 u120 120),Z1296,Z1296⟩,⟨Z2156,(R Z5975 u88 88),Z2156,Z2156⟩,⟨(R u128 Z3218 128),Z6975,(R u128 Z3218 128),(R u128 Z3218 128)⟩⟩,⟨⟨Z705,(R Z4891 u120 120),Z705,Z705⟩,⟨Z1478,(R (R (R (R Z5542 u36 36) u90 90) u100 100) u102 102),Z1478,Z1478⟩,⟨Z2364,Z6323,Z2364,Z2364⟩,⟨Z3505,Z7159,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3764,(R Z7312 u88 88),(R u65 Z66 65)⟩,⟨Z972,(R (R Z5028 u76 76) u102 102),Z972,Z972⟩,⟨Z1809,Z5742,Z1809,Z1809⟩,⟨Z2647,Z6729,Z2647,Z2647⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z4214 u36 36) u100 100),(R Z7523 u88 88),(R (R Z297 u86 86) u102 102)⟩,⟨(R u22 Z1101 22),Z5189,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R Z2051 u36 36),(R Z5807 u102 102),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨Z2981,Z6862,Z2981,Z2981⟩⟩,⟨⟨Z492,(R Z4775 u102 102),Z7708,Z492⟩,⟨Z1343,(R (R Z5422 u90 90) u102 102),Z1343,Z1343⟩,⟨(R Z2188 u108 108),Z6055,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u128 (R u127 Z3296 127) 128),Z7018,(R u128 (R u127 Z3296 127) 128),(R u128 (R u127 Z3296 127) 128)⟩⟩,⟨⟨Z722,(R Z4924 u76 76),Z722,Z722⟩,⟨(R u22 Z1508 22),(R Z5568 u90 90),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2390,Z6411,Z2390,Z2390⟩,⟨Z3572,(R Z7190 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z139,Z3827,(R Z7400 u88 88),Z139⟩,⟨Z988,(R (R Z5051 u76 76) u120 120),Z988,Z988⟩,⟨Z1913,(R (R (R Z5759 u36 36) u100 100) u102 102),Z1913,Z1913⟩,⟨Z2700,(R Z6755 u82 82),Z2700,Z2700⟩⟩,⟨⟨Z364,(R Z4478 u102 102),(R Z7549 u88 88),Z364⟩,⟨Z1189,(R (R Z5237 u36 36) u100 100),Z1189,Z1189⟩,⟨Z2110,Z5826,Z2110,Z2110⟩,⟨(R Z3016 u90 90),(R Z6904 u82 82),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4816 u36 36) u90 90) u100 100),Z7752,(R Z562 u76 76)⟩,⟨Z1398,(R (R Z5465 u36 36) u100 100),Z1398,Z1398⟩,⟨(R u44 Z2255 44),Z6131,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3357,(R Z7054 u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z748 79),(R Z4962 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1542,Z5607,Z1542,Z1542⟩,⟨(R (R Z2502 u108 108) u111 111),Z6523,(R (R Z2502 u108 108) u111 111),(R (R Z2502 u108 108) u111 111)⟩,⟨Z3617,(R (R Z7213 u82 82) u88 88),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3668,(R Z7242 u82 82),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4989 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5708 u36 36) u100 100) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2541,Z6615,Z2541,Z2541⟩⟩,⟨⟨(R u1 Z199 1),Z3874,(R Z7489 u88 88),(R u1 Z199 1)⟩,⟨Z1069,(R Z5139 u102 102),Z1069,Z1069⟩,⟨Z1940,(R (R Z5779 u36 36) u100 100),Z1940,Z1940⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6793 u88 88),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4584 u36 36) u100 100),Z7629,(R Z405 u88 88)⟩,⟨Z1280,(R (R Z5272 u36 36) u100 100),Z1280,Z1280⟩,⟨Z2144,(R Z5863 u120 120),Z2144,Z2144⟩,⟨Z3183,(R Z6950 u88 88),Z3183,Z3183⟩⟩,⟨⟨Z688,(R Z4868 u102 102),Z688,Z688⟩,⟨Z1427,(R Z5519 u90 90),Z1427,Z1427⟩,⟨Z2350,(R Z6227 u82 82),Z2350,Z2350⟩,⟨Z3434,Z7116,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3729,(R Z7275 u82 82),(R u1 Z36 1)⟩,⟨Z943,(R (R (R Z5016 u36 36) u76 76) u100 100),Z943,Z943⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5724 u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2575 113),Z6707,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u22 Z250 22),(R (R (R Z4082 u36 36) u76 76) u100 100),(R Z7509 u88 88),(R u22 Z250 22)⟩,⟨(R u22 Z1087 22),(R Z5161 u102 102),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨(R (R Z2028 u111 111) u119 119),(R Z5795 u102 102),(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,⟨(R u49 Z2927 49),Z6827,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z455,(R (R Z4742 u76 76) u102 102),Z7671,Z455⟩,⟨Z1300,Z5296,Z1300,Z1300⟩,⟨Z2170,Z5995,Z2170,Z2170⟩,⟨Z3222,Z6984,Z3222,Z3222⟩⟩,⟨⟨Z709,(R Z4901 u120 120),Z709,Z709⟩,⟨(R Z1494 u95 95),(R (R (R Z5547 u36 36) u90 90) u100 100),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2368,Z6347,Z2368,Z2368⟩,⟨Z3527,Z7169,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3774,(R Z7319 u88 88),(R u1 Z91 1)⟩,⟨Z976,(R Z5032 u76 76),Z976,Z976⟩,⟨(R Z1815 u100 100),(R Z5747 u120 120),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2670 u36 36),(R Z6734 u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4314 u90 90),(R Z7529 u88 88),(R u15 Z320 15)⟩,⟨Z1154,(R Z5213 u102 102),Z1154,Z1154⟩,⟨Z2065,(R Z5812 u102 102),Z2065,Z2065⟩,⟨Z2989,Z6879,Z2989,Z2989⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4780,Z7721,(R (R Z508 u76 76) u90 90)⟩,⟨Z1369,(R Z5430 u90 90),Z1369,Z1369⟩,⟨(R (R (R Z2236 u108 108) u111 111) u123 123),Z6075,(R (R (R Z2236 u108 108) u111 111) u123 123),(R (R (R Z2236 u108 108) u111 111) u123 123)⟩,⟨Z3317,Z7036,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z728 15),(R Z4929 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1512,(R Z5576 u90 90),Z1512,Z1512⟩,⟨(R Z2398 u102 102),Z6443,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3579,(R Z7199 u82 82),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z158,Z3831,(R Z7404 u88 88),Z158⟩,⟨Z1004,(R (R Z5055 u76 76) u120 120),Z1004,Z1004⟩,⟨(R Z1922 u102 102),(R (R Z5763 u36 36) u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2732 113),(R Z6761 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z372,(R (R Z4514 u36 36) u100 100),(R Z7555 u88 88),Z372⟩,⟨(R u22 Z1193 22),(R Z5244 u120 120),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2121,Z5831,Z2121,Z2121⟩,⟨Z3071,(R Z6910 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4823 u90 90) u120 120),Z7764,(R u44 Z581 44)⟩,⟨Z1402,(R (R (R Z5470 u36 36) u100 100) u120 120),Z1402,Z1402⟩,⟨(R u44 (R Z2264 u36 36) 44),Z6147,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨Z3368,(R Z7084 u88 88),Z3368,Z3368⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4966 u76 76) u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1550 u86 86),(R (R (R Z5614 u36 36) u100 100) u120 120),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2515 49),Z6539,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3632,(R Z7218 u82 82),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3691,(R Z7247 u82 82),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5003 u76 76) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5712 u36 36) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2545 49),Z6631,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z218,Z3881,(R Z7494 u88 88),Z218⟩,⟨(R Z1074 u86 86),(R (R (R Z5148 u36 36) u100 100) u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1944,(R (R (R Z5783 u36 36) u100 100) u120 120),Z1944,Z1944⟩,⟨(R u63 Z2826 63),(R Z6798 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z423 1),Z4622,Z7644,(R u1 Z423 1)⟩,⟨(R Z1286 u90 90),(R (R Z5276 u36 36) u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u44 Z2148 44),(R Z5870 u120 120),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R Z3199 u64 64),(R Z6955 u88 88),(R Z3199 u64 64),(R Z3199 u64 64)⟩⟩,⟨⟨Z692,(R (R Z4873 u102 102) u120 120),Z692,Z692⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5529 u90 90) u120 120),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2356,Z6279,Z2356,Z2356⟩,⟨Z3465,Z7127,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3745,(R Z7287 u82 82),(R u1 Z40 1)⟩,⟨Z951,(R (R (R Z5020 u36 36) u76 76) u100 100),Z951,Z951⟩,⟨Z1784,Z5732,Z1784,Z1784⟩,⟨(R u49 Z2596 49),(R Z6717 u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u22 Z263 22),(R (R Z4110 u76 76) u120 120),(R Z7513 u88 88),(R u22 Z263 22)⟩,⟨(R u22 Z1091 22),Z5171,(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨Z2033,(R (R Z5799 u102 102) u120 120),Z2033,Z2033⟩,⟨(R u113 Z2947 113),Z6836,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z475,(R (R Z4758 u36 36) u100 100),Z7685,Z475⟩,⟨Z1304,(R Z5304 u120 120),Z1304,Z1304⟩,⟨Z2180,Z6015,Z2180,Z2180⟩,⟨(R u63 Z3238 63),Z6991,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z714,(R Z4910 u76 76),Z714,Z714⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z5552 u90 90) u102 102),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2375,(R Z6373 u88 88),Z2375,Z2375⟩,⟨Z3538,(R (R Z7174 u82 82) u88 88),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3794,Z7342,(R u65 Z116 65)⟩,⟨Z980,(R (R Z5039 u76 76) u120 120),Z980,Z980⟩,⟨Z1874,(R Z5751 u120 120),Z1874,Z1874⟩,⟨Z2682,Z6746,Z2682,Z2682⟩⟩,⟨⟨(R u79 Z335 79),(R Z4378 u90 90),(R Z7537 u88 88),(R u79 Z335 79)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),(R Z5224 u90 90),(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z5816 u102 102),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z2997,(R Z6884 u82 82),Z2997,Z2997⟩⟩,⟨⟨(R u15 Z518 15),Z4800,Z7729,(R u15 Z518 15)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z5454 u36 36) u100 100),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R (R Z2241 u111 111) u123 123),Z6095,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨Z3323,(R Z7041 u82 82),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4934 u76 76) u120 120),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1516,(R Z5583 u90 90),Z1516,Z1516⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6483,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3591,(R (R Z7204 u82 82) u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3847,(R Z7410 u88 88),(R Z165 u36 36)⟩,⟨(R (R Z1017 u82 82) u88 88),Z5098,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z1928,(R (R Z5767 u36 36) u100 100),Z1928,Z1928⟩,⟨Z2756,(R Z6765 u88 88),Z2756,Z2756⟩⟩,⟨⟨Z380,Z4546,(R Z7563 u88 88),Z380⟩,⟨(R u22 Z1197 22),Z5260,(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2131,Z5841,Z2131,Z2131⟩,⟨(R u44 Z3087 44),(R Z6918 u88 88),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4846 u120 120),Z7780,(R u15 Z622 15)⟩,⟨Z1406,(R Z5485 u120 120),Z1406,Z1406⟩,⟨Z2295,Z6167,Z2295,Z2295⟩,⟨Z3394,(R Z7089 u88 88),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4972 u76 76) u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5625,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2526 113),Z6559,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3639,(R Z7225 u82 82),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3699,(R Z7255 u82 82),(R u65 Z25 65)⟩,⟨Z917,(R Z5008 u76 76),Z917,Z917⟩,⟨(R Z1733 u36 36),(R (R Z5716 u36 36) u100 100),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2549 49),Z6659,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3998,(R Z7500 u88 88),(R u65 Z227 65)⟩,⟨(R u22 Z1079 22),(R (R Z5152 u36 36) u100 100),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2001,(R (R (R Z5787 u36 36) u100 100) u120 120),Z2001,Z2001⟩,⟨Z2875,(R Z6804 u88 88),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z437 65),(R Z4722 u120 120),Z7649,(R u65 Z437 65)⟩,⟨Z1292,(R (R Z5282 u102 102) u120 120),Z1292,Z1292⟩,⟨(R u44 Z2152 44),Z5959,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u128 Z3214 128),Z6970,(R u128 Z3214 128),(R u128 Z3214 128)⟩⟩,⟨⟨Z697,Z4878,Z697,Z697⟩,⟨Z1447,(R Z5538 u90 90),Z1447,Z1447⟩,⟨Z2360,(R Z6295 u88 88),Z2360,Z2360⟩,⟨Z3495,Z7136,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3759,(R Z7292 u82 82),(R u1 Z45 1)⟩,⟨Z967,(R (R Z5024 u76 76) u102 102),Z967,Z967⟩,⟨(R Z1788 u36 36),Z5737,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2619,Z6722,Z2619,Z2619⟩⟩,⟨⟨Z284,Z4186,(R Z7519 u88 88),Z284⟩,⟨(R u22 Z1095 22),Z5177,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2044,(R Z5803 u102 102),Z2044,Z2044⟩,⟨Z2969,Z6846,Z2969,Z2969⟩⟩,⟨⟨Z482,Z4769,Z7695,Z482⟩,⟨Z1308,(R Z5310 u120 120),Z1308,Z1308⟩,⟨(R Z2184 u108 108),Z6031,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R u63 Z3247 63) u64 64),Z6999,(R (R u63 Z3247 63) u64 64),(R (R u63 Z3247 63) u64 64)⟩⟩,⟨⟨Z718,(R Z4917 u76 76),Z718,Z718⟩,⟨Z1503,(R (R (R Z5556 u90 90) u102 102) u120 120),Z1503,Z1503⟩,⟨Z2381,(R Z6391 u88 88),Z2381,Z2381⟩,⟨Z3553,(R Z7181 u82 82),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3800,Z7395,(R u65 Z127 65)⟩,⟨Z984,(R Z5045 u76 76),Z984,Z984⟩,⟨Z1896,(R (R (R Z5755 u36 36) u100 100) u102 102),Z1896,Z1896⟩,⟨(R (R Z2696 u100 100) u120 120),(R (R Z6750 u82 82) u88 88),(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4418 u90 90),(R Z7544 u88 88),(R u79 Z344 79)⟩,⟨(R u22 Z1184 22),(R Z5231 u90 90),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2105,(R Z5820 u120 120),Z2105,Z2105⟩,⟨Z3012,Z6900,Z3012,Z3012⟩⟩,⟨⟨(R u79 Z551 79),Z4811,Z7741,(R u79 Z551 79)⟩,⟨Z1394,(R Z5461 u120 120),Z1394,Z1394⟩,⟨(R u44 Z2248 44),Z6111,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3328,(R Z7046 u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z742 79),(R Z4954 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u22 Z1520 22),Z5600,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u44 Z2465 44),Z6499,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3613,(R (R Z7208 u82 82) u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z179,Z3858,Z7433,Z179⟩,⟨(R Z1021 u88 88),(R (R Z5106 u90 90) u102 102),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z1932,(R (R (R Z5771 u36 36) u100 100) u120 120),Z1932,Z1932⟩,⟨(R u22 Z2768 22),(R Z6779 u88 88),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨Z392,(R (R Z4561 u36 36) u100 100),Z7567,Z392⟩,⟨Z1201,Z5264,Z1201,Z1201⟩,⟨Z2136,(R Z5851 u120 120),Z2136,Z2136⟩,⟨(R u128 Z3110 128),Z6935,(R u128 Z3110 128),(R u128 Z3110 128)⟩⟩,⟨⟨(R u79 Z647 79),Z4857,Z7813,(R u79 Z647 79)⟩,⟨Z1410,(R Z5506 u120 120),Z1410,Z1410⟩,⟨Z2330,(R Z6191 u82 82),Z2330,Z2330⟩,⟨Z3405,(R Z7094 u88 88),Z3405,Z3405⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4977 u76 76) u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1617,Z5637,Z1617,Z1617⟩,⟨(R u113 Z2530 113),Z6575,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3645,(R Z7231 u82 82),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3663,(R Z7239 u82 82),(R u1 Z5 1)⟩,⟨(R u79 Z792 79),(R Z4984 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u128 Z1645 128),(R (R (R Z5669 u36 36) u100 100) u120 120),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u113 Z2537 113),Z6599,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3866,Z7442,(R (R Z192 u76 76) u100 100)⟩,⟨Z1063,(R Z5114 u90 90),Z1063,Z1063⟩,⟨Z1937,(R (R (R Z5776 u36 36) u100 100) u120 120),Z1937,Z1937⟩,⟨(R (R Z2801 u86 86) u120 120),Z6790,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4576 u36 36) u100 100),Z7586,(R Z402 u88 88)⟩,⟨Z1260,(R (R Z5269 u36 36) u100 100),Z1260,Z1260⟩,⟨Z2141,(R Z5860 u120 120),Z2141,Z2141⟩,⟨(R u63 Z3128 63),(R Z6947 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4864 u36 36) u100 100),Z7852,(R u79 Z659 79)⟩,⟨Z1415,(R Z5514 u90 90),Z1415,Z1415⟩,⟨(R (R Z2347 u111 111) u125 125),(R Z6211 u82 82),(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3417,Z7106,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3725,(R Z7270 u82 82),(R u65 Z31 65)⟩,⟨Z938,(R (R (R Z5013 u36 36) u76 76) u100 100),Z938,Z938⟩,⟨Z1758,(R Z5721 u102 102),Z1758,Z1758⟩,⟨(R u113 Z2570 113),Z6695,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4038 u120 120),(R Z7505 u88 88),(R u65 Z239 65)⟩,⟨(R u22 Z1084 22),(R Z5158 u102 102),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R (R Z2024 u111 111) u119 119),(R Z5792 u102 102),(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,⟨Z2912,Z6822,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z449 65),(R Z4739 u76 76),Z7665,(R u65 Z449 65)⟩,⟨Z1297,Z5292,Z1297,Z1297⟩,⟨Z2167,Z5979,Z2167,Z2167⟩,⟨(R u128 Z3219 128),Z6979,(R u128 Z3219 128),(R u128 Z3219 128)⟩⟩,⟨⟨Z706,Z4892,Z706,Z706⟩,⟨Z1479,(R (R (R Z5543 u36 36) u90 90) u100 100),Z1479,Z1479⟩,⟨Z2365,Z6327,Z2365,Z2365⟩,⟨Z3506,Z7161,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3765,(R Z7313 u88 88),(R u65 Z68 65)⟩,⟨Z973,(R Z5029 u76 76),Z973,Z973⟩,⟨(R Z1812 u100 100),Z5743,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2656,Z6730,Z2656,Z2656⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4242 u120 120),(R Z7524 u88 88),(R (R Z298 u86 86) u102 102)⟩,⟨Z1129,(R Z5191 u120 120),Z1129,Z1129⟩,⟨(R Z2052 u36 36),(R (R Z5808 u102 102) u120 120),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2984,Z6866,Z2984,Z2984⟩⟩,⟨⟨Z503,Z4776,Z7710,Z503⟩,⟨Z1363,(R Z5424 u90 90),Z1363,Z1363⟩,⟨Z2189,Z6059,Z2189,Z2189⟩,⟨(R u128 (R u127 Z3297 127) 128),Z7020,(R u128 (R u127 Z3297 127) 128),(R u128 (R u127 Z3297 127) 128)⟩⟩,⟨⟨Z723,(R Z4926 u76 76),Z723,Z723⟩,⟨(R u22 Z1509 22),(R (R Z5569 u90 90) u120 120),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2393,Z6423,Z2393,Z2393⟩,⟨Z3574,(R Z7191 u82 82),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z141,Z3828,(R Z7401 u88 88),Z141⟩,⟨Z989,(R Z5052 u76 76),Z989,Z989⟩,⟨(R Z1918 u102 102),(R (R (R Z5760 u36 36) u100 100) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2706 49),(R Z6756 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z365,Z4498,(R Z7550 u88 88),Z365⟩,⟨Z1190,(R Z5238 u102 102),Z1190,Z1190⟩,⟨Z2112,Z5827,Z2112,Z2112⟩,⟨(R Z3017 u90 90),(R Z6905 u82 82),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z576,(R (R Z4817 u90 90) u102 102),Z7755,Z576⟩,⟨Z1399,(R (R Z5466 u36 36) u100 100),Z1399,Z1399⟩,⟨(R u44 Z2258 44),Z6135,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3359,Z7080,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4963 u76 76) u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R (R Z5608 u36 36) u100 100) u102 102),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2509 49),Z6527,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3618,(R (R Z7214 u82 82) u88 88),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3686,(R Z7244 u82 82),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4990 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5709 u36 36) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2542 49),Z6619,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3875,(R Z7490 u88 88),(R u1 Z200 1)⟩,⟨(R Z1070 u86 86),Z5141,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1941,(R (R (R Z5780 u36 36) u100 100) u120 120),Z1941,Z1941⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),(R Z6794 u88 88),(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩⟩,⟨⟨Z406,(R Z4606 u102 102),Z7632,Z406⟩,⟨(R Z1282 u90 90),(R (R Z5273 u36 36) u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2145,(R Z5867 u120 120),Z2145,Z2145⟩,⟨Z3194,(R Z6951 u88 88),Z3194,Z3194⟩⟩,⟨⟨Z689,(R Z4869 u102 102),Z689,Z689⟩,⟨Z1429,(R Z5520 u90 90),Z1429,Z1429⟩,⟨Z2351,(R Z6231 u82 82),Z2351,Z2351⟩,⟨Z3452,Z7117,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3730,(R Z7276 u82 82),(R u1 Z37 1)⟩,⟨Z948,(R (R (R Z5017 u36 36) u76 76) u100 100),Z948,Z948⟩,⟨(R Z1762 u100 100),Z5726,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2593 u82 82),Z6711,(R Z2593 u82 82),(R Z2593 u82 82)⟩⟩,⟨⟨(R u22 Z255 22),(R (R (R Z4084 u36 36) u76 76) u100 100),(R Z7510 u88 88),(R u22 Z255 22)⟩,⟨(R u22 Z1088 22),(R Z5164 u102 102),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R (R Z2029 u111 111) u119 119),(R Z5796 u102 102),(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨(R u49 Z2930 49),Z6828,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z459,(R (R Z4748 u76 76) u120 120),Z7672,Z459⟩,⟨Z1301,Z5299,Z1301,Z1301⟩,⟨Z2171,Z5999,Z2171,Z2171⟩,⟨Z3223,Z6985,Z3223,Z3223⟩⟩,⟨⟨Z710,(R Z4902 u120 120),Z710,Z710⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R (R (R Z5548 u36 36) u90 90) u100 100) u120 120),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z2369,(R Z6363 u88 88),Z2369,Z2369⟩,⟨Z3528,Z7170,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3791,Z7320,(R u1 Z92 1)⟩,⟨Z977,(R (R Z5033 u76 76) u120 120),Z977,Z977⟩,⟨Z1817,Z5748,Z1817,Z1817⟩,⟨(R Z2671 u36 36),Z6735,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4330 u36 36) u100 100),(R Z7530 u88 88),(R u79 Z328 79)⟩,⟨Z1167,Z5218,Z1167,Z1167⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),(R Z5813 u102 102),(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,⟨Z2990,Z6880,Z2990,Z2990⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4781 u120 120),Z7722,(R (R Z509 u76 76) u90 90)⟩,⟨Z1370,(R Z5434 u102 102),Z1370,Z1370⟩,⟨(R (R Z2237 u108 108) u111 111),Z6079,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3318,(R Z7038 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z730 15),(R Z4930 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1513,(R Z5577 u90 90),Z1513,Z1513⟩,⟨(R Z2399 u102 102),Z6447,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3585,(R Z7200 u82 82),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z162,Z3832,(R Z7407 u88 88),Z162⟩,⟨Z1005,(R Z5056 u76 76),Z1005,Z1005⟩,⟨Z1925,(R (R Z5764 u36 36) u100 100),Z1925,Z1925⟩,⟨(R u113 Z2733 113),(R Z6762 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z374,Z4522,(R Z7556 u88 88),Z374⟩,⟨(R u22 Z1194 22),Z5245,(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2125,Z5833,Z2125,Z2125⟩,⟨Z3073,(R Z6914 u82 82),Z3073,Z3073⟩⟩,⟨⟨(R u44 Z585 44),Z4827,Z7765,(R u44 Z585 44)⟩,⟨Z1403,(R (R Z5471 u36 36) u100 100),Z1403,Z1403⟩,⟨(R u44 Z2265 44),Z6155,(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨Z3380,(R Z7085 u88 88),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4968 u76 76) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R Z5615 u36 36) u100 100),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2518 49),Z6543,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3633,(R Z7219 u82 82),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3694,(R Z7249 u82 82),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5004 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5713 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2546 49),Z6639,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3886,(R Z7497 u88 88),(R u65 Z221 65)⟩,⟨Z1075,(R (R Z5149 u36 36) u100 100),Z1075,Z1075⟩,⟨Z1977,(R (R Z5784 u36 36) u100 100),Z1977,Z1977⟩,⟨Z2860,(R Z6799 u88 88),Z2860,Z2860⟩⟩,⟨⟨(R u1 Z426 1),Z4626,Z7645,(R u1 Z426 1)⟩,⟨Z1289,(R Z5278 u102 102),Z1289,Z1289⟩,⟨(R u44 Z2149 44),Z5871,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R Z3200 u64 64),(R Z6956 u88 88),(R Z3200 u64 64),(R Z3200 u64 64)⟩⟩,⟨⟨Z694,(R Z4874 u102 102),Z694,Z694⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R (R Z5532 u36 36) u90 90) u100 100),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2357,Z6283,Z2357,Z2357⟩,⟨Z3488,Z7131,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3746,(R Z7288 u82 82),(R u1 Z42 1)⟩,⟨Z960,(R (R Z5021 u76 76) u102 102),Z960,Z960⟩,⟨Z1785,Z5734,Z1785,Z1785⟩,⟨(R u49 Z2597 49),Z6719,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u22 Z267 22),(R Z4134 u90 90),(R Z7514 u88 88),(R u22 Z267 22)⟩,⟨(R u22 Z1092 22),Z5174,(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2038,(R Z5800 u102 102),Z2038,Z2038⟩,⟨(R u113 Z2958 113),Z6837,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z478,Z4761,Z7687,Z478⟩,⟨Z1305,Z5306,Z1305,Z1305⟩,⟨Z2181,Z6019,Z2181,Z2181⟩,⟨(R u63 Z3239 63),Z6993,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z715,(R (R (R Z4911 u36 36) u76 76) u100 100),Z715,Z715⟩,⟨Z1500,(R (R Z5553 u90 90) u102 102),Z1500,Z1500⟩,⟨Z2377,(R Z6375 u88 88),Z2377,Z2377⟩,⟨Z3539,(R Z7176 u82 82),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3795,Z7351,(R u65 Z117 65)⟩,⟨Z981,(R Z5041 u76 76),Z981,Z981⟩,⟨Z1892,Z5752,Z1892,Z1892⟩,⟨Z2688,Z6747,Z2688,Z2688⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4386 u90 90) u102 102),(R Z7539 u88 88),(R u79 Z340 79)⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R Z5225 u36 36) u90 90) u100 100),(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),Z5817,(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨Z3002,(R Z6887 u88 88),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z524 15),Z4801,Z7730,(R u15 Z524 15)⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z5455 u102 102),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u44 Z2243 44),Z6099,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3324,(R Z7042 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z737 15),(R Z4935 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u22 Z1517 22),(R (R Z5585 u90 90) u120 120),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6487,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3593,(R (R Z7205 u82 82) u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3848,Z7411,(R Z166 u36 36)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z5099 u120 120),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z1929,(R (R Z5768 u36 36) u100 100),Z1929,Z1929⟩,⟨(R u22 Z2757 22),Z6767,(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨Z383,Z4550,(R Z7564 u88 88),Z383⟩,⟨(R u22 Z1198 22),Z5261,(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2133,(R Z5847 u120 120),Z2133,Z2133⟩,⟨(R u44 Z3091 44),Z6929,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4849 u36 36) u100 100),Z7792,(R u15 Z634 15)⟩,⟨Z1407,Z5499,Z1407,Z1407⟩,⟨Z2300,(R Z6175 u82 82),Z2300,Z2300⟩,⟨Z3395,(R Z7091 u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4973 u76 76) u90 90),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5634,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2527 113),Z6563,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3641,(R Z7226 u82 82),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3701,(R Z7256 u82 82),(R u65 Z26 65)⟩,⟨Z922,(R (R Z5009 u76 76) u120 120),Z922,Z922⟩,⟨(R Z1734 u36 36),(R Z5717 u102 102),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2550 49),Z6663,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4006,(R Z7501 u88 88),(R u65 Z232 65)⟩,⟨(R u22 Z1080 22),(R (R Z5153 u36 36) u100 100),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2004,(R (R Z5788 u36 36) u100 100),Z2004,Z2004⟩,⟨Z2878,Z6807,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z440 65),(R Z4734 u76 76),Z7650,(R u65 Z440 65)⟩,⟨Z1293,(R Z5283 u102 102),Z1293,Z1293⟩,⟨Z2153,(R Z5963 u82 82),Z2153,Z2153⟩,⟨(R u128 Z3215 128),Z6971,(R u128 Z3215 128),(R u128 Z3215 128)⟩⟩,⟨⟨Z702,(R Z4880 u120 120),Z702,Z702⟩,⟨Z1469,(R (R Z5539 u90 90) u120 120),Z1469,Z1469⟩,⟨Z2361,Z6311,Z2361,Z2361⟩,⟨Z3496,Z7143,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3761,(R Z7293 u88 88),(R u65 Z62 65)⟩,⟨Z969,(R (R Z5025 u76 76) u102 102),Z969,Z969⟩,⟨(R Z1789 u36 36),Z5739,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2623 113),Z6723,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4198 u90 90),(R Z7520 u88 88),(R Z294 u86 86)⟩,⟨(R u22 Z1096 22),Z5179,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2045,(R (R Z5804 u102 102) u120 120),Z2045,Z2045⟩,⟨Z2977,Z6854,Z2977,Z2977⟩⟩,⟨⟨Z483,Z4771,Z7696,Z483⟩,⟨Z1310,(R Z5418 u90 90),Z1310,Z1310⟩,⟨(R Z2185 u108 108),(R Z6035 u82 82),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u128 (R u127 Z3291 127) 128),Z7009,(R u128 (R u127 Z3291 127) 128),(R u128 (R u127 Z3291 127) 128)⟩⟩,⟨⟨Z719,(R (R Z4918 u76 76) u120 120),Z719,Z719⟩,⟨Z1504,(R (R Z5558 u90 90) u102 102),Z1504,Z1504⟩,⟨Z2384,(R Z6393 u88 88),Z2384,Z2384⟩,⟨Z3560,(R Z7185 u82 82),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3813,Z7397,(R u65 Z128 65)⟩,⟨Z985,(R Z5046 u76 76),Z985,Z985⟩,⟨Z1897,(R (R (R Z5756 u36 36) u100 100) u102 102),Z1897,Z1897⟩,⟨(R Z2697 u100 100),(R Z6751 u82 82),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u79 Z346 79),Z4426,(R Z7545 u88 88),(R u79 Z346 79)⟩,⟨(R u22 Z1185 22),(R (R Z5232 u90 90) u120 120),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2107,Z5822,Z2107,Z2107⟩,⟨(R Z3013 u90 90),(R Z6901 u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z555 79),Z4812,Z7744,(R u79 Z555 79)⟩,⟨Z1395,Z5462,Z1395,Z1395⟩,⟨(R u44 Z2249 44),(R Z6115 u88 88),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3351,(R Z7050 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z743 79),(R Z4955 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1529,Z5601,Z1529,Z1529⟩,⟨(R Z2478 u64 64),Z6507,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3614,(R (R Z7209 u82 82) u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3860,Z7435,(R Z188 u76 76)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z5108 u90 90),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z1933,(R (R Z5772 u36 36) u100 100),Z1933,Z1933⟩,⟨(R u22 Z2769 22),Z6780,(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨Z394,(R (R Z4566 u36 36) u100 100),Z7571,Z394⟩,⟨Z1202,(R Z5265 u120 120),Z1202,Z1202⟩,⟨(R u44 Z2137 44),(R Z5854 u120 120),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3112,Z6939,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4859 u36 36) u100 100) u102 102),Z7830,(R u79 Z648 79)⟩,⟨Z1411,(R Z5507 u120 120),Z1411,Z1411⟩,⟨Z2339,(R Z6195 u82 82),Z2339,Z2339⟩,⟨Z3408,Z7095,Z3408,Z3408⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4978 u76 76) u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1628 u64 64),Z5639,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2531 113),Z6579,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3647,(R Z7235 u82 82),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3665,(R Z7240 u82 82),(R u1 Z7 1)⟩,⟨(R u79 Z793 79),(R Z4987 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z1653 u88 88) u95 95),Z5694,(R (R Z1653 u88 88) u95 95),(R (R Z1653 u88 88) u95 95)⟩,⟨(R u113 Z2538 113),Z6603,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3868,Z7472,(R (R Z193 u76 76) u100 100)⟩,⟨Z1064,Z5120,Z1064,Z1064⟩,⟨Z1938,(R (R Z5777 u36 36) u100 100),Z1938,Z1938⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),Z6791,(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R Z403 u88 88),(R (R (R Z4578 u36 36) u100 100) u120 120),Z7587,(R Z403 u88 88)⟩,⟨Z1273,(R (R Z5270 u36 36) u100 100),Z1273,Z1273⟩,⟨Z2142,(R Z5861 u120 120),Z2142,Z2142⟩,⟨(R u63 Z3140 63),(R Z6948 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4865 u36 36) u100 100) u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1418,(R Z5517 u90 90),Z1418,Z1418⟩,⟨Z2348,(R Z6219 u82 82),Z2348,Z2348⟩,⟨Z3418,Z7107,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3726,(R Z7271 u82 82),(R u65 Z34 65)⟩,⟨Z940,(R (R (R Z5014 u36 36) u76 76) u100 100),Z940,Z940⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5722 u102 102) u120 120),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2572 113),Z6699,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z244,(R Z4070 u76 76),(R Z7506 u88 88),Z244⟩,⟨(R u22 Z1085 22),(R Z5159 u102 102),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R Z2025 u111 111),(R (R Z5793 u102 102) u120 120),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u49 Z2920 49),Z6825,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4740 u76 76),Z7667,(R u65 Z450 65)⟩,⟨Z1298,Z5294,Z1298,Z1298⟩,⟨Z2168,Z5983,Z2168,Z2168⟩,⟨Z3220,Z6980,Z3220,Z3220⟩⟩,⟨⟨Z707,Z4893,Z707,Z707⟩,⟨Z1481,(R (R (R Z5544 u36 36) u90 90) u100 100),Z1481,Z1481⟩,⟨Z2366,Z6339,Z2366,Z2366⟩,⟨Z3510,Z7162,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3771,(R Z7317 u88 88),(R u65 Z70 65)⟩,⟨Z974,(R Z5030 u76 76),Z974,Z974⟩,⟨(R Z1813 u100 100),(R Z5744 u120 120),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2665,(R Z6731 u82 82),Z2665,Z2665⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4243 u120 120),(R Z7527 u88 88),(R (R Z299 u86 86) u102 102)⟩,⟨Z1130,Z5211,Z1130,Z1130⟩,⟨(R Z2053 u36 36),(R Z5810 u102 102),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2986,Z6867,Z2986,Z2986⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4778,Z7715,(R (R Z506 u76 76) u90 90)⟩,⟨Z1364,(R Z5427 u90 90),Z1364,Z1364⟩,⟨(R u44 Z2191 44),Z6063,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u128 (R u127 Z3300 127) 128),Z7032,(R u128 (R u127 Z3300 127) 128),(R u128 (R u127 Z3300 127) 128)⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4927 u36 36) u76 76) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1510,(R Z5571 u90 90),Z1510,Z1510⟩,⟨(R Z2395 u102 102),Z6435,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3575,(R Z7193 u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z146,Z3829,(R Z7402 u88 88),Z146⟩,⟨Z990,(R Z5053 u76 76),Z990,Z990⟩,⟨(R Z1919 u102 102),(R (R Z5761 u36 36) u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2707 49),(R Z6757 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z366,(R Z4502 u120 120),(R Z7551 u88 88),Z366⟩,⟨Z1191,Z5239,Z1191,Z1191⟩,⟨Z2113,(R Z5829 u120 120),Z2113,Z2113⟩,⟨(R u63 Z3025 63),(R Z6906 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z579,(R Z4819 u90 90),Z7757,Z579⟩,⟨Z1400,(R (R Z5467 u36 36) u100 100),Z1400,Z1400⟩,⟨(R u44 Z2261 44),Z6139,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3363,(R Z7082 u88 88),Z3363,Z3363⟩⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R Z4964 u76 76),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R Z5610 u36 36) u100 100),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2511 49),Z6531,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3619,(R Z7215 u82 82),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3689,(R Z7245 u82 82),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4999 u76 76) u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5710 u36 36) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2543 49),Z6623,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3879,(R Z7491 u88 88),(R u1 Z201 1)⟩,⟨(R Z1071 u86 86),Z5144,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1942,(R (R Z5781 u36 36) u100 100),Z1942,Z1942⟩,⟨(R u63 Z2814 63),(R Z6795 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4610 u102 102) u120 120),Z7641,(R u1 Z414 1)⟩,⟨(R Z1283 u90 90),(R (R (R Z5274 u36 36) u100 100) u120 120),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2146,Z5868,Z2146,Z2146⟩,⟨Z3195,(R Z6952 u88 88),Z3195,Z3195⟩⟩,⟨⟨Z690,(R Z4870 u102 102),Z690,Z690⟩,⟨Z1438,(R (R (R Z5522 u36 36) u90 90) u100 100),Z1438,Z1438⟩,⟨Z2352,Z6255,Z2352,Z2352⟩,⟨Z3456,Z7118,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3732,(R Z7277 u82 82),(R u1 Z38 1)⟩,⟨Z949,(R (R (R (R Z5018 u36 36) u76 76) u100 100) u120 120),Z949,Z949⟩,⟨(R Z1763 u102 102),Z5727,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2594,Z6713,Z2594,Z2594⟩⟩,⟨⟨(R u22 Z261 22),(R Z4090 u76 76),(R Z7511 u88 88),(R u22 Z261 22)⟩,⟨(R u22 Z1089 22),Z5166,(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2030,(R Z5797 u102 102),Z2030,Z2030⟩,⟨(R u49 Z2932 49),Z6829,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z471,(R Z4749 u76 76),Z7677,Z471⟩,⟨Z1302,(R Z5300 u120 120),Z1302,Z1302⟩,⟨Z2172,Z6003,Z2172,Z2172⟩,⟨(R Z3228 u125 125),Z6989,(R Z3228 u125 125),(R Z3228 u125 125)⟩⟩,⟨⟨Z711,(R Z4906 u76 76),Z711,Z711⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R (R Z5549 u36 36) u90 90) u100 100),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨Z2370,(R Z6367 u88 88),Z2370,Z2370⟩,⟨Z3531,Z7172,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3792,Z7336,(R u1 Z104 1)⟩,⟨Z978,(R Z5034 u76 76),Z978,Z978⟩,⟨Z1871,Z5749,Z1871,Z1871⟩,⟨(R Z2672 u36 36),Z6737,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4370 u90 90),(R Z7532 u88 88),(R u79 Z331 79)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z5219 u120 120),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R Z5814 u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨Z2991,Z6881,Z2991,Z2991⟩⟩,⟨⟨(R Z510 u90 90),Z4782,Z7727,(R Z510 u90 90)⟩,⟨Z1375,(R Z5440 u120 120),Z1375,Z1375⟩,⟨(R (R (R Z2238 u108 108) u111 111) u123 123),Z6087,(R (R (R Z2238 u108 108) u111 111) u123 123),(R (R (R Z2238 u108 108) u111 111) u123 123)⟩,⟨Z3319,(R (R Z7039 u82 82) u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z731 15),(R Z4931 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u22 Z1514 22),(R Z5580 u90 90),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R Z2400 u102 102),Z6455,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3586,(R (R Z7202 u82 82) u88 88),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3842,(R Z7408 u88 88),(R Z163 u36 36)⟩,⟨Z1006,(R (R Z5063 u36 36) u100 100),Z1006,Z1006⟩,⟨Z1926,(R (R (R Z5765 u36 36) u100 100) u120 120),Z1926,Z1926⟩,⟨(R u113 Z2745 113),(R Z6763 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z377,Z4538,(R Z7561 u88 88),Z377⟩,⟨(R u22 Z1195 22),(R (R Z5258 u36 36) u100 100),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2128,(R Z5835 u120 120),Z2128,Z2128⟩,⟨(R u44 Z3085 44),(R Z6915 u82 82),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z586,(R Z4835 u120 120),Z7766,Z586⟩,⟨Z1404,(R (R Z5478 u102 102) u120 120),Z1404,Z1404⟩,⟨(R u44 (R Z2266 u36 36) 44),Z6159,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨Z3392,(R Z7087 u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1552 u86 86) u90 90),(R (R Z5622 u102 102) u120 120),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2524 49),Z6547,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3635,(R Z7220 u82 82),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3696,(R Z7253 u82 82),(R u65 Z22 65)⟩,⟨(R u22 Z875 22),(R Z5006 u76 76),(R u22 Z875 22),(R u22 Z875 22)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5714 u36 36) u100 100) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2547 49),Z6643,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3982,(R Z7498 u88 88),(R u65 Z225 65)⟩,⟨(R u22 Z1077 22),(R (R Z5150 u36 36) u100 100),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z1978,(R (R Z5785 u36 36) u100 100),Z1978,Z1978⟩,⟨Z2871,(R Z6802 u88 88),Z2871,Z2871⟩⟩,⟨⟨Z429,Z4646,Z7646,Z429⟩,⟨Z1290,(R Z5280 u102 102),Z1290,Z1290⟩,⟨(R u44 Z2150 44),(R Z5872 u120 120),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z3201 u64 64),(R Z6957 u88 88),(R Z3201 u64 64),(R Z3201 u64 64)⟩⟩,⟨⟨Z695,Z4876,Z695,Z695⟩,⟨(R Z1445 u76 76),(R (R Z5533 u90 90) u102 102),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2358,Z6287,Z2358,Z2358⟩,⟨Z3489,Z7133,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3747,(R Z7289 u82 82),(R u1 Z43 1)⟩,⟨Z964,(R (R Z5022 u76 76) u102 102),Z964,Z964⟩,⟨(R Z1786 u36 36),(R Z5735 u120 120),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2598 49),Z6720,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z269,Z4146,(R Z7515 u88 88),Z269⟩,⟨(R u22 Z1093 22),(R Z5175 u120 120),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2039,(R Z5801 u102 102),Z2039,Z2039⟩,⟨(R (R Z2961 u123 123) u125 125),Z6838,(R (R Z2961 u123 123) u125 125),(R (R Z2961 u123 123) u125 125)⟩⟩,⟨⟨Z480,Z4762,Z7689,Z480⟩,⟨Z1306,(R Z5307 u120 120),Z1306,Z1306⟩,⟨Z2182,Z6023,Z2182,Z2182⟩,⟨(R u63 Z3242 63),Z6994,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z716,(R (R Z4912 u76 76) u102 102),Z716,Z716⟩,⟨Z1501,(R (R Z5554 u90 90) u102 102),Z1501,Z1501⟩,⟨Z2378,(R Z6379 u88 88),Z2378,Z2378⟩,⟨Z3543,(R Z7177 u82 82),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3797,Z7359,(R u65 Z118 65)⟩,⟨Z982,(R Z5043 u76 76),Z982,Z982⟩,⟨Z1893,(R (R (R Z5753 u36 36) u100 100) u102 102),Z1893,Z1893⟩,⟨(R (R Z2694 u100 100) u120 120),(R Z6748 u82 82),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4406 u90 90),(R Z7542 u88 88),(R u79 Z341 79)⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z5228 u90 90),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z2083,Z5818,Z2083,Z2083⟩,⟨Z3003,Z6898,Z3003,Z3003⟩⟩,⟨⟨(R u15 Z531 15),Z4802,Z7732,(R u15 Z531 15)⟩,⟨(R (R Z1392 u95 95) u123 123),Z5456,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u44 Z2245 44),(R Z6103 u82 82),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3326,(R Z7044 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z739 15),(R Z4936 u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u22 Z1518 22),(R (R Z5598 u36 36) u100 100),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6491,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3595,(R (R Z7206 u82 82) u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3849,Z7423,(R Z167 u36 36)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z5104 u90 90),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z1930,(R (R Z5769 u36 36) u100 100),Z1930,Z1930⟩,⟨(R u22 Z2762 22),Z6772,(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨Z386,(R (R (R Z4553 u36 36) u100 100) u102 102),(R Z7565 u88 88),Z386⟩,⟨Z1199,Z5262,Z1199,Z1199⟩,⟨Z2134,Z5848,Z2134,Z2134⟩,⟨(R Z3093 u64 64),(R Z6932 u88 88),(R Z3093 u64 64),(R Z3093 u64 64)⟩⟩,⟨⟨(R u79 Z645 79),Z4852,Z7799,(R u79 Z645 79)⟩,⟨Z1408,(R Z5503 u120 120),Z1408,Z1408⟩,⟨Z2326,(R (R Z6179 u82 82) u88 88),Z2326,Z2326⟩,⟨Z3397,(R Z7092 u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4975 u76 76) u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5635 u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2528 113),Z6567,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3642,(R Z7227 u82 82),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3703,(R Z7263 u82 82),(R u65 Z28 65)⟩,⟨Z927,(R Z5010 u76 76),Z927,Z927⟩,⟨(R Z1735 u36 36),(R Z5718 u102 102),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2551 49),Z6667,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4010 u36 36) u100 100),(R Z7502 u88 88),(R u65 Z233 65)⟩,⟨(R u22 Z1081 22),(R (R (R Z5154 u36 36) u100 100) u120 120),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2007,(R Z5789 u102 102),Z2007,Z2007⟩,⟨(R Z2881 u64 64),Z6816,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4736 u76 76),Z7651,(R u65 Z441 65)⟩,⟨Z1294,(R Z5284 u102 102),Z1294,Z1294⟩,⟨Z2154,Z5967,Z2154,Z2154⟩,⟨(R u128 Z3216 128),Z6972,(R u128 Z3216 128),(R u128 Z3216 128)⟩⟩,⟨⟨Z703,Z4885,Z703,Z703⟩,⟨Z1470,(R Z5540 u90 90),Z1470,Z1470⟩,⟨Z2362,Z6315,Z2362,Z2362⟩,⟨Z3498,Z7150,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3762,(R Z7308 u88 88),(R u65 Z63 65)⟩,⟨Z970,(R (R (R Z5026 u76 76) u102 102) u120 120),Z970,Z970⟩,⟨Z1791,(R Z5740 u120 120),Z1791,Z1791⟩,⟨(R u113 Z2624 113),Z6727,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R Z295 u102 102),Z4206,(R Z7521 u88 88),(R Z295 u102 102)⟩,⟨(R u22 Z1097 22),Z5186,(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z2046,(R Z5805 u102 102),Z2046,Z2046⟩,⟨Z2978,Z6860,Z2978,Z2978⟩⟩,⟨⟨Z484,Z4773,Z7701,Z484⟩,⟨Z1311,(R Z5420 u90 90),Z1311,Z1311⟩,⟨(R Z2186 u108 108),Z6043,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u128 (R u127 Z3293 127) 128),Z7012,(R u128 (R u127 Z3293 127) 128),(R u128 (R u127 Z3293 127) 128)⟩⟩,⟨⟨Z720,(R Z4919 u76 76),Z720,Z720⟩,⟨(R u22 Z1505 22),(R Z5566 u90 90),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2386,(R Z6395 u88 88),Z2386,Z2386⟩,⟨Z3561,(R Z7186 u82 82),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3823,(R Z7398 u88 88),(R u65 Z129 65)⟩,⟨Z986,(R Z5047 u76 76),Z986,Z986⟩,⟨Z1911,(R (R (R Z5757 u36 36) u100 100) u102 102),Z1911,Z1911⟩,⟨(R (R Z2698 u100 100) u120 120),(R Z6752 u82 82),(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩⟩,⟨⟨Z353,(R Z4458 u120 120),(R Z7546 u88 88),Z353⟩,⟨(R u22 Z1186 22),(R Z5234 u90 90),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2108,Z5824,Z2108,Z2108⟩,⟨(R Z3014 u90 90),(R Z6902 u82 82),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4813 u90 90),Z7746,(R u79 Z556 79)⟩,⟨Z1396,Z5463,Z1396,Z1396⟩,⟨(R u44 Z2252 44),Z6119,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3352,(R Z7051 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4956 u36 36) u76 76) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1530,Z5604,Z1530,Z1530⟩,⟨(R u128 Z2494 128),Z6511,(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3615,(R (R Z7211 u82 82) u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3861,Z7436,(R (R Z189 u76 76) u100 100)⟩,⟨Z1023,(R Z5110 u90 90),Z1023,Z1023⟩,⟨Z1934,(R (R Z5773 u36 36) u100 100),Z1934,Z1934⟩,⟨(R u22 Z2773 22),Z6781,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨Z397,(R (R Z4568 u36 36) u100 100),Z7576,Z397⟩,⟨Z1207,Z5266,Z1207,Z1207⟩,⟨(R u44 Z2138 44),(R Z5857 u120 120),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u128 Z3115 128),Z6944,(R u128 Z3115 128),(R u128 Z3115 128)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4861 u36 36) u100 100),Z7831,(R u79 Z656 79)⟩,⟨Z1412,(R Z5510 u90 90),Z1412,Z1412⟩,⟨(R (R Z2342 u111 111) u125 125),(R Z6199 u82 82),(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,⟨Z3410,Z7096,Z3410,Z3410⟩⟩,⟨⟨(R u79 Z786 79),(R Z4980 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1629 u64 64),(R Z5650 u120 120),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2533 113),Z6587,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3649,(R Z7236 u82 82),Z3649,Z3649⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34108 ok34108)
