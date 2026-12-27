import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s24842 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1597464) (lf 90117) (lf 90117)) (node (lf 352291) (lf 981877084186689576) (lf 352291) (lf 352291)) (node (lf 131405666967755) (lf 1004423677142073424) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846315699) (lf 909824986230259762) (lf 16846315699) (lf 16846315699))) (node (node (lf 11342585993) (lf 688195) (lf 11342585993) (lf 11342585993)) (node (lf 33538124898317) (lf 786496) (lf 33538124898317) (lf 33538124898317)) (node (lf 138003542139083) (lf 8117513223126915891208) (lf 138003542139083) (lf 138003542139083)) (lf 139105067245805)) (node (node (lf 79724190736521) (lf 927820693713305616) (lf 79724190736521) (lf 79724190736521)) (node (lf 11363464596172407341076) (lf 14966489108) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 7315726437) (lf 11945787428) (lf 7315726437) (lf 7315726437)) (lf 3391773)) (node (node (lf 12550643867) (lf 95667980976156) (lf 12550643867) (lf 12550643867)) (node (lf 532543) (lf 778300) (lf 532543) (lf 532543)) (node (lf 68727060930667) (lf 11408998442) (lf 68727060930667) (lf 68727060930667)) (lf 3490139))) (node (node (node (lf 1597587) (lf 1134996726765027356) (lf 1597587) (lf 1597587)) (node (lf 127005875314855) (lf 113261241024556) (lf 127005875314855) (lf 127005875314855)) (node (lf 62128917192721) (lf 81372987424776) (lf 62128917192721) (lf 62128917192721)) (node (lf 2023607) (lf 9002956965054864048184) (lf 2023607) (lf 2023607))) (node (node (lf 24740957921293) (lf 13087014998) (lf 24740957921293) (lf 24740957921293)) (node (lf 25841409253391) (lf 786518) (lf 25841409253391) (lf 25841409253391)) (node (lf 53332555767837) (lf 120955675049996) (lf 53332555767837) (lf 53332555767837)) (lf 2105595)) (node (node (lf 10403094675) (lf 774711497837576216) (lf 10403094675) (lf 10403094675)) (node (lf 1515577) (lf 516132) (lf 1515577) (lf 1515577)) (node (lf 1099008067021611204) (lf 1098976173398310948) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3309867)) (node (node (lf 86322065875085) (lf 10469687324) (lf 86322065875085) (lf 86322065875085)) (node (lf 1614019) (lf 16376389748) (lf 1614019) (lf 1614019)) (node (lf 1080994218402152620) (lf 107764488110136) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3211625))) (node (node (node (lf 13221601413) (lf 107213927219244) (lf 13221601413) (lf 13221601413)) (node (lf 31338833158153) (lf 927837185984954414) (lf 31338833158153) (lf 31338833158153)) (node (lf 102158438020455122562727954) (lf 7231871349203642138632) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 17248886969) (lf 8560280149878373056580) (lf 17248886969) (lf 17248886969))) (node (node (lf 774698310208405636) (lf 756683906530738192) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7718002739) (lf 122608834625599) (lf 7718002739) (lf 7718002739)) (node (lf 778319) (lf 115458653700116) (lf 778319) (lf 778319)) (lf 8658067569)) (node (node (lf 85771907383428) (lf 12482723864) (lf 85771907383428) (lf 85771907383428)) (node (lf 94905178124558541550665770) (lf 122609505796132) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 13282160193960349040680) (lf 1098986069003108388) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3473729)) (node (node (lf 221199) (lf 8043555127638289121320) (lf 221199) (lf 221199)) (node (lf 1630405) (lf 1004411580903374904) (lf 1630405) (lf 1630405)) (node (lf 16040911023) (lf 15838576700) (lf 16040911023) (lf 16040911023)) (lf 3449251))) (node (node (node (lf 13356032135) (lf 12483584058) (lf 13356032135) (lf 13356032135)) (node (lf 90068884532266470469812234) (lf 12482773050) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327135043605) (lf 120955406614536) (lf 64327135043605) (lf 64327135043605)) (lf 16846250203)) (node (node (lf 13892722831) (lf 819734302656217104) (lf 13892722831) (lf 13892722831)) (node (lf 4094058533) (lf 1004418174752014344) (lf 4094058533) (lf 4094058533)) (node (lf 1892581) (lf 8117504222524730900500) (lf 1892581) (lf 1892581)) (lf 3178761)) (node (node (lf 31337759301641) (lf 131948912214040) (lf 31337759301641) (lf 31337759301641)) (node (lf 4094124077) (lf 1004418176765280294) (lf 4094124077) (lf 4094124077)) (node (lf 1908905) (lf 114360350015526) (lf 1908905) (lf 1908905)) (lf 3293515)) (node (node (lf 8191210140627507527822) (lf 113260972589096) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12175256455500754599946) (lf 1004423676336767044) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1153054011731837160) (lf 115462680232016) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 927831143100301328)))) (node (node (node (node (lf 1138821) (lf 13086933016) (lf 1138821) (lf 1138821)) (node (lf 1466531) (lf 837764092986343468) (lf 1466531) (lf 1466531)) (node (lf 131405532717255) (lf 1098993770618060882) (lf 131405532717255) (lf 131405532717255)) (node (lf 8389566549) (lf 9002893911361545863218) (lf 8389566549) (lf 8389566549))) (node (node (lf 2885902347) (lf 1597536) (lf 2885902347) (lf 2885902347)) (node (lf 59927477723173) (lf 138546787287104) (lf 59927477723173) (lf 59927477723173)) (node (lf 8191345281055680184474) (lf 8707908112678497615880) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 141304224719069)) (node (node (lf 114909770817677) (lf 79170609250320) (lf 114909770817677) (lf 114909770817677)) (node (lf 93694038668630720082395158) (lf 122605479100436) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7852630117) (lf 13288128548) (lf 7852630117) (lf 7852630117)) (lf 3490079)) (node (node (lf 12550627467) (lf 102265050841116) (lf 12550627467) (lf 12550627467)) (node (lf 1564859) (lf 13289119814) (lf 1564859) (lf 1564859)) (node (lf 13429788193594314407980) (lf 120957688315946) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3375457))) (node (node (node (lf 2483101701) (lf 13087604776) (lf 2483101701) (lf 2483101701)) (node (lf 6715398561535624495238) (lf 11543511084) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14027448465) (lf 801715503818375176) (lf 14027448465) (lf 14027448465)) (node (lf 2023669) (lf 1098986069003108412) (lf 2023669) (lf 2023669))) (node (node (lf 9887652997286160605194) (lf 702640708586242064) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 96218744414351) (lf 131956025983066) (lf 96218744414351) (lf 96218744414351)) (node (lf 12839492372788973043740) (lf 9932406804) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 2105535)) (node (node (lf 14161207443) (lf 981877083783626776) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558553) (lf 122607492284452) (lf 35737953558553) (lf 35737953558553)) (node (lf 7047274535) (lf 1098979471933243428) (lf 7047274535) (lf 7047274535)) (lf 3457325)) (node (node (lf 121506840682645) (lf 138548935098396) (lf 121506840682645) (lf 121506840682645)) (node (lf 1459221260487139394) (lf 882810542271004722) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1957999) (lf 115461069619256) (lf 1957999) (lf 1957999)) (lf 3178861))) (node (node (node (lf 1543577607) (lf 927848737299611694) (lf 1543577607) (lf 1543577607)) (node (lf 101716168335497) (lf 11677630510) (lf 101716168335497) (lf 101716168335497)) (node (lf 133055068520594) (lf 8117315064743311228936) (lf 133055068520594) (lf 133055068520594)) (node (lf 2056315) (lf 8117504250012521594950) (lf 2056315) (lf 2056315))) (node (node (lf 1171471) (lf 756683908007133200) (lf 1171471) (lf 1171471)) (node (lf 133603213631667) (lf 1004384089891045384) (lf 133603213631667) (lf 133603213631667)) (node (lf 12987084341976450695248) (lf 134150351650836) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 8657969217)) (node (node (lf 10470203524) (lf 5637668888) (lf 10470203524) (lf 10470203524)) (node (lf 138001260109995) (lf 129755190755364) (lf 138001260109995) (lf 138001260109995)) (node (lf 16175145191) (lf 1098993765584617508) (lf 16175145191) (lf 16175145191)) (lf 3178821)) (node (node (lf 1319063) (lf 100066832859176) (lf 1319063) (lf 1319063)) (node (lf 15637995657) (lf 107764957872188) (lf 15637995657) (lf 15637995657)) (node (lf 62129856946281) (lf 114362363281476) (lf 62129856946281) (lf 62129856946281)) (lf 3416479))) (node (node (node (lf 13745036271621) (lf 1135009371618508858) (lf 13745036271621) (lf 13745036271621)) (node (lf 102815948431499) (lf 1080966172667019322) (lf 102815948431499) (lf 102815948431499)) (node (lf 47834326425623) (lf 9002812823478508863496) (lf 47834326425623) (lf 47834326425623)) (lf 2072701)) (node (node (lf 13892706439) (lf 79170474868752) (lf 13892706439) (lf 13892706439)) (node (lf 7852154917) (lf 1099000913752653832) (lf 7852154917) (lf 7852154917)) (node (lf 1876131) (lf 11140382756) (lf 1876131) (lf 1876131)) (lf 3178765)) (node (node (lf 10330428900450345598996) (lf 92369446043676) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 68723570860077) (lf 14966669354) (lf 68723570860077) (lf 68723570860077)) (node (lf 7181262891) (lf 134151559610406) (lf 7181262891) (lf 7181262891)) (lf 3244369)) (node (node (lf 4362346525) (lf 11275075624) (lf 4362346525) (lf 4362346525)) (node (lf 1053962173398212802) (lf 1004418178912763974) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1153054011597586640) (lf 134154378182736) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 89619862126608)))) (node (node (node (node (lf 1138823) (lf 756694358065217564) (lf 1138823) (lf 1138823)) (node (lf 30239724216359) (lf 837764095133827116) (lf 30239724216359) (lf 30239724216359)) (node (lf 8191291231262545068174) (lf 1099005865245966440) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 138554908754148) (lf 882806686598266936) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 11476770955) (lf 113262784593998) (lf 11476770955) (lf 11476770955)) (node (lf 130303739125901) (lf 119860592590926) (lf 130303739125901) (lf 130303739125901)) (node (lf 1810525) (lf 882782497342259212) (lf 1810525) (lf 1810525)) (lf 1153060609606975724)) (node (node (lf 936836693155233932) (lf 1134986279256752144) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 101717107957911) (lf 1004417076045676564) (lf 101717107957911) (lf 101717107957911)) (node (lf 7852564517) (lf 14764703780) (lf 7852564517) (lf 7852564517)) (lf 3227941)) (node (node (lf 33537051025421) (lf 10469507100) (lf 33537051025421) (lf 33537051025421)) (node (lf 11806492703664705601592) (lf 13960208464) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 132507057873069) (lf 1044928579018129450) (lf 132507057873069) (lf 132507057873069)) (lf 3490145))) (node (node (node (lf 4630618117) (lf 107213658783784) (lf 4630618117) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 8855364991469339918380) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1728595) (lf 936823494652755976) (lf 1728595) (lf 1728595)) (node (lf 2023609) (lf 1044949469739221052) (lf 2023609) (lf 2023609))) (node (node (lf 95117487743115) (lf 79170474541072) (lf 95117487743115) (lf 95117487743115)) (node (lf 1071961176664260774) (lf 138554572243056) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 138553297944732) (lf 91269397528596) (lf 138553297944732) (lf 138553297944732)) (lf 2056383)) (node (node (lf 7748434236364146507923) (lf 11543085080) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825541145) (lf 14965768228) (lf 3825541145) (lf 3825541145)) (node (lf 16040911047) (lf 115454224334884) (lf 16040911047) (lf 16040911047)) (lf 3424567)) (node (node (lf 8117288054694580748428) (lf 1134992876326518812) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 125357547602052) (lf 1004423675128807474) (lf 125357547602052) (lf 125357547602052)) (node (lf 7449731119) (lf 134152767569976) (lf 7449731119) (lf 7449731119)) (lf 3285391))) (node (node (node (lf 9597689991) (lf 927848737836482614) (lf 9597689991) (lf 9597689991)) (node (lf 127555698237606) (lf 12214337590) (lf 127555698237606) (lf 127555698237606)) (node (lf 64327672045651) (lf 765686707470549000) (lf 64327672045651) (lf 64327672045651)) (node (lf 8255266907) (lf 9003002014245277368400) (lf 8255266907) (lf 8255266907))) (node (node (lf 5301739535) (lf 9297915697060171284496) (lf 5301739535) (lf 5301739535)) (node (lf 1089973376620322978) (lf 860280996443275272) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 12987084341976450596896) (lf 9002812830075578630164) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 2105585)) (node (node (lf 3691192343) (lf 688152) (lf 3691192343) (lf 3691192343)) (node (lf 1126004372998078634) (lf 12819152934) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15638257833) (lf 1099005860212703268) (lf 15638257833) (lf 15638257833)) (lf 3293509)) (node (node (lf 1269911) (lf 102265856147496) (lf 1269911) (lf 1269911)) (node (lf 1613961) (lf 122609505796156) (lf 1613961) (lf 1613961)) (node (lf 13577380161132323209296) (lf 129755526299716) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3383707))) (node (node (node (lf 9740061028098481635332) (lf 1597504) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8633913991695816810658) (lf 138550948364346) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 51133398278219) (lf 936823494652952584) (lf 51133398278219) (lf 51133398278219)) (lf 68727329366077)) (node (node (lf 9346855575561) (lf 1134986279256588304) (lf 9346855575561) (lf 9346855575561)) (node (lf 7852236857) (lf 1004393985764278284) (lf 7852236857) (lf 7852236857)) (node (lf 1892515) (lf 936839987327189028) (lf 1892515) (lf 1892515)) (lf 3457297)) (node (node (lf 1269787) (lf 9297915703657241051164) (lf 1269787) (lf 1269787)) (node (lf 8389140541) (lf 1062972119015325738) (lf 8389140541) (lf 8389140541)) (node (lf 15906726059) (lf 990883183661121574) (lf 15906726059) (lf 15906726059)) (lf 3227987)) (node (node (lf 6509830169) (lf 8043708250025619996712) (lf 6509830169) (lf 6509830169)) (node (lf 8634058124478159274122) (lf 1099000917913403462) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7718199347) (lf 129757136912476) (lf 7718199347) (lf 7718199347)) (lf 107213926793240)))) (node (node (node (node (lf 1204363) (lf 89620667170844) (lf 1204363) (lf 1204363)) (node (lf 100617059377319) (lf 94563771875372) (lf 100617059377319) (lf 100617059377319)) (node (lf 1712209) (lf 630578717038575624) (lf 1712209) (lf 1712209)) (node (lf 7986798647) (lf 7748515317645549535288) (lf 7986798647) (lf 7986798647))) (node (node (lf 13624369291) (lf 1135020368882270286) (lf 13624369291) (lf 13624369291)) (node (lf 129753983303820) (lf 14630469716) (lf 129753983303820) (lf 129753983303820)) (node (lf 68725718605909) (lf 9395732492) (lf 68725718605909) (lf 68725718605909)) (lf 1153060609204256988)) (node (node (lf 5570207763) (lf 10469212184) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651925158) (lf 1099000914557960212) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15638241477) (lf 828760191729549348) (lf 15638241477) (lf 15638241477)) (lf 3227943)) (node (node (lf 51131384569869) (lf 1080949679992602652) (lf 51131384569869) (lf 51131384569869)) (node (lf 565315) (lf 15571083368) (lf 565315) (lf 565315)) (node (lf 139104396091565) (lf 114361155321906) (lf 139104396091565) (lf 139104396091565)) (lf 3228003))) (node (node (node (lf 9463472261) (lf 11544059948) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241189) (lf 1080958476085887020) (lf 57727112241189) (lf 57727112241189)) (node (lf 50033618214931) (lf 1098953083654012936) (lf 50033618214931) (lf 50033618214931)) (node (lf 2007273) (lf 8117459212916736180292) (lf 2007273) (lf 2007273))) (node (node (lf 95118293082253) (lf 702640712344371216) (lf 95118293082253) (lf 95118293082253)) (node (lf 1466419) (lf 131948912312404) (lf 1466419) (lf 1466419)) (node (lf 1826911) (lf 107762072190996) (lf 1826911) (lf 1826911)) (lf 1958111)) (node (node (lf 5704458261) (lf 12214255640) (lf 5704458261) (lf 5704458261)) (node (lf 1531963) (lf 122608834625572) (lf 1531963) (lf 1531963)) (node (lf 15503777959) (lf 945863679390810148) (lf 15503777959) (lf 15503777959)) (lf 3350935)) (node (node (lf 990879889489035404) (lf 774711499179786280) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12027736550504384708614) (lf 1098983324385181746) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175194287) (lf 13959299132) (lf 16175194287) (lf 16175194287)) (lf 3539313))) (node (node (node (lf 11208351879) (lf 107214598307894) (lf 11208351879) (lf 11208351879)) (node (lf 127555698237576) (lf 12214501430) (lf 127555698237576) (lf 127555698237576)) (node (lf 64327135158293) (lf 107761266884616) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980599003) (lf 9003056064037875679324) (lf 16980599003) (lf 16980599003))) (node (node (lf 5301985295) (lf 774698306382430224) (lf 5301985295) (lf 5301985295)) (node (lf 4094107699) (lf 891817738707189768) (lf 4094107699) (lf 4094107699)) (node (lf 843843) (lf 1098959680723976212) (lf 843843) (lf 843843)) (lf 3219847)) (node (node (lf 5838921751) (lf 16912449560) (lf 5838921751) (lf 5838921751)) (node (lf 4362575931) (lf 122606687060006) (lf 4362575931) (lf 4362575931)) (node (lf 15638241449) (lf 11140562982) (lf 15638241449) (lf 15638241449)) (lf 3293511)) (node (node (lf 1237135) (lf 981877083783823400) (lf 1237135) (lf 1237135)) (node (lf 1908873) (lf 134155384815676) (lf 1908873) (lf 1908873)) (node (lf 141303419347177) (lf 129755660517446) (lf 141303419347177) (lf 141303419347177)) (lf 878287698908119056))) (node (node (node (lf 11342520455) (lf 138549404860480) (lf 11342520455) (lf 11342520455)) (node (lf 1417261) (lf 13825065024) (lf 1417261) (lf 1417261)) (node (lf 104576584825608357357961242) (lf 8117450172732132589576) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 114852675792889672658419772)) (node (node (lf 10035389073414974177288) (lf 119856431841296) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 4093943829) (lf 1004411577950584844) (lf 4093943829) (lf 4093943829)) (node (lf 1990851) (lf 1098969576328445988) (lf 1990851) (lf 1990851)) (lf 3375385)) (node (node (lf 3959644179) (lf 774704903452196892) (lf 3959644179) (lf 3959644179)) (node (lf 4094009373) (lf 12819300408) (lf 4094009373) (lf 4094009373)) (node (lf 16846250155) (lf 8560226090190170095654) (lf 16846250155) (lf 16846250155)) (lf 3424599)) (node (node (lf 10805813393) (lf 92365419872296) (lf 10805813393) (lf 10805813393)) (node (lf 44535523106831) (lf 1062960575552520266) (lf 44535523106831) (lf 44535523106831)) (node (lf 16443662515) (lf 134156257230956) (lf 16443662515) (lf 16443662515)) (lf 4496818200))))) (node (node (node (node (node (lf 90119) (lf 113262784528408) (lf 90119) (lf 90119)) (node (lf 417827) (lf 1080956277062631464) (lf 417827) (lf 417827)) (node (lf 114912858300559) (lf 1099000918584492112) (lf 114912858300559) (lf 114912858300559)) (node (lf 16309182643) (lf 990889780730888242) (lf 16309182643) (lf 16309182643))) (node (node (lf 756683911430455428) (lf 704547) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 59927477723179) (lf 16107044928) (lf 59927477723179) (lf 59927477723179)) (node (lf 121510733373595) (lf 9002956938666584981512) (lf 121510733373595) (lf 121510733373595)) (lf 139105067245789)) (node (node (lf 114908697059469) (lf 927820693847523344) (lf 114908697059469) (lf 114908697059469)) (node (lf 1499191) (lf 860285395295158292) (lf 1499191) (lf 1499191)) (node (lf 7852597349) (lf 12348489764) (lf 7852597349) (lf 7852597349)) (lf 3490077)) (node (node (lf 14698127515) (lf 783712102706954268) (lf 14698127515) (lf 14698127515)) (node (lf 516155) (lf 1826876) (lf 516155) (lf 516155)) (node (lf 68727060930605) (lf 107763548586026) (lf 68727060930605) (lf 68727060930605)) (lf 3244381))) (node (node (node (lf 7158066364012550996100) (lf 774711505823563816) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100617059360903) (lf 11543412780) (lf 100617059360903) (lf 100617059360903)) (node (lf 1513271052884099088) (lf 7231790284410349322248) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16577880247) (lf 8560280143281303289912) (lf 16577880247) (lf 16577880247))) (node (node (lf 80999653353768227677749252) (lf 131954482479190) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 61026049810471) (lf 16107044950) (lf 61026049810471) (lf 61026049810471)) (node (lf 68725987057693) (lf 127552744914956) (lf 68725987057693) (lf 68725987057693)) (lf 2105591)) (node (node (lf 12013707411) (lf 92363272028184) (lf 12013707411) (lf 12013707411)) (node (lf 4362543159) (lf 1564708) (lf 4362543159) (lf 4362543159)) (node (lf 1892455) (lf 101159096746020) (lf 1892455) (lf 1892455)) (lf 3326251)) (node (node (lf 121506572230805) (lf 119857237147676) (lf 121506572230805) (lf 121506572230805)) (node (lf 1630403) (lf 1004403883919212594) (lf 1630403) (lf 1630403)) (node (lf 1135039063399415980) (lf 108863999754296) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3260777))) (node (node (node (lf 13221666949) (lf 1080958479508570156) (lf 13221666949) (lf 13221666949)) (node (lf 57728185999397) (lf 95663283503150) (lf 57728185999397) (lf 57728185999397)) (node (lf 133605361344659) (lf 7305658325498614562824) (lf 133605361344659) (lf 133605361344659)) (node (lf 2105529) (lf 9003002007648207601732) (lf 2105529) (lf 2105529))) (node (node (lf 774704907479523466) (lf 92368640737296) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 63225610002451) (lf 122609103093823) (lf 63225610002451) (lf 63225610002451)) (node (lf 1827035) (lf 120956211920916) (lf 1827035) (lf 1827035)) (lf 8658067553)) (node (node (lf 10470203538) (lf 102260219002904) (lf 10470203538) (lf 10470203538)) (node (lf 94905178124558541550665754) (lf 122609640030244) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1621353597059760168) (lf 990906273405468708) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3506497)) (node (node (lf 188431) (lf 774711501327269928) (lf 188431) (lf 188431)) (node (lf 1712327) (lf 1004418177973239864) (lf 1712327) (lf 1712327)) (node (lf 16040714415) (lf 16375513148) (lf 16040714415) (lf 16040714415)) (lf 3187075))) (node (node (node (lf 7305658333200028598407) (lf 927843788759089210) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 102816082665643) (lf 102260219052090) (lf 102816082665643) (lf 102816082665643)) (node (lf 12544308438262509879316) (lf 127552476479496) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 16846250171)) (node (node (lf 11745222795) (lf 837748699823554576) (lf 11745222795) (lf 11745222795)) (node (lf 4094058517) (lf 1004423672310235144) (lf 4094058517) (lf 4094058517)) (node (lf 1925349) (lf 8117513229723985657876) (lf 1925349) (lf 1925349)) (lf 3211529)) (node (node (lf 31337759285257) (lf 138546787287064) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094124061) (lf 1062972118746890278) (lf 4094124061) (lf 4094124061)) (node (lf 1925227) (lf 120957419880486) (lf 1925227) (lf 1925227)) (lf 3359055)) (node (node (lf 1318945) (lf 11274977320) (lf 1318945) (lf 1318945)) (node (lf 12175328513094792527882) (lf 1044942878508122180) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1085498367919587536) (lf 120960238452816) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 107212048072720)))) (node (node (node (node (lf 1204357) (lf 10939531288) (lf 1204357) (lf 1204357)) (node (lf 3020234789) (lf 102266124582956) (lf 3020234789) (lf 3020234789)) (node (lf 113813078204559) (lf 1099000918718709842) (lf 113813078204559) (lf 113813078204559)) (node (lf 13724936101522781798484) (lf 9002902918560800620594) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5033517067) (lf 16107724912) (lf 5033517067) (lf 5033517067)) (node (lf 59926403915789) (lf 1135039055815114816) (lf 59926403915789) (lf 59926403915789)) (node (lf 9224371956933029675162) (lf 666609713080860684) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141304224653533)) (node (node (lf 720655664502898824) (lf 981863889644453904) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 93696104730989123407855638) (lf 1004410478975811604) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7315693637) (lf 13556596772) (lf 7315693637) (lf 7315693637)) (lf 3522847)) (node (node (lf 14698111115) (lf 837755299040804892) (lf 14698111115) (lf 14698111115)) (node (lf 1564855) (lf 14966898758) (lf 1564855) (lf 1564855)) (node (lf 13429788191944845590572) (lf 127554758180906) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3408225))) (node (node (node (lf 4630585349) (lf 107213658685480) (lf 4630585349) (lf 4630585349)) (node (lf 8486322024707362447522) (lf 131952938975276) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 132505178595473) (lf 828737101985251336) (lf 132505178595473) (lf 132505178595473)) (node (lf 16577896633) (lf 936857579513495612) (lf 16577896633) (lf 16577896633))) (node (node (lf 9887652997285959254020) (lf 756683904919994384) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 131403384971431) (lf 138553095848026) (lf 131403384971431) (lf 131403384971431)) (node (lf 139103053766813) (lf 801722100888141844) (lf 139103053766813) (lf 139103053766813)) (lf 2056439)) (node (node (lf 12013756563) (lf 92365419511832) (lf 12013756563) (lf 12013756563)) (node (lf 31339772715033) (lf 105015708942372) (lf 31339772715033) (lf 31339772715033)) (node (lf 6912794663) (lf 107756703416356) (lf 6912794663) (lf 6912794663)) (lf 3359023)) (node (node (lf 121506840682637) (lf 981870486714220572) (lf 121506840682637) (lf 121506840682637)) (node (lf 1459221259480481796) (lf 891817741525762098) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7584211047) (lf 120958627840056) (lf 7584211047) (lf 7584211047)) (lf 3244397))) (node (node (node (lf 2617319431) (lf 107214061436974) (lf 2617319431) (lf 2617319431)) (node (lf 128105521160359) (lf 927837187193028654) (lf 128105521160359) (lf 128105521160359)) (node (lf 1089990970752647314) (lf 8560036922513145774088) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8389615731) (lf 8117513257211776352326) (lf 8389615731) (lf 8389615731))) (node (node (lf 1140973579) (lf 8043537100045640073232) (lf 1140973579) (lf 1140973579)) (node (lf 133602945163411) (lf 105012487553032) (lf 133602945163411) (lf 133602945163411)) (node (lf 12986944728738600452128) (lf 6789203541226405904404) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 8657838145)) (node (node (lf 1237015) (lf 6442975256) (lf 1237015) (lf 1237015)) (node (lf 138001260109979) (lf 129757338239012) (lf 138001260109979) (lf 138001260109979)) (node (lf 16175145191) (lf 1044956066809085988) (lf 16175145191) (lf 16175145191)) (lf 3195205)) (node (node (lf 1319055) (lf 819747496795750440) (lf 1319055) (lf 1319055)) (node (lf 1712325) (lf 122608700391484) (lf 1712325) (lf 1712325)) (node (lf 62129722695761) (lf 115461874925636) (lf 62129722695761) (lf 62129722695761)) (lf 3506557))) (node (node (node (lf 22541666230281) (lf 524323) (lf 22541666230281) (lf 22541666230281)) (node (lf 129205167038635) (lf 1135009369000771642) (lf 129205167038635) (lf 129205167038635)) (node (lf 12618104422856248672278) (lf 828737102253850632) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 68727732019261)) (node (node (lf 13892968591) (lf 79170609086480) (lf 13892968591) (lf 13892968591)) (node (lf 7852154901) (lf 860268902083624972) (lf 7852154901) (lf 7852154901)) (node (lf 1925351) (lf 801731996492808228) (lf 1925351) (lf 1925351)) (lf 3293453)) (node (node (lf 10330428896601853558792) (lf 756690504942682140) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723570860061) (lf 860285396771553322) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040960235) (lf 801731997163995174) (lf 16040960235) (lf 16040960235)) (lf 3342673)) (node (node (lf 6509830173) (lf 131952670539816) (lf 6509830173) (lf 6509830173)) (node (lf 981897982089117834) (lf 1004423676470984774) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1990771) (lf 120960372670546) (lf 1990771) (lf 1990771)) (lf 107212048171024)))) (node (node (node (node (lf 1204359) (lf 774708756574732316) (lf 1204359) (lf 1204359)) (node (lf 56628540203047) (lf 9297996777246626889772) (lf 56628540203047) (lf 56628540203047)) (node (lf 8781650092566125297806) (lf 1099008064269221996) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2023543) (lf 990893079265771576) (lf 2023543) (lf 2023543))) (node (node (lf 13624254603) (lf 113260637192270) (lf 13624254603) (lf 13624254603)) (node (lf 11611226252) (lf 13825212494) (lf 11611226252) (lf 11611226252)) (node (lf 53332555817045) (lf 91268860657676) (lf 53332555817045) (lf 53332555817045)) (lf 1153060609606975708)) (node (node (lf 936836693155233928) (lf 756690501989793816) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 101717107859607) (lf 1004418175557320724) (lf 101717107859607) (lf 101717107859607)) (node (lf 6778560549) (lf 15570108452) (lf 6778560549) (lf 6778560549)) (lf 3309861)) (node (node (lf 33537050976269) (lf 927827290380304412) (lf 33537050976269) (lf 33537050976269)) (node (lf 96718788228421268288241696) (lf 14966997074) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 139104127639725) (lf 101167015591986) (lf 139104127639725) (lf 139104127639725)) (lf 3514795))) (node (node (node (lf 2483200005) (lf 819749701120606252) (lf 2483200005) (lf 2483200005)) (node (lf 1384489) (lf 94564443127852) (lf 1384489) (lf 1384489)) (node (lf 50033618231379) (lf 990866690986508296) (lf 50033618231379) (lf 50033618231379)) (node (lf 17248985321) (lf 990907372917112892) (lf 17248985321) (lf 17248985321))) (node (node (lf 95118293049483) (lf 79171279847440) (lf 95118293049483) (lf 95118293049483)) (node (lf 1071961176664260750) (lf 113256140800078) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 138553297944732) (lf 97866467393556) (lf 138553297944732) (lf 138553297944732)) (lf 2023663)) (node (node (lf 1220629) (lf 94563637493784) (lf 1220629) (lf 1220629)) (node (lf 35737953443865) (lf 107764957872164) (lf 35737953443865) (lf 35737953443865)) (node (lf 16040911015) (lf 120952453562404) (lf 16040911015) (lf 16040911015)) (lf 3522871)) (node (node (lf 990879889489084564) (lf 1080949679992864796) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1630279) (lf 1044940128856637490) (lf 1630279) (lf 1630279)) (node (lf 16175194347) (lf 13153894460) (lf 16175194347) (lf 16175194347)) (lf 3457393))) (node (node (node (lf 10134560903) (lf 107214598225974) (lf 10134560903) (lf 10134560903)) (node (lf 127554691580040) (lf 100061195796534) (lf 127554691580040) (lf 127554691580040)) (node (lf 51132995624981) (lf 97865662087176) (lf 51132995624981) (lf 51132995624981)) (node (lf 8255135803) (lf 8560280157574954451026) (lf 8255135803) (lf 8255135803))) (node (node (lf 5301723147) (lf 6420241635954756255760) (lf 5301723147) (lf 5301723147)) (node (lf 1089971177395601554) (lf 12818907144) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 843877) (lf 828743699323617300) (lf 843877) (lf 843877)) (lf 3162371)) (node (node (lf 5838675991) (lf 14630469656) (lf 5838675991) (lf 5838675991)) (node (lf 1126004372998078618) (lf 14966636582) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16175145189) (lf 93469628776486) (lf 16175145189) (lf 16175145189)) (lf 3342661)) (node (node (lf 1269903) (lf 837761895305265192) (lf 1269903) (lf 1269903)) (node (lf 15637979273) (lf 122609640030268) (lf 15637979273) (lf 15637979273)) (node (lf 132507192107241) (lf 134153572876356) (lf 132507192107241) (lf 132507192107241)) (lf 3441023))) (node (node (node (lf 9740061028098951421956) (lf 119857706909760) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 8633859947400709554314) (lf 102261024522298) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 67626206978131) (lf 990866690986704904) (lf 67626206978131) (lf 67626206978131)) (lf 68727329235005)) (node (node (lf 44531361898505) (lf 113259361976336) (lf 44531361898505) (lf 44531361898505)) (node (lf 3825508373) (lf 14966423564) (lf 3825508373) (lf 3825508373)) (node (lf 1990891) (lf 990883183660941348) (lf 1990891) (lf 1990891)) (lf 3490065)) (node (node (lf 1946378259) (lf 6862963500321660567580) (lf 1946378259) (lf 1946378259)) (node (lf 35738221912093) (lf 1098983323848310826) (lf 35738221912093) (lf 35738221912093)) (node (lf 16040943819) (lf 1044926379994873894) (lf 16040943819) (lf 16040943819)) (lf 3277139)) (node (node (lf 4362346513) (lf 927833888658145320) (lf 4362346513) (lf 4362346513)) (node (lf 1695823) (lf 1004417079669555274) (lf 1695823) (lf 1695823)) (node (lf 16577896691) (lf 134155183489116) (lf 16577896691) (lf 16577896691)) (lf 107214061027352)))) (node (node (node (node (lf 1335435) (lf 10940022812) (lf 1335435) (lf 1335435)) (node (lf 96218610196615) (lf 981879282807078956) (lf 96218610196615) (lf 96218610196615)) (node (lf 62128917192783) (lf 76974940848136) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986667575) (lf 8117450199120411656248) (lf 7986667575) (lf 7986667575))) (node (node (lf 13624500363) (lf 13086933076) (lf 13624500363) (lf 13624500363)) (node (lf 129753983303820) (lf 786516) (lf 129753983303820) (lf 129753983303820)) (node (lf 51133398294557) (lf 107761535320076) (lf 51133398294557) (lf 51133398294557)) (lf 1007735)) (node (node (lf 5570256915) (lf 927827290380009496) (lf 5570256915) (lf 5570256915)) (node (lf 9076653869361651925142) (lf 122606686879780) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16443613413) (lf 97860561813540) (lf 16443613413) (lf 16443613413)) (lf 3309863)) (node (node (lf 85837127537679366701088780) (lf 1134992876326354972) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 581699) (lf 15839256684) (lf 581699) (lf 581699)) (node (lf 139104127590573) (lf 120958225186866) (lf 139104127590573) (lf 139104127590573)) (lf 3309923))) (node (node (node (lf 10000343173) (lf 107213927137324) (lf 10000343173) (lf 10000343173)) (node (lf 31338833174537) (lf 1135001672419639340) (lf 31338833174537) (lf 31338833174537)) (node (lf 63227757748243) (lf 91268592222216) (lf 63227757748243) (lf 63227757748243)) (node (lf 16443580601) (lf 8117513256112264724548) (lf 16443580601) (lf 16443580601))) (node (node (lf 95118293049477) (lf 8043483056850111528976) (lf 95118293049477) (lf 95118293049477)) (node (lf 3959873587) (lf 138546787385428) (lf 3959873587) (lf 3959873587)) (node (lf 794719) (lf 108861583835156) (lf 794719) (lf 794719)) (lf 1958079)) (node (node (lf 5704491029) (lf 100061195714584) (lf 5704491029) (lf 5704491029)) (node (lf 33539064487979) (lf 111063492804644) (lf 33539064487979) (lf 33539064487979)) (node (lf 9076870068535266164902) (lf 990899676335603748) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375425)) (node (node (lf 270359) (lf 94569274638376) (lf 270359) (lf 270359)) (node (lf 15503843527) (lf 1099000916571226162) (lf 15503843527) (lf 15503843527)) (node (lf 16040943823) (lf 14093533244) (lf 16040943823) (lf 16040943823)) (lf 3277173))) (node (node (node (lf 13355835527) (lf 1080963977066709046) (lf 13355835527) (lf 13355835527)) (node (lf 1400875) (lf 12214517814) (lf 1400875) (lf 1400875)) (node (lf 64327672045637) (lf 108860778528776) (lf 64327672045637) (lf 64327672045637)) (lf 16980598971)) (node (node (lf 9731956875) (lf 774698307187736592) (lf 9731956875) (lf 9731956875)) (node (lf 3825623077) (lf 1004411577682149384) (lf 3825623077) (lf 3825623077)) (node (lf 843811) (lf 7748515297854340235284) (lf 843811) (lf 843811)) (lf 3285391)) (node (node (lf 12282159251) (lf 113255335444504) (lf 12282159251) (lf 12282159251)) (node (lf 35738222026797) (lf 1004410480183771174) (lf 35738222026797) (lf 35738222026797)) (node (lf 1974505) (lf 107763280150566) (lf 1974505) (lf 1974505)) (lf 3162443)) (node (node (lf 1826967) (lf 92365419708456) (lf 1826967) (lf 1826967)) (node (lf 1044949476048404616) (lf 1004411581708681284) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 132507057856721) (lf 114362765934666) (lf 132507057856721) (lf 132507057856721)) (lf 774708755769425936))) (node (node (node (lf 92918464454789) (lf 13826023502) (lf 92918464454789) (lf 92918464454789)) (node (lf 33538124898341) (lf 688192) (lf 33538124898341) (lf 33538124898341)) (node (lf 104576584825608357357895706) (lf 9002893888271801679880) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 114852675792889672658288700)) (node (node (lf 10035389081661512728588) (lf 9664462864) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 7852236837) (lf 1099000914021089292) (lf 7852236837) (lf 7852236837)) (node (lf 1990819) (lf 11408850980) (lf 1990819) (lf 1990819)) (lf 3424537)) (node (node (lf 6107389979) (lf 774704904257503260) (lf 6107389979) (lf 6107389979)) (node (lf 8389107757) (lf 12348809272) (lf 8389107757) (lf 8389107757)) (node (lf 15772246187) (lf 8560280133385698639910) (lf 15772246187) (lf 15772246187)) (lf 3490135)) (node (node (lf 10805805200) (lf 1080956277062533160) (lf 10805805200) (lf 10805805200)) (node (lf 100949364644900102929465358) (lf 1062972121162809418) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880275) (lf 828760191998033970) (lf 16577880275) (lf 16577880275)) (lf 286744))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 13086916632) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 1134999473396383784) (lf 1368227) (lf 1368227)) (node (lf 131405666967751) (lf 1004423677276291154) (lf 131405666967751) (lf 131405666967751)) (node (lf 9224480056519836713138) (lf 1098976173398392882) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2885787659) (lf 14631067738) (lf 2885787659) (lf 2885787659)) (node (lf 59926403964941) (lf 16912449600) (lf 59926403964941) (lf 59926403964941)) (node (lf 138003407855819) (lf 8560280116893024223240) (lf 138003407855819) (lf 138003407855819)) (lf 139105067180253)) (node (node (lf 88520417976457) (lf 8043708236831480463376) (lf 88520417976457) (lf 88520417976457)) (node (lf 30239992635415) (lf 1004400583371014164) (lf 30239992635415) (lf 30239992635415)) (node (lf 7047258181) (lf 491556) (lf 7047258181) (lf 7047258181)) (lf 3522845)) (node (node (lf 12550627475) (lf 783712103512260636) (lf 12550627475) (lf 12550627475)) (node (lf 516151) (lf 13154902084) (lf 516151) (lf 516151)) (node (lf 13429788193594314408036) (lf 108863060230186) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3277149))) (node (node (node (lf 872488965) (lf 92369916002344) (lf 872488965) (lf 872488965)) (node (lf 127005875364007) (lf 11543429164) (lf 127005875364007) (lf 127005875364007)) (node (lf 1513271053890756624) (lf 747672307484622856) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16577781943) (lf 9003002001051137835064) (lf 16577781943) (lf 16577781943))) (node (node (lf 9887580933094851559428) (lf 131952334995552) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11142328850567594852366) (lf 16912449622) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 68725718556701) (lf 129751768203276) (lf 68725718556701) (lf 68725718556701)) (lf 2105583)) (node (node (lf 14161191059) (lf 11274616856) (lf 14161191059) (lf 14161191059)) (node (lf 3825655833) (lf 1826852) (lf 3825655833) (lf 3825655833)) (node (lf 7986815079) (lf 990893079265738788) (lf 7986815079) (lf 7986815079)) (lf 3375405)) (node (node (lf 121506572230797) (lf 10469769244) (lf 121506572230797) (lf 121506572230797)) (node (lf 1663171) (lf 105015306321970) (lf 1663171) (lf 1663171)) (node (lf 1135037413930598572) (lf 111063023042616) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3309929))) (node (node (node (lf 882786900221427845) (lf 1135001675037114412) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 57727112224777) (lf 981880382318706734) (lf 57727112224777) (lf 57727112224777)) (node (lf 133055538421954) (lf 7453232278088559411208) (lf 133055538421954) (lf 133055538421954)) (node (lf 1908921) (lf 8707908145663846449220) (lf 1908921) (lf 1908921))) (node (node (lf 774704907278172292) (lf 7600815242275805528080) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 63225878437907) (lf 122610311200831) (lf 63225878437907) (lf 63225878437907)) (node (lf 1827023) (lf 127553281785876) (lf 1827023) (lf 1827023)) (lf 8658067521)) (node (node (lf 10000416900) (lf 102261024309272) (lf 10000416900) (lf 10000416900)) (node (lf 94905178124558541550600218) (lf 122610311200804) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1621357445551800360) (lf 1044949469739221028) (lf 1621357445551800360) (lf 1621357445551800360)) (lf 3522881)) (node (node (lf 86441664369572614215221262) (lf 9297933724652820332584) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1908935) (lf 1004423675531460664) (lf 1908935) (lf 1908935)) (node (lf 8855513644349823500462) (lf 108864805060676) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3219847))) (node (node (node (lf 1122313) (lf 102265520914490) (lf 1122313) (lf 1122313)) (node (lf 96218878664843) (lf 981886979388473402) (lf 96218878664843) (lf 96218878664843)) (node (lf 12544308438262509764628) (lf 129751499767816) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 16846119099)) (node (node (lf 13892706443) (lf 9664200720) (lf 13892706443) (lf 13892706443)) (node (lf 7852236851) (lf 1062972116733624328) (lf 7852236851) (lf 7852236851)) (node (lf 1990885) (lf 9002956945263654748180) (lf 1990885) (lf 1990885)) (lf 3293449)) (node (node (lf 84626873552489231146975240) (lf 138546787385368) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8389107771) (lf 1099000915765919782) (lf 8389107771) (lf 8389107771)) (node (lf 7315742795) (lf 127554489745446) (lf 7315742795) (lf 7315742795)) (lf 3457359)) (node (node (lf 2214830105) (lf 11274993704) (lf 2214830105) (lf 2214830105)) (node (lf 12175328519691862294538) (lf 1099000917779185732) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1153054011731837136) (lf 127557308317776) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 107212048089104)))) (node (node (node (node (lf 1335429) (lf 13087014936) (lf 1335429) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 837764094328520748) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 131405532717199) (lf 1062972122370768988) (lf 131405532717199) (lf 131405532717199)) (node (lf 16980549875) (lf 9002956961756329164850) (lf 16980549875) (lf 16980549875))) (node (node (lf 9597722763) (lf 16912769148) (lf 9597722763) (lf 9597722763)) (node (lf 59927477723149) (lf 13825114190) (lf 59927477723149) (lf 59927477723149)) (node (lf 9224371956933029609626) (lf 81373255860236) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 139104664527069)) (node (node (lf 7674566190327676371080) (lf 79171280338960) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 93696104730989123407757334) (lf 1004411578487455764) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7315693605) (lf 13959299108) (lf 7315693605) (lf 7315693605)) (lf 3178789)) (node (node (lf 14698373275) (lf 8855274910680699322396) (lf 14698373275) (lf 14698373275)) (node (lf 1564847) (lf 13557555274) (lf 1564847) (lf 1564847)) (node (lf 13429788193594314358828) (lf 129753781469226) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3440993))) (node (node (node (lf 1409392645) (lf 981877088682983464) (lf 1409392645) (lf 1409392645)) (node (lf 8486285992611741450374) (lf 138550008840236) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16174948497) (lf 74770817515528) (lf 16174948497) (lf 16174948497)) (node (lf 2023657) (lf 990900775847247932) (lf 2023657) (lf 2023657))) (node (node (lf 9887652997286160605188) (lf 79169132363792) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 131403384971407) (lf 16107044960) (lf 131403384971407) (lf 131403384971407)) (node (lf 16913244378) (lf 882786895388770324) (lf 16913244378) (lf 16913244378)) (lf 2056431)) (node (node (lf 14161240211) (lf 1134999473395925016) (lf 14161240211) (lf 14161240211)) (node (lf 4362543145) (lf 122607894986788) (lf 4362543145) (lf 4362543145)) (node (lf 16040927463) (lf 111055640952868) (lf 16040927463) (lf 16040927463)) (lf 3440943)) (node (node (lf 121506572181645) (lf 85768350105628) (lf 121506572181645) (lf 121506572181645)) (node (lf 11953940565910645915652) (lf 1004411580500721714) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7584211023) (lf 127555697705016) (lf 7584211023) (lf 7584211023)) (lf 3309933))) (node (node (node (lf 4764803079) (lf 100066497396790) (lf 4764803079) (lf 4764803079)) (node (lf 128104447402121) (lf 1135002771931168814) (lf 128104447402121) (lf 128104447402121)) (node (lf 1089990970752647314) (lf 8707610875103090622472) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8389615707) (lf 9003002008747719229510) (lf 8389615707) (lf 8389615707))) (node (node (lf 1140973575) (lf 756683908678221840) (lf 1140973575) (lf 1140973575)) (node (lf 133603213598867) (lf 122604673597448) (lf 133603213598867) (lf 133603213598867)) (node (lf 12987084341976450695200) (lf 801722101559345172) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 2105597)) (node (node (lf 1677910035) (lf 131948912050200) (lf 1677910035) (lf 1677910035)) (node (lf 138001260044443) (lf 134153237332004) (lf 138001260044443) (lf 138001260044443)) (node (lf 132506789404841) (lf 1098999263142838308) (lf 132506789404841) (lf 132506789404841)) (lf 3227973)) (node (node (lf 1564833) (lf 819747497601056808) (lf 1564833) (lf 1564833)) (node (lf 15638077637) (lf 122608834625596) (lf 15638077637) (lf 15638077637)) (node (lf 13577380161132323242088) (lf 120959433146436) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3539325))) (node (node (node (lf 9739988966106397196292) (lf 1335360) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 102816082649227) (lf 12482936890) (lf 102816082649227) (lf 102816082649227)) (node (lf 12618104422856248573974) (lf 8117396129536604045320) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 70926889558109)) (node (node (lf 7600842263877932630150) (lf 981863889644290064) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 4094107685) (lf 105012755988492) (lf 4094107685) (lf 4094107685)) (node (lf 1990887) (lf 828753594659684388) (lf 1990887) (lf 1990887)) (lf 3326221)) (node (node (lf 10330428900450345598984) (lf 8043537106642709839900) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 4362575917) (lf 909832139498405930) (lf 4362575917) (lf 4362575917)) (node (lf 16846266603) (lf 8117396146029278461990) (lf 16846266603) (lf 16846266603)) (lf 3162451)) (node (node (lf 2214797329) (lf 138549740404776) (lf 2214797329) (lf 2214797329)) (node (lf 1053955576127045770) (lf 1062972120894373958) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7852679251) (lf 134154512400466) (lf 7852679251) (lf 7852679251)) (lf 1080953530431176720)))) (node (node (node (node (lf 1335431) (lf 819744752848519196) (lf 1335431) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 11543248940) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8781650092566125265038) (lf 1099008066416705644) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7986896983) (lf 1044936275599523896) (lf 7986896983) (lf 7986896983))) (node (node (lf 11476787339) (lf 113262784675918) (lf 11476787339) (lf 11476787339)) (node (lf 15839109290) (lf 131955220676686) (lf 15839109290) (lf 15839109290)) (node (lf 68725987057755) (lf 93467883945996) (lf 68725987057755) (lf 68725987057755)) (lf 1153060609606910172)) (node (node (lf 936836693155217544) (lf 783712100156669976) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 100617327796375) (lf 1004423673115541524) (lf 100617327796375) (lf 100617327796375)) (node (lf 15906709733) (lf 15838576676) (lf 15906709733) (lf 15906709733)) (lf 3326245)) (node (node (lf 51129237020685) (lf 85767544635420) (lf 51129237020685) (lf 51129237020685)) (node (lf 11806492703664705601568) (lf 14967079004) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 139104396091621) (lf 11945869362) (lf 139104396091621) (lf 139104396091621)) (lf 3539297))) (node (node (node (lf 4630683653) (lf 837764099630121004) (lf 4630683653) (lf 4630683653)) (node (lf 31338833174565) (lf 1080958476085788716) (lf 31338833174565) (lf 31338833174565)) (node (lf 63228026200147) (lf 1044909887320260616) (lf 63228026200147) (lf 63228026200147)) (node (lf 2105589) (lf 1044956066809086012) (lf 2105589) (lf 2105589))) (node (node (lf 86321394720901) (lf 702640711002193936) (lf 86321394720901) (lf 86321394720901)) (node (lf 1071961176664227982) (lf 1080977167783460942) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 138553297944732) (lf 101165002326036) (lf 138553297944732) (lf 138553297944732)) (lf 2023647)) (node (node (lf 1946361877) (lf 95661806960664) (lf 1946361877) (lf 1946361877)) (node (lf 12416639145) (lf 122608700391460) (lf 12416639145) (lf 12416639145)) (node (lf 16577781959) (lf 127550328635428) (lf 16577781959) (lf 16577781959)) (lf 3359035)) (node (node (lf 990879889489084556) (lf 9298239962830412316700) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 47834057990151) (lf 1062954527366152242) (lf 47834057990151) (lf 47834057990151)) (node (lf 16175194343) (lf 13288128572) (lf 16175194343) (lf 16175194343)) (lf 3482023))) (node (node (node (lf 11208302727) (lf 981884785264377910) (lf 11208302727) (lf 11208302727)) (node (lf 1044936279962468488) (lf 100062001102902) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 64327135158341) (lf 101164197019656) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980599027) (lf 9003002015344788996178) (lf 16980599027) (lf 16980599027))) (node (node (lf 3154239495) (lf 94567664025616) (lf 3154239495) (lf 3154239495)) (node (lf 1089973376418857106) (lf 860285394489851912) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 876645) (lf 9002839851673342902292) (lf 876645) (lf 876645)) (lf 3187075)) (node (node (lf 3691175955) (lf 786456) (lf 3691175955) (lf 3691175955)) (node (lf 1126004372998013082) (lf 1004400584578973734) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 132506789388457) (lf 765703200144965670) (lf 132506789388457) (lf 132506789388457)) (lf 3162439)) (node (node (lf 1564827) (lf 11274813480) (lf 1564827) (lf 1564827)) (node (lf 1908945) (lf 122610311200828) (lf 1908945) (lf 1908945)) (node (lf 132507192107217) (lf 114362497499206) (lf 132507192107217) (lf 132507192107217)) (lf 3506559))) (node (node (node (lf 92918464454791) (lf 10939531328) (lf 92918464454791) (lf 92918464454791)) (node (lf 8633913990596238000266) (lf 1135009369000935482) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 51133398278171) (lf 1044909887320457224) (lf 51133398278171) (lf 51133398278171)) (lf 68726792364093)) (node (node (lf 44531361882121) (lf 9664364560) (lf 44531361882121) (lf 44531361882121)) (node (lf 7852204069) (lf 860285394758287372) (lf 7852204069) (lf 7852204069)) (node (lf 1925315) (lf 1044926379994693668) (lf 1925315) (lf 1925315)) (lf 3522833)) (node (node (lf 3959660571) (lf 774704902110019612) (lf 3959660571) (lf 3959660571)) (node (lf 68723839311917) (lf 12819251250) (lf 68723839311917) (lf 68723839311917)) (node (lf 16040943787) (lf 7748524314949199642662) (lf 16040943787) (lf 16040943787)) (lf 3424597)) (node (node (lf 6509830161) (lf 8855364989270316662824) (lf 6509830161) (lf 6509830161)) (node (lf 44535523139655) (lf 1004418179181199434) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846332147) (lf 129757942218856) (lf 16846332147) (lf 16846332147)) (lf 107214597963800)))) (node (node (node (node (lf 1597579) (lf 981874339434151964) (lf 1597579) (lf 1597579)) (node (lf 127005338443943) (lf 94564442964012) (lf 127005338443943) (lf 127005338443943)) (node (lf 53331750412305) (lf 7231754255613330292744) (lf 53331750412305) (lf 53331750412305)) (node (lf 2023667) (lf 9002893914660080746552) (lf 2023667) (lf 2023667))) (node (node (lf 1155085) (lf 13087014996) (lf 1155085) (lf 1155085)) (node (lf 15839109260) (lf 16107044948) (lf 15839109260) (lf 15839109260)) (node (lf 68725718605853) (lf 108861046964236) (lf 68725718605853) (lf 68725718605853)) (lf 909375)) (node (node (lf 5570453523) (lf 85768349646872) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651826838) (lf 105014769303588) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15906676933) (lf 882803388063301668) (lf 15906676933) (lf 15906676933)) (lf 3162411)) (node (node (lf 85837127663781805736280084) (lf 113260167282716) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 614467) (lf 15839518828) (lf 614467) (lf 614467)) (node (lf 1135039063399416036) (lf 127555295051826) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3342691))) (node (node (node (lf 13221568645) (lf 981879287706239020) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999399) (lf 837765192497971246) (lf 57728185999399) (lf 57728185999399)) (node (lf 102158438020456222141603906) (lf 6789149491433807593480) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2007225) (lf 8560235113882099269700) (lf 2007225) (lf 2007225))) (node (node (lf 6346382602072256233604) (lf 702640713149677584) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7717969971) (lf 1135039055815114836) (lf 7717969971) (lf 7717969971)) (node (lf 778331) (lf 111060607123476) (lf 778331) (lf 778331)) (lf 9445859000902036996286)) (node (node (lf 83418980732527781374738436) (lf 1080963973643681816) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 32439015923739) (lf 122609103093796) (lf 32439015923739) (lf 32439015923739)) (node (lf 1908841) (lf 1044942872669356068) (lf 1908841) (lf 1908841)) (lf 3408193)) (node (node (lf 270351) (lf 774711500521963560) (lf 270351) (lf 270351)) (node (lf 13893165191) (lf 105015708975160) (lf 13893165191) (lf 13893165191)) (node (lf 16040943791) (lf 14764703804) (lf 16040943791) (lf 16040943791)) (lf 3309941))) (node (node (node (lf 11208417415) (lf 1080971125167358006) (lf 11208417415) (lf 11208417415)) (node (lf 32438747504683) (lf 12214599734) (lf 32438747504683) (lf 32438747504683)) (node (lf 51132995510293) (lf 111059801817096) (lf 51132995510293) (lf 51132995510293)) (lf 16846315739)) (node (node (lf 9731956871) (lf 8855211853688846254096) (lf 9731956871) (lf 9731956871)) (node (lf 3825623061) (lf 909832137216704520) (lf 3825623061) (lf 3825623061)) (node (lf 942187) (lf 8117450179329202356244) (lf 942187) (lf 942187)) (lf 3293443)) (node (node (lf 12282159239) (lf 119852807913496) (lf 12282159239) (lf 12282159239)) (node (lf 35738222026781) (lf 1004411579695415334) (lf 35738222026781) (lf 35738222026781)) (node (lf 16175145129) (lf 108862791794726) (lf 16175145129) (lf 16175145129)) (lf 3195211)) (node (node (lf 1564815) (lf 1080956277062369320) (lf 1564815) (lf 1564815)) (node (lf 1663051) (lf 1004413780731969604) (lf 1663051) (lf 1663051)) (node (lf 141303419347153) (lf 120959835799626) (lf 141303419347153) (lf 141303419347153)) (lf 10939924496))) (node (node (node (lf 9731907717) (lf 688163) (lf 9731907717) (lf 9731907717)) (node (lf 24741897609229) (lf 704576) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510733439179) (lf 8117504215927661133832) (lf 121510733439179) (lf 121510733439179)) (lf 114852675792889672121417788)) (node (node (lf 10035389081661512728584) (lf 131951059927056) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 7852236821) (lf 122605478903828) (lf 7852236821) (lf 7852236821)) (node (lf 8929278100447367282850) (lf 93462515236900) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473689)) (node (node (lf 10537361555) (lf 9297933718055750565916) (lf 10537361555) (lf 10537361555)) (node (lf 8389107741) (lf 14966784056) (lf 8389107741) (lf 8389107741)) (node (lf 9224444023324234301610) (lf 8707908129171172032550) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359067)) (node (node (lf 303139) (lf 1134999473396285480) (lf 303139) (lf 303139)) (node (lf 100949364644900102929432590) (lf 1099000918181838922) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880243) (lf 9002839868166017318962) (lf 16577880243) (lf 16577880243)) (lf 1335320))))) (node (node (node (node (node (lf 1106053) (lf 10939449368) (lf 1106053) (lf 1106053)) (node (lf 1400995) (lf 100067101294636) (lf 1400995) (lf 1400995)) (node (lf 131405666967695) (lf 1062972121699680338) (lf 131405666967695) (lf 131405666967695)) (node (lf 2007157) (lf 8117450195821876772914) (lf 2007157) (lf 2007157))) (node (node (lf 5033271307) (lf 1335392) (lf 5033271307) (lf 5033271307)) (node (lf 33538124849165) (lf 6443139136) (lf 33538124849165) (lf 33538124849165)) (node (lf 9224371956933029675210) (lf 9003001974662858768392) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 141304224719085)) (node (node (lf 114908697043081) (lf 927820694518611984) (lf 114908697043081) (lf 114908697043081)) (node (lf 65424633258023) (lf 1004403881905946644) (lf 65424633258023) (lf 65424633258023)) (node (lf 7047258149) (lf 13153894436) (lf 7047258149) (lf 7047258149)) (lf 3359007)) (node (node (lf 14698111123) (lf 837755296893321244) (lf 14698111123) (lf 14698111123)) (node (lf 516143) (lf 14966882372) (lf 516143) (lf 516143)) (node (lf 13429734148749317144620) (lf 114360618450986) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3318163))) (node (node (node (lf 1409359877) (lf 11275624488) (lf 1409359877) (lf 1409359877)) (node (lf 127005875298439) (lf 119858310889516) (lf 127005875298439) (lf 127005875298439)) (node (lf 16174948559) (lf 9127100424) (lf 16174948559) (lf 16174948559)) (node (lf 16577896681) (lf 990899676335603772) (lf 16577896681) (lf 16577896681))) (node (node (lf 9887652990688889487364) (lf 131954482479200) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11142328850567594819598) (lf 14630518874) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12839366271999406669852) (lf 134149814779916) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 2105567)) (node (node (lf 12013723795) (lf 92364614205464) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558569) (lf 105015306240036) (lf 35737953558569) (lf 35737953558569)) (node (lf 7047274567) (lf 1044936275599491108) (lf 7047274567) (lf 7047274567)) (lf 3391789)) (node (node (lf 88521223348365) (lf 131951865233436) (lf 88521223348365) (lf 88521223348365)) (node (lf 1728707) (lf 122607492366386) (lf 1728707) (lf 1728707)) (node (lf 1135039063399366828) (lf 114361557975096) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3342697))) (node (node (node (lf 1105927) (lf 11678277678) (lf 1105927) (lf 1105927)) (node (lf 57728185999369) (lf 1080959575597252654) (lf 57728185999369) (lf 57728185999369)) (node (lf 119860928987282) (lf 7674593206973476683784) (lf 119860928987282) (lf 119860928987282)) (node (lf 1153056760913526968) (lf 9003056050843736145988) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 774704907479523460) (lf 756683907872915472) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 102816619585683) (lf 1004379691844468744) (lf 102816619585683) (lf 102816619585683)) (node (lf 70925010313297) (lf 129752305074196) (lf 70925010313297) (lf 70925010313297)) (lf 8657969249)) (node (node (lf 85771907383428) (lf 524312) (lf 85771907383428) (lf 85771907383428)) (node (lf 102816351084699) (lf 127556167467044) (lf 102816351084699) (lf 102816351084699)) (node (lf 1621357445551783976) (lf 990907372917112868) (lf 1621357445551783976) (lf 1621357445551783976)) (lf 3547567)) (node (node (lf 1319067) (lf 95668786282536) (lf 1319067) (lf 1319067)) (node (lf 1630345) (lf 1044940129259290680) (lf 1630345) (lf 1630345)) (node (lf 1974385) (lf 111063828348996) (lf 1974385) (lf 1974385)) (lf 3391869))) (node (node (node (lf 13745036271623) (lf 1080966176089964602) (lf 13745036271623) (lf 13745036271623)) (node (lf 129204361732267) (lf 102261024358458) (lf 129204361732267) (lf 129204361732267)) (node (lf 65426781003847) (lf 134149546344456) (lf 65426781003847) (lf 65426781003847)) (lf 9298289549712696230074)) (node (node (lf 11745222791) (lf 927820693310537744) (lf 11745222791) (lf 11745222791)) (node (lf 3422855189) (lf 1098983321566609416) (lf 3422855189) (lf 3422855189)) (node (lf 1876163) (lf 9003001981259928535060) (lf 1876163) (lf 1876163)) (lf 3326217)) (node (node (lf 10330320810210796666888) (lf 756690503600504860) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 33539064438813) (lf 12819185706) (lf 33539064438813) (lf 33539064438813)) (node (lf 7315742763) (lf 129753513033766) (lf 7315742763) (lf 7315742763)) (lf 3211601)) (node (node (lf 2214830097) (lf 119858042454056) (lf 2214830097) (lf 2214830097)) (node (lf 120410416439435) (lf 1004413780866187334) (lf 120410416439435) (lf 120410416439435)) (node (lf 1153054011731804368) (lf 129756331606096) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 981891930814890000)))) (node (node (node (node (lf 1597573) (lf 131954482479128) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 8043618180232095678508) (lf 1368103) (lf 1368103)) (node (lf 8781650092566125297862) (lf 1099000919389798492) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980549861) (lf 9003056040948131495986) (lf 16980549861) (lf 16980549861))) (node (node (lf 10403029131) (lf 113262784577614) (lf 10403029131) (lf 10403029131)) (node (lf 11068532865973856059404) (lf 13825130574) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 9224371956382669815962) (lf 9395535884) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 9445872513900345131228)) (node (node (lf 936828446616682632) (lf 1080943082922999824) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 101717107957927) (lf 1004413777510744084) (lf 101717107957927) (lf 101717107957927)) (node (lf 7852564549) (lf 14093533220) (lf 7852564549) (lf 7852564549)) (lf 3195173)) (node (node (lf 1286173) (lf 9297996768450533867548) (lf 1286173) (lf 1286173)) (node (lf 11806208975238779568160) (lf 14966931530) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 139104396091627) (lf 891806189405831210) (lf 139104396091627) (lf 139104396091627)) (lf 3473761))) (node (node (node (lf 2483134469) (lf 981891932425502760) (lf 2483134469) (lf 2483134469)) (node (lf 8486322021408760414342) (lf 927836087681400876) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 131955422773392) (lf 882780298319003656) (lf 131955422773392) (lf 131955422773392)) (node (lf 16577798329) (lf 1098989367538040892) (lf 16577798329) (lf 16577798329))) (node (node (lf 86321394720907) (lf 9663873040) (lf 86321394720907) (lf 86321394720907)) (node (lf 855780147877691534) (lf 16912449632) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14832844956) (lf 1098959680723779604) (lf 14832844956) (lf 14832844956)) (lf 2056415)) (node (node (lf 14161436819) (lf 94562295316504) (lf 14161436819) (lf 14161436819)) (node (lf 4362543129) (lf 12818284580) (lf 4362543129) (lf 4362543129)) (node (lf 15638257831) (lf 114354578489380) (lf 15638257831) (lf 15638257831)) (lf 3506485)) (node (node (lf 720662262378037388) (lf 1080949679992766492) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11953940565910645915652) (lf 945860937054306354) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7584210991) (lf 129754720993336) (lf 7584210991) (lf 7584210991)) (lf 3342701))) (node (node (node (lf 4765048839) (lf 12215148598) (lf 4765048839) (lf 4765048839)) (node (lf 128105521160329) (lf 102266795671606) (lf 128105521160329) (lf 128105521160329)) (node (lf 51132995625029) (lf 93467615510536) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389615675) (lf 8560280156475442823248) (lf 8389615675) (lf 8389615675))) (node (node (lf 3154255887) (lf 8855193839290336739344) (lf 3154255887) (lf 3154255887)) (node (lf 837769598262853778) (lf 1004393985495842824) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 106390194929471084095471648) (lf 7231925398996240449556) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 17249050865)) (node (node (lf 1677910023) (lf 13825064984) (lf 1677910023) (lf 1677910023)) (node (lf 855786745484361882) (lf 134155384815652) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1908967) (lf 1062977062656868388) (lf 1908967) (lf 1908967)) (lf 3260741)) (node (node (lf 1826977) (lf 837761893963087912) (lf 1826977) (lf 1826977)) (node (lf 1908933) (lf 122609103093820) (lf 1908933) (lf 1908933)) (node (lf 13577380161132323242064) (lf 127556503011396) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3359103))) (node (node (node (lf 9740061023700435124228) (lf 548928) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 6862972516324592599178) (lf 12483035194) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1794139) (lf 8560117987306438590472) (lf 1794139) (lf 1794139)) (lf 68727329366109)) (node (node (lf 1187857) (lf 79171280175120) (lf 1187857) (lf 1187857)) (node (lf 4094107669) (lf 122604942032908) (lf 4094107669) (lf 4094107669)) (node (lf 1892547) (lf 91263491948580) (lf 1892547) (lf 1892547)) (lf 3440913)) (node (node (lf 10330428900450345582600) (lf 756690505747988508) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 4362575901) (lf 1062954526829281322) (lf 4362575901) (lf 4362575901)) (node (lf 15906726091) (lf 8560118003799113007142) (lf 15906726091) (lf 15906726091)) (lf 3195219)) (node (node (lf 4362346521) (lf 927833887852838952) (lf 4362346521) (lf 4362346521)) (node (lf 1053962173196812426) (lf 1098987173548294214) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7852679219) (lf 127558113624156) (lf 7852679219) (lf 7852679219)) (lf 94568939094040)))) (node (node (node (node (lf 1597575) (lf 837759151358033948) (lf 1597575) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 94563637657644) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8781650092016033906830) (lf 5460866824533992112136) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986896951) (lf 1098979471933276216) (lf 7986896951) (lf 7986896951))) (node (node (lf 11476885643) (lf 1080977171206242382) (lf 11476885643) (lf 11476885643)) (node (lf 129753983303820) (lf 704596) (lf 129753983303820) (lf 129753983303820)) (node (lf 53332555816989) (lf 101164465455116) (lf 53332555816989) (lf 53332555816989)) (lf 1139548161054703836)) (node (node (lf 1204243) (lf 85766202163224) (lf 1204243) (lf 1204243)) (node (lf 7010591510958326464662) (lf 1062972117538930708) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16443580645) (lf 16375513124) (lf 16443580645) (lf 16443580645)) (lf 3162407)) (node (node (lf 51131384569877) (lf 85768349941788) (lf 51131384569877) (lf 51131384569877)) (node (lf 11806492703664705568800) (lf 15570821224) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 132507057823917) (lf 107764085456946) (lf 132507057823917) (lf 132507057823917)) (lf 3162467))) (node (node (node (lf 4630814725) (lf 94568939257900) (lf 4630814725) (lf 4630814725)) (node (lf 22542605918217) (lf 1135001672419541036) (lf 22542605918217) (lf 22542605918217)) (node (lf 63228026216531) (lf 1062924286098178056) (lf 63228026216531) (lf 63228026216531)) (node (lf 17248985273) (lf 1098999263142838332) (lf 17248985273) (lf 17248985273))) (node (node (lf 95117487743109) (lf 85771570872336) (lf 95117487743109) (lf 95117487743109)) (node (lf 8781505959233624260750) (lf 119853210615892) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16913244316) (lf 9932603412) (lf 16913244316) (lf 16913244316)) (lf 2023615)) (node (node (lf 46731190542357) (lf 11677319192) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416630952) (lf 108864469516324) (lf 12416630952) (lf 12416630952)) (node (lf 16577781927) (lf 134148203708452) (lf 16577781927) (lf 16577781927)) (lf 3440955)) (node (node (lf 990878240020267148) (lf 6862963506918730334248) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12027736546106338197510) (lf 1062972119552196658) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175194319) (lf 13556596796) (lf 16175194319) (lf 16175194319)) (lf 3506545))) (node (node (node (lf 13355786375) (lf 100066497658934) (lf 13355786375) (lf 13355786375)) (node (lf 1044936279962468488) (lf 1080963973643763766) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 46734814781461) (lf 9127297032) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980599019) (lf 9003056058540317540434) (lf 16980599019) (lf 16980599019))) (node (node (lf 5301723143) (lf 7600833256674315042832) (lf 5301723143) (lf 5301723143)) (node (lf 8929061901273685835922) (lf 122604673794056) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 876647) (lf 990873288056471572) (lf 876647) (lf 876647)) (lf 3195139)) (node (node (lf 5838659603) (lf 16107044888) (lf 5838659603) (lf 5838659603)) (node (lf 9224227823600260169882) (lf 1004403883113906214) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1908965) (lf 101166210285606) (lf 1908965) (lf 1908965)) (lf 3211591)) (node (node (lf 1826971) (lf 92364614402088) (lf 1826971) (lf 1826971)) (node (lf 1712265) (lf 134153237332028) (lf 1712265) (lf 1712265)) (node (lf 132507192074449) (lf 120959567364166) (lf 132507192074449) (lf 132507192074449)) (lf 3539327))) (node (node (node (lf 9731907719) (lf 131952334995520) (lf 9731907719) (lf 9731907719)) (node (lf 8633913991695749628042) (lf 9298239979323086733370) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 67626072694859) (lf 7748515291257270468616) (lf 67626072694859) (lf 67626072694859)) (lf 114852675792889672658419804)) (node (node (lf 10035172900632860393480) (lf 9664380944) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 7852204053) (lf 122604942229516) (lf 7852204053) (lf 7852204053)) (node (lf 1925283) (lf 1062940778772611108) (lf 1925283) (lf 1925283)) (lf 3326229)) (node (node (lf 6107144219) (lf 94568469331996) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311901) (lf 14966734898) (lf 68723839311901) (lf 68723839311901)) (node (lf 16846250187) (lf 8117459196424061763622) (lf 16846250187) (lf 16846250187)) (lf 3408215)) (node (node (lf 6510092321) (lf 9298086847040151207976) (lf 6510092321) (lf 6510092321)) (node (lf 61028331806791) (lf 1004423676739420234) (lf 61028331806791) (lf 61028331806791)) (node (lf 16443662547) (lf 134155988795496) (lf 16443662547) (lf 16443662547)) (lf 4295254040)))) (node (node (node (node (lf 1335443) (lf 89620667432988) (lf 1335443) (lf 1335443)) (node (lf 100616656707719) (lf 1135001672419377196) (lf 100616656707719) (lf 100616656707719)) (node (lf 62127843434513) (lf 666607514057605128) (lf 62127843434513) (lf 62127843434513)) (node (lf 2023655) (lf 8117504242315940200504) (lf 2023655) (lf 2023655))) (node (node (lf 15944059559941) (lf 131954482479188) (lf 15944059559941) (lf 15944059559941)) (node (lf 1433647) (lf 16912449620) (lf 1433647) (lf 1433647)) (node (lf 68725987057749) (lf 114358605185036) (lf 68725987057749) (lf 68725987057749)) (lf 115457138689183988937637950)) (node (node (lf 10134659219) (lf 1080949679992307736) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 122606955348004) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16443547845) (lf 1044932977064558628) (lf 16443547845) (lf 16443547845)) (lf 3244331)) (node (node (lf 85837127663781805736280076) (lf 10469670940) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 680003) (lf 16376127604) (lf 680003) (lf 680003)) (node (lf 9298240007368016167084) (lf 12348522552) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3178857))) (node (node (node (lf 10000375941) (lf 94568939520044) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241161) (lf 11677466670) (lf 57727112241161) (lf 57727112241161)) (node (lf 102158438002440724053245970) (lf 747672308961034248) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2105577) (lf 9002956971651933814852) (lf 2105577) (lf 2105577))) (node (node (lf 702640716170477700) (lf 9297861653864642740240) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3959840787) (lf 122606687084582) (lf 3959840787) (lf 3959840787)) (node (lf 778327) (lf 114359142055956) (lf 778327) (lf 778327)) (lf 2105473)) (node (node (lf 85771907383428) (lf 102258876825624) (lf 85771907383428) (lf 85771907383428)) (node (lf 67623924949035) (lf 114362027737124) (lf 67623924949035) (lf 67623924949035)) (node (lf 1621357445551800420) (lf 1062957271447273508) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3440961)) (node (node (lf 221207) (lf 774711500656181288) (lf 221207) (lf 221207)) (node (lf 1035941177349128326) (lf 122607895019576) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040911055) (lf 15570108476) (lf 16040911055) (lf 16040911055)) (lf 3252619))) (node (node (node (lf 13355901063) (lf 102265520652346) (lf 13355901063) (lf 13355901063)) (node (lf 90068884478223274941366282) (lf 100062001283126) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 64327672045589) (lf 114358336749576) (lf 64327672045589) (lf 64327672045589)) (lf 16846315707)) (node (node (lf 11745239183) (lf 783705504295010320) (lf 11745239183) (lf 11745239183)) (node (lf 7852204083) (lf 1004413776705437704) (lf 7852204083) (lf 7852204083)) (node (lf 106994141370981130044981282) (lf 9002893894868871446548) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3318163)) (node (node (lf 100065692762246) (lf 6443139096) (lf 100065692762246) (lf 100065692762246)) (node (lf 68723839311931) (lf 1004413778718703654) (lf 68723839311931) (lf 68723839311931)) (node (lf 16175145129) (lf 111061815083046) (lf 16175145129) (lf 16175145129)) (lf 3244363)) (node (node (lf 1826959) (lf 1134999473396121640) (lf 1826959) (lf 1826959)) (node (lf 58829979639883) (lf 1004418178778546244) (lf 58829979639883) (lf 58829979639883)) (node (lf 9445818464107210014928) (lf 129755928952906) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 13087408144))) (node (node (node (lf 11342520453) (lf 1335380) (lf 11342520453) (lf 11342520453)) (node (lf 59926403964965) (lf 14630469696) (lf 59926403964965) (lf 59926403964965)) (node (lf 138003542139091) (lf 8560226073697495678984) (lf 138003542139091) (lf 138003542139091)) (lf 114852675792886373586534460)) (node (node (lf 10035389081661512712200) (lf 138548129792016) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 7852040213) (lf 12819005460) (lf 7852040213) (lf 7852040213)) (node (lf 1876069) (lf 936842186350477348) (lf 1876069) (lf 1876069)) (lf 3490073)) (node (node (lf 10537361547) (lf 783712101364776988) (lf 10537361547) (lf 10537361547)) (node (lf 68723570745373) (lf 1564732) (lf 68723570745373) (lf 68723570745373)) (node (lf 1941613) (lf 101166478721066) (lf 1941613) (lf 1941613)) (lf 3391835)) (node (node (lf 319523) (lf 92365419888680) (lf 319523) (lf 319523)) (node (lf 114912858300615) (lf 1004418179583852624) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846315731) (lf 882803388063383602) (lf 16846315731) (lf 16846315731)) (lf 548888))))))
set_option maxRecDepth 524288 in
private def p24842 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c3a761c2091d853da602187609ecf345c2308d069ecb0f2c0874f638b72179a7b0c11300b208b27afc1691ebb1e3437dc7c10df50ace114822f0a660aca7adcd170cde34423bdc7930ef51cc63e087309eb301640f04f578b7217827aac263069d3d4e0c081ae8f7b1d443de4f5180b23d1c1164f4f8a3a0ec27a6c58f0b2a13f27a5c18b02913d260308539077d3d1e07380e300450eb61cc83ac9e8b13bc00b822c9e8712ec36584cc9e83330c6de819319413cfe32c84ab0d2511261d384489e7b0dcc79dc4a10ca53ce61c680df0c7d38ee22c8e3a8f3b062c06d81e08e0b1d1c382465383ee1e720bdc17b0ca610cc23c4f378cb60d42268c4bb09a13cd62da85b309f93cce25d81eb0942133272ac0550076020a721cce71c86115c72a44498c061122798c6cf0b321a425f2cb191816115c5f24f2f9ba6332422b8dec889304bc224479d89761b2c2668ed31cf10d4e1c483528e47159c04284df04be1e7439c87229e5b04942254f2b801e005c0414f298026020a793c055045d3c9626184448a6f14dc29986bc9e47098c1a8428d851a323a790c3a7024a112278fc65b06a53b1e3678ec69e3b0e9c2244f1b8a4e01342a180711e331e94372c7870dc93c5e102852f04553c5606782a686ab0e241aa4f138712196c1aa4f11830206d2787c57b013609d215ac38d05693c3628285429d1b17042de84fc9cf7080404282608e3b0a1438e4c879d221ba2640cc5501ea325a63cc39d0ad23a343cc43af80620eba3ccc201011609821d7c50b075d1c76285856707320804042803104c21c741d747518f0e1d4237bc7390ded1cae6408c8708aa31e238fc4eb09da199a38cc4e309ca199a378c5391cf5055621081f50d8e12ec2d78387019e0ce43c4878f0fa21ed4383872b0f9e1bc43d98f0b054e03ec07e85cf0ba2096c294804b010a00942b3850104c21c8438f87870f7e1b743cc8719000a137c10b81550c2e071434f81710c920d52785c5af070e033c1524f0981be04421cac6c3070207dc1ba83949e0f1b141c94f0589761b1c21084ce8d3302e4059869900b2008a781c3990a160eaa780c0851d653bfe77286cd0d793bf61d184c5077d3bee045825e822b28a42c18aae821f04540e5810e9df303840864ef789fa18342ce444d825e1132185c38506153bd601583ab00da1b8e371874a9d9f0e047674ef380560eaa778c3a300b603ac1df4eef861e39ea776c0231d060b2c18d4eeb830605fc1f548f38842106c4794ee98e763b9e3e8872a8e0307340ee810c833712ec267819b0f161f243804ee58cae195427e40c781be044a061c0c30012031a116c20504593b8e04983ec9cf7081473d4ee18aee0fb41f4801b0cba13f276fc65909561a5276ec5af0ba1104e26280eb08253b6e04983ee9db312ac34b4ed781be043a76ac4bb03ee3b3c2678ed38e861e463c987909da30e141938ecf83ee0e5a766c03f1d2e008a765c65302f60d0a764c3890cc63b1e2d986bc9d8b130c1c486650d793b0e301812f05a506e62f9861f09f906de0db81c703713b06199832b14a13afe295804f07713af61068ebb80de1c3c371c7c50dc517962dc85e4896b063c25a4eb98cb61af275bc24504193ad6337858a9d67009407a80a69d631b543a44eaf8aca161a05ec0bd0342069c0f04ead8756162c755c74d0f571efc3d5471d9d561c723adc75b1d571f0c3a44ea989f213941d84ea78bb2174c35e4ea58c02199416a4ea383d6071426687070fa21e22750c6270c661af274fc5b70bc93a6e0e581c9056a1acc18e463f8b720ad20a4c6590915050e0a4800b02851636316863f0d7916261d28e9a89ab163426a85888bd33a5c09f45e38bc61a942f44e9d8aca162a74dc57b01360fb274cc4d70a813a5e090811f03c1104e2e184129d2b0e341594e61898a170c20b46998342069c05981e1023e398234bc6970d421a62730c205017e008c0d081a71cc139c61048e709d2713142094e8f8e361d663c387588f531ea438e47558f861d6a36ac6d50ea91d861d0876081e73a3c079802907963432748c7c30e391dce3ab875c8db71b6c3b947a18a4e0eda36cc6d90f411d5e36c87568ebf1d7c3df87709d1f00ac0148d069d1b0f8c36fc6df0e411ea63e187a89d17162c2c386c10ba11d8628f83b0855f0e3415746df8dbe1d8238bc7c30e2d3a2629485429d0f03fc742c78f0b4f1ed437845a38b4e138c2d14e8382ba056c0114e818cb2060c2454e7f819e03f273ec5e50a2a179a73dc061045d39e61c083949cef048c1694e7580ea01ec0114a65992a0a2c6c64a1b991e34541428cfa941f286c1b68359141e28442498a0c943739cc53283611436124c50e4a6594ce124c5324e73942e0d845314e71824617e41694e6f839207440da4e6782fe060c1f74e258396074c0da4d259c4a0bec692420d83fa083268ccd191cce39bc69b82db1c09346668c82f105b20bb46904e699cd20bc41768d169cdf0b7c17a8d1a9cdb3414735c2e91b29399e68c8e669a53048c01184f905a9346669482e505f63462694cd2905c237f2734cd0305f636c2733cd231bf60ba470b4e659b82172c6df4e6380b2398602e81e09cbf01041d84c8b807e051a60bce5f182e00940148c8a982f397c60f802f182d397e013802d0066306272ec283051233ea72dc1f70725) (q (ReplayFast.packedGroup 6 0x1494385501b84c63dd60758f74a0330eac05386ed0ea5405e130804b202b001439050138a86404636c874aa01f06dc71281b5021a00ec03b8ffe9f833f041cb500d80823d3a7f6c3891fd9402e01d8f019e02020a804cf6f0999401e0e981129f071bec39f839698ff07dc7c14c47877a1052618cc7f186208e4623478b8efe1e2a802ce79033e1c0c3a1500381a203ea37ac5ad01a21bd27d5c6ad1f55400611182c700453ffe0be817f00453ff60c281e09ff705440b646ef82da1bbc07e4ff983023c4a7f4c5af019e1e243c78ee70b4e1ecc7858fe901f53fde35186ab0d291ebe37687ae9feb157c2f04ff38cb61a527f8c25d1b013fbe2d883fa9fdb197c1a985fd8bfa1af27f5c5b105493fa614285ce9fcf1b643874fe5806202aa7f1c66306a93f8606785af0de93f7e1bb86c51cf13f762af8f569fb7128c36183b89fb31e3c3d985a70f123b9c06785af1dba1f1c11f80fc9faf15c41384fd583ee1b2c2684fd38d8a39e47e8c67d1f9f1eec39e4fcd84320c740ec863e9f9713447ae816c9f93083c12945bd855e0ad42de82748ddf1bec3774fc78e2a1d4a7e2ce8509a115f6133857c9f8701ec05b810e9f833dec0b64fbf9d060c727dec665091d3eee2dc8fb98abe179a7dbc59709f93ed605b80b1004511b630d815908d93ece2108f829f0316b47c04fb1819e3eb27d7c03f017d3eb673c8f8b01f53eae1318e949f531bec0b44fa78e0a1f327d2c081021d3e8e2af85e29f4303840894f9f80aa08b27cec3c902253e6e297822c9f33054c0b64f97830612327cac1d3021911ee326847a9efb3df42e74f93831a19942464f919f0e3e3e3a1879109a13e363648e789f171bcc3a14f8981be3a527c3c6cb1cf13e1606f8f769f071b2c73c8ed307713e0606883fa9eff024c06247b98e8a1ee27bec7b709a13dee37f874288f310cc23c47b78f221eda7bcc0df04c63dde2dc8e949eeb170c74a4f738b620a9a7b8c09d0afe0a5a36dc6db0e9d3dbe3dd878a9eab3c147a8ce8501f93c8e11f8d129d37054c74d4f158e861e447a14f078dba1e22780c05100a6078277dc0050e113a1e2108e871e091e6e0e2879a8deb03ec2e786f50f713bde2db84149deb00440414ef381a203f2776cd070a1e345a770c6c30946133276ac45519713b4607182ae9d8f10b42f14eb58b720ac2756c12f0c060b52751c0070026051a74dc6fb02d905561c481548d3300fc34c40bd807e02f2391c2010e4539fe1c58eec9cb7146c77b4d2989763a8a63cc3991d590ace10282b2833707ac0cd47d787323bd23eac2051ea114262848eb48fa70e0476a47d1841234a23cec3891ea912f6261879c82f712f40bd47cf8cae3b1a3e4c08b18f10a36144828c8f8f0e1c78a47c5871a3c8a3e1c3811e0d1f061cc8ef28f7f15a477d47b5850a3c023d0c1cd1d351e4e1cd87a08f0f1b2c7684781874a3b821cbc381072d0a961c382a484c30804130425f8402097a267c1f31cfd0ee625d84ce861b0e6c1dc4217870a0c320ffc1ff042d08560ff8214854f0e1c15343e3873a0f8a184c38506110d061c183408e8f0e0472d439387020e4a1c8c38107210e3e1c0838e87570e641d543a987320ea221fc39f087d0ede1cd83b6887b0e7c21e447b897a11ea1fdc4c107f51c1e3a387068e8b1d1c3a247338e8e1cca37ac7470de907163c981c48e071e4c38147398f261e02379c7930de51bfe3c986fe8e2b1ce438a46ed8e721bb2373c7390dcd00163c380048dd71e1c37547b38f6a1eca3b2c7b50ec91ca63da87288eeb1f043ba47798f821de23ddc7c90f8d1dfe3e4877e8e4f1f24393470b8fa21c2a36ec7d10db91df63e8877c8ec71f443b147358fa21cd23d8c7b10f751e163d887848f071efc3c147698f7e1da23b3c7c50ecd137e3e184de8da71f0c369476d8f861db234fc7d70d3d1e6e3ea869e8f2f1f4c34f470b8f9e1a7a26fc79709bd1c263cd84de838b1c240e247078e16071236ec7070389001636e80048daf1b5c00246d38da600127b6c04307610d0e1c18342868b0e0c1a24479897a11e2235c4bf08d511b625f846c87fb13041fe43e1873a0f821f2c39d07c911061cf8440899b12ec26644c989761322265c4bb09953d3e1d08f4e9e97130c7a54f4383ee3d0a79bc3891e6d052626181489e4f08147934e5f8742397a78fc3891e3d3cb61d38f2c9ddf14e47774f0583ea3c127b5c6cb1d9d1e662b487989dd70e94775444d8c06113276dc3a51db53a961048ea49d970e0c7654ee3874a3b8a75fc39b1d7d3aa60208ea88c7f0e3431f4e8189563a02158c38d05610ade1c682b6882f131420b426f840e09ba139c20704e509c61038270890f130c24343b187420ec21f8c3a507e10fae1d283ea87d30e941f44e77841239da208c4c50821103e262840e882b131420a431987160c6218ec38b06390c7e1c5831e888b0e9c222435787120d5a1a8c38906a10d3e1c4834e845f0814117422b840a08aa118c205046109d61038274859f082416742d384120b4a223c3a7088d08a61028228862f0e2c18b431b87160c6a16bc20905ad0b4610482d085ab082416a4277840e09da1dfc3a3077d0fb61d283ec87df0e941f7444b874e112a247c4c3091d122e261848a8913130c244448d89861232733c3a51ccd3d261d18f489e4b0e9c7924f0f840e) (ReplayFast.packedGroup 6 0x2ece00c80c48db71b6c1d64baf803203025bfc1e92009047608e85f108812c0e5818b7e97571a345d4c51b0c212c0e5918aff16052e962b785a49737144c01b83aa96070b8417c8b0295ff2bfc5914b8d802203025c4c00b003202fa57fc3890716409c57f838907160bfc16885f9173d2dce145820c8a13159c2844b6f88e20f925a8c04d16a12db629385cb0a812dae0378f190a812d461fa83b6969b149c2a047738ee60f8a390c7210dd64232597c5f71e392bd61c4838d16910af65a882bd165e2c8c17682db15ea2e925a4c29d05262cce2b88276965f0e2c1c68f1704962de2593c74b0db23c32576c4eb0b490e6e1c4838b071a09c4852826e857b0e6c15e8aed0a0e14145994aed97c6144c5a342bd96a20e6c15e4ad589d61672569c56f1dc50af656982bc8d6f1aa435b864695a72bd45698b3315da2ea2569caf515a62c9c56a8b4d05ca2cba56acad315ea2c9c56a863d16552b5616c8b2e95a72d2456982e105b62b545eb4b1d800e004c0a24ad58c7a2ef2569caf521522b4c5d98b1d0466091483b8ad4963b2dac01b8b1d04192dae13c909316d609ec5d24b4995ea2cee1748b74963b1c3c36c9082857b0af458e4b37809a058c0384b1d96ea2bd61c4838b071a2b7616882cf09da2b66009823095a70e241c58bab21222fba15ec2bd172d0b16048827685870a5406042c1810a029a15ec2c316462e145cd82bd171a00dc162823305821b54568c74907550b165658037058a2b4413f8a4e858b00dc1c5838d00aa08c427582c5149f293c10642c1a1520e2c1c68229045641dc023801109d62b6456e83ed07e61e4a15ec03707322b4c1018565057a0b043844ad3a1520e2c1c685230a4e08c402a8ad8949f1c4c160c75107550af61c4838b05820af452742c587120e3413c827f04e22d9a161d0a907120e2c1c68ad304660914114822b16662cdc5a48047002213ac291802b04ee2c741618b3b07da0fcc3c986d50e921f02161c5670732080c1c4838b01160eac3a484df0da60b141618a4e95a72b4c8548b8895a72bd45698b32967f1c4c3a887c095eb2b4c576c2e117912b4e3e0852720252b2e1c4838d0e0315ec04d827687372d44854838907160e3438084e109fe138c27285190a3e147411582310466011c008801300aa09dc16b8acb15a62fbc6088bb9169a304c5b9839b0a4e080c014856704fe083438684df0be23c746044ad387120e2c16b838d04ee2b4c5d58b2717662dac5da839b0a4e07f4014856704fe083438684df0bda2bb2569caf515a60ba45a34ad3873617bc1018389071a09dc2938b3f0daa137c569879316de0fcc2b283ed16d92cfe3cf854105d22d241e585cb167d2b4e293839b15a52bd61748b3695cf1c443d5858695a71b5426f87930ad2159c1f983ed17f12b2e5738acb05d22b52380c70107a22b4a575c56907c51dbe00583b08e0301945a890a907121aec0ee838b071a0ec4003800b008601041e783cb0462105438084ed05ae2bac35d86a90bce1dbc47d88fd11e62e423b7c0f5172110fe21f85430db21dba576cf1d175d2bae5758af505ce2bb2854c38b071a429e29c80610461429627590a3802208c2850c56f1db5427e00880be87ff0ffc2c4509d811615a41f2509b87120e342b88f4f001209da84cc51f1cbd1bfe37f8168a12f15bc2ce509587120e34843509387120e347eb50918bf20b42847c7af0155423604280aa98f3142c63c508b835a322a844c51d0079421e048826ea10b149c026830ca107149c7865081824a051283fc51f007b00f41d8507d8bee3cb283dc6a907161adc83cc3370c8d41de1c5838d20eb01541144ef788563bda839c3710f850e0e1c1864f0e1541c63648fad83e63eb27e3c03707523f1c106506f840e0814158506d8da23fd22fec6010bf941ae327867c8f5b008c7a387aca0d33a5415a8267043a13f2833c5710b393fbe06c8feea0cb1a8c35985e0a0c70634332848a9edf1b0c7b7506181b603740114f8b9f160e5a82fc1750687193c1a1500383ea107480142178c36056410b419f8946067a39bc7310e6d417625189fca0b70904689505998aa36b41228d029d9b02441038ecca0af0244062505587aa0962829cca30516344a08ac115155941460f8816c825b05f40d74129825a04a40f0504f92b2128c48c504d836a3c440bf827494b705440a98a5a9f9707c47e5504b800e0044062504983de0dc4362832f0725411e1c4818103c1311e07485b7188d41160c083548c9b1b1c2c1864d092a19f2821c5c301d610523dec7bd0c1541066828c9904fa360280fc159203d40fe0488728a07b404c1d547298ae209ca392c5af06b6097414787250e523b9c3a082a5037a3e3281dcee905493e1e0fb8f86a073060478f503783e63c2c3648ee70e760e5a81ace8501f51bd636381f50de93f160fa8fc501f93c1e25d81531e0e1342814d029030e0b3a819c04b03fd40862e19020a0630abc0ec831ea0533b0c81482d0a05f0f0c20b502d8c9a19f2815c2e918cd40a6300848a8ecb1d943c74ecb85763b2a813c123059d3dbe2668f6f0cf540967a382b4a0470e9c1d28488a04303ac15a501f8c360c2a787c4131e1e3dd280ec6090276339a7d3c18703c13a2e7d3819e8f5b099474a45ab84320ac415786b303b20c72292c6e90dd6137c3d685ab1d16))) (q (ReplayFast.packedGroup 6 0x12d603683f116d111ce145827d16e106c685f806d80da2c940d8802f1732141c5c78b9d051611cc25a8b8288e715940438472896b00bc2838b730466090c11c82e116fa2d4c8648b7683632e0c17d8ba105c206c45bb44a7824604fa23bc3d7021511d61fa804e88d3130c3a9874d0dda11a2239c4c30e261c4437584698f5602ac25a858a88cf00ec7948144887b141c75b43e597da3d245b1439d8ae209d2101c5290a4e2c6c7a48b38836317e45d540a583ee1b2c78a839680db2e640d8806d162a2c3c0528b19162a2c2c22d850300620eb43a48755010e0e741f284dd08b6140c01883ad0e9e1ec4101439d88b6140c01883ad0e9e1ec4261847116260e9c2268b050bde080e3058673161102965cc80a5162611c41e58b11013a077c0e784c3098a0f041e88b0d1592043486d40a58742021c1ce84c3089a2c147928447040613b42728117002600f477e83cb15922c34588802507ea013436b8757182101b60d8809d03be073c26184c5172a0294863806d07960f041e8810d087a2ffc5f48ae107ea03d448089070926241221ec1b1172a029403683cb087a1144601809d03be073c1e083d117e20434574844187ea03d4481443d83622e5405290d500db01b45fe90c717ea1144561809d03be073c25c84c3098a0f2c5f983c107a22f9c56f810d01ea2404458890d121624241fc81530ca211d423384c680db431c5fa8bfd0bda2e642818451073e110435786a7079621f438487590dca01b428e868f17f619bc54f406d97e62b0c04e81df039e12e4261803d07822b7c0868be7004a03d4484804d182211a423383f900da2434485847508e6131a052cb9503622e648638b870732141401880a5087a2fd45fe844f0bda0eb43a4844109be07f459e4441898a14a42938b5f1e922f9a21ecb990a0a431c5c98031089e2dbc3ad83ac814b02948638b9282af10641ed40a5836202945fe8b95170e2e6426e80310a0a113c1d6874f0f62182c3398bce814b2e540d88b8700622e64282844f075a1d243aa84d7010e11c41f080a5169e055c57483c707ae2fc41fa8c0282af1d2c36c843c814b13745ca8b87089e00c45cc8505075a1d243b684710882045c3aa808707c21d2c36c874f0f0a1ec43a986ed09ae055c052860b0ce62b5c21ec505048a150a052c08700ca00ec305866d027e063c05284a7060310740688fc482af06c45ca8b87089e13740188b990a0a0eb43a4876d08e210f4220815721ca1d3c3d886a70d6a130c30586730c8e0c844ae8ab7060207c437f872e886b1314294852716b63d245ed43df898a2d947a48bf083632e640d88f69135622ec5f08031173214148628c05010e0e7426184c5086a2a5c54c8a8d10fa0eb421b843907be1d2436984df008e0ed45f5443597ba00c45cc8505218a301404386b90d4e19dc6068a8f08ee10cc21a8aa1110614942f08aa28a4b1594562839d097213142e385cb0d8e3004264842f0f121e3c07787b30a4a4012547c5650a0a0f943aa8ad08cef43146028bdd17be181c04e857f151e2a440e781d708ee10cc5508aa50d8619dc3e587911e6606d44d04a91813a130c55581cf03ae130c0da8bd506fa268a547d0c5180a077c0e784c3098a16645478433154e2a448588aa8951f077c0e784c515422a3c55190b1883630041eb810b085d2f7e2618a27086628925eecb45050e2f5245dc9ab010e43143578bdd0a0a00c45ef88bb07561d4c3768bf701562d0c1438bd297ef130c24d90e69177027445d4bdf889e42c25eed0c5013a1abc0e781d709862f7c23890b1154e12840da89a28f6f1edc2e749aba18a02745fa8bf717ba113c45dc1cf03ae130c54c8a9b092e06d44cf41b1a18a02740ef81cf03ae130c58a8b0f03622c4c23890e91356113c585907f15920f2c588810d01ea22ea874cb0f162a431458984710d5e42c426190e789422a9a872c47102392fae2918efd17d5438e2fc90c382460b52263c1f10e0e131a34fd099039e075c2618f692185131e1fb84c70d3d013e027852b076d240e26184c5120610cc48250e182a607c43618f5f0999437e02b8efca1bb1abc35384c30d2212b2576c4e115d9436e07a83f51209436604e81cf03ae130c0998195036211c422989aaa1af14747b650d58d5e42c2284c2850a11434e26184c507d60fa400c84f308950fc626184c5013615ec1f850d18bf20b52867c4c3098a0fac1f4800909c60ec206bc41b12ad034e06980d70da543360218144a0771abc35386929fd703647f54ecfa1960ee22d8c6cb1d9e03642d8903aa1971edc2e84fcf9f9e19ea864c30f066d431e26190c0a18b17dc79250c3835e12ba860c125088d2be61d3844c95e32be47a48af0a17f130c26290bd8ade0fa233fc6c30cfd42ee332818d06a942e610282509d731b3c75c50b7a022150285ac1291e393e560e38f94842b013c10a4b6f810e2dba859c3cf04b142c62188491090e42be2388a98a15b15c42d050ab8ade0fb2852c27309d608b2848c57b07dd2db62808b6d1fce0832819c0f50159401604380a69e1b12b40c184b6983b12b425b8c138306123a604c087181112d633484b49823149c02683b6981315941f14b518a4e2d425fcc567050a39ea5f7c30f045d2f8e294903297af149c2a14bc9861e0b4a5dec02f005230725dcc26903120d3a5dac03f028e) (q (ReplayFast.packedGroup 6 0x142c74e476f83ea3eca2f8c15d0be110f6014843c8edb08fc5f14759806e2ef23abc36b20bd1d3e0f48fde8e8f07ac7ed472f84021efa38ec6cb0e8d1c5e148903e8e23038477b470d884e311a384c4c31d011bfe0e381d302211bde37b86ff10d20d7441046ff86be0ddc40b46f790be21e41b588188dcb14143e046d780823dfa357c9e1083a27a22dec5bd04dd1a9e0fc900e8d3f00ec0a2467784c642ea339c091011a3a521fec3b90eca0ff2337c183091519b635986ad0c0a3cd2328c56b0a2a13f202dc05b03c117c610f831c8bdb091c82d452583f203740f04509857a08e411a8bc689b7075c0ea84d98bfa0b52262c4c501c2078225cc1ef02d112d610283a30a723b92254c807101213f2239c47121ca12a43c18770889b113409d81351291113648b8139132911062bd809b09560fba21acce11a860bfc72843e98b7613f21efc0cf084240d4782439f8d961f4a0efc09104e904fe2618fa681a705ec3c584ca80e307ac0ce4049827e2e1c1f483cb07be147c83f839f00922d0417c8bd0809301c406981df039e397c086804907ea433c5c74049809213146088ab312021b5407a84210f3e2bbc283854087bf0fa4862907f15c2147c1d88041158e1a7c8678ae321b22b7a1d4c9ef13f2106c4fd439f827e080c1218247166a41fc566413f840604fc29e839f00da2bbc1768af6873f0bcc186c2ef166104fe09f90c51725080e31e8b7c827f18f409f8b7d04862c920a3cab515721074487413f827e051a0fec2f316f9051e282804920260ea209fc071089e2c0409f84b5007e06b42538438827f00fc5968b45035a2cc40a382d902462ca208cc1ad028501c60388119027e0be45e590c508ae2f4a09fc071170e04640388133098611845f283a7089a07f208cc07102322cd42308b4e823304648628b42823301c422b8b3480e301c42728f250a3e080c28e90dc80e300f406984c300e2397c08c876f088d046608c8ae108b21a7c57441198266305c86781df039e04645778b3d16860f2c086844116810466283824502723c6a038c13f04060f2c08c845316862b845ff824500520134186807102c618f45e1430d8dc21b5460883f5219e2fd208cc203079601242618b45180a2b8c6008507048a013408c86e10dce1b543d38c11061a1504219841b154d046631e81188407080c60784591809080e22f8453181504fe1d084c3089a431409f845f169e07f61738bba827f2d1460782e9176104f660887590e2504665e28ae3004e2cda069c4c517163d245a940498a52149c101804901a60464174866d08e5012629185290a4e012428490df0cde437c2f8411985b6080a024c5270a5201241ef820305f612e45e640d3898a17b2024c63d0a4e14a40ed86b5098a11cc0fe83df00922c0410182db073e3d2418e8e7116a90126293852908e6058c293852903fa0f7c123813f086a00ac32884d309b2136c26184c5218a149422b8119075a257c4ad895d0e921d4c3a580d30dee1b9c36c813d00e2151c0bb849700921b1c694413f8a4e14a41e0813f0cdf11cc1cfc52704060bb45e641fd85ea080a09fc13f0782149c294866d0a4e0bf45e6413f8796149c29486b90d5e1a9c29e8b01027e080c863863d03fa43742ef852507be1a3c17d839e8cdb18f41ef4651898a2b047a48abe8be32d74124805517dd17be3a687ab0b0917b65d68f4916a914962628b611e922fa2284c4c515b63d2456744b9898a3d245ac4473898a2f047a48b56827f04fc2348b990a52149c10183df08e60ba45aa4473973213147a4852705d22eb209fc06d1732131409f85290a4e2bc458083af807e0c0e0918144827f2c04091846900da04fc57d81ff807e051209fc13f16020c3c813806d0d5e075c1aa8af30522142481f413f97322c942838b01024611a435786a703ae12e41d7803f027e06b43498525052202cc23983550fa2409c16a8047060613cc272859d0b8e15043cf871703fe0bec5ac452596020ebc234852502461abc35381d7007e04fc0d683550d260b542b1c4f309ca1692292c06d207e2bca284c091007e048c104830f1cee13e4011821b066d080e262820288d311a459244c7812209ca25cc6b903be0ad225acbc505da2f52239c23916a511a6580806d15e600fc31e8145024610e621c82db05da2e9a21ccbbf05c22e8a1f8c44f215d0fa67b48b00876b0c3c16843af80da2bca0d8c1f51d0d04760b480a39ef60e4a036c06d217e2c040d880a300da2e641f88b1f07d22d1408e90cf166904762b38285010a14041cc8031076a2d3c8638b43089e0ebc38e87490ea61d3419c876d0dda1eac87180ab0b162ca424e811c87d30fc458f90cf166a00c428083ab0ace0a14042803108d10f9680883aa876b0e6422d85091d560eba1cfcbd117aa19bc22885cb157906c65a580a380da2e640d884b5076a2c5c0fe80a321a6301a0fec4c50a52149c1f240a381460fc4239850703fa130c262839f0ac60fa2051c08507e211cc017850709861314374870d041a10f4119823915ca2d8c01d8e5501de028c0c783eb086f006409f439f873e3a4426f8e7b0be217b419c8bb721c630521dac4b50ace021403683f1036211cc0178b990a0e07f404e82970986131486983eb07d22e4c00884eb1dfa2e2c293839f098613145138a21144a10e41da84371df5) (ReplayFast.packedGroup 6 0x312e2ad85e29877090461d4c3d97fa0f6a61ad0990d2130ae2888df8984b33d461e8c35184a08f46154c3d987a090c11a8c4a987b30f46374cf599da091c11d824119e933b66b78ced047e349a6b7c245046e35ba799c50b0a0a353a722c5070a1a144c7224eed8a6608b2710cdf908c2331a61ec2391879387677685110a26374a70cce1908c2115c7104e199c3a116470c4f238b963192767cf2318c63b3c6134f239e663c8c6744f33848a08dc6b24f2598c6090c6134f079e0e3cba78accbd198632e41f88cc09e0f11642308dca9767002c5d94ecf848a08e461d4d73814a275261fcd7318ea30b411c8c3e9ae735cc69a823f19dd35ce11b82451ae50f8e3ad83e29d0f3194613827f189d362e6f3827f1b0d35e66c58dbf04f6344a6a2c6c71d9d33c62dd8edb179930c66188d45047e09146784d459a8a08dc6bc4e5d85562f0a039c7c1005601ca601c2091805308e0198c229b1b36347834d839b0609fc6834d859a1209fc6c24d8d9cba363413d8d14922f3a1c48b4f079b02370413f8d049dfb02e414e4efb8f123b9c7f54bd5892e2a6248bc91717a93bde1b38a6099c7003400d80c4901707bc4054cdd99c6115466e4ed58d920e5a10ac5130429173e36485ce9d7b3b546604ebb9f1e3daa75cc6c71ef93ade3db84ca9d3b07dc745c6cb1f21173636485cc83133cdc0c48f1e821b07240ec810c9d0f245c0f781e912393a0604e82929cff098c14a4bff979e305a35cc6bb0d7215d413b8bff012a078273dc36514c13956103829291e30df44784e17861e09626fec36306ca266a525c0d1019e292a6fdc0910529311e12c831304a5305e2b5859c982b40341ed4c118b3613f2601cc030045303e35d86b917d63d641184c0d9712322a605c421150522fe1b8836f117d301e003909e8aab15542cb85e2980b146c2ce4c038d761ae40938ad698030c6c124831e97ff025c5f4430982a20c225fec531077d2fee187825297eb17e41694bcd81c21042534cbcd14d20d8c4cc4bf381ba018a5f8c6ad06a62fa25f6c0291d792fae02e8bbc922f07dc0f581f1122d2fa62ba827697cf07e405c810a9573072455c4be581ba05740314bcf89c22f3a5f1c2e31bf92f86545899906d629a25efce1719a60bac6fd47d38be21f4a5eec20909fa0b2c7da4bdb86b20dbc1b8898e96e307245b84bd5929607944cb4bd385320d4c13b4bd195062a0420d8a78979f138c2e24aa98a162aa25e6c36f06b226325dec6bb0d5a1ae43528bbc979715cc1f64bc78d761ae45e2c08f011a0782357c6af11852d5e0478b56978715d41394bc18576407a5dec53704612ede2168fa2976304ec48e41c7838e401a5d6c5731dc52eae0e98356974705445294b6f83922dba5d0c14b063d1dee3bd8742973b081c102820920612e4e1088216971f157c12c4b8b83ea10742684b87a17612ba59ec49f16792e0e1ec810e8f8713b427985c4833b04dc0f78377094a1f0c39f87430df61c0c0ce4b778d5a1a94349497386de0d644b94b7386360c640ae822c831306241394b7183b2044a5b7c1d902210596032816496d3020412b4b65840a082418c4b638aea131a0cec19d02d12d86040825896bf00a475d843c96bb15ac2d043e98b7e0fa20b3c4a1026e132c7ae8166823b0cbc08e497586fa25d208ec1ef026a0dbc08e4b5b8d5a1a943484b5984120e9c30184fc8f4308643d04841907e210427e4b57834a03125aac207040a2a925a9c00704612d2e07681e0968b127c5164b43812a09ca5a0cf1d091d2cfe003801103f2031259ec3710e392c5609c8b1496733e7c7b04b3789563e5a59ac64f1edd2c962f18b1f87ae096258dd0090cfd2c5e0ac846a935f04d409c89ae962b127c87048d78842106c46b4b138d86127c2664b11886611aa587c1f909892c3625183770e392c2e78f8b0583a20c7a580c48d090e061c78e4af39ef612e2578c6c709a12ba636384c895cb3d241ed4ae3806e0eb2570c04d156a2d3256fce9702bd2b6e3658fca814707bc09a836f014605aa56bc12b03c12b460c681850895293e35686a50d29085601b8a4e837f14ac10a41bb83d20ddc3e1416f82ee3a2c816416b82de06ec0b5419d837e0672467cf491de20aba462c8cf118a2b3e20d88cc959b024c0604ac9953a160c54f4ac78b062a12371c061045901ce3718072958301745604ac58b0627b2561c05500a60c7a560c313045d009e0138c2e957f3d7c2684abd8a52150255bc1f7156d2ae60ec810a8e3b3d0c769871c956f1b2c7c7871c956b3c6403744018b8610ba056c129089502a62008588800302b400080a8955300ac5544a31883a28c2554c06f0dc61f02552c0df055d2a4615585c494132824509c37106b2284a504ca0906ca287a547c0df13df07e408949ab812203024aec1c703a6042a4adc12705a5243e1aa904503120312485c039018124260fc81ae920f10047714905a16e0eaa481c56518f122ee06f888383f2042a43cc4e509c20c3c5f7801305ad1a66102869890d3431485a47ada0de1eb2410ce8d20d120260f88f06900f08248004723850a1c8a3e9c4f91cfd11ce227847281a7124c06947d1804a40ca3dfc50b167d1bd620f86f4833f07ac0cf478b83e63ec2328c4a5203914b6296865089b704ac26d43df83ea0f7a3c2c02f16e51e0e1c48eb88ee3)))) (q (q (ReplayFast.packedGroup 6 0x15ac2b686bca25b127c4f64b4b978a2d2a56ac4e115a93f1e2898fc6a25316e488b4a778c1229da7fec51b0bee18425f0c2a91ffa0e7258dce8d09fa15c474a4a77893e2c6a51cc9af0276247a518cfff03f2078408880af1d0526d62b585711f1126365f089b5131a0ddc53b49b586ba26d246ec8dd146228e2799d02117963cca4fac9f5083a280a799c589056124f649e832522512cf61978b3c9c8b17dc2254d3f9c8a3ccc69f85011a7944ae306860f09f944a6191894ca24f40842c44a5786fa29aa49ec93d065e295a892c27304de15e41a9512380620eaa890c621063d447e36890cea23b038406d83eca23700c488cc5050a52241288bc6cf0bcd37ee6fd829ca22b1a8c35985e6a227166414a51118b6e2ff2887c0df0569330e0a18cc2a21b15c414881dea1c310b4368855b1ec53b2e3678f56851b0a3468a828719492c9e59386e497f343846a047218e422fe239bc429217d0d961b282bb1d961cdc80f510b8aee12041f75109a0d23dd41f5510785d20bec17f8ccc99a3334417382f91c09334666c82e119a1441671b84611c4d1ea619485ce8b170a0c2c587a90f3105be24e816ea207138c2798610a2032f6c6fe8986a1ff17f416b50fd82863d2a87dc4e50b391c8e28d85a08c33185c30c8722837b40e41a9865f0c2103fe0fc81b281f303e40de80fe8e0f0e140a88706a1f3255406bc0d7129d43de3628177093a2dfa7edc0d11fb543d61758d16a1e73adc78b85e6a1e313842768610846b08d411b8c54987730ec6ab50cb8b5e1b1c804842121953fa6363900908423fa223fc47f0889200627584f305aa2dca3fec8010ffa008a877c16b1f0707bc7c150ed8d663cbc18e50eb928e0c9452850e98aa2156427e4adf95be0782873c4f709d21692509ca1306ea0d6c53850e1999e38241738cde99eb141467a43e387ea0f8a86fc4f709d21672802c20720092b5e1c5815b15ae4376310831a95cf3cd42f048b38a1a2b9c3c244db9d2e1a7a1a5c1ef03e622ca0cbc34b09b506560ca8c8d032e326286dc99f153e128c54d43e387c62e6a58dc6c31635436628e9096a1ab141c122843d1fce2f5a3bfd0091da63b521d7d03903023c441d781b28eef1dfc3bb4169827207c40b445c1871a170435e50d383f202e40da50cf9e6a179a862c18b2189421601c9084a19306343328352a18f156c2f350c5830e008a7e8c1f91df10e4e7e883929f7b06347de46618cba198427e50bf81c2105204cc09907dd10de0048436a16f010404980bea16b13ac2d050b1835a03123aec7670eb912fe25f84bb1541421604980229d2302340498e928ed701bc373876a8e2b1b5484242618e2a10f20bcce91011209840bc86d2843f004c10f82cea15f1b1c1dc509f8c1a183c1f450918716188435e4fb78b223eda838c5b91f6141a604d90909cc7154c2a484fc975f002c5d74d1d9cc608c2667cd1d05fe0ba46674d1d995a0bac68e50358b7218fc81a82b0a0bf17f4168505b8022038c117863e8bf717fc2fd86bc9a73114469c4d4788aa351a81fd0ab0b12038c74a503581c609d23b4c7690e9917ce2fa85f30d7940ce0f9903186ea39e22f2c6d10bc940b61a981310cca197c2224f7381b23dca813c61f0c3a13f2809c333202530462c98c10a03b1b447a6861d0c1a191a7c5c1f300d63e2c07e501380d63dee8288f7b1ed540467bd8ed4a01f153c80750098d8e4022807c5571dc940260fa842109a1110e221848e9eff3dfc6b2cd65048608f467445358a6a1af272bc44f08b6395a803d06f00463d1c02a82b4a00b081415b4a6386ca0dc453150019f1603ea739cdc91bc6117465f4a0d9ce60db41ac8a0c9e973d2c6e68df308c2330a7efc45d1b953f6e20f90709eff36b47bf8d029f9737346f5845719853f1635686a10bc13ece162829491f3196447c4e659cca36e275dc1f71d752e662a985491dc901260248b989f6315747d3c6d10bcd06667868909096d06560ca8199196d273e28e859c86d7259c4ef836b139d26d61af89b49f230aac7974a8b8d8e1b0c5454a019402281424e896e92db12844b64a918aea2a42799c5131e651e162868784966f196459b46e38a721b8a483c573120d3e3e1998a149acb359411a8d129eff08e46ab4f7d820e178a644c3d90bc529960528a149437286c6448a6504fa32927b7ca211452106c5154f6192d227441ae89d492e725cc50a4f5f8a2a16827aec16d1ef60e3a797c0551dd93c2653d8373133d3c1e7848eec9d7b3c1c75e8f2e9eb3328c11c8c929e873d0c6df4f4b9e96332422d8cb89e97117c22e8dd29e87341411c8d589af717540874ae9885a043a3dbc6c70f6e2ba2679c0df021530ce6198cf3048a08dc6bd4eb78a6608aa2e6c5cd1da9297e0a8815314bd35f63638eb68b9f173c76a4c37986e27aa548c533152133b66768c549a9f24944ea83291391322650d827f14c931be6fa8c65048a3452626c9d5073e27a261bc9e9083627823dcc7b91afa353c11b8c888f731ee461b823918991ee61228c6e880b14c420285c48b9b1ee42e64d6f8b9e3e326a5c1f703d6259a642cbcf16b9173e3dc85ce95d7022c5754c839e9642aa624c45b089e320a619cc49186608e4642496d892625b2693c51d16b933ce6a5823f19e533de54e8a9b08362a3267ac50f1aa131be67b823f1a9d) (q (ReplayFast.packedGroup 6 0x7dc20d8d7c90832104409835d106921061ad8373102d20ee1048207069e0d440e986ad200920c61998f8a8eef03ac2e1900482f71ddc0bd482f83ee35ba3fac207208105be1038295052615fc04e816e82d704d4035816a8e0b1c143fa480382660bac401482b8412081c8a8482981723952407c207222520361028d58900b437c14a48038412334469b47f583d6128c3ca9168875b06341d647f38b862f2a3f5c52f049a3c9a3f3c353069e15e426347e58c5218d435e47e3835a1f7e0498fae8bdf135c2f747d98baa17742f947878a52141c11c85428e5b144c2828d128dfb108446a46f98c3e14ea377c1cb03a606ca331c4270cc519f63628fcf0721198e2db84f98da219142f344f586e226a2277ce6d1b85139e007865f0cc6398a267c02b18f106560ca8f40875b0824103866506ad0e9e251867c8747123c2448659096d0e861b8836f136105664fc896b13ae2c344fe401d8a2a1672007c871003a05640329159111207c4007917107420e8c1d387df1ed60eb420c841b0e7e45241ed86fb111e200c31c8e19097100760ac806511120e841d18645003a0f6a0acc87122b222240f8800f22e21f7c7b5877f08361cfc74d8158895307bc80884b8875b003c8b880a50efe1f621d2c50f0759056644891490fc9055e0fa802188423f8200ec4190fc5005e3688f56801f055c007885d1146203c0ac83a510e1003e00b800f10e2451c2b0917107420e8c3ef80a5083212441ed8065099e1be2007c00f004205148b883a1074e203444e8ebd027218f465a40178dde20a400e81570dfa21c400b84ef045e0e8c3c387111e7212a442c884b04221cb2254d17103ee3dac39f86fb0e6212a44298f990fe912a68b884f909ce13d427787e709522e4c3f947e7a2e23fea3c3c55b07420e8c79583db08321f7c3f5472da2e222547b9872d0e62085c45046fd82ae2174414801d22e2228c40788a702b2414437d873f0df91bbe0778f2b0ddd1bf63c388708ddf007437e86ef0dfa20a445188a7101e056480988708ddf45c41d083a30ab60f6c20c87e3227a2284406815903da1bba3f1c7df10e11bf600e815722e20e841d1885d10a621643fa855b02a607d482883db0dfa106421385a71de621423efd1710fe100760328829003a44e4445401d8042005c00e800f0ffa01ac3ef415782ae20bc032863d066a1f9c89c882b0fc62012415c00f00420514415482f82ae18f4007887122e200840a2882b100a226c7bd889c90570e841d38ebc8fe31b2c75d47e3905601ac3f147e790e2203c4518153074b45c444f88a702722bcc7b541579116055c8b883a51e56156c82c8828874b055c43890e10ab610b47a2916b03a23d143689171074a0e9c2f38f7f0d5a20ac418848f014a124c417415790e21fc441d914702ae1fac8b880a50fb3124437cc7d90fc5055e3108fcd0aba45c41d083a303e61be444486cb1ed61d0c3c8815709a11be60f9917100ca0f5c8a584cf101a44f442588950fce05b437c86fd0df63b9c2d3873f1fd603dc140838e899f452c0f991710d96133c7a880a5093e223a41dc87122e2203c45181ef02a62afc41d47f18fe2203c451815310e207bc8b88841157f01940b686fb114e1cfc7b548418fe220ee40783a31146054c43881ef22e20e8445386cb0ac20f6c20c889f02722afa3f8c62110e21fc441d91750aba13e427383d70bc61664308483ba2e20e846d0855d046645c41d18c551b5a453c6d147f18aba20ec12c87f102a607bc8b8806502da1bec39f917109f2139c27a84ef1ed6210230dc61b162d45c68b89158a2eb1b442ae8646a2730e841d191389ea3034420e8f51171545ce11882509877158412c4235846a30ea8b8c32f10e145be1bb8652a2db158412851478aba10b48a3516b8c420c728b4c6c30999392e22a8e4a9c67389c22a8e3288ef11dc088516783de3b5258bc433162d451e1d083a3228d459609a8ca8a2c707c455f516183f202e4679515f9afe340c13f8dae9fd307d47f4515d8e8a0e4213ecd7f1a0609f464b50338946194a769c6c320663b4c5c5515b921225741eb86fe9007200c0a98890a27b0344067913ca2b3008400b801d001e1ff28abcd03042a36822e8c6c90ba144f644a913d109545567de84aea2a7075c35e46db806e144c36d90e49813188418c475b87ea448c3ad8c08a2a306041a7415582aa10847ec514f8a4e2c9a38ac7150e912266289820c88e311c484e487b8c8e21263558690899f07d4365887b09a21e3c2d3887b03ea0e8c1d0855f07b60194267914b113244a4779884891333bcc44c487b883210748a5887aa2930e8c1d29148a29b07d407d514b87460e9489b514988522f328a3c08107b5408e8838cd09d0b3a1478247e782a622823ecc4a109261f6481187e68f731ee46198675187d45166cd8df305d234428a1c5ad1d7145060fa80fd227f169c3c79008a27b170c1d183a501d6105a89dc1d1039206ca89cc42d0ab60f6a89bc5b7081d408e0c190229137054c44d4e6181d6398289ac4e109da152457351318bfe1112690d13113d11bc63789020995f12944d24cab94020bec6684a01940232bc1728caa94030b8c17e8d2092db25b450051338d161a1435e47698ed2108a898c969161a27b2835c6cf15d9333e1af906a8ca3278c4f6865112d12fe66678bf8a25f) (ReplayFast.packedGroup 6 0x12ee0ea915288ff0824102912088f7113c36d44438b5e17421d6c50b0eb50e9e1bb90f6872307dc3bf438581222fc2150c4fb05410d7601b8898869717fc23f433f8a2633d219ec1f70695061e0c38442860f1b2c5454305801e0a7c1418f4682cf07940b342a399e242fa150c6230fa508ee1228b5e846b17dc43441e986b237f20b7c533181d05967ba88ce829708d46748d030476309a07bcd8b1a19006e1ec8c4e802b0a0c10381e902ca3fc400d8015040e444c41c401b81ee006c0b78829107103de103801b02de20a427484f7060d006e103814b052a15fc14987dd003607d40f98874804336ec2278db2803708140f48d59040e360407b8b81013a006c01086c70d9221d2010c8770d96229200dc2830542059419f82a3067a07a41c38305004221dc42d801b114900861418021110d052e0f480f706ba059414183870412081410387db108620dc06785af03e61b247c68d811ab22e0439d833d067e1b74182870b02962144419435d82ca07a414182071fe10c1e2d08d8c8423038474941e982ca0d6443641bb992a09ec64741578d8e055a0b7c86d1036082410380151e6e05bc1ae886082df0844427816502de20320b8cf871dd20a9a0b7c16f02e206ec18380f705060a8415184bb002a0e1c103833d060a444c0f4430783ee07ac40c41e98d961b1c43b41bb842205c40b78209040e005479b8283070e0814432881f10ae05d407b81bb10ea22940f486c90b5e12fc6ac82a106090846443821102de059419e80f6842305bc141820504220a846ac4211897608241028283070e21b40fb8f870e8607140a591208377203c00a417182de082410380151e6e0a0c1028171106a204c41f817503d606ec07b8d59067e0a8c15082111066006c41b421185060a8415184bb070e0c1436588368377082410380151e6e210441b401b89760a0c1c38209040a1b2c7c387430e76071400d870a82e305bc1048207002a3cdc141825d102e05c41b9885e82e3338c3fa416f82ca21b40b7835d103505be1038d8082cb082410380151e6e218200ac01504f2081c8738d8c802b0054436816f108a06ec1908205066a20cc3f7815106e205c482481ef01ee34146e1873f05ce18ec37d816504a506ee436816f108a1b1400a8283070e082410290b90a7a1fbc0f78c090aba20cc42183290b5e3b546cf85cd1aae2dec6c9873b0cd60c1c385416f90da00540b790b90abe0e120cfc3c71b6905be446837102de1b141908207052a15fc0b8819f0c9e19e48ae87cc833f20ac4304171841239b20b7c32106e205c41038295041239b40dd873d0f761b142bf816f0cf105c61b880f7066a205415d88171056206a0b7c209040e1924327835110c103de1048d9480e3157c129401582de005441b8845104620d441f86c506be12ec0fb8f870e861cec1418387041208141038d591b02365410882a305420cf44198383038a006e3098ba0802b05bc00a886d111a0d7c430401590da22340388283040a1b140b887430de6209c72a809d103602e400a87e9019e07cc07b8d59046e341200ac283003e005400d800d03ee1f7406780f700d61ff20b8ce791f0e202a038c16f031e1bdc446807102ea217c819886480e305bc0c786f7111a0e4403887430f961d3c43a8705040e217c43a864f0d86067c7b883a680e31c0c0b7818f0dee22341c8820700e221d4740819e80e31c0c1c88209040e1d3c39e87bb02e22194251819f00e20274099829b0afe19fc30391071006346a0b8c1710946221a1c8c837106a20fc362874f0c9e05d425187430e761cf438187350f7601c43ab82eb0cf50e16103880482e31d3c39e87bb0d8a05d41038ccf1ee22dfa0b7c88d0412081c1a7818102de05c41b8881882e30a0c1048207069e06040b78171070a0e4410883ad06ee21cc24e83ad040a12cc6b14391909a0ddc40a4171904a0ddc408416f85060e440b8821102de208a1c8c209040e0d3c0c083510c920e141d6884d1066215440a81e9093a0e420b8c20519de08246b58207069e06041a88649075a13040b8816f8412081c1a78181075a209441688110d8a07a40b74391a1ee3dc47e9417186720eb41048207069e06041028d5502e20a0c33e8819103a1b1419383910e861cec39c8ee71ee61bd43e4847a8deb125440f467d840a081c104834f03020eb433e84b31ae119f61d6849d1109130641b8823107a204c193849d05d219f21c2c209040a081c1a8834f0d562c121abc6c309a10a0e4238205040e2a9414188470eee214c2174283908e0e141418b550fc2130420e88530fd90a0e423828316aa1f72141c847050641bc3598b9d109a211c141820920de1ab41038205055e074c1ab885f05763662141c38503ea3a2c1418209040e0cee6cc833b1b0d0a0e423838505060824102820720de3ad415786ad1756219a260c777040a081c75a8896850707d47458777040e20ec4318283106a395414a809d0afe1bd2141c20709821bd4141828919fd13061038281050e33fa1c2c8470eee224c42988a50b5a13041048205040e2d5483782af0fd21f8435986ad0192074c5ce835710ae219443a83850412081410386c903e636646c38d61067a0c1619f8305060e1e6a429c205040e3ad2428c613063d1f86423877710a21f843f44851908e1ddc210841f11251f8620d87e09097))) (q (q (ReplayFast.packedGroup 6 0x2d2e32d8b308c6f18ac31b86b4968f15c427e4b3f8032057a598c6310c861ad2596c1cd03ba044a595c09501d91aa635486bb0bc12ca62d2865509f92c6e3ea8646963314ec33d4b178a8a41b21d1c3a3095d2c363668690961308bc3f0867903c12c1e28587690f812c160e581b290ef1aac35086468fd706ac0d281e08fd31e0c76284ac8ebf1d7c4da88448e0b037c1c680b5030240e442f8705113e2972339c5b90ce600e43f4838d002a443443b81850cf2049c3f583530d42179a274c74b07ea13a257ec12313612b3e2ca86cf0fb21a045674afb8a4e241257bc2cd09f92bce3ea867e8ebf0104060447199fa34cc6968d1b1a6234dc22d84710ebe4392577c04113552b9e12989ea920b14144824ae3861e429a56fc04b0a522daa163c03900aa131c04884eb058e09ba56dc53704612b5e43280c0959f14dc27e47e78a361692163c015004608c40c282c70fcd295609180228ba329542e848b9917204e409d88a8917322c409a88b8957f0bcc17b8d169557343464f82871b712a2e0e681dd0221121e330848694bb049c0af4a5585fe3342518cd851bb127de6888d8904fe37c24f9d0630e0127c61458565116526c62fe82d293470bec1708e0c8b17159c2c549438cc21232467c38909ce1ad2453cead1f262be2452c2f905f63322451c2ed05b63652292c525209522863688fdc831700640c58ea5091d204628e88108a27144c571489f80ba01640f045bb83a63bac73385bb0829227609786031791226e2818e88913300640a24897807617a244ac895112e339422d8cda912f113c2288cde912b337467348939a2e37dc1228c6691230fb41f585770915223e0848738911b0aac5f4488b83c21f842f44889831a0d541a9858916b23ef202dc9f1092a27da024c04900b5221e0248f00907b012441e4531809214c23ecc0490fb11f9602487e4910b012482f45e9809217a243bc04917c121d60248b4a90e701248974871809244ca407c049101d21b60248ade8b1b01242c64869809243fa2e0c0490b81136e02484da90cf012456b44d980921362432c049178917ee02485fa8be701242f9486380923472430c0492121149602485248f0701243c145fd809217f242fc049208d1ce6024873882530124094485d8092402a42dc0491fd902f602480bc8f9f01243e74537809214da34cc0490d3119fe024867e90b30124750485580923a9a3b5c0491d911af60248e968d6b012435e41e1809207822f6c5ed1e4902b602485fb015910e61fa804d0ed6108a186ceb108e9093602a824d1f3507f621089f2839f25244b1835f128501b61458214809301b431e804880db0c345a78bd905f207f45dd8b19024601240e78b9521162bec322806c861b0124186864516620bfc58481cf172a01b408c8af6861b073c5ca82fb05fa2bf4186806d02322bba186c6450091080e00c8274809301245be41fd83fa0b8402482e504062d3a0fec2b903fa215459841fd809218f45df41db84ae0f1c37c40498872076c31c804883b7076c19081fc83b70c8435a81db041e0c74186843988722d3c1788b3088730bd41768bd8861b0c84738843916520b6459841fd861a07f458382ed16110c36596830d15f9215e1928a5490ab21545ec82e11775215617482fb174d214e3c785a72299214620f8ab2909f07bc4aa484194ba0ca44aa44c393da12544f34499883204420e7c1cf098611a62518aa7155e126454d41cf839e2104099863908d12106248903a8947128c24f84931555128e54f8495153112760a99162892f075c5578aa7093a26920ebc1d7135212544d141d7892e128c55541cf8922073c0eb81b309862104426c84d09422f52426c9a30926267a423c4f309ca1682422c51d0b41210e0038b8c908326945fb8a9a8c3b187c30e86b30f5a41b2284c0e108523e7420a444b889617dc32a8692847b142411e483f80123bd241ec0391e0120ee59c8b3f045920e60c6866521760d4c2bd88379d863ef241ac5b7084e3ee2374c6e9211920ce6cc8de905d23432416c5b7084e3ec2415c6d1218d20a6613902b18a520966648cb305d232a202dc05f00b5208e2ab854f09f915ee04d857b04e5208685083ef0aee1a5240fc4290421207607480229033412c0854817865e1c7240ac42103ea3d52409c41f159d186e32c86908a8f3b8c7de45458d661a94323453582720cbc0a98af3071d134e2a384d30a8914c62988534837f3a3c0df417b82f6186a007c00f223d20460078b1a901f003c518480d801e44aa405c00f1821201e0079134900b003c8124803801e43a23fec00f2109198600786608feb003c57347ef801e43123f6c00f219d1fa600790068fc3003c7ff47dd801e403a3edc00f20391f5600790268fa7003c7df47cd801e427a3e5c00f17311f260078e628f5b003c7db477f801e300a3bbc00f17b90fa600783e88cdb003c33646a7801e1a9a296c00f0a591d6e00787ac8eaf003c830474f801e208239cc00f1d991c2e0078e8c8e0b003c4034703801e3ed237bc00f0fa91bd60078f4c8db7003c79a4699801e1a6233fc00f1dfd19f60078e5a8373003c0dc467b801e3b9233cc00f1d0519ae0078e748047003c01144fd801e13f2309c15315b5174687a8d008b9b1b4474f44f783de3d72274c767084508f615e8b47047a2caa260c6ad0bcd) (ReplayFast.packedGroup 6 0x24c427b8a148037156c13c8089085a2dc40cf801b06ce2cb40e385250d9e179c2db8a388113156c62783670036163c2ca82c700ee0934367819f020e179c00a8f850b0a16dc1e38ad304f200e4260890f0b6a35e466f827b020204142e380ef01121f6c4068321066e137c12e880f178e10dc11c8311140109361638f85033e041c082801b0d86174c12683c90a122b4c3cf43678ab60d9a3cfcd811b7235646da85691b6d0d9e0cf801b06ce438438b436786ce10b40e384c1189e171c0778f851af20d541bf8d0518ae29ac28380290dc609fc6ac436786ce0b1e0cf8107020a006c13c8717058e3ce21b3c077033e041c7c285850d8609ec03b819f020e44542608101020a00e400a801b06ce02bc2d887e1004621b41e3812903661c445698c1309590d9e13c890f06cd1b0e6bc8f8500ee067c08385851a0a141c0cf81071b72006c2e38d591e8614a42a0879f0daa0f1c3888db515a611d46db419f95d2067c2ad842d0dfe06ec00a801b189e09e48948ccf09823f5c36183528ecf0b2419b419f885a067c870801b04f206ec2b88b43022207e466e419f87b210b400d819f0b2a1b3c0dd8571002a313c13c8f630fda3f5c0c486c3859217e4361442387ea36da0cfc01b037615c413c85a509fe14746d98c990b8e03bc2168db922461d2c3b3842307e616246db83f5033d24b66998c73048a38d21b9d05d12d50d6e1ad8373131116c605780b5122509764e389d104ba16c2494c4c313d1248e3328b4092270e2c33c802303c204ac18f484d804642ac0c340998fde02623ebc01921551e6e6b18de31b1237742b48dd68f2f1b4488a800f0a36191a3bfc92b13b60ca44e6477393ae0ca44e547699536029453d475d94f63a7454d46c38da2445483c464b909a2a9c54d849b134918564f489690bdb12844f145df8bda41622c2c01b189e09e4776883b20d6179a2a5cbab1e2913a62dc8f2e88f736846d28dab1b2636a423d8d0289bf1dfc01181290cd911ae64b8dad1b423dfc88d8d56887734844ea44399eb2323a212c7d5119d0fe66838dd305d2365a044cd5f1aba02246a9401b885a006c2f143f7802a203434843a7922624b449183a712510f4e0248c3c86d31b3c2ef86ad18690c3601b85290472241211bc507005208da13fc23f15bd08de1228ae080370f1400d408987ea108c3ae8aea8037006c6ec8711079e006c68a842d1bce171c0778dd117361d2c3b3842307ea377c04485891f09022613c857b1b19006e1e2801b0a96313c5c1842d04fe02241e98b830082006c048823681131c442c4842d011234342e380ef061a0f6461340898036152c6278b83085a022413fcf851ad5022600d8089170602441e98b83008208de216854b04f2313c11b80c481131c442c4828906d20f642e380ef011236d46db8d1d1b6508de547883a8113317462d876918b1006e1e7827f003608dc1b485c701de33ec6718ce91642159c285802b160e1f0402587490e961d343eb87670f5610942c286c303e20f1436a8ce30732080425f8a310a560fe41fb8ebf09be054c30a864b0f361e5c04487790da610ec235427f846e0f64743401b846e03bc4c7823704fe006a11bc23706d20f6461383c504f23ce42bd85c701de0c366838d091a3a342a11bc369061a0f1479c82790af6171c077802909d2261c11b8dc50872371a274cd5b1aba34746af430d86d20f641e28f3904f215ec2e380ef09d2316462e8c5b006e0c3478144e99882310c622803709d23c0a1b4c42d06d115a62b4808b07ea1dcc23a476987ea1da45cd4d6b84f220ea4c7c27f1aa6338c4c3c04b046e2aa21b4cd0d1b720a246f342718af209c21b3c367131e261c1b4899a9aab00540114d31871613f431285fd16e534761fa8b068b6327544f489e10b62271a67fc5790d6933d66cf8d03051236ba678cefb1fa933be5028e9d13bd339e4f48e9d13a9338e6c18dd094d734146df8c57048a338a509cd051b7e091462b498f86b60dd44c7437f84f2284c530836915090d9e1b9837f06ce29aa627c2790102313c2ae825904a60cd410782bd085a071c5b88fb120e214945de4ce5a14e10b48384ce39a0a36fc62b8db50a0e00a45704b6781022e3a339cd051b860bfc65b42c78ce60b1a13dcb6704f62c8a66fcd0d04f6361a66ec36d06f20dec4cd41bba08206ec143828119f5336e6cf8c97050e340a668c28d1a0a32641458dc095b7149456d43e38ad20f8a667c6cf0b2a1fb264ac5050a023742627c08115d130ae54d839f14f530462868c2a981f17f43e44c0384ea40d4297905a97ef025c13a4b83885a2e0a5c9c8730b411dae3b58b9297e321cc2cf4be18d9e17823ecc51b0fb218425eec86501892cfe0088b3e95b32f241878ad89473403461e49af839a077408544c18d4213024b0c9af147225825ecc89f04512f1656c82d287370e6c0e58bc497ab042408181e0978b2d0c2758862977f189435a4bbb80b208ba5d5c925026a25a2584c0b516112e9e3668860974316e414f8283071a1b443ea86b4973b14dc1174b9988ba2252470c89508c2390a42bc857129522c647488b1065223825cac56d1727197c27e4b81883a29e253bc1f114ed2dfe7878f4896fb07c44564b7b901a15125b5c5fb16bf04a478e46258c4a188c27e4b558cc21fbc2464b4f8aee1ad203dc07b0189)) (q (ReplayFast.packedGroup 6 0x128a29bc769014a1824542453585fe14d4662400f87a20f6488a8c890b2e005438882c7001e14dc2fc8c091efe171c4ea892513920ca4235471187b2130464485970b222e821f1cd03192e36846d18da71afe369404283e28dff367c68182f919691aa607681e08c07341c6e8828b1935180601c8b8d010517660118075830a01d22b4ca9b151a107447a442d992e369c6d08da31b5e0eb46d243279a12342c6748d0d0ad233ea044cdd31a0e0bfc65c403d9d820c9a00dc01b0c4200f4354855b0bb210b48708089021e2dc418f86e318290226368855b085a179c00d8621007a1aa40448ac300fa180427480b1020a040400a89128c03006c31086d1007a1aa42f38b6f09d20c7a2ecc55b1d8d12f6197832d1255108e6da84231b7110ae18d8b650cf100f6216803d1895065e2298b991c7d00f60cb801b071602242c884bd0da200f41488f850162082405b86790b2e1894354831d163614dc2fc810902061eb443382270e05065e00d838b0112164425e86d1007a02c410480b70cf2165c3128197085512f636882090ba6303a215c089007a02e400d830f06421aa42cb82090b22166400784ed0eee01dc0cccecf0875065e2ea8bd5032e1ad201ec03d0e2210ac3e9403d8112165c00d82090b22189401e8199058e17e4216800e833302242cb82090b2218941c585d30bb2176c2fe8b6f0f5a14bc18e403d8112165c00d82090b2218941c5803d0f92180442a403d80360c3c79c8311064202242cb82090b320e2c21686ff001e043c2608603059217e4165807700fa0a4c5a4803d0d3e066425e85890316192c4368a9b0e3a29ea420ca8906fa26523e9c3c7021d1aa600d833516cd09a65b287d2803709a42af826900362d822aec55d0b321aa240bc84110ad09a62ad808911c209a203ac01500ea0d5204cc09903c11dce09581e0890f1dcc49342698ab609a2193c947064e24e2166c333064e24ea134cec7090e09a41668089052210b4260890e859b02247be81070522130400a835106aa04ac03b870284d309a457442c78da2191a134c089053a10b42438089052609a400a84c10dfe0d4c88a80890b2e3de403b807d00460b343d686db058d1dfe1b889ec8c23036c13b44c38b120a4a243cec70da2006c04485910b2e130c05c80b1052200547c28b1b085a181c00a86d121e6179c3f68f7f0b6a16dc5e585f706d612dc24389e913da27443258d4b1669130e368801b085a438487991150982179c08786ff0c8e16dc03b807d1ffa3dfc30884b70916130c3bf819c89873d8426146118112165c30886ff15162dbc25e44c38986249440b89d487ef0fdc1b7836314cd0fde4cb83591315006e00d83f70111243e0e383548037022448780b900360c8430dc9550c362a02186cdf71a2e35a41868dd2872707bc1b88392928b25944a589450c9e0e4a0ceca05125627e44ed819d12dd186e55789a5033a2a6a1c9c6c50725137e55d8a7306be2a1a246c697043f186c257401b866e022400d8599176d006e19b801b176d01d61358af706a5006e044890f0522165c05c8015066e157431e807504a633943888ad3085a15741298ce51f0a006c7d881c709822ef41aa84b71d46087c24681d7195620ea03ac089016e02c403a8107020a04047d886bb09bd07a60f48a56907720ec639471d97b61c7225ec01503f206d425e84ac921f243c574492f893e2a12490c1f1128d243e040833687ef0fdc00a87cb0c763cc2470c5991d8d0fde04485990d9e17847e285b30b6a0fda04bc09704ed21b672188e11c7622521b5cbdb06d520ee71a8d3321aa38b2403d0db093e12844d444bd897a21322f2c371138902262ad85e510da02223e7c55d100e42e4354890f04a11aa685c86cf0d521f3a403c6cf0bce20ec2f147cfa0ca201c58b87cf1019243e10782bd0d9e16542c78acf163521b6367842d1d8e179c41dc5b5002a1f6a044c55b085a022410285e50bc61d9e2b187968a6f083c15e82050da243cc2f184c1222a1e5c29b86470bf22dca044c55b0bca022400d8b690deb26e449089c5137a2cf44e145e5885a1792361c6d1100d179636185e5049613041248b71038e043c10782bd0da2438419a8ada8d871794368855b21c2179c2f185b51e5e20ec6bd45d1826617422f2c6450d86094c2f24247848e25d450f46c3810217922a0c54106bb3f9c1ae45e5803602244dd4585913e08b229ac2391961149600a85b089ef02bc05a8022833f067c51944259cd2367c55f8cb681131b44119842d0ab643842f385b50112043c41d8ece8113156c7638525085a1b442f385b500361094310838b10e6161400a86f50466130487080651e5e3dfc6b280890d2612445328a1d09ee14d43b390388b0b00544064525885a1b442ad85e70b6e3b1c292810f201a2b947674525803610b4870855b0da2179c1198f2f1aca3d0c292892f143a287c50b8b1514311096216855b046610947bf8233066d1096368820521e63e142dc85e5136a3d8c73e8425180514d61ac8a108a4b0dc451d8a37168a0292284c3330fe113de1b7897a886f054c7e0424786e20dbc4be4241886e091c69a824118e9091e1218247185910de70a8d23048a31aa1e4ca291d3a28521b3c48109590b1e83a83c70a7509ee107822b04bb0af429b424d83de14d20cfcb45144502264988a2502a6) (ReplayFast.packedGroup 6 0x85213ec0011b4e000431e807d9bd2343417d8db880030f441ec82c1000201f413e8b6f078e410c85f90ed007909f6160800100fa0f1c1f99043217e3cbc2bb4001800211ac4e64001858203bc03e80011b421cb449d83ab0ea61bb42c4827d192d0b0603e883f0d3e11ac37f832d124d09f66bf827d0581187e01e8572865b0cc419689468aef36846818da31aae25ec5cd45739a0632d41738d9288fb15cc5a7443988722712225c44b1e95119e4fc89fb0842231a216c2791249028e5e5878080fb0f440008337071611f42168b6f08fe01f403b846b08ce18f41c5847d16de11fc1908065014511f62b985771661119e0a1911d101d028e1c5911d101e119c7a58a7b12a22a744cf86c90145119e24884af0ed2112e23e8ebc885b11ac41f842c805b00b401a8031191910e647988fd083a2a52216c3d10c7a1a7c3aa43e185fa345a1d4c4490745064e0fc8f5280030f640c98321000211ac1e883c7007a0ea44e68de5193e37246ea8c9500620eac3a586d92106090c68643a98822103c82181d921d9064e000846b00ca0f441e3842d0c7a064c23580650266119c34f8bcd024a23144fa8bd121f243bc36586c91559064e5398755179a064a000c3d10001044617a8de880030f845458b6f0002044419083a907c7151443b8ba700790ea6190851b0c1a1a0400a87e5007a1c2c876411180020f841d483c716de2a2c03b869f0286006409181f92072044406f843916660f8a21cc1f90c620cdc18f8f0710e21a9a1faca3b1a250ea637f83e1078e2f3423580650c7a064e30988c480030f845b780010642064c34f812321ba00f20c9c00108d60f1c1fa400187c203bc5378337000200ec5b7847f0c622a2c23580770d3e050c091880f063e037c535400187c203bc537863d14e60f8454580ef14de190c31e83c7179a2dbc19b863108d623840008f4b1d7a0d2c224831f14ae0a4a000c2791c3a0ea4044893b075617444098753061e1bb421c8001032619ca1f0c46b107e0f1c23383e10d9a2a4c30f868d0c1a1a04580844b1e2a06540db89190272267a30fc32114e6151443b8647081e218430f81fd1e4e3592549c467152618f437f4a9388ce29cc235875591d2184e75e853f889217421f0c46b078e119c1f083f587ea11d68818c0487eb0c842a28a73081e27321f0c467078e20fc3098da11b4e36b464b8da51b460f8c537893b0e5a0eac043852707ea1d243a586d50eaa1b6423a83e10a7e355c23784211f22111c20789751565184e233883f08d60194321863d066e28d43094a73931e3432309c59d09ca3c7475e88e90c2529be6d08d03192e369449d808717361d4c3768cdb014d29ae56a8f9e94cf2e9c19b4a65a0ce0a4a52bc0551f22294e4308b9c904b005433f48139972323465e872d10251ae6208840f2086072c0ec86b885d7408c4128d1b05d634da29ac2390a6a35a24c7ccbf05fe37a246cc98f11b1240621089009477331417f8df6947322bc4ab842112a928d61c5862110e517462e888249397272c2bd4a3193263fbc4bf4a1f8cca2cc250ec6cd16352866366869294230e2c5df4a019e66262a3c0c7810d691bc6378904290ab099c42a49fd92623e3c4dd49f59b9237a422a8de0927700dc49d498d9b5e369c6d6898d1b3d274e85f89cda1f22f441998c369397410c2c449c591f62a4c20f8aac936b060404b498d8b96263237eca2b0dfa28a24c7ca33084228d24c5d06921921c024c3c6b30d5a18141f4497d9b8632dc2308db292f73ac4027494984e6286a492c57b1435121e4bd89d7156e27e2195c4190e410b3624382cd14a60cac4a44721938e27544f589250e4227224bdc9d313ae0d7c4fe46358c5218d44398c0492eb368465a84571b5100f601e8d4e921b398421748e9953623d42108a9c918b33dc3094851828e23142108850918b23a4052890c839b07340d74813810e40620fec8c513ea231440981fc92df0fa420a402d993600b465c49659946344c1438dbe927700c4647492793d6230c21089e8921f269c4ce841b1349242e28d86871725238623585a2919f1c7c12e48b39eea1b8a447c1bb12ed215e27090b4856741dc02a907501be0aca42ac22509f9212e27990fa907f002c79445398dc6059629c816488d70f5c235461394f62a6c54b861312a11cbe18785fd06191b7e39786df2139204600a8810907b1b4446748058206223a390c1ef0e41091e66e824687370aa41cd47d3a0de20123a7c0150e9d1f260f58ee08cbb107c7c041878cba061a3d4c07f00f2355212ec20f04b906f60c081bc8e4316bc3d44179840205e20c2c185205916b62d6884a850b0a14390479f851622ca353c0150d4d1e6e65a8d0305fe36c23bbc4130dc511ae007801b107e242c00d883f07b21b442f385b7001e16e45e1846b06421c460dd870c89d323945c08a8088d70f441ec85c70e2213a47bf846b0e3b275419789248e230f647d3470d9452235450a8a21083a1fc2007c01b107e32242cc8591001e00e414880bf01061c3402b805507da1b442ad85e709821aec82285371f2e1e7c3cd84a30a772abc540835f14dd14de0d581a510790c362cb80150f5a1b6c29d400f803632242ad84c1001e18f41e886d10bce20fc2db8bcb09d20c842cc85c7061a1c7429b8711100d1c76557860915351c4629b84911f2e))))) (q (q (q (ReplayFast.packedGroup 6 0x12944f64a259a723502503ce3d08a2391a502cd4d1a8e34ea500ce591c82115472949fb9c6638da4fccc4918ee114463d49f794c62a241ac8a7486e70dcc4fc445f88be2a1a4faca87135a0ddc55d45ffa1762be41a8834f0bfe2b424ecd10519ad11c60c18488872311c469541cf87222a6a03bc307039e276420c904300ed27668b187f117450e4654e8a7b072223d24ebc9f90fe2275a4e9caf921763ab24e6d0bb2051268e17089a305f6113c70449c59872354411f8cf8931b0b8417d8e0b1c1e4354634490785c20bec10a8e0890db116c2278d4890d330e41728c2890b73b0c2e84099871a10bc730856f0806026237ac09b069209da348c1a715ad161e0d581a510e90eae1d58586840715e41a4820310d118fe330848e8a8f28543f88a2882f7281c5128a0b02f6289a2a0c9e9225a278a1adc35b1dee264225ec8fb0142269216fc807195e2aba16ec2dd05ee0b7c66642dd99b20b74702426b90b609ac25e44d98cf61a42263cc991b7203d462b44bd90b621b21d3c4a31535075e09184d880b7156c3688015131a302431086470bf2016c0eb879707860c320ebc55b131a016c13c8c090da2188432385f922d607641c581c9046a095c00d85c70bc617842d985b711e20b542ef829d0a8202744ba8c0d120e151c25e84b703ae0e9c78a816318c1016e60486d10c42191c2fc916b03b218fc0e48257002a016c51a851b0db613f40298aec80b71b4431086470bf20e2c11a801b0bc216cc2db88f105aa177c1bd86f519a2131c2a3915f095a12f402d89f6931b156c12b803d1b5a368462a8d5719da2002478c0150b6616d45bd45e593b60dc4502437b86f617944dc46678692199a41ed0c909591cb63688015107a13622a0cda11aae36b4681872d0a521502465c09b140109861308b4c837f06b47d7404f837e013a45fc8bf11e222d23bfd09519fe077a1d5ceab075512563bf89d480b7016c24a898d19dd125624a88cb1da627621bdc37b06da277a4c6c41d11a124165148a21083a235217ec2e505fa332a2f7c3ab0bde24124bdc9d7014a27e24b5c37b06da2a122f6c96b13ae27e42f6839e84c309843d34975817602cc13441fb83f6219405f4925981200f2135c26b09f9244e70882151a45199e2bc86668b0b09742c2454b8ee60b4a29bce690a6e152c6e14901882a03a47cd48e19902369a462cc7f1429225e312831c856f170c07582b690db3f8c27e4841913e13da41fcac71505209e35e8c8a901f2dfc37147778eee3d22400c529164d12f625e89da8d6f3e6c00988008c3f16bc75c460181be2d0a2b9c12b06a9152e17a8d0485ab1dcc16a45379cd2367a29acac513d514961f4840e89eb39ec54244df86b20dc453843a18742210220dc6210835117e1b88aba88371c2c09d426d802a09b4011867903090b3635789d50fe227a20a3d0c9088d01de26f8077028d062e50b839f1465050620d914282771d5433f410594f60dc454f4083827604e448c40778836240202bc2fb05c2382202ac055150a0df44c8405586de13d2029c6870d022842028c5c317f9003e834841280030f641e8800f00ee000402b805100a62bfc5ba8b7905b62c8a029c101020a2382028c057001e00040808105020e015401c805101620f1c58180530c5209a430f877317e9014602b800f0002041402a80391efe020c58180c500a2024c6048449031612bc2a5408380aa015c7bf800f00ee209c00080af1606040408281070072203c01187730c3d015e000800f0202041403b8055066e0e2c31080570a4a225a02bc3370c420e2c00780010202041403b8055007218f400a891310ca0c442e84053803615143cd89d314e501460628b3f17b9003e30083d7001e000401c808300a2015c41f8053028221b435d841508722e42029c055000200e4041805308be45ac30083d707a2301c007883f0a6a2cbc166803d12e90b3616688e91b4d14d600080390106014402b85450d6e105429b84391e960b346d3445f8c020f5c1e88055000200e40418c070c62000401c808300a60cdc18f8449071618f40078537032e29cc339853508cd0ace22e8d1084fb275c23387f113f10156000803900aa020c080810520ee081413e87030d7a1dcc1e883c70566219c30f42b3800200e402a8083020a040483b82050e0602e408380650c7a0cdc19081290d7a006c189813f095e0a8c0cb88c484fb000401c8055010604040828107003641dc03283d1078e117c13e90751e4e410c15984ed16be00f44ba88c484fb117c000803900aa020c0808105020e006c83b8205101e219c0118141011e024443283150c422494366864704fa36344fe8572924b168c6c6834f13fa263222fc001007201540418101020a41dc31e8337061e117c2e8453587ea14d41f0c3e11951238635e8897002a13da159c101020a0e3439c82b28ee7049c3b948958036168a443c90b0b4521b601c81a1034e221a300c6010001204e35e814488bf0814189888a832f21b444a845f032d1e06340825d0cf91da65a483470525167e28d88730d02167a3aac2250df11bfe65c844f19810ace1598aa48d4f0ddc74e400187ae00022bbc47d07dd11ae17c82e71b290b066828fc71b6509f628d85a316ba1a04529400187a2000210fc21f096d090e366864680030f6413e80011b9234346f282431556) (q (ReplayFast.packedGroup 6 0x212c60281e3155a08c40fc80131d460b4c2e841e3a2c2098c0a183b50ba105962cd809904a60a4403b810f135e15c410384291522059419a86cd0faa1ad431e865b03c50596148859b04a626bc2b88207043a2bca054c4ef144a34041728d1680ef026412d8279015201dc0b282c106d615c42028419064210bc1f981fd027a3b3c2f287f113a90dae31e8253066a2ef40038013109605145e485d086cf1fc43db89dc83fb1ab47768eb700220c3c44690c906a612b40c0864b1585059604c807705563b3c12985c303fa098c05482070642059461e8487000e004c31e884b1e3a048475e4165880201de0b280770132096c160c3db06420b04183cb2104a50b063718ecf138e27ac461903713a9059603b80a9013209e4131826502ca0e341ed85710642212c60290691e660b047778b31221612140e78ac310da0084512822885833ccc1c6823316620ed4885848514e223a4114c90710d9059603b841307b602a456a8f491de20ad2074cf4904a501de04c80e9159641a403b8a1f0e01051e22581ce80ef026407483ff015215c4602809b212e2b2c148827904c63ccc03b8879085e0fcc20c832106ce04f4574853b02660c1c3f8849c80ef0264074809b1e66086413183ff085e0fcc0548571180a212c5658419052209e4190836705a204f4574853b02661fc403b892f228903a60548099028e05940748ecf05220c8456281cb012a2d2411484b7095a3d4c53f8fbc8453389421d40e9828e05940548ad5085e2b14074822c833b121c1b5819d133620ea0a3c2530152059419a814683c72d2456e88990ba105961e1890c828f2b542178ac501d208c2054c09901520f6c0a3816503c610242c441e387b60c8411482070556104c21c863d187a001c0908a7282cb094c1558b20828f02640a38acb02c9051e05483db0642051c0f182298dc63b3c4ea89e9124e1fc20f1c099040e02a42cd8571071a104c13184390c7a2bcc2768a70828f0f6c2cd8253215212d459840a9813202a431e842f08320f0c16085a91cc202642bf8b770922078c0a38ecf1389051e2df86b3045208b418780110026051c5f441e38132106421783c3058216fc2d486b31cc20a442bf832104a60cd45de801100262fa40a3876902de078c54441478b36081c0a38ae08583398404c8291082e077404a8b4b169102a656580a902cb41a432c8b3082b3068c7514099852600540ac80bb0132094c0908ecf01660cdc31e86310cf2274c18f4121866e18c443440998526056405c82c115aa11d404c812107b6059457185d082432b544258475085e3dd456c85d08133083c15e80b9017602cc00a8699034e048408f8013094e083c15e83c301322aec43142c185260564160898d07b6059459086e2931b3fe405c842f1eea2cb42ffc30f15b90b0614981590172083c15e80b30d3206b40d38121024a048c16084a787b6059437190a715f21aa2160c321078610bc1f9863d04f204f40e7898d10d9088e171846b1a01056619082230582094c767863d096e050c0ac85ff094a2762160c293044611d416081e9217612cc2ff803f1916129c090834e858309e41498223041e0af423a884b15aa050c1608b19061e2f24009812b024e08c45ea81649633088c23a846182861742160cc07163208b41198db3196e370c23082c09637322c606811f02422f52111cb1b0446094c31e8ecf028632ac4e9c9d31d7a278a111c29304462ccc187863d15ba42ec32d84af14312cce0a18b2d8c7a1742111cf7502ca10bc05880b704463e22590c335214d088e2cd80150e16088c10d863d15d5088e2cd80150e160cdc31e822315d504f66828dbf18ae36d409e843c963709e46828dbf18ae36cc122821496333dd421784391b712c5e22a8dba893b251c24e8a7c962b104420780e91dd905960b283da92873c8486084ed12852c1e85383da95f3094c10782bd07b60eec5564af7842a371244fcd17042a374a354c89f06261aa24cdcab70942127c4cd4aeb8caa2ddc42684ae8bff0e840f485ff032d2ba60db8f4b07420baa570c80b0cf6181256fcbb914d520066df8c571b6620046ac4adb9a1a08546e44ad1885e2b1e21c8a72958b40bc2174ac3954a2a9a55fc23115770cd41164ab383a6072c0d74aad84a60cd44314aab9a1a37941228c5e954f344410a8dcc954b34446f7824518c121a644c81450cf2048c18f450f8a1e2894172886919d608fc68f41e9a2022f6c0f44a9599fa364462890d51b1d2a4e7188c711a5e435471542298dc608a475b8059082d2a2e60588e495132a243f885cf15592a1e54386b4903b039440e4a6193220d8c5304a7194e6430c41940579f8e015c5384907920e085453840579f8e015a544ca83147e187c54049c593d21edc4f547d7990642f23dec4451e3a1f5c580450f987e28944e24187830e0b3a1d2c3a50a1e1ef20d1c1a903460782428c27d10a230c21b3c631078610bc2e18e61166221c41b3489980122262543c25d0b8929fe4258f2094eb1fc44c84a719a5637fc1748e2894c700542cd8a6294df2a042498a7e94d719e418f4a638d261ab458c4a578cb244c2502c33f0a22141c72348cf919e08b2436c86d1409289617082fb18d20914707486d90da2892529c24513f128ee3958a05048a2802513c01317dd17ee2fd8f20940f395c50344a592d2) (ReplayFast.packedGroup 6 0x2134410803f035a0a440d0830321020d3c114805713ee0e42426c61d0da2158419a87ed20e21304072869890430d1c41a859111320fb486b8597002a17541eb8899028608cc13c8af504a617ec410847115fa08a441bc3a72289208657a86b5095a1fa4330821d16911fbe281819d164e1be229dc2a916550b5e3f782d712510b6e6998e0305b6384a120c24112250bd629d82f505e20bb46a647fd877625ba3f9ce4918fa350c86a8e4e8fdf21b42818a0121aa38e47258e4c8ed3163c3b4437f86fe2822361c6c52061064e05c81928737074c1cd44f189e21b0a156c575055908261048a548f6f081c5a343d38d760f4a3ccc1f916110556363815489f713ec42645b183f216c2382c0af0e091e5e3cb85e28ed3081456746658cca22223adc09310410e4e1978392831b0634491472b999e178a380ca6f14f51be65038dee850f0a1c68342af855e139479046f5884a39dc68c46b9972a411234fcdc3162e36ca34ccb0704a5136e1de84da8c7f237446b88db083e28ba143cdb3050e326a2b9c2d30ae60b42311c8e1117222fc669435b86b625ca16bc86d1476294c50341898ae206247eb42b7856e06ec37e8a72856f2ebc0618ff905ad080e10186b4801f003c15b460599be36e2158c2b11ad104ae16982d102563c4a2f2d1270af50ab61568b4285cb0b9468045d989da188c5b9433b867636e22dfc20f057a1a622ddc20f22d90bd669982f51c6d129625290da8ad700042ef453b9a4a384a287c3cf07a20962281c9f90e5507ee6038a5d03f50b7616e8bde80eb0b4c03a82d0893b0f5c82a448f8a1e30fa22cce011c5e0ba4696444b99ae34cc17f8e36884741145c34405879e3b3a1fbc3350ac20f4412983b104ba2d4a1a3c0770a3a04f42ce8571037f4034149413d80ee403409e81bf036e01dc3668693079619645bb829320d2192c1e08de3081e10e209ec077201a01dc28e8a6500ee403414980770a3a00542c987d5067e06fc2bf9089213621c41e782930762001c211800b00120054248832107820cdc1a3813d156612ac208844708722a446f08cbf1bd21164428413d802a0d1c24884af122e04f21a3c5890fe60fa413b8eed080904f600a8279027a0fdc13b8eed080a43241a3892287ef16a42e1826308720fda211c561081b0cd412982ab17790fde5348d7d07ed0d7620986e316290cfe1e58076856332c417f8ce8839f073c6f742afa182060c4a141fd84361d6a0e7cc611a2243546eb413d884604f20dfd0d700ef01dc04d81a3849e00020ccca05067e35042818d3c828f27b44f389e513920d944e8409b837e01dc04d81470ad63014425808104f20004119833506422a9c44f81cf08b60fe20a3c1bf013615ac602884b0d761ab403b808106420f5c00084ad1e1a09240cc8bff03fa10340d1814683fb123c5a081250a7d066635680810b860abc0cc848f024a1272072c03b0d3e420409186048137026c03b8001066a092411986310c7a190c1eb81bf109602042258279064214ec1588a7306ba10e459888730ba2103c20a80e505a21bd485d83ee813701dc000807f049218f41eb81bf0896050c181807f210208cc13c809b052206b48a884ef03fa27da04dc0810136103c21c883285630ac415a8291156514ee25b8f4b039d136e40e841481370a4c26d809b02461ea226dc8cb0525132622b8d0e894f0e24167449d8ad6301456344538fde18fa0d1c1430d3e047c0d142af80fe1ea413282ae833306643f944519b9e08546894417990e1e62193c6f9104906fe366844b0b26166c03b8279010200543ea83d70c7a0004119824900fe01e422986ad082e0a4434981bf028a114456841bf80322e240df8f3f21420c9a20bc2790b36112c03b80810b2600543ea83d70c7a0004119824908a601e403f849d082e10e403e449d84f2166c22580770b2600543ea83d70c7a0004119824908a61b3404085c30872166c00a870b0d761ab403c807f0d260a4c15682650f522bac0be8485035229ca242c4db035d114e37c835d1049105e356841688a320743fe8410882f16fc149841708221ae403a881c86bb0af45c28b9716462e7c1ae889a81030204000444b878e01da1b9c96d06e50fe60448e7707f1106e41b82d085930b2456f4327864e08540444417802a1c0404d85d8881310542dd8b0480ef191403b44058c4a0b2458543ff83c63b3a182c86304a50abe18282ae87532574431436b90a61322173cc2105ce314a160c38b066d025e0da8f11012d07f64368215033b372c6e984511b9906662c48ed082cb3f2c2298fde813300ac01a8c1e80ef0264148807712ba26bc2b8819d03fa059486988830b3a12b404a80e1179e287c5a4416581320a440fe84b7033a05942b88321180a2b540cc822d04563a8c1878ae883fb06740b28099052201dc087841912ba26bc2bf832103fa434c0fc84910d0a1a2c2c28ecf166216a41b389e883fb059404c829100ee043c55c895d08520f0c2c483370286190c31e863103fa0c7c1d48a6283fb18f419b81e3861e17420cec09904c601dc8b081650522043c20c857104f20c841e181fd096e212c602819d03c63b3a0fec099052201dc08783c3085209948b08165157226bc103859b0c7a18c419b8143083604ec02282ab17e62baa0b2c33502ca0264129829100ee25744d7857115aa))) (q (ReplayFast.packedGroup 6 0x420c6bb40bd8c7a0c9c022833501d218c405e81590d9a1584129820f057a21cc0a1805716ee3cfc0a1889907de067c7128ac482b3158402b8253041e0af43668b771432196c52b888505d502f63188045066a158419380e900ae215c423842f04a6083c15e88710316101c5f582310022004c72e80bd05a63cdc0ac82eb9d7a2834175436790b6065a193c0e906e509f613e8a7a850f0294168837f0ba20e3c4a281330e7e297c7d4427d925e2a02114c1f516f903a6022855f01d208a41ed9129060d08a602b804501d216542c786310c7a005436883350abe08cc2ea878304a6083c15e88710d6a2bcc4428a570a4608740c485d1033e06ec3f78a22833f2ebc0ff40e9808a1b4441a855f01d2015c57686310c7a01143688835066a157c1ed85d5064e094c13e819f175e07fc1b3419f84a6083c15e86b509fe158c57685c704660c841bd8231053e0e447908e77033e259414384d312760f920cfc8990c9215fc0cf83930fd208a21c9c719073a28242378a950dbe11620cfc19f146e24cc1c98a1687230e441da81fb048e112a1dac391036d0dee0038013028a0d9e16585d0864f18c42d288731f920af2166ccb708d63412165c4a7136109f681f856f21460fb2113c0c3007e1a4209dc89109110116322863d0002011205ec8471e3901160228057017a0f6c19b8227028609f4190813b124e01f209dc6cd22521b8c09d427d9d9e203c7779038844f089c30989e2808b000405e8057008a09f42bf837b059a0b2a189c45b089e37b2166c4c71a0a370c0ff81231cd509f60228899017a190c31883db00ae3b3c29c8777101e39747629068808b02f402b83db04fa0dec19b8045100109f619b8227808a3b3a09dc5e71d9e16dc16640bd8276015c05e832107ae18c4189822704fa43f47a586cd14323cfc32a865b2262430c4369145134613ba189c2c1083215fc190849110e216a41138367119a276c50189c3125607b41b68d6e844f0f4c19b418b880221c209dc373017b015c19080150baa109c160818b0b1e16543ea867f07862cc43c1832709da0ed419b813b044e0c4c13885d1113203b405e871083170b0402b86310baa1b4420c83370d6a00040c585fb07a60dec34f89e287a73b3c18780a883170cdc000832103163d2c1ff89e2831712443f4834b1d7a121c506818b04163412136d1110bcd011618786e300c21ddc29c880f04da43248508044874f0234076437380ae168a1a8ca17156e28ca1a3d0ad032a06dc447430d800e004c26d42db90e62a1a165c8cd11a222ac53b88c6827b16e47764057802a015c28d813d0b261a0434382cb05af20343ea85c08597015c09e86870d02164c2cc868d04f215fc00a82cb101a18342a7825d1efe094400082d7071630248b58531089207440e481d9039e122c16a83af0c950b5e493872085930964128807905430974118413d80ae04f423a40ab810a105c05542219b6632dc22e8dbc827b156c09e41bd87b2016a09ec2cb0b22015c28d8015037a2ea487881b90bea2e841108f6911320b5c3d4807900fe0f1c09e91728443015c28d8591175217d45d081bd0da220d42fc82cb002a43c47fe825904a2088403c807f08a608c425682a105922ee424b81e905b50b5e368883504ae083c7a482bd0fb20f6a0dec2cb0b22015c28d8ba90da217d42fc80011742176413d803d00b60ec486b900d0796002431181bd16910b2603c82c9036d0b2e31e8056859344ec3f080b302621ea2110cee3098507ee403861a827b19e460082cb0f5a0884186412180aa367a02fcdeb08aa37ca02bc0570a6e166409e405784f2005402b81fb0b2e16442ad86d10002017c80690d707620f2c1e08293000e00243f684c10bce13b45d085b71dda2fa476786650d5e12b43f981b706e5017e02b81fb0b22165c00a86d10ab600043ea853702420d1c16b87ed0982179c1ed8ba10b6e30f4371800700be00041908015066e0b2418f8ecf08921abc0cb84868693436c6de434783f616442cb80150da2156c25b8f0d095a015c00082d70fda13042f3834909da2e842db8c3d035619940088b4885af07ec2c88597002a1b442ad80570a6e0cdc1c581210faa17541e1872f0ba104861a3805703f616442cb80150da2156c00087d50a6e41ec16b84c10bce0f6c5d085b7187a1b8c003812085af22640a183370002164413c85d5084e0f0c2fd83ed0e5e11c416b8836868f14dc02b81fb002a000425b84ad1e1a06b40d48349066e22641a343498da2156c2f383db0b6e0f4a1a3c5970b221f54368855b0baa0f0c50887e90cc21d545a441fb868e14da02bc5370ac20d1c2cb86d100ae0f2c83884c107ed015e02b8537068e16442cb80150ac21b4430e8835066a0d241488ad3160614fc7d887ed20e213042da869900f201fc27d8b5503f617445ac819713ee0e9c22541fb802a1ae40fd835089f712b425b80b309f514fe5818347052209e42ea83c307ae094c1c885d1113a27340cb83a7020a20ea1a4c0570a6e0d1c2cb80150ac21b4430e8835066a0a4c2c4834900f201fc12483d7078e0c3426084ed0a7e06dc5aa80550c96112a29fc4ad096e14fc6094349906a0a4c129820f1e920af41ed85d50d6a17441a4888487231fa444285d080af14dc1a385910b2e00542b086d10c3a20d419a823304f2435c0a1889907da) (q (ReplayFast.packedGroup 6 0x25614c81d3012a2acc7388bd281c71834307874f01c6005438586cd1dbe0754884831509fa08740ed43158cae15f2112c09b03aa005436686210c8e183c30683150cb6195c341867b08de08942358899218610ac05d83f688df18844ba8e6f22d511ae7d981b6862b075436686210c8e1834307809b0716005434a86b50db61c2c1f4846b15223fe418a90dd21a2004c14c80b90b0d0c5618a829b017602cc215446b8c420e2c4ba916b03a207240ec848504aa09c2225c3a122ad101e36687811439026e02b808100ae02e404d868d0895026e00a81d50b36164c2cc8369013628721b4c36921ae0da402b80b9156642245f3436986d20a7428f840688bb1c2c5f441938db61c2c217819317d111662fc903886d30a7434b8ed916b6075405c81ad080e138c76d83cb06d20f042078ac688ab2d6c5f040fb802a1b342a8855909b1018607d914d00c1114e5458a80889f1834401444b9c4a2f9a0eac1d50172015c225440988123b8a225c639049d105e6e48de7197e376c01a890284db1a8c424424f802a09b20eac1d50a2a0a720dac0810369075614e8057010226bc00a829d0b261f542ad81f9010245840ea84ed049e0f5477c41d58b26005441141cd83aa0732203c0bb07610fe63548bd887ef06dc14d889904ed0fc630687f487df1f2c7e2431394f60d64536419da0fa3cb432a868e80bf0674189805e87cb09d413784eb0aea0e3433f43d38d661aec5bb890b149d0ed66ca8db71b6636ec2398dbc875300bc0148c1a874308cc2b5439d86de0db44bb439389ca13845138bc887233b0c831902886cf015c14e431f90be0c7a0bbc17708f10d562ed8f5e867f21840af433d835a209a196c333072d0c162b7872285a73e94165c001021d05160008112803f003400f8144850f006c87c833317a109c6196871c84db1f7458642498492213c540424983ee248210fca81065e255203dc07b0001080e0408fa083d3092400041e3805e08320ccc01b008905ee6478c1b048a328a0acc535137503fe7a585ec818f38846e840ad81ba2062028c0ad021e01440ac80ad066a006c0a181f9017206b40d080c70b46215c0cc88630ab2094a056c05102b2006c0bd801503d2078c0fc8cf3066a03fc42b80ac83d3040c0848b1b03421af4420825282f715643178641079a21cc03b85a082b319140f1815903f2031c0bd83350d3105ee02881e3008605640fc8335151e0c1427083b082b30cd420c81e303f207a41018cf302b22c3434b84ab0cb609c42488a1b079205ec506415980a20cd40f181e9040607e46798419043e2264256883904de286c0ac421f83c6080c0dac1f912ba06d210dc06f1e322f5a101c1e303f2014408186bd03fd07a677e81e3828601420acca090791028e2bc827280a31914051810f00a202d40fc80a3151e056418284e1040505660f1825280a3028c0ac833503d201445d981c7008203140488f13059e17420f4c25302b2006c36681e900ee0a54586833d0cae087432d82c483d3123414881be82b305642e880a320962ecc19a864305a60b3c165865f038e10341aa415984a6174418780a31f86190c0ac81e904070ec434c41e989c213945e2415984a6006c06f821d02b20a5403b884b10210566129821b061e103413188848253147403b40a38ba22fec2e881290146006c1298159108e215c5e24159814604a412985d10036168c42386cd02560aac31882028253028c07fc01b067d02b61d482528147190c318833506ce04240818253015a02d40578205003610a41e5852102b2086c10e80230fc2028c19e812901fe114c256415982b21742056c335015a0d9c1298bb32096190c318801b08520a1c6c6815f04da2f52056c367064218c432183c3052a02e413c81090206094c00d842907962a4410f869703f620ec0f483a11d8a02b40cb4367853a334419a895d12120a1e20c83210c860f2c10f8367050d0c7e16a831e86ff17f433386b486f711f488e4351956a150a182c1c706090d3681c883c867b005429084d8864f27544e389e119e227a2175ce1b1c4e0b6470342e1996e36ec22b8db2856f132468340d3937226f44e189bf136e27040fb80d284db2a4413642b19b7636f46d983f11b6d0a1e1a88a1706de25e2136c4bb069a1dfa127c5c5104908a6784875c83db19645804199802a19ec50c41598ee6152c3e182ca81d31aac350859e81cb14445f640bd982234542808d1281131c0c55c407f867a08a2030c33d00c207b4477407989be13d2030c33d0452252a022c079008a0cd405e806100fe015c1e3863d01ca211c04484390dfa410c42380e90ba20b4c15b80190e5103a6181819f0561039602b80790b45022668688331cee263a03cc045066a02f40308249049e08cc00a85c70982445431e819900f219a439585eb01ca174404481591d861e943d18ebd0ea21ec430585131a2d01e605e804500c2093c03c826d0c7a015c368883520e2130419a8249046601f42bf83210ac615a427483f9067a0a1c3de80e910d90a1e24884ad10720a1a158c189037509b6368826c82b30ac455e83f4817b0f5c030c04500ae02f419380518ac20f6c19a8253060e42a40ac806100a22d2a125c2e1196508663de87d683170864810415984960f6c5bf869881d32e6c3a586d901d2281c2278787210635d2074ca010f0e) (ReplayFast.packedGroup 6 0x9940a2406f8206363420382371bce00a406d80df0202037413c840101de01bc15586e0846f040408182891b720a2401482790c0213ac06f80db0396074c07785cb04fe08dc8928db51ab205145718258880f37d41448dbe880308cc8528ece85571b5401482791b1a037c2bd80ef048a01bc37387530f4e10041558ddf16a20f046ec42ab848a0aaa200cb9b1ba20aae2e584d284df09bc3bf82ab0b790fde2dc8400871b08f4346863486f73e0c25c4367815a0d9a1aac36311c50d46282903c869b012c01585050a520d42196c51b0db61f92195c81d08210c7e65280f51bcd0c46285858a860f08fc88c42db8d9e1a4a10dc04d04350b666cf85371a0a228c17990e3196d0a9e2d782a6859f31546d08da31b5a1c5437242cb9ede006c48242b5817e37ec06141d183a207240ec877306223c4c1674145828a2ce2103c20708b90a4e0f7832c82ef126c0bb41dd83ba0dea113c23d044d0a4611e880484e7109c2e6426b80b214ea03bc01b00ed09965568258845f08143cc415583ea05520d8c40d04b106be28085ee831b1adc78b401f803e21a20c4c30704b105ae00a826a825b0cc40b540ff840e2152029c51b00a502b600d80ac81c7006c05c80ad853a01dc14940978bc615542a684fc80f7014419b4077810201ec03b80e3071a0fdc028849c80ef01dc1da8077015a03fc04b83f7215a25740968f1f06b613ba096c3930253050c21240ff81c6443c359807700f6025c1fb83cb08320f5476782430642050c30985ec815b01ec20c807701c6037c1c6809707ee15c4148910d012204243af810706aa211c056885717660b4439c81290bca443c76786b304860c840c684af01fd04a6148838d020e15c41aa82d1055608bc886865b174d01ee071838d012e0fdc2b8812905a6024403d812d00a23d7c12c412d81c604a485682d300ee038c04b8129221a02443af807b0a2a412c096910f204230f2096c4e10cb60aac5d3822e82530a440408ed680ef168c2b889cf00ee0fdc29b40e3825a168c04b812d096e04b42b8801d025a1c5c0c48001157204a413c8097074206bc8b580e30dc6129441d41af8e2e04a40c482cb074215fc19540e381c6277c1b78970831304a424e871705a504a6096857102521672096c3b51fae196c09683f7143104b638b812d010226ba096c12d0b3615c410387d5025a1a2c34287170ae2020455c810f079610a41ea807705b6096461281b0825b025c7eb857b031211248aa40978ae2025c04d812d0e2e26d41398899121104b604b809b212604b41328685108e2e9c06f81f9040e1acc155831f02ba16c423b412d812e0fdc09681ae84cb037c04b809b03f20fdc2b8904d16ee443438282b4835f06bc0fc910d0e0a2ddc88741af83f20204679412d812e026c84983f70ae23d7c16c80970136211c06f9093025a443405a87eb16ae256c78f412d800222ea04bc0970b46037c1c681f9040e0a445f38265000219ac35e812c812f07e42b88717136a020404b81af1096168c5f3911d095a18441a68fbd02463c721fbc51b215a15c41da8c0487c3158428a83b50c8a156c7af8b5d0ada2e9c1f0803d16f10f867af856d0a2a2d742c643b58b320ed403b900d00ae02047b243b5876a158402b808104b20ed61da8057013602041388143013616642cd8593196a00545d5840719d90ed604d85990b2600542a782710cfa050c3cd43ab8a3a2e921c5c77b22cd0e261c486c90d8a2ac21c4ca830d822a1215ec5070b963a643cf41879d86106c7de818680bb083c15e8c0700b201743f5431b83b20c6c5dd437d835a1a5a160c6ab0d661f9211ecaff047a2c8c59d8b9e847b18e41be82c1047a0e2c6a78b7886fb18f42dd82bc86e34034022414581be05120efc1df17ee06ba1b2ca9f153229b452c8365152d0c560208acc810f3abc043908e85fb103c156841085b30204168c05104b10a1e2b7884484ef0a1c61b42619f561f12112c6cd091907fe530836f06b226220e6c8430b0e030a0dcc56d165106c62cd8015112e1664000857f00ae0cac087419d8a0e091413041998dd63aca0c9c01b00ad05fe0cc8076823f142c1d540e386fa0dc44b340958ce622941f0406183aa0e84030836904f2455a03fc0870ee21ebc7f2407585fa2f8c66a406181360754366887b044a1834307806109d6195c03a90390d9a026c34a8491007a205c2ae893d03aa025420c90eb065e01fc63f40959cca43ac197807f86b22502030c09b044a00f4071860d0d9a3b7c2ae893d102e0254356865b0d060b441fb80b91db60b1403086ef158a3a4c87588f3065e0cec4a04061844a00f42ae809b01c6025432d868307ee02e440b807f06d21b3476f8edb0176027430682d10d62183c00a84fd127a1b1c334818f163a06740ff81a70342047c1da888b10ea03241dd8525083213443c785a700c223e4458849305b2366a04ac2250d9a026c34a8491002a183c30684fd04ba075401e855d127a205c12b8065012a027405c81b121d60cbc4574095844a1b3400a860f0c1a13f412e81d5007a095c04d869501c6157449e881706d209e43348299088202540c9817f113224240e683d70a621044479841683270894366809b0d2a0a6422080150c1e183401e81b901c615741b482790cd209dc1c4903903021ad4738890907d2064c0edc439082d)))) (q (q (ReplayFast.packedGroup 6 0x2ba05ac09b06fa0a72057cab3053211045628e9303b502b60b286ff1f9501be43b8a18809702b4025806f020602bc05c81f9003608f41d780dd201a211c16a85d10a220c1434383d30c4218ac59b84c30169037603780b9015a07e41d7804b020602bc20c86cd1fee09bc6c6808a816b10a41f5849d007a11ea056c04b00de041c0d680b5002a02bc081852b0cf207e405c83cb034a02b406e86830c1e1834080863b066e141c129870b02dd040624e8639007a112a06ec07b04da093c12140ad803601dc346884702561742037c04b22b606d40408883015a037c070806f19a21064045c9311452285419787f080df006c03b88470d161a143468c850846430c2638d190c4211ba025c2d30a96012c045900d00de0db40808c5f0172397c28c8d0d1bca0b4412289ba8117012c05a87608097105c7fc854b01ba02d41b680b9040600543ab80af0a9e0cec0258ddb07d642ac255806f1ce6288a025c36d0172152c05a80150eae074c20b8ff901ba04042a7833b1b0e080462f8dc901be0764045804b025e366465f82e31b71012e65f802b0732045c6f0813108ae343428982f30e92369c36985ff0096358219dd0e306761814505454f815e02d42a78cbf035a0824092833b00be29b22a7cde905fe343220bc54b01be02d41b680b9040600543ab866900ee1804843858900de138c81c81231cbe105a2a5c1f90102044a101c1f904050db60fc820303f20b4c05c801b0a9602041658a8f022601bc64280b900360b2c87c808106da0cbc6cf8d05041630dc02880e90a0d152e1018bd087e3142c368860f002a0fc2285c0150a16152c306854d8d020cb22a5c1930a16146c368862909d61692285c54d0036064c2a588430bb61b44022864710ee18841eb849d0a16016a2a6c3cb0a9740342a5801b1f4e01142a2427b861e09ea2a5c5d304fe00542a48515032606e229fc03f024a3ebc2df80c086e710a421383728a7b1a341b94485835a1212266c2d300ad104e0188f02822b045474e883e87cf00040fc855486ab14b413f430d8912100c09d42ad83e64002117c355116906f61e283cf055a06f209fc53d080d003e524830d0a7e003c2148f750b86104c37890690cb22e9a007c01b19ee003c29f800114f6037c5f3895107ce04fc1178a7a87cf050c4d6813506de32da1a4c95f026a26b2186c00f01be14fc0008be7061a436c4a8813f14f60ccc052430d93ea0d2209fc53f13c5003e29f89e31536003c53d82831446153c2a686c907ce1d0c3c8830d099a04fc3e48a4c827f10a482183bd027d133653d854f061a288c00783e70e861e442a58747153d0c360078a7b14460c342a58576861b003c2a78081144629ec14180e108520c344f78982861b10a41f3854d0d9215ac186813e87cf1b24149839512c504fe82183b30826037c040873f0e861de43c884cd21b6128c54b81f91fa213dc1f3846d016a04fc33c8a588aef15dc1ba8e9c8aef14244b1456b8a9a006c2d485c30a9615ac564882e8ad7006c1ba896306662b242e7455d84164592007ca9b001e29ec2acc99f12a2047454b400f801e29ec54d822f8a122542007c1f90d9a0a0c29f80810036106408780af149233dc06f85c320860c341dd84c3045e1c240074555821e006c2d1855180de044a2a7c01b153915360fb81ef12bd152e00d8cf68a8718f403d453f81021584168863d04b10d2625b83488a77020c4cf423d8a6a00ec01f810a833b368c6d78da718aa36b468185cb033901ee11e807a83a308f40e8432d847a0cb2160c23d058114e611e8b0e8a6b08f440942d1847a0b4219ec23d0679073611e81cc87f308f41fc4051847a01421bfc23d06fd099611e82648a6308f439641d7847a075a295c23d0fd5149611e858485ab08f416a4523847a15da074c23d01d111f611e847c8a2308f4443422f847a08ba285c23d1739141e11e86368a0b08f43b44049847a012227fc23d0a6113ee11e87e489eb08f444244ef847a17a2275c23d10e5137e11e886489b708f42f944c5847a131209fc23d027d08d611e823489b308f442e44c9847a2162263c23d0d69078611e81e0898708f45b544bb847a2d7a225ccf5089512e631c8258894f32a465d8cc521aa3082252c23d121509de00d827682c731940b18cc681db08f458e80ed1025126e68982891be9124e355876a890f251c03589d4890b08f458d41e583e207944d241fd801200640fe44798106103223bc0571f45087611e88a10b2e005430e85b90da21ad41318b95043a3ad2239c23d166111be11e808100f50c8e191893888d70cbc875445d80ae0a520fec1fd0fa5047e2b2811e8107063c09a808312a110ae20c82d288371b3c7fa440d828632da08ec1530d960472203c23300023b3a200c5e308710e6e11e8ad6869f08cc00042fd847a145431986270aa221cc4068bf0857b410c2bd82fc855b16dc821890085570af47f38784847308e4295803706a109862cc845481b714b42a240a384c60d3c0e9826080df363403780df04f20ab406d80a304ff08f42c6406f84f2363430084eb01be0374080810301b6072c0e9840100de343468a8d130b96449413f81451c2e0e6a13fc10100362b9a037c237020201bc632828918ad08de28685071be901be11e82791b1a1804275810101be040c0e581d3080e08dc037804b1ace) (q (ReplayFast.packedGroup 6 0x8f4121c5411bc508f63578c330f72128c55742238cde11c43568408843b338470f82f71ca1080e181883284031abc89b892683c7014412a4199851606620efc5a1085e15bc730415b97ca02260ad808883b7012c2d141d78a2a09620eac041018602fc02b8dfa83a7091415541d18c1233220e6c2fb05c900c6018802b006e30620ccc0f50a1a078c5f68713000606620e2c04b039a071427984e50b4a006c02b81cc838b156c00a83210f2e2c7c0e241cd8642156c59281c58ab607142f18021053a33444fe41c58036015c19086d10ab6012c01e8621146a1f9c16341b582a62c4200bc01b00ae156c00b41b1803623920cbc01b08ed02ae4c889190156269c4cf89a102a60cbc09c84a8815702ac4ce8663015626744c8801b134a206c2ad827300ae25dc0b789a906ea201c329416f8fb6163c2ca84ed0a9a2872055c197064205bc00d88b7134a10744c886cb03ea134474e83010f121e3c3ca81ff1dce1d8c2d387450672400c01280ab13021f3c10e89a9072a25da055cfeb1fde0a040554197803622dc4d2841d14e905be00d88b701a2269420e89910d9625a4418891882cb015c2b1415f80ee3e220a4c35d0902120c29240598916052487886608043006c285805911420594213816f07960f5c2af8baf018641b47e28021175a2d8c5c7819f06420cd431e815f039a3e5c7a5904506c906360d8829482df059402c850b20da157c14a83d7036105961eb80590abe006c4218c070026094c12c85bf0c7a0252098ceeb11210166285855b0da210642f0805911e20e8424a8ce680b3006c28586d10ab6178431e801709e201646038abf080e30345ad84b70ca1016628586d10ab617842db8bad1f8a41940b780170036005405980bb00b23e5c6098183035611241fc816480b305bc000863d0a16156c02580bb01660c8436885e10b6e2eb483284f1002e0f0c20c801b002a0f2c25683370cf206340098b1d088e065c0da8059026106d67e285e1002a018c13d85210cd9063602584ad017602cc55f840714d6007c4f188a7032d05be0b7801b0c7a067c04a416f8796006c1eb884300b604f4368850b0bc2006c1eb8baf0da200542a48553079a175c13f862d00b6139c0c6853102de0c6c7bb418d802a1aac249877e82df08ac0c68d3080b301641d3416594d60cda098cecf13ad04be04988cb058504ae0148c228233183c306870b174d041e8af819c81f7097411640dd842a345204dc0150db5002e3b0800b165d014e14f82830e15012e04d80530c7a0004083804b002a1b34307860d0c721fd42ef80dd0cb63fe427d825b0f9a1c2c493832681bb014c000809b0c7a18e42ef860d020e1b3402580150c1e1fd476f80fb05b2283c08c8683124e13ec3e6842f01ba313208ccd1105da36aa083c09b0d0203ec00a82c10c1a0cb4252410196ba13ea054cca9198e0a2465b40538202014c04d802101f6005405486810d0e142c17e82c90c421292054c05301520082080c10100a7026c010868d1c4a014c08386b31d2a026c010868d036e041c35986810d0e18ac2648b1d04a2218415041078136183404d80210d021a1c26384eb0a36005427e852d0a6618f41284053813600843468e6f036e146c02580150ae2041c2fc8e7102461edc0298625219a14cc022831c820f00842b880fb2072226413a41018202026c010868d01f6041c3778f770a361bbc5ae8e94820f03ec025819e8203026c010851b0d021a1c00a87170ae20b5a07bc4bf0e0d02be25f8382811712fc0e24039897e1b72010c08b083602bc0108039011603ec04d804b0d9a3fcc07b86ef020e0cd427a8100820f005432b844f0c1e08cc128825920fe12d424e8415025503de04d808b09f502be0108039015e363404881b6815f3634057808b01f6026c13a865709f502be01c86cd1fe5008601c8899004202bc07d809b002a1b34307862b1fe60f946c640af81f60462010c02101f6012c0cf8cd08043143c01c80fb01361b347f98233009618e476f825920fa0f5c56d8aa711b2283c0104039809603ec045809b0d0613245f0803919a202ba01cc08b01361a2434180fb009606ac4218baf099203dc01c833f073503de28382588117293c083809b01ee145c07d812f035606b40988d8d011504c607d809b002a2d8c2ba81df08b21c2a097ccd101170b2c0454119809602ba07bc0f7020f00543e6809a81ef041c12c83d100960464083825101f608cc04d83f115221274095843901ed04ae31f8ada820f041c08cc04b022e03ec668808a822f10642004107864203ec04d804b149e1244255811921322ebc722810716c607340e88100820f16e41fb84391b92378465f8457185504061668223049632a207dc0610c7a026a06ec2ed1a19026e04d853681a71b3c7dd40a980960dc204dc09501520df414e80a906fa026c02580fb161a115444c865b0cae09d450d80ae8137026c04a90d7013614dc0258044816b069c29a40a98096435c022409b81362d6c04a86cd161a196c0eb409ba0721a5c255809b012a0df466880010096005458683ef0dfa093c05480d2815f1bf4045409b809619a413c836903aa098404d869716b62c3432d8657016a03747d980ae81bb018419b809b016a075434b8b5b04c2012c00a80dd016602ec0d281ab0cf207840758ad081bb0da413c804b0cd2) (ReplayFast.packedGroup 6 0x16b44a780e1093235f42d7810c81e7032c124894712aa02fc4ac80a512ae22bc51c80cd0ede35f42d6837506be16bc4a789311282406c49b40cd817e256404c8954819702fc4ac80a512ae160c498857f006a0a6a05dcfad01f2070406680cb01e60d141a1825f057e405201ac947014a255c05f89590d82027405d8583126202e44578a39006a055c3c5810c82af027405d80bf12b202944ab8583126202e401a88af12aa19d41ef810c806b22bc4aa80bf12b202944ab894f006a400c33a8e848177251c4aa80bf12b202944ab80bb129e02642d640bb813a09244a38955017e256405289571eea24dc0ab88af017224c41ba87250d86250439e87bb0c9a42ec4a940b5817602d20a2c551021d04367ba8936810702ac0a1808281f711e405540d3803e0112052c0a512aa251c4a880bf12b2127c3298377038a02aa05fc95112aa251c02580ab06de3cea052c94712aa1b2c2ad801b115e3dac3a187910fe22e2c20c894f0b6e445c4aa8947014a256404cc49f12a101661e5807c8087007c1e5807d0bc6008c1e882590289008e1e5802280130f2c004400d807a1504626400b85be436a004c07d079e004c1e083d101323e5402180bf0e6e2f347e886b30d4a151428f87610016002400685230f9a12dc02c40bf803643e467b8139196a0cbc5e840438026043400d80431ed2050c7b68303163a04a47e884e121ba037c11881e3184a30da04cc09900863da41818d18813301f405f88e9147204e404c8cb4817f0f3c00f85e2813301f451c83310a1e249a041c0831969007e1e5801e80e3065404c401f80fa007c07780bf00e2005428e805710ae2d740dc847280e3147427c85b50b6e16e41e883b1000e2afc03884050d5d02fe00f80ef002a147404780bf0da218e43f6816f02c902fe7b4801f01de147472f80570a7a0d1a00fc0bf0a3a007c2d190ad0096008c46a80c30375007e02b8081003e133205fc0fb032e171c05f80fb0a3a064c069819d1cbe06ea0c9c01b0b8e02fc47f88fb034a06c207dc01b01f623fc0c983ab079e171c05f801b118601f4203835d09d223ec0d2c1f7072a1d0c3c88b1311e903ee00d88c30d9e14741e784c1080e44a407d80070761067628e872900120ec20c6c2151b9d060e1eb807c82fb0bcc1768cb682b7006c0ed4159a1d611ac19141499a2e37e46e98ca7112601b20a2c5df124d04be01f8366806300c43ac8c2f004a3242094c14303f214d2088c0810871041e0ad916a81cf188413440c1809602aa05fca2b0036235205ec49b1b7d01f603e863d1b4e34341768db8813306dc0554097a2d600f2047d0d708490236025868d025101ee0a1844d196901e617882ef1991018e381810c806b251c4ab88af1fb6253a019c0370131009e01a8033004d017609190cc8083015c1438d27081d008e00983d1021d004e1e8801f0046004c020876103aa06b4212402380820f3c1e580231e9e178a011c013079e096400f8023062a09e485b804b07820f2c00983cf0bbe249c2a087f2804701741e083cb003e004c1e785df040201043b082030045017600990b28047403434b85410439007e1e5900d002601043b083cf07820b4400f804b004609e41f1819c8047177c168801b0082031436b8091179a041c61b81111a19007e00983cf0bbe01043b082d1201a006c07783c1003e056405e8d151bea376463280290435007e00983cf0bbe01043b082d10796006c1e0801f186e151485f401f817209e400983cf0bbe01043b082d107960f042a084b70fe5004e02087610046004c25b81ad0129004e0098041201a007c3b080510cb22d6c533402380821d84011805d00821d84009805106420f3c21d81fb1549017600f80410ec2004c02883cf0172060c1e58b7107ce14e41658aab0485008e8068696803f40341e580410ec2004c1e783c10046012c0a1807b095e192c00f40239cbe0f0400982a300821d84028801b00ba30dc01180b902b2379a011c3c100260a8c020876100a2006c72f83cf09c2008c02e8c370966050c21a405d89c201043b0801300a20f3c2038145072607e423040239252125c20381f90289007e1518051003610d41ff8c368027010402e80c100ae02fc1e7801f00461d841e08e5f0796138427184e500f20a5400a8097009618c4321833500c617440098391031a0dfa03cc2530342069c29a82950552099202ec3cf003e01043b0809101ce072422e82270129008e00f8041079e0f041e58e5f201a3aa4270805d0032023c049808d1e3a0e8c011852a80bb094c02e8abf017e012c25680c104f219dc821811700f22a4a073c4df0047311c59f401f9cbe139427184e1201a0754025812f079601043b083cf078218c432180e7035a06840d382271e42078414a802300260cdc00f82a90459008e00a86f700462074831823c81cf40342f18e5f09ca138c0ea804101ce05240d2817d00c5052602581b3095a29cc2f18117124e410c0a4840681cf40342f18e5f09ca138c0ea8041039606ac031801314e6045c493841520863bb42034063802a3c741118edb06562b1a011c01509be0e6c011829500c6039c162412f83aa07640e483cb002a01043b083cf0782397c80684e109ca178c56084bb04960cf41278093025e19e44ad424f83b21044563424b8096076489d8303025e11c4208823d880e))) (q (q (ReplayFast.packedGroup 6 0x34e30f8141148103361e482790229032607f910e817f19743b28f048177033c40a40b782720742058c1391761029e09784ee8007000c0534027804e32b2057c2050a5e155c33d80231619023e75e800e811700543e584c880df050c4b08cb480af003414c40458a520d4200bc35b0cb6091a007c06b0046015c524800f1cfe0c4a007c06f064229ec00781f3071e1cec39a87430de6015c524806b004609e4022887d1102370419a8a590ac2005c6df8a9d01f6140436485c90b96012c73f8a9f14da193c2c082bb015e0d0430c80ba80ef012c07d4057801e29ec037832100d6008c022805700ee06042b0808b22a20d4c12d8fc5206e2a72045c0570096041403580231b8201142b08dbf0a0201bc19a8a5914f6003c0f98321153e41cc3a1873f0e62033c1c08233057200d47618151203e0c241858dbb0116084c30b811b087d01de53d800f03e601bc190805700962a7c839873f0e6229b40378321008a0cd452c8bc1152d003e0358279008a23d40078081053e01dc02585610a76050c0c484a680ef01ac0118efd001612dc29d8cc280df00d453d81ef15361b2c03b806f1dce1cec197839680ef2a6c0358045001e0cbc3f88419032e23a2037c06f041e29ec54d806b0046011411980771ed61fc43a184190f22065c54e88e920120a9c04080d5021e36bc62a80131552368203bc32f14f501be8b6804480d701140378a9d008e01ac416856880df01ac02385c711d101ae040801b008e10640228cf700ae01440408fd103f203840228a7b0ac200d400d8a9d10fe00241ed83b3077a2a5c27b886714b20ca41c5846c80af29ec2ac8a9a80a318f4028404794f6288c114804b153e0dd43ae4045806a000402389e3153629ec19986cb18aa3dac3a087b3008a015c082806b0036003c0038a9d0b5e319409d80b917ce10ac0648edd02e2083c09f406b953600d428480d311d209cc2b44057896e002c630404580960112023ca7b13c600d403588f51536006c54e800f00ca03343a087b300ae04fc2218419008e33da02bc9e3006a01ac47a801b153a033439d8ee7001e2a6c032820f1ee62a34214804796e2071c29c8a97023a02aa022c53b02863082011c00700ad007e55188f708422a8200ecf2318c5003600f8045000f006c003800d000e006c0ad8047071a0f0c2148023003a020403b80ef08ea1a1c0258681002a01bc405825d04ae08640f6864b011e041c2b9408f817e0bac6b68e2301e631b2037c0070036183423a40478046001c00e808100360f6c023801508ea1a1c340859309fe2032023c0070036003628d80e90201001e0ad808f0036059c0ad884b0dea006c0b38ad5003a02040ad8259000e305c0af859d0ada425c3108b73089230740b2854105e9001e0ad80070832007404082590036059c42590df15aa011c037822b184a0032037c15b01b6057a023c15b00de02dc00e808104b202c400d816715aa09e4077854510ee18840af8b73045a112402380112156307407383a113c5039e37c8503047621b205bc08102b6001c1e1806f0036059c86f8106800f0074040815b0162006c0b38ad507b602dc1df8f49000e004407340b782b6051a058c01b02ce212c86f815b016e02c40b58147212d05ae0ad80db103d02de1b9801d0102006c5e690d907b502c60ad806f02ce020400e8259077a056c1b9816b010213345b880b701620c5c104842482d70dcc00e808100ee006c1ae90d911660f6a0b3c3b500df00740ad801b0b460234037416582b600741d0415b82ca01dc31e815b02ce05ac50c842306b603ea0b5c15b0036211c42b801502ce0594040863d00a20c8400e86850cb6196433d851d06b6111432589fb125a25ea0b3c04b02cb22540adc077037e05fa00ec3e1112a005400e84f30ada0d5200ec3b5003600720a3c4e50de901d603a82dc82772b2451141338f8e405c152412b8842059c0e18814825305dc34d81b4821b1a0c25840ed9e3a11240c240e380260f6a059c9f320d10126024864502ad0126071803f060600540d681a10c8618f4318837d009202cc3ab81dd024a0432059c049007e04a2024c049066a038c31e837d007e0c0c0d68133064200d41c48a5b06f609f48a240498342069c26c863d0c8a038c0cf80130a4202cc1be86310c8600fc18181ad0642056c02490810a6a04ac5fe813b077e03b4239879d0e3d04ae00a83bb0816261c075816b0256051a0adc19f0c8a06840d384d900260f6c21780b304f2038c31e837d007e06b48408535061a100c0e782b100be128c22f4147802a233c535848f028d038e071837082af142c01085e282570abc238410d891211a48a24037805600dc61340f9839a39b2079c23f069901e6015830680eb01e403a40a589c20292071c0b902b5035e01b812a819b1b2414940cb864a00d205fc3211249029627687fc8133076411a4035817e25644aa8947006a02ac827916e806b255405280350196035a01ac0bf12b2251c04c8375126200d41af894104c624dc066824912aa02944ab87fb0ffe42bc0aa80e3115d032e05f8959128e02641ba8931014a28e40fc80e10172126204cc0cd006a096c4a38955017e256405289571f0e1dbc63f873d115e035c39381f901c2126404e80b91262160c147403592aa02fc4ac809901e607e406580350492251c4aa80a512ae) (ReplayFast.packedGroup 6 0x4e4306860f0226026c02980e10b521244303866900aa0dbc1bc836317a20184265878d0f121bec3bc87750efa04b42328463086201145238a3d148202fc1ee8fbd148a04a45214045819e0e1c265878f0b4e1e2477387c7054a453407e825b013a027c0c88045007235140b08a2b00ae01ba030c6690c0e012c0078491022616a4307860d01c2014c04d8025002e01541b78a8080ab079409c890f00aa265c4c28a4b13660d6419786c921de40dc2e782ad00d20a1202ac13909961e343c4878f0eea1d8c2d3846500aa264c4cc897f01a628c48018fe900fd005e012860d0c1e044c04d805301c216a4248800f0096181c00b8083121e01c402ac32f073d005e0f2813906de01545e881170156029426580d90f1a1e243ba876308c60fec21883dd1f7a018400b402580960094040836f00c50096306860f0226026c02980e10b52124402590f90116247448f8915123607d426586c701760f7c86580cf07fa3f640128f1b0a023ae2045c36f0c1a183c089809b129a079c1b1837906de183430781130136038487c80530922252c03189350fee1fe449f86c70115044e34184fa811705541dc40158c1a183c04d808b002903b679080ec802b022400a411181120a72084c0891d9503c604485e081b702247ee40998392026206bc0891141030e0448fc48183022427840b9890e00f2057c02302250286028807c811b108489f914c80c310cc030404788424502011c023014e011c02580230186023405780c1001e128479e8ca1014200f2057c04b0046030c0238109001a087c64b408d801a0232023c04b00460224006857f145625dc02380b903d6044403e861f07aa0f5c1e180af0236075c2ef89ba808f008c0448111004628a4011804700460224515804b12ee079c2bf8eb90d3a1b1c03e83c307ae0f541e58035001a04dc250812b01ae03c406d8d291012058416740db8096008c4bb81910046036a06bc19b03820daa019c4270192157c32281bc804f00cc06b802681f7012c06140dd81ba374200ac01501f5001e00382b4803f001c00f411d800e114a08dc00703bd0466003853e822f001c1174115800e067a089c007022d044600386fc821f001c135410d800e2a2a085c0151039042600384bc820f001c3ef4105800e119a081c0070e1904060038aee81cf001c4d540e3800e1f8a070c01507d1030e00380c281bf001c46440c5800e230205cc00711b502be00388d28157001c46f40a5800e239a051c0071221020e00388b48103001c4544071800e22f2035c00711f9018e00388ac80c3001c4754055800e23ba028c007085d00f600388e48037001c46a401791da001e00b8081021e001c0fc80b90079001e003808100a2001c322801b000e0cdc031800d002e101c1878055014607fc732806080ab018c03884070dc6038a00dc01701022dc4003833708fe01c4031801b00aa091c3228a1280ab001c00680170d9a015453382111d221964885875a80ab1f345ad401b80e22ed402a801b121e43e42ae82ca807b001c00680550102005c01e40638c2a001c1908d7313d1018600d8961081900f65b881c7028a1314165400781ce00f403183c500c2005c15e806b000e3632030c06100d6001c67a406b8102005c087803d0106018c00b83c500aa0b2c5e6806b0c72024c062803f0f35020e0fc803d0102015400b8fa1059501ae01e89fc80c7018c1d0803d015626ec4f489d51e7a01aa031c0630742015400d80e1186d018e0fc80de807b020401e8c3b04e100f603880b9007a0482030c27700a900f603086cd00aa005c073803d04ee18845b2806301c202941ae847d101a02bc323406180c2020a031cb650102005c18c831d02ba049c03140ff8c7a002207dc6d10fe903ce06489ea81df022422a40e38102005c07140e9807e42c206fc081002e044a020c089000e0102066c3d907ae032604485e2816302247d140a78b46022605385d30046022420c8015001a05bc3b340a78112106441540898306016404440979bde3734630802b1bae2bec6e64089801a14dc006807d0bba175402d84db0a0a2ea2020c41908720f04020407b822201f2002c14d029e0012038c081002e043a02ac07d002f001c00b829d00aa005c08180b90212029c03d8cb680ab005c05c8055019a18f4038407b806a04d40554071802e018420c807b019a01c435980df002e001c040801b007a2d943e68089052a2a4404b4071819a18a400b8061019a050c306860f0d9a037c0038419098e0a5432b86590cb6043403880c9007a01ee03d87f1016101c6162807081cf020461d40df8102096431c80cd8096001c112408982ba022200bc0cd0096005c1ce80fa8163050c65a80b10691005e5408035019a012c06686cd000e037c2488143089a1a5400b8cb681bf039c06f8a1503e203343348007083242bc3c687890eea3b9c3b180e9002e0d841bc8015161a2e9c4ca86070f9a046422684651326034c4bf8a3106223faa074c143089a32da073c01b1505037e040854302b2033403dc04b00f5033606680e701d2087c1908419003600d40ac824904e220fc54186210be2187c06f8a3e81d30334197803481cf00d4066832f1429033620c80cd12d6151a066c007019a370206fc0070102037c2d587a102c60a4408540db918a28a206ac4190a8d033620c801b0199)) (q (ReplayFast.packedGroup 6 0xfcc003400187b20f540004019813217dc597834b01da006410384fa8043008c668827901f5007e00f8023000601f401685cb1a26373c05e8214803f096400dc00d000601f400d801f0042309c6838d13006e172c03c8ce9004e08cc77780f90c7a345a013cd13005e341a010c0210022007c00d8027006208541198407048a3bbc1734031802232e417c8db2804f0034001807d0042006c00880270512082c6d9802f801a000c2e58f030e961b6426940218022331417c8dbe803f0f6c00dc0ff001a004c00d8c2718ce002c00f401b801a004c03e80210022323c68980f5003500860098021191e329c17f8c8c804301f407a802f1a26006e00d8020805f01f400181d307e9007e61082ff184d0026004801e805b00244f5402b801204ea014c00907110086004806a803b2bdc684401b808200562e58002800f0024028400180460f3c31c8007002a2ed40d680011a22345c683845b001d005613c800700fa0f1401183cf0c7200540088536802b000c6138d171a0e3424022802b1e06013463c87490e9a135c2b286d50f560edc68584d5083e038c34b8d1108b6028a003c023000601f41e283cf001600c46138d07191e3c0c3a986ed0f6a33ec14e807d191e341c0018d09075a272c6854001822a004401f8dfb000e0a540d080b5002a01f4000810b01d604940918385016611ec007840f04e2017c1e384b880030024087916d0002052c61b40158012014401f80b50216048c09283d7001e005402f847b097209c200ac03f00723ccc181898a802300441e8801503d2068c1e3800d0006006c145860320a6327411c8c92803700441a783d1002a068c1e3800d0006085464d8dcf1b8a00bc5b68182802b00340164011801a00b4005c01105f6326400882e90c0e000c005801500ba367400d8828802b002c00882fb1426004400182fb00da36ca005c3d500220bec62b807d19a203d4005401199a2000c2868011002a319c00e8dd302920f5403e87c10ea61bb43e8818f0285007663383cf1bee006e0e98058802b18f400480030c72177c12c89eb002a0f2c00d4015801218e42ef825913d6000c00a801b80fa066400e4015800618e42ef806d00061e1438786d90a1a18e46e78bd707863712008c00919a20ea4001850d1836329c31c863d02f6328c12c820d13d6172c03e83cb0f7e326a005c29d0035000e68a80150006319401d800b1bf218f401e400380ca00440198d15046e00a46378df500063764293821b06a20c7c1e58dd080070194008803318de011c146800900ca004400182590066345411b8c6f07820f0c6e8807d063e04140108073049a0312023c3c101b9000e0198cd10c7a37e40198ca51a2a00a4008806518de37d421e80dd0e261bac1e5831f00060392019c01100ca31bc0098015007e345406e8033007b36bc18188a28067012401f827920ae363200acd15002a331a010c00913d6037c21089fe802b0be46e040118c7237e4005cd1505f63702004c6d10012191407885b700160c84081803d01123342005c03d022100260048033001609e41ea8015007a022402385b90b6600840088948801700241ea8033007a002c04485df053a26ea023c6d101e100ce1eb800981920f6400480150066156c57240459a2a34143388d16807b156c0ab4039812604640838131080602d2010c13d001702c4010800a805b012401f8006801700e401980cd171e0c8405884190112002c2c48a1b0a8d002e0448cd10abe002c0028039006603345c78321007a00c40448d3f01b61afc08480b1083208cc2e38a21003628a406e8a2d01a20ab4353802d010e342a01cc033019a00f4018800b0b7208cc04485c704f207f414b826707da03740168d07023e342a016c215193627c46e3400b81620f2c0058039064202c420c8089085a00cc2c480570a8d002e05883c30072157c005863d01dd002e2e3855f019a08cc00585c70abe03340618233005a025c7cb8468805b03342af8f0d005a06a40608264805b171c2568089001e011401c8233005a00d419a863d030e031c5fc80b7035d002e25b800b012d011602382790abe00f40224047808e00e4190855f01aa0322023c55f011202f2022c23308a100f61e580b0807300cc2af80af03062e3a012c2590bbe03ca00ac00900b5001601c803d15020094002807d079600d40198a7903ea00543c785a71de601943c48ee70f1a1bec06b8a7d147e003c0a98f73041e016c1908168800b00f4540802515061b1c0fa84d1007200143ca4039817200f454081f5004a00e453c8ef30b4e1e3c00ac03d150200940fa8af106ae132c5418a850922005416d86590e0100e6540803d006a00cc5418025017207d457880470f1a070c37d827102d90016002811d014100160028a3f07e6062c1198a7d007a2a040fa8a83023a2bc43c687790e660014528846d009e032c10b4005823a2a0c01e8a8110d621bc01a85af019e0e1c0fa8af1008e3fa430f90cb011a1e243ca806700d23b9c78587c70ace02140028179008a1ba2002c0f700721db4002871a808b033c0ba8173026500965c080330219005e02580170d9a008c24640178c72008c00b86cd0d2a009431e82590bbe012c32d8f6105b1009601284fb20fe005c007804b14ae050c056402587ae183c30680e1013601ea00bc077002e009402581e5001e) (ReplayFast.packedGroup 4 0x600140008ca8800b003c09c8034800300041e78043000200141e783cb00350006000863d0011000600080190006001a004c0030129001e002817d196a0be4120400180020f3c31c8009011d000e00280030016000400c82590bbe00b400a807d000e0f2c1e1801d042a435462c40078002000c2ef8259184e002c016801500fa0f2c1e18d07229e3422001c00700020064006863d0022000c68b8d111eb6001400d8c270796341c01b845b099e13741d2400b800a000400c800b1a2600442ef83cb0319002e01180010036177c00940078046000c0008005002e0f2c24283c3001634246898c271a0e323c02684130e921b540038792802f00140118001003601f401285df002a004e689800b0026007a00ac023002900262248074800b0f5c03e8009006a005c1978004802f019401a8005049210dc00b8028803309e401080a719a2363413c80e7007e003c0138cd1002602a46c6800304f200ac00c822105120acc6834019813217dc048801909c603b413a402b8152000c1708289056d009e6688d8d012209e4015802701d2003c080805e804f00ac013808e805736346688279005e0404015402f99a200fc840402b8006008413c802b0152000c4be82891ecd009e0098cd0800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24842 : (runProg 6 (evenMask 217) (s24842,get4 s24842 0) p24842).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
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
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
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
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h26 h38 h76 h82 h88 h94 h96 h100 h102 h108 h112 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u90 := (R u26 Z1288 26)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u100 Z2276 100) 108) 124)
  have u106 := (R u124 (R u108 (R u100 Z2282 100) 108) 124)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s24842 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4088 u38 38) u76 76) u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5303 u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2006,Z6640,Z2006,Z2006⟩,⟨(R u113 Z2956 113),(R Z7580 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u100 Z186 100),(R (R (R Z4595 u38 38) u102 102) u106 106),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1084,(R (R (R (R Z5721 u38 38) u96 96) u102 102) u112 112),Z1084,Z1084⟩,⟨Z2329,Z6870,Z2329,Z2329⟩,Z3208⟩,⟨⟨Z380,(R Z4876 u106 106),Z380,Z380⟩,⟨(R u26 Z1309 26),(R (R Z6116 u24 24) u88 88),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u49 Z2542 49),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3452⟩,⟨⟨(R u79 Z647 79),(R (R Z5093 u38 38) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z6359 u24 24) u88 88) u94 94),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2755,(R (R (R Z7400 u24 24) u88 88) u94 94),Z2755,Z2755⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4186,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z952,(R (R Z5382 u38 38) u102 102),Z952,Z952⟩,⟨Z2050,(R (R Z6734 u24 24) u88 88),Z2050,Z2050⟩,⟨(R u127 (R u124 Z3051 124) 127),Z7677,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z261,(R (R Z4680 u107 107) u112 112),Z261,Z261⟩,⟨Z1141,(R (R (R (R Z5803 u38 38) u102 102) u107 107) u112 112),Z1141,Z1141⟩,⟨Z2361,(R (R Z6955 u24 24) u88 88),Z2361,Z2361⟩,(R u127 Z3248 127)⟩,⟨⟨(R u65 Z437 65),(R Z4921 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1394,(R (R (R Z6177 u24 24) u82 82) u88 88),Z1394,Z1394⟩,⟨(R Z2593 u82 82),(R Z7226 u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3524⟩,⟨⟨Z702,(R (R (R Z5159 u38 38) u102 102) u107 107),Z702,Z702⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6400 u24 24) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2802 u102 102),(R (R Z7502 u24 24) u88 88),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4300 u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z984,(R Z5456 u96 96),Z984,Z984⟩,⟨Z2108,Z6769,Z2108,Z2108⟩,⟨(R u124 Z3115 124),Z7763,(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4773 u96 96),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u26 Z1242 26),Z5918,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7089 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3266 63)⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R (R Z4993 u38 38) u76 76) u102 102),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1469,(R Z6208 u82 82),Z1469,Z1469⟩,⟨(R Z2670 u36 36),(R Z7256 u82 82),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3617⟩,⟨⟨(R u15 Z732 15),Z5203,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6460,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u127 Z2850 127),(R (R (R Z7520 u24 24) u88 88) u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4478 u38 38) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1048,(R (R (R Z5654 u38 38) u96 96) u102 102),Z1048,Z1048⟩,⟨Z2156,(R (R Z6802 u24 24) u88 88),Z2156,Z2156⟩,(R u127 Z3164 127)⟩,⟨⟨(R u79 Z335 79),(R Z4831 u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1293 26),Z6008,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u113 Z2525 113),Z7154,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3351⟩,⟨⟨Z573,(R (R Z5039 u76 76) u106 106),Z573,Z573⟩,⟨(R u26 Z1505 26),Z6272,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u124 (R u100 Z2693 100) 124),(R (R Z7313 u24 24) u88 88),(R u124 (R u100 Z2693 100) 124),(R u124 (R u100 Z2693 100) 124)⟩,Z3668⟩,⟨⟨(R u79 Z757 79),(R (R Z5277 u38 38) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1893 u38 38),Z6556,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2907 u88 88),(R (R Z7546 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4100 u76 76) u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5352 u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2015,Z6670,Z2015,Z2015⟩,⟨(R u26 Z2984 26),Z7596,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u1 Z211 1),(R (R (R Z4608 u38 38) u102 102) u112 112),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1094,(R (R Z5737 u96 96) u106 106),Z1094,Z1094⟩,⟨Z2343,Z6881,Z2343,Z2343⟩,Z3215⟩,⟨⟨Z394,(R (R Z4883 u106 106) u107 107),Z394,Z394⟩,⟨Z1362,(R Z6128 u94 94),Z1362,Z1362⟩,⟨(R u49 Z2546 49),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3465⟩,⟨⟨(R u79 Z658 79),(R (R Z5129 u38 38) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6366 u24 24) u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2777 u38 38),(R (R Z7407 u24 24) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4220 u38 38) u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z964,(R (R (R Z5386 u38 38) u102 102) u112 112),Z964,Z964⟩,⟨(R u100 Z2063 100),(R Z6751 u82 82),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u124 (R u108 Z3100 108) 124),(R Z7696 u94 94),(R u124 (R u108 Z3100 108) 124),(R u124 (R u108 Z3100 108) 124)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4733 u76 76),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1167,(R (R Z5808 u38 38) u102 102),Z1167,Z1167⟩,⟨(R Z2373 u38 38),(R (R (R Z7039 u24 24) u82 82) u88 88),(R Z2373 u38 38),(R Z2373 u38 38)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u65 Z447 65),(R Z4932 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1400,(R Z6184 u82 82),Z1400,Z1400⟩,⟨(R u49 Z2598 49),(R Z7237 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3531⟩,⟨⟨Z710,(R (R Z5164 u38 38) u102 102),Z710,Z710⟩,⟨(R (R Z1733 u36 36) u38 38),Z6410,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2806,(R (R Z7506 u24 24) u88 88),Z2806,Z2806⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4340,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1004,(R (R (R Z5474 u38 38) u102 102) u106 106),Z1004,Z1004⟩,⟨(R (R Z2133 u106 106) u107 107),Z6775,(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,⟨Z3124,Z7778,Z3124,Z3124⟩⟩,⟨⟨Z300,(R Z4778 u107 107),Z300,Z300⟩,⟨Z1274,Z5960,Z1274,Z1274⟩,⟨(R Z2475 u44 44),(R (R Z7094 u24 24) u88 88),(R Z2475 u44 44),(R Z2475 u44 44)⟩,(R u63 Z3273 63)⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z5005 u76 76) u96 96) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1491,(R Z6226 u82 82),Z1491,Z1491⟩,⟨(R u124 Z2678 124),(R Z7282 u82 82),(R u124 Z2678 124),(R u124 Z2678 124)⟩,Z3632⟩,⟨⟨(R u79 Z743 79),(R (R Z5238 u38 38) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1854 100),(R Z6494 u94 94),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2860,(R (R Z7524 u24 24) u88 88),Z2860,Z2860⟩,Z3875⟩⟩,⟨⟨⟨Z152,Z4510,Z152,Z152⟩,⟨Z1057,(R Z5660 u96 96),Z1057,Z1057⟩,⟨Z2204,Z6817,Z2204,Z2204⟩,Z3177⟩,⟨⟨(R u79 Z344 79),(R (R Z4852 u96 96) u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1297 26),Z6028,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u113 Z2529 113),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3372⟩,⟨⟨(R Z588 u44 44),(R (R Z5064 u38 38) u102 102),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1509,(R (R Z6296 u24 24) u88 88),Z1509,Z1509⟩,⟨(R u49 Z2719 49),(R (R Z7319 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3691⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5281 u38 38) u102 102) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1918 u102 102),Z6580,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2911 u88 88),(R (R Z7551 u24 24) u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩,(R Z4034 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4122,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z922,(R Z5359 u112 112),Z922,Z922⟩,⟨Z2025,Z6706,Z2025,Z2025⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z7633 u94 94),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4628 u107 107),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1112,(R (R Z5791 u38 38) u102 102),Z1112,Z1112⟩,⟨Z2348,(R Z6907 u82 82),Z2348,Z2348⟩,(R Z3225 u94 94)⟩,⟨⟨(R Z403 u88 88),(R Z4888 u106 106),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1370,Z6144,Z1370,Z1370⟩,⟨(R u49 Z2550 49),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3491⟩,⟨⟨Z679,(R (R (R Z5139 u38 38) u96 96) u102 102),Z679,Z679⟩,⟨(R Z1628 u24 24),(R (R Z6374 u24 24) u88 88),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2783,(R Z7441 u94 94),Z2783,Z2783⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4240 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z969,Z5394,Z969,Z969⟩,⟨Z2083,(R Z6757 u82 82),Z2083,Z2083⟩,⟨(R u124 (R u108 Z3107 108) 124),(R Z7715 u94 94),(R u124 (R u108 Z3107 108) 124),(R u124 (R u108 Z3107 108) 124)⟩⟩,⟨⟨Z276,(R (R Z4744 u76 76) u106 106),Z276,Z276⟩,⟨(R Z1177 u88 88),(R (R Z5815 u38 38) u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R Z2397 u106 106) u112 112),(R (R Z7054 u24 24) u88 88),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,(R u127 Z3256 127)⟩,⟨⟨Z455,(R (R (R Z4943 u38 38) u76 76) u102 102),Z455,Z455⟩,⟨(R u26 Z1408 26),(R (R Z6192 u82 82) u94 94),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u113 Z2632 113),(R (R Z7242 u82 82) u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3575⟩,⟨⟨Z719,(R Z5177 u106 106),Z719,Z719⟩,⟨(R (R Z1763 u102 102) u106 106),Z6436,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u63 Z2826 63),(R (R Z7511 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4440,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R (R Z5599 u38 38) u96 96) u102 102),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2142,(R Z6782 u94 94),Z2142,Z2142⟩,⟨(R u63 Z3138 63),Z7829,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4783,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1283 u90 90),Z5970,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2479 u44 44),Z7106,(R Z2479 u44 44),(R Z2479 u44 44)⟩,(R u127 (R u124 Z3295 124) 127)⟩,⟨⟨(R u15 Z518 15),(R (R (R (R Z5022 u38 38) u76 76) u102 102) u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1495 u94 94),(R (R Z6238 u24 24) u88 88),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u124 Z2682 124),(R Z7291 u82 82),(R u124 Z2682 124),(R u124 Z2682 124)⟩,Z3639⟩,⟨⟨(R u79 Z747 79),(R (R Z5249 u38 38) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z6508 u94 94),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R Z2884 u24 24),(R (R Z7529 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3881⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R (R Z4520 u38 38) u96 96) u102 102),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1071,(R (R Z5679 u38 38) u102 102),Z1071,Z1071⟩,⟨Z2300,(R Z6832 u94 94),Z2300,Z2300⟩,Z3195⟩,⟨⟨Z354,(R Z4858 u96 96),Z354,Z354⟩,⟨(R u26 Z1301 26),Z6040,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u113 Z2533 113),(R Z7181 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3395⟩,⟨⟨Z618,Z5072,Z618,Z618⟩,⟨(R u26 Z1513 26),Z6344,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2733 113),(R Z7349 u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3701⟩,⟨⟨(R u15 Z765 15),Z5287,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1923,Z6600,Z1923,Z1923⟩,⟨(R u49 Z2932 49),(R (R Z7562 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4060 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4146 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z948,(R (R Z5367 u96 96) u107 107),Z948,Z948⟩,⟨Z2030,(R Z6714 u82 82),Z2030,Z2030⟩,⟨(R u63 Z3036 63),Z7646,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4648,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R (R Z5797 u38 38) u102 102) u106 106),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2354,(R (R (R Z6948 u24 24) u88 88) u94 94),Z2354,Z2354⟩,(R Z3229 u94 94)⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4912 u38 38) u76 76) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1389,Z6168,Z1389,Z1389⟩,⟨(R u113 Z2570 113),(R Z7215 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3501⟩,⟨⟨Z691,(R Z5145 u96 96),Z691,Z691⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6392 u24 24) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2794,(R (R Z7494 u24 24) u88 88),Z2794,Z2794⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4278 u38 38) u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z974,(R Z5412 u112 112),Z974,Z974⟩,⟨Z2096,(R Z6763 u82 82),Z2096,Z2096⟩,⟨(R u124 (R u108 Z3111 108) 124),Z7737,(R u124 (R u108 Z3111 108) 124),(R u124 (R u108 Z3111 108) 124)⟩⟩,⟨⟨Z287,(R Z4761 u106 106),Z287,Z287⟩,⟨Z1235,(R (R Z5847 u106 106) u112 112),Z1235,Z1235⟩,⟨Z2401,(R (R Z7085 u24 24) u88 88),Z2401,Z2401⟩,(R u127 Z3260 127)⟩,⟨⟨(R u26 Z475 26),(R (R (R Z4982 u38 38) u76 76) u102 102),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1447,(R Z6200 u82 82),Z1447,Z1447⟩,⟨(R u113 Z2636 113),(R Z7251 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3613⟩,⟨⟨(R Z723 u94 94),(R Z5197 u96 96),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1789 u36 36),Z6446,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2841 127),(R (R (R Z7515 u24 24) u88 88) u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4456 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R (R Z5618 u38 38) u102 102) u106 106),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2146,(R (R Z6796 u24 24) u88 88),Z2146,Z2146⟩,⟨(R u127 Z3153 127),Z7850,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4792 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1289 26),Z5994,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u49 Z2516 49),(R Z7127 u94 94),(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3320⟩,⟨⟨(R u15 Z531 15),(R (R (R Z5028 u38 38) u76 76) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u26 Z1501 26),(R Z6252 u94 94),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u124 Z2688 124),(R (R (R Z7309 u24 24) u88 88) u94 94),(R u124 Z2688 124),(R u124 Z2688 124)⟩,Z3649⟩,⟨⟨(R u79 Z751 79),(R Z5263 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z6532 u94 94),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2896,(R (R Z7537 u24 24) u88 88),Z2896,Z2896⟩,Z3980⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4550 u96 96),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1076,(R (R (R Z5717 u38 38) u96 96) u102 102),Z1076,Z1076⟩,⟨Z2318,Z6844,Z2318,Z2318⟩,Z3199⟩,⟨⟨(R Z376 u24 24),(R (R Z4871 u38 38) u102 102),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u26 Z1305 26),Z6068,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u113 Z2537 113),(R Z7187 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3432⟩,⟨⟨(R u15 Z630 15),(R Z5081 u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u26 Z1517 26),(R (R Z6354 u24 24) u88 88),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2744 113),Z7380,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3719⟩,⟨⟨(R u79 Z786 79),(R (R Z5294 u106 106) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1984,Z6622,Z1984,Z1984⟩,⟨(R u113 Z2947 113),(R (R Z7566 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R (R Z4079 u76 76) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4092 u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5307 u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2007,Z6652,Z2007,Z2007⟩,⟨(R u113 Z2958 113),(R Z7584 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z188 u76 76),(R (R (R Z4597 u38 38) u102 102) u107 107),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1085,(R (R (R Z5722 u38 38) u96 96) u102 102),Z1085,Z1085⟩,⟨Z2330,Z6873,Z2330,Z2330⟩,Z3209⟩,⟨⟨Z383,(R Z4877 u107 107),Z383,Z383⟩,⟨Z1341,Z6118,Z1341,Z1341⟩,⟨(R u49 Z2543 49),(R (R (R Z7203 u24 24) u82 82) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3456⟩,⟨⟨(R u79 Z648 79),(R Z5095 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z6360 u24 24) u88 88) u94 94),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2768,(R (R Z7401 u24 24) u88 88),Z2768,Z2768⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4190,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z960,(R (R (R Z5383 u38 38) u102 102) u106 106),Z960,Z960⟩,⟨(R (R Z2053 u36 36) u38 38),Z6738,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z3057 127),Z7682,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z268,(R Z4684 u107 107),Z268,Z268⟩,⟨Z1142,(R (R (R Z5804 u38 38) u102 102) u107 107),Z1142,Z1142⟩,⟨Z2364,(R (R Z6956 u24 24) u88 88),Z2364,Z2364⟩,(R u127 Z3249 127)⟩,⟨⟨(R u65 Z440 65),(R (R Z4926 u76 76) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1395 26),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2594,(R (R Z7227 u82 82) u94 94),Z2594,Z2594⟩,Z3525⟩,⟨⟨Z704,(R (R Z5160 u38 38) u102 102),Z704,Z704⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6404,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2803 u102 102),(R (R Z7503 u24 24) u88 88),(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4302,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z985,(R (R Z5458 u96 96) u107 107),Z985,Z985⟩,⟨Z2128,Z6770,Z2128,Z2128⟩,⟨(R u124 (R u108 Z3116 108) 124),Z7765,(R u124 (R u108 Z3116 108) 124),(R u124 (R u108 Z3116 108) 124)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4775 u38 38) u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1251,Z5922,Z1251,Z1251⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7091 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3267 63)⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R (R Z4995 u76 76) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1470,(R Z6212 u82 82),Z1470,Z1470⟩,⟨(R (R Z2671 u36 36) u60 60),(R Z7274 u82 82),(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩,Z3618⟩,⟨⟨(R u15 Z735 15),(R Z5204 u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z6472,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u127 Z2852 127),(R (R (R Z7521 u24 24) u88 88) u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3866⟩⟩,⟨⟨⟨Z139,Z4482,Z139,Z139⟩,⟨Z1051,(R (R Z5656 u96 96) u106 106),Z1051,Z1051⟩,⟨(R Z2159 u44 44),(R (R Z6803 u24 24) u88 88),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u127 Z3165 127)⟩,⟨⟨(R u79 Z340 79),(R Z4838 u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1294 26),Z6016,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u113 Z2526 113),Z7159,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3352⟩,⟨⟨Z579,(R (R Z5041 u76 76) u106 106),Z579,Z579⟩,⟨(R u26 Z1506 26),Z6288,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2700,(R (R Z7316 u24 24) u88 88),Z2700,Z2700⟩,Z3680⟩,⟨⟨Z758,(R (R (R Z5278 u38 38) u102 102) u106 106),Z758,Z758⟩,⟨(R Z1894 u38 38),Z6558,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2908 u88 88),(R (R Z7548 u24 24) u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩,(R Z4024 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4106 u76 76) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u26 Z875 26),(R (R Z5354 u38 38) u102 102),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z2016,Z6672,Z2016,Z2016⟩,⟨(R Z2986 u60 60),Z7604,(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4612 u38 38) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1095,(R Z5751 u96 96),Z1095,Z1095⟩,⟨Z2344,(R Z6884 u82 82),Z2344,Z2344⟩,Z3217⟩,⟨⟨(R Z400 u88 88),(R Z4884 u106 106),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1364,Z6132,Z1364,Z1364⟩,⟨(R u49 Z2547 49),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3467⟩,⟨⟨(R u79 Z659 79),(R Z5134 u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6368 u24 24) u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2778 u38 38),(R (R Z7408 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4228 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z965,(R (R Z5387 u38 38) u102 102),Z965,Z965⟩,⟨Z2066,(R Z6752 u82 82),Z2066,Z2066⟩,⟨(R u124 Z3101 124),(R Z7698 u94 94),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4734 u76 76),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1168,(R (R Z5810 u38 38) u102 102),Z1168,Z1168⟩,⟨Z2384,(R Z7040 u82 82),Z2384,Z2384⟩,(R u127 Z3253 127)⟩,⟨⟨(R u65 Z449 65),(R (R Z4933 u76 76) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1402,(R Z6186 u82 82),Z1402,Z1402⟩,⟨(R u49 Z2610 49),(R (R Z7238 u82 82) u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3536⟩,⟨⟨Z712,(R Z5173 u106 106),Z712,Z712⟩,⟨(R (R Z1735 u36 36) u38 38),Z6414,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u63 Z2811 63),(R (R Z7508 u24 24) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4356 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1005,(R Z5484 u112 112),Z1005,Z1005⟩,⟨(R Z2134 u106 106),Z6776,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3125 63),Z7783,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z302 15),Z4779,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1277,(R Z5962 u82 82),Z1277,Z1277⟩,⟨(R Z2476 u44 44),Z7095,(R Z2476 u44 44),(R Z2476 u44 44)⟩,(R u63 Z3274 63)⟩,⟨⟨Z512,(R (R (R Z5008 u76 76) u96 96) u112 112),Z512,Z512⟩,⟨Z1492,(R Z6228 u82 82),Z1492,Z1492⟩,⟨(R u100 Z2679 100),(R Z7287 u82 82),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3633⟩,⟨⟨(R u79 Z744 79),(R Z5240 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z6496 u94 94),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2871,(R (R Z7525 u24 24) u88 88),Z2871,Z2871⟩,Z3878⟩⟩,⟨⟨⟨Z158,(R (R (R Z4517 u38 38) u96 96) u102 102),Z158,Z158⟩,⟨Z1058,(R Z5662 u96 96),Z1058,Z1058⟩,⟨(R Z2212 u44 44),(R Z6818 u94 94),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3186⟩,⟨⟨(R u79 Z346 79),(R (R Z4853 u96 96) u107 107),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1298 26),Z6030,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u113 Z2530 113),(R Z7175 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3378⟩,⟨⟨(R Z589 u44 44),(R Z5066 u106 106),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1510,Z6298,Z1510,Z1510⟩,⟨(R u113 Z2727 113),(R Z7321 u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3696⟩,⟨⟨(R u15 Z762 15),(R (R Z5282 u38 38) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1919 u102 102),Z6588,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2912,(R (R Z7553 u24 24) u88 88),Z2912,Z2912⟩,(R Z4036 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4126,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z935,Z5362,Z935,Z935⟩,⟨Z2027,Z6710,Z2027,Z2027⟩,⟨Z3018,(R Z7639 u94 94),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z227 65),(R Z4634 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z5792 u38 38) u102 102) u112 112),(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨Z2349,(R (R Z6918 u24 24) u88 88),Z2349,Z2349⟩,(R Z3226 u94 94)⟩,⟨⟨(R Z404 u88 88),(R Z4904 u76 76),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1375,Z6148,Z1375,Z1375⟩,⟨(R u49 Z2551 49),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3495⟩,⟨⟨Z688,(R Z5140 u96 96),Z688,Z688⟩,⟨Z1629,(R (R Z6380 u24 24) u88 88),Z1629,Z1629⟩,⟨Z2788,(R (R Z7489 u24 24) u88 88),Z2788,Z2788⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4262,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z970,(R (R Z5399 u106 106) u112 112),Z970,Z970⟩,⟨Z2084,(R Z6760 u82 82),Z2084,Z2084⟩,⟨(R u124 Z3108 124),(R Z7719 u94 94),(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨Z281,(R (R Z4747 u76 76) u112 112),Z281,Z281⟩,⟨(R Z1179 u88 88),(R (R Z5819 u106 106) u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R Z2398 u102 102) u112 112),(R (R Z7082 u24 24) u88 88),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,(R u127 Z3257 127)⟩,⟨⟨Z459,(R (R Z4945 u76 76) u106 106),Z459,Z459⟩,⟨Z1411,(R Z6194 u82 82),Z1411,Z1411⟩,⟨(R u113 Z2633 113),(R (R Z7244 u82 82) u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3579⟩,⟨⟨(R Z720 u94 94),(R Z5187 u112 112),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1765,Z6438,Z1765,Z1765⟩,⟨(R u127 Z2834 127),(R (R (R Z7512 u24 24) u88 88) u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4448 u107 107),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z5601 u96 96) u106 106),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2143,(R (R Z6793 u24 24) u88 88),Z2143,Z2143⟩,⟨(R u63 Z3140 63),Z7837,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z315 15),Z4784,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1285 u90 90),(R (R Z5974 u24 24) u88 88),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u49 Z2509 49),(R Z7107 u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3317⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5024 u38 38) u76 76) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1496 u94 94),(R (R Z6240 u24 24) u88 88),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u124 Z2684 124),(R (R Z7293 u24 24) u88 88),(R u124 Z2684 124),(R u124 Z2684 124)⟩,Z3641⟩,⟨⟨(R u79 Z748 79),(R Z5251 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1860 100),(R Z6512 u94 94),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2886,(R (R Z7530 u24 24) u88 88),Z2886,Z2886⟩,Z3883⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4534 u96 96),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1072,(R (R Z5689 u106 106) u112 112),Z1072,Z1072⟩,⟨Z2301,(R Z6835 u94 94),Z2301,Z2301⟩,Z3196⟩,⟨⟨Z360,(R (R Z4868 u38 38) u102 102),Z360,Z360⟩,⟨(R u26 Z1302 26),(R (R Z6048 u24 24) u88 88),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u113 Z2534 113),(R Z7184 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3397⟩,⟨⟨(R u15 Z619 15),Z5076,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1514,Z6346,Z1514,Z1514⟩,⟨(R u113 Z2738 113),(R Z7350 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3703⟩,⟨⟨(R u15 Z766 15),(R Z5288 u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1977,Z6604,Z1977,Z1977⟩,⟨(R u113 Z2940 113),(R (R Z7563 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z4064 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4154 u38 38) u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z949,(R Z5368 u96 96),Z949,Z949⟩,⟨Z2038,(R (R Z6717 u24 24) u88 88),Z2038,Z2038⟩,⟨(R u63 Z3037 63),Z7648,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4652 u106 106) u107 107),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R (R (R Z5798 u38 38) u102 102) u106 106) u112 112),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2355,(R (R Z6949 u24 24) u88 88),Z2355,Z2355⟩,(R u63 Z3237 63)⟩,⟨⟨(R u1 Z424 1),(R Z4913 u76 76),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1390,(R Z6172 u82 82),Z1390,Z1390⟩,⟨(R u113 Z2572 113),(R (R Z7216 u82 82) u94 94),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3505⟩,⟨⟨Z693,(R Z5147 u96 96),Z693,Z693⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6394 u24 24) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2797,(R (R Z7497 u24 24) u88 88),Z2797,Z2797⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4292 u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z978,(R Z5414 u112 112),Z978,Z978⟩,⟨Z2099,(R (R Z6765 u24 24) u88 88),Z2099,Z2099⟩,⟨(R u124 Z3112 124),Z7755,(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨Z290,Z4763,Z290,Z290⟩,⟨(R u26 Z1236 26),(R (R Z5849 u106 106) u112 112),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7086 u24 24) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u26 Z478 26),(R (R Z4984 u76 76) u106 106),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1452,(R Z6202 u82 82),Z1452,Z1452⟩,⟨Z2645,(R Z7253 u82 82),Z2645,Z2645⟩,Z3614⟩,⟨⟨(R u15 Z727 15),(R (R Z5199 u38 38) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u100 Z1797 100),Z6448,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u127 Z2846 127),(R (R (R Z7516 u24 24) u88 88) u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4458,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1023,(R (R (R Z5619 u38 38) u102 102) u107 107),Z1023,Z1023⟩,⟨Z2153,(R (R Z6797 u24 24) u88 88),Z2153,Z2153⟩,(R u127 Z3154 127)⟩,⟨⟨(R u79 Z328 79),(R Z4795 u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1290 26),Z5996,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u49 Z2517 49),Z7131,(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3324⟩,⟨⟨(R u79 Z550 79),(R (R Z5029 u76 76) u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1502,Z6256,Z1502,Z1502⟩,⟨(R u124 (R u100 Z2690 100) 124),(R (R Z7310 u24 24) u88 88),(R u124 (R u100 Z2690 100) 124),(R u124 (R u100 Z2690 100) 124)⟩,Z3661⟩,⟨⟨(R u79 Z753 79),(R (R Z5264 u96 96) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u100 Z1867 100),Z6536,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2897,(R (R Z7539 u24 24) u88 88),Z2897,Z2897⟩,Z3986⟩⟩,⟨⟨⟨Z179,(R (R Z4592 u38 38) u102 102),Z179,Z179⟩,⟨Z1081,(R (R (R (R Z5718 u38 38) u96 96) u102 102) u106 106),Z1081,Z1081⟩,⟨Z2319,Z6847,Z2319,Z2319⟩,Z3200⟩,⟨⟨(R Z377 u24 24),(R (R (R Z4872 u38 38) u102 102) u112 112),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u26 Z1306 26),Z6100,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u113 Z2538 113),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3434⟩,⟨⟨(R u15 Z634 15),(R Z5084 u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u26 Z1518 26),(R (R Z6355 u24 24) u88 88),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 Z2745 113),Z7392,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3722⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z5295 u106 106),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z2001,Z6624,Z2001,Z2001⟩,⟨(R u113 Z2952 113),(R Z7567 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R (R (R Z4085 u38 38) u76 76) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4096 u76 76) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5309 u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2009,Z6660,Z2009,Z2009⟩,⟨Z2961,(R Z7587 u94 94),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4602 u38 38) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1086,(R (R (R Z5724 u38 38) u96 96) u102 102),Z1086,Z1086⟩,⟨Z2338,Z6878,Z2338,Z2338⟩,Z3211⟩,⟨⟨Z390,Z4878,Z390,Z390⟩,⟨Z1355,Z6120,Z1355,Z1355⟩,⟨(R u49 Z2544 49),(R (R (R (R Z7204 u24 24) u82 82) u88 88) u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3458⟩,⟨⟨(R u79 Z656 79),(R Z5098 u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6362 u24 24) u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2774 u38 38),(R (R Z7402 u24 24) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3746⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4210 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z961,(R (R (R Z5384 u38 38) u102 102) u107 107),Z961,Z961⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z6748 u82 82),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u127 Z3062 127),Z7684,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4710 u112 112),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1153 u24 24),(R (R (R Z5806 u38 38) u102 102) u107 107),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2367,(R (R Z6957 u24 24) u88 88),Z2367,Z2367⟩,(R u127 Z3250 127)⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4928 u38 38) u76 76) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1397 26),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u49 Z2596 49),(R Z7234 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3527⟩,⟨⟨Z706,(R (R (R Z5161 u38 38) u102 102) u112 112),Z706,Z706⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6406 u94 94),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2804 u102 102),(R (R Z7504 u24 24) u88 88),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3799⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4310,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z986,(R Z5459 u96 96),Z986,Z986⟩,⟨(R (R Z2130 u106 106) u107 107),Z6771,(R (R Z2130 u106 106) u107 107),(R (R Z2130 u106 106) u107 107)⟩,⟨(R u124 (R u108 Z3117 108) 124),Z7766,(R u124 (R u108 Z3117 108) 124),(R u124 (R u108 Z3117 108) 124)⟩⟩,⟨⟨(R Z298 u102 102),Z4776,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1254,Z5938,Z1254,Z1254⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7092 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u63 Z3268 63)⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R (R Z4998 u76 76) u112 112),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1471,(R Z6220 u82 82),Z1471,Z1471⟩,⟨(R (R Z2672 u36 36) u60 60),(R Z7275 u82 82),(R (R Z2672 u36 36) u60 60),(R (R Z2672 u36 36) u60 60)⟩,Z3619⟩,⟨⟨(R u15 Z741 15),Z5207,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z6480,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2855,(R (R Z7522 u24 24) u88 88),Z2855,Z2855⟩,Z3868⟩⟩,⟨⟨⟨Z141,(R Z4498 u112 112),Z141,Z141⟩,⟨Z1052,(R Z5658 u96 96),Z1052,Z1052⟩,⟨(R Z2162 u44 44),(R (R Z6804 u24 24) u88 88),(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R u127 Z3166 127)⟩,⟨⟨(R u79 Z341 79),(R (R (R Z4850 u38 38) u96 96) u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1295 26),Z6024,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u113 Z2527 113),Z7162,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3357⟩,⟨⟨Z586,(R (R Z5053 u76 76) u112 112),Z586,Z586⟩,⟨(R u26 Z1507 26),Z6292,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2706 49),(R (R Z7317 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3684⟩,⟨⟨(R u15 Z759 15),(R (R (R Z5279 u38 38) u102 102) u107 107),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1896 u38 38),Z6568,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2909 u88 88),(R (R Z7549 u24 24) u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩,(R Z4028 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4108 u76 76) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z887,(R Z5356 u106 106),Z887,Z887⟩,⟨Z2019,Z6696,Z2019,Z2019⟩,⟨(R u124 Z2992 124),Z7622,(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4618 u38 38) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1096,(R (R (R Z5789 u38 38) u102 102) u106 106),Z1096,Z1096⟩,⟨Z2345,(R (R Z6887 u24 24) u88 88),Z2345,Z2345⟩,Z3220⟩,⟨⟨Z401,(R (R Z4885 u106 106) u112 112),Z401,Z401⟩,⟨Z1366,Z6136,Z1366,Z1366⟩,⟨(R u49 Z2548 49),(R (R (R Z7208 u24 24) u82 82) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3488⟩,⟨⟨(R u79 Z660 79),Z5135,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6370 u24 24) u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2779 u38 38),(R (R Z7409 u24 24) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4234,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z966,(R (R Z5389 u38 38) u102 102),Z966,Z966⟩,⟨(R u100 Z2075 100),(R (R Z6753 u82 82) u94 94),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u124 (R u108 Z3105 108) 124),(R Z7701 u94 94),(R u124 (R u108 Z3105 108) 124),(R u124 (R u108 Z3105 108) 124)⟩⟩,⟨⟨(R Z273 u38 38),(R (R Z4740 u76 76) u96 96),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1171,(R (R (R Z5811 u38 38) u102 102) u112 112),Z1171,Z1171⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),(R Z7043 u82 82),(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u65 Z450 65),(R Z4936 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 Z1405 26),(R Z6188 u82 82),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u113 Z2621 113),(R (R Z7240 u82 82) u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3539⟩,⟨⟨Z715,(R (R Z5174 u106 106) u112 112),Z715,Z715⟩,⟨(R Z1736 u36 36),Z6416,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u63 Z2814 63),(R (R Z7509 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4426 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1006,(R Z5493 u106 106),Z1006,Z1006⟩,⟨(R Z2135 u107 107),Z6777,(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R u63 Z3127 63),Z7793,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4780 u112 112),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1280,(R Z5964 u82 82),Z1280,Z1280⟩,⟨(R Z2477 u44 44),(R Z7096 u94 94),(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R u127 (R u124 Z3291 124) 127)⟩,⟨⟨(R u15 Z513 15),(R (R Z5009 u76 76) u96 96),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1493,(R Z6230 u82 82),Z1493,Z1493⟩,⟨Z2680,(R Z7289 u82 82),Z2680,Z2680⟩,Z3635⟩,⟨⟨(R u79 Z745 79),(R Z5243 u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1856 100),(R Z6500 u94 94),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R Z2881 u24 24),(R (R Z7527 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3879⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R Z4518 u38 38) u96 96) u102 102),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1063,(R (R (R Z5673 u38 38) u102 102) u106 106),Z1063,Z1063⟩,⟨(R Z2214 u44 44),Z6825,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3189⟩,⟨⟨Z349,(R Z4854 u96 96),Z349,Z349⟩,⟨(R u26 Z1299 26),(R Z6034 u82 82),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u113 Z2531 113),(R Z7176 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3380⟩,⟨⟨(R Z590 u44 44),Z5068,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u26 Z1511 26),Z6318,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u113 Z2731 113),Z7339,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3697⟩,⟨⟨(R u15 Z763 15),(R (R Z5284 u38 38) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1920 u102 102),Z6596,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2920 49),(R (R Z7556 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4138,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z940,(R (R (R Z5364 u38 38) u96 96) u102 102),Z940,Z940⟩,⟨Z2028,Z6712,Z2028,Z2028⟩,⟨(R u63 Z3030 63),(R Z7640 u94 94),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4636 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R Z5793 u38 38) u102 102),(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨Z2351,(R (R Z6932 u24 24) u88 88),Z2351,Z2351⟩,(R Z3227 u94 94)⟩,⟨⟨(R Z405 u88 88),(R Z4906 u76 76),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1381,Z6156,Z1381,Z1381⟩,⟨(R u113 Z2568 113),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3496⟩,⟨⟨Z689,(R (R Z5141 u96 96) u106 106),Z689,Z689⟩,⟨(R Z1630 u24 24),(R (R Z6388 u24 24) u88 88),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2790,(R (R (R Z7490 u24 24) u88 88) u94 94),Z2790,Z2790⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4266,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z972,(R Z5400 u106 106),Z972,Z972⟩,⟨Z2089,(R Z6761 u82 82),Z2089,Z2089⟩,⟨(R u124 (R u108 Z3109 108) 124),(R Z7727 u94 94),(R u124 (R u108 Z3109 108) 124),(R u124 (R u108 Z3109 108) 124)⟩⟩,⟨⟨Z284,(R Z4757 u96 96),Z284,Z284⟩,⟨(R Z1180 u88 88),(R Z5820 u106 106),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R Z2399 u102 102) u106 106),(R (R Z7083 u24 24) u88 88),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u26 Z471 26),(R (R Z4955 u76 76) u96 96),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u124 Z1429 124),(R Z6196 u82 82),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u113 Z2634 113),(R (R Z7245 u82 82) u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3589⟩,⟨⟨(R Z721 u94 94),Z5191,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1783,Z6442,Z1783,Z1783⟩,⟨(R u127 Z2837 127),(R (R (R Z7513 u24 24) u88 88) u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4450,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1020 u82 82),(R (R Z5604 u96 96) u112 112),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2144,(R (R Z6794 u24 24) u88 88),Z2144,Z2144⟩,⟨(R u127 Z3151 127),Z7839,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4790 u38 38) u102 102),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1286 u90 90),Z5978,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u49 Z2510 49),Z7117,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3318⟩,⟨⟨(R u15 Z524 15),(R (R (R (R Z5025 u38 38) u76 76) u102 102) u112 112),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1497 u94 94),Z6244,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2686,(R Z7296 u94 94),Z2686,Z2686⟩,Z3642⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5259 u38 38) u96 96) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u108 (R u100 Z1861 100) 108),(R Z6520 u94 94),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨Z2888,(R (R Z7532 u24 24) u88 88),Z2888,Z2888⟩,Z3885⟩⟩,⟨⟨⟨Z173,(R (R Z4538 u96 96) u112 112),Z173,Z173⟩,⟨Z1074,(R Z5692 u106 106),Z1074,Z1074⟩,⟨Z2302,(R Z6836 u94 94),Z2302,Z2302⟩,Z3197⟩,⟨⟨Z366,(R (R (R Z4869 u38 38) u102 102) u106 106),Z366,Z366⟩,⟨(R u26 Z1303 26),Z6050,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u113 Z2535 113),(R Z7185 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3399⟩,⟨⟨(R u15 Z621 15),(R Z5077 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1515,(R (R Z6350 u24 24) u88 88),Z1515,Z1515⟩,⟨(R u113 Z2739 113),Z7364,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3710⟩,⟨⟨(R u15 Z767 15),Z5289,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1978,Z6608,Z1978,Z1978⟩,⟨(R u113 Z2943 113),(R (R Z7564 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z4072 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4170,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z950,(R (R Z5369 u96 96) u112 112),Z950,Z950⟩,⟨Z2039,Z6721,Z2039,Z2039⟩,⟨(R u127 (R u124 Z3045 124) 127),Z7651,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨Z247,(R (R Z4660 u106 106) u112 112),Z247,Z247⟩,⟨(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z5799 u38 38) u102 102) u106 106),(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,⟨Z2358,(R (R Z6950 u24 24) u88 88),Z2358,Z2358⟩,(R u63 Z3245 63)⟩,⟨⟨(R u1 Z426 1),(R (R Z4917 u76 76) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1392,(R Z6174 u82 82),Z1392,Z1392⟩,⟨(R u113 Z2573 113),(R Z7217 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3517⟩,⟨⟨Z694,(R (R Z5157 u38 38) u102 102),Z694,Z694⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6396 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2800 u102 102),(R (R Z7498 u24 24) u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4294,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z979,(R Z5443 u96 96),Z979,Z979⟩,⟨Z2104,Z6767,Z2104,Z2104⟩,⟨(R u124 (R u108 Z3113 108) 124),Z7756,(R u124 (R u108 Z3113 108) 124),(R u124 (R u108 Z3113 108) 124)⟩⟩,⟨⟨Z294,(R Z4764 u112 112),Z294,Z294⟩,⟨(R u26 Z1239 26),(R Z5851 u106 106),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7087 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3263 127)⟩,⟨⟨Z481,(R Z4988 u76 76),Z481,Z481⟩,⟨Z1464,(R Z6204 u82 82),Z1464,Z1464⟩,⟨Z2647,(R Z7254 u82 82),Z2647,Z2647⟩,Z3615⟩,⟨⟨(R u15 Z728 15),(R Z5201 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u100 Z1798 100),(R Z6450 u94 94),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u127 Z2847 127),(R (R (R Z7518 u24 24) u88 88) u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4460,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1025,(R (R (R Z5621 u38 38) u102 102) u112 112),Z1025,Z1025⟩,⟨Z2154,(R (R Z6798 u24 24) u88 88),Z2154,Z2154⟩,(R u127 Z3162 127)⟩,⟨⟨(R u79 Z331 79),Z4796,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1291 26),Z5998,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u49 Z2518 49),Z7133,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3325⟩,⟨⟨(R u79 Z555 79),(R (R Z5037 u76 76) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1503,Z6260,Z1503,Z1503⟩,⟨(R u124 Z2691 124),(R (R Z7311 u24 24) u88 88),(R u124 Z2691 124),(R u124 Z2691 124)⟩,Z3663⟩,⟨⟨(R u79 Z754 79),(R Z5265 u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1871,Z6540,Z1871,Z1871⟩,⟨Z2899,(R (R Z7542 u24 24) u88 88),Z2899,Z2899⟩,(R (R Z4014 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R (R Z4593 u38 38) u102 102) u106 106),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1082,(R (R (R (R Z5719 u38 38) u96 96) u102 102) u107 107),Z1082,Z1082⟩,⟨Z2326,Z6865,Z2326,Z2326⟩,Z3201⟩,⟨⟨(R Z378 u24 24),(R (R Z4873 u38 38) u102 102),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u26 Z1307 26),(R Z6104 u82 82),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u113 Z2540 113),(R (R Z7191 u82 82) u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3436⟩,⟨⟨(R u79 Z645 79),Z5087,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u26 Z1519 26),(R (R Z6356 u24 24) u88 88),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2750,Z7395,Z2750,Z2750⟩,Z3733⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5297 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2002,Z6628,Z2002,Z2002⟩,⟨(R u113 Z2953 113),Z7577,(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R (R (R Z4086 u38 38) u76 76) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4098 u76 76) u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5343 u38 38) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2013,Z6668,Z2013,Z2013⟩,⟨Z2965,Z7593,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z201 1),(R (R (R Z4606 u38 38) u102 102) u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1093,(R (R (R Z5734 u96 96) u106 106) u112 112),Z1093,Z1093⟩,⟨Z2342,Z6880,Z2342,Z2342⟩,Z3214⟩,⟨⟨Z392,(R Z4879 u112 112),Z392,Z392⟩,⟨Z1356,Z6124,Z1356,Z1356⟩,⟨(R u49 Z2545 49),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3460⟩,⟨⟨(R u79 Z657 79),(R Z5127 u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6364 u24 24) u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2776 u38 38),(R (R Z7404 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4218 u38 38) u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z963,(R (R Z5385 u38 38) u102 102),Z963,Z963⟩,⟨(R u100 Z2062 100),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u124 Z3099 124),(R Z7693 u94 94),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4712 u112 112),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1154 u24 24),(R (R (R Z5807 u38 38) u102 102) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2370 u38 38),(R (R Z6958 u24 24) u88 88),(R Z2370 u38 38),(R Z2370 u38 38)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u65 Z446 65),(R (R Z4930 u76 76) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1399,(R Z6182 u82 82),Z1399,Z1399⟩,⟨(R u49 Z2597 49),(R Z7235 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3528⟩,⟨⟨Z708,(R (R Z5162 u38 38) u102 102),Z708,Z708⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6408 u94 94),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2805 u102 102),(R (R Z7505 u24 24) u88 88),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3800⟩⟩,⟨⟨⟨Z88,(R (R Z4334 u38 38) u102 102),Z88,Z88⟩,⟨Z990,(R Z5461 u96 96),Z990,Z990⟩,⟨(R (R Z2131 u106 106) u107 107),Z6772,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u124 Z3119 124),Z7767,(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨(R Z299 u102 102),(R Z4777 u106 106),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1273,Z5956,Z1273,Z1273⟩,⟨Z2468,(R (R Z7093 u24 24) u88 88),Z2468,Z2468⟩,(R u63 Z3272 63)⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R (R (R Z5003 u38 38) u76 76) u96 96) u102 102),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1490,(R Z6222 u82 82),Z1490,Z1490⟩,⟨(R (R Z2673 u36 36) u60 60),(R Z7279 u82 82),(R (R Z2673 u36 36) u60 60),(R (R Z2673 u36 36) u60 60)⟩,Z3620⟩,⟨⟨(R u79 Z742 79),(R (R Z5213 u38 38) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z6482,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2859,(R (R Z7523 u24 24) u88 88),Z2859,Z2859⟩,Z3874⟩⟩,⟨⟨⟨Z146,Z4502,Z146,Z146⟩,⟨Z1053,(R (R Z5659 u96 96) u112 112),Z1053,Z1053⟩,⟨Z2203,(R (R Z6805 u24 24) u88 88),Z2203,Z2203⟩,Z3175⟩,⟨⟨(R u79 Z343 79),(R Z4851 u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1296 26),Z6026,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u113 Z2528 113),Z7169,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3359⟩,⟨⟨(R Z587 u44 44),(R Z5062 u96 96),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1508,(R (R Z6294 u24 24) u88 88),Z1508,Z1508⟩,⟨(R u49 Z2707 49),(R (R Z7318 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3690⟩,⟨⟨(R u15 Z760 15),(R (R Z5280 u38 38) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1912,Z6572,Z1912,Z1912⟩,⟨(R Z2910 u88 88),(R (R Z7550 u24 24) u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4112 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z917,Z5358,Z917,Z917⟩,⟨Z2024,Z6700,Z2024,Z2024⟩,⟨(R u124 Z3002 124),Z7631,(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4624 u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1100 u24 24),(R (R (R Z5790 u38 38) u102 102) u107 107),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2347,(R (R (R Z6903 u24 24) u82 82) u88 88),Z2347,Z2347⟩,Z3224⟩,⟨⟨(R Z402 u88 88),(R Z4886 u106 106),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1369,Z6140,Z1369,Z1369⟩,⟨(R u49 Z2549 49),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3489⟩,⟨⟨Z671,Z5137,Z671,Z671⟩,⟨(R Z1627 u24 24),(R (R Z6372 u24 24) u88 88),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2781,(R Z7435 u94 94),Z2781,Z2781⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4236,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z967,(R Z5393 u112 112),Z967,Z967⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z6754 u82 82),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u124 Z3106 124),(R Z7711 u94 94),(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨Z275,(R (R (R Z4742 u38 38) u76 76) u102 102),Z275,Z275⟩,⟨(R Z1176 u88 88),(R (R (R Z5813 u38 38) u102 102) u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),(R Z7052 u82 82),(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u65 Z452 65),(R (R Z4941 u76 76) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1406 26),(R (R Z6190 u82 82) u94 94),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u113 Z2624 113),(R (R Z7241 u82 82) u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3569⟩,⟨⟨(R Z718 u94 94),(R Z5175 u106 106),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1737 u38 38),Z6426,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u63 Z2815 63),(R (R Z7510 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4434 u38 38) u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1016,(R (R Z5589 u38 38) u102 102),Z1016,Z1016⟩,⟨Z2141,(R (R Z6779 u24 24) u88 88),Z2141,Z2141⟩,⟨(R u63 Z3128 63),Z7827,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4781,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1282 u90 90),Z5968,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2478,Z7097,Z2478,Z2478⟩,(R u127 Z3292 127)⟩,⟨⟨(R u15 Z517 15),(R (R (R Z5021 u38 38) u76 76) u102 102),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1494 u94 94),(R Z6232 u82 82),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u124 (R u100 Z2681 100) 124),(R Z7290 u82 82),(R u124 (R u100 Z2681 100) 124),(R u124 (R u100 Z2681 100) 124)⟩,Z3637⟩,⟨⟨(R u79 Z746 79),(R Z5247 u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z6504 u94 94),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R Z2883 u24 24),(R (R Z7528 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3880⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R Z4519 u38 38) u96 96) u102 102),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1070,(R (R (R Z5676 u38 38) u102 102) u112 112),Z1070,Z1070⟩,⟨Z2295,Z6826,Z2295,Z2295⟩,Z3194⟩,⟨⟨Z353,(R (R Z4855 u96 96) u112 112),Z353,Z353⟩,⟨(R u26 Z1300 26),(R Z6036 u82 82),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u113 Z2532 113),(R (R Z7177 u82 82) u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3394⟩,⟨⟨(R Z591 u44 44),(R Z5069 u112 112),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u26 Z1512 26),Z6342,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2732 113),Z7340,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3699⟩,⟨⟨(R u15 Z764 15),(R Z5285 u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1922 u102 102),Z6598,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2921 49),(R (R Z7561 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z4058 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4142,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z941,(R (R Z5366 u96 96) u106 106),Z941,Z941⟩,⟨Z2029,Z6713,Z2029,Z2029⟩,⟨(R u63 Z3031 63),(R Z7642 u94 94),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z237 65),Z4638,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R (R (R Z5796 u38 38) u102 102) u106 106) u107 107),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2352,(R (R Z6947 u24 24) u88 88),Z2352,Z2352⟩,(R Z3228 u94 94)⟩,⟨⟨Z406,(R (R Z4910 u76 76) u96 96),Z406,Z406⟩,⟨Z1388,Z6164,Z1388,Z1388⟩,⟨(R u113 Z2569 113),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3498⟩,⟨⟨Z690,(R (R Z5144 u96 96) u112 112),Z690,Z690⟩,⟨(R Z1631 u24 24),(R (R Z6390 u24 24) u88 88),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2792,(R (R Z7491 u24 24) u88 88),Z2792,Z2792⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4270 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z973,(R Z5402 u106 106),Z973,Z973⟩,⟨Z2095,(R Z6762 u82 82),Z2095,Z2095⟩,⟨(R u124 Z3110 124),(R Z7729 u94 94),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨Z285,(R (R Z4759 u38 38) u102 102),Z285,Z285⟩,⟨Z1181,(R (R Z5843 u106 106) u112 112),Z1181,Z1181⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z7084 u24 24) u88 88) u94 94),(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,(R u127 Z3259 127)⟩,⟨⟨Z472,(R (R (R Z4957 u38 38) u76 76) u102 102),Z472,Z472⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z6198 u82 82),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2635 113),(R (R Z7247 u82 82) u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3593⟩,⟨⟨(R Z722 u94 94),Z5196,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1788 u36 36),Z6444,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2840 127),(R (R (R Z7514 u24 24) u88 88) u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4454 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1021 u88 88),(R Z5605 u96 96),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2145,(R (R (R Z6795 u24 24) u88 88) u94 94),Z2145,Z2145⟩,⟨(R u127 Z3152 127),Z7841,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4791,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1287,(R Z5988 u94 94),Z1287,Z1287⟩,⟨(R u49 Z2514 49),(R Z7124 u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3319⟩,⟨⟨(R u15 Z525 15),(R (R (R Z5026 u38 38) u76 76) u102 102),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1499,Z6248,Z1499,Z1499⟩,⟨(R u124 (R u100 Z2687 100) 124),(R (R Z7308 u24 24) u88 88),(R u124 (R u100 Z2687 100) 124),(R u124 (R u100 Z2687 100) 124)⟩,Z3644⟩,⟨⟨(R u79 Z750 79),(R (R Z5261 u96 96) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z6530 u94 94),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨Z2891,(R (R Z7535 u24 24) u88 88),Z2891,Z2891⟩,Z3886⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4542 u96 96),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1075,Z5706,Z1075,Z1075⟩,⟨Z2312,Z6842,Z2312,Z2312⟩,Z3198⟩,⟨⟨(R Z374 u24 24),(R (R (R Z4870 u38 38) u102 102) u107 107),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u26 Z1304 26),(R Z6060 u94 94),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u113 Z2536 113),(R Z7186 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3420⟩,⟨⟨(R u15 Z622 15),(R (R Z5079 u38 38) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1516,(R (R Z6352 u24 24) u88 88),Z1516,Z1516⟩,⟨(R u113 Z2743 113),Z7366,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3718⟩,⟨⟨(R u15 Z768 15),Z5291,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1983,Z6616,Z1983,Z1983⟩,⟨(R u113 Z2946 113),(R (R Z7565 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R (R Z4077 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4174 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z951,(R Z5372 u96 96),Z951,Z951⟩,⟨Z2040,(R Z6731 u82 82),Z2040,Z2040⟩,⟨(R u127 (R u124 Z3049 124) 127),Z7669,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨Z258,(R Z4664 u106 106),Z258,Z258⟩,⟨Z1129,(R (R (R Z5801 u38 38) u102 102) u106 106),Z1129,Z1129⟩,⟨Z2360,(R (R Z6952 u24 24) u88 88),Z2360,Z2360⟩,(R u63 Z3247 63)⟩,⟨⟨(R u65 Z434 65),(R Z4918 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1393,(R Z6176 u82 82),Z1393,Z1393⟩,⟨(R u113 Z2575 113),(R Z7224 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3521⟩,⟨⟨Z695,(R (R (R Z5158 u38 38) u102 102) u106 106),Z695,Z695⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6398 u24 24) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2801,(R (R (R Z7501 u24 24) u88 88) u94 94),Z2801,Z2801⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4298 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z980,(R (R (R Z5455 u38 38) u96 96) u102 102),Z980,Z980⟩,⟨Z2107,(R Z6768 u94 94),Z2107,Z2107⟩,⟨(R u124 (R u108 Z3114 108) 124),Z7758,(R u124 (R u108 Z3114 108) 124),(R u124 (R u108 Z3114 108) 124)⟩⟩,⟨⟨(R Z295 u102 102),Z4767,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u26 Z1241 26),Z5890,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7088 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3264⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4991 u76 76) u96 96),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1465,(R Z6206 u82 82),Z1465,Z1465⟩,⟨(R (R Z2668 u36 36) u60 60),(R Z7255 u82 82),(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩,Z3616⟩,⟨⟨(R u15 Z731 15),(R Z5202 u107 107),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1817 u107 107),(R Z6452 u94 94),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u127 Z2849 127),(R (R (R Z7519 u24 24) u88 88) u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4470 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1046,(R (R Z5639 u107 107) u112 112),Z1046,Z1046⟩,⟨Z2155,(R (R Z6799 u24 24) u88 88),Z2155,Z2155⟩,(R u127 Z3163 127)⟩,⟨⟨(R u79 Z334 79),(R Z4802 u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1292 26),Z6000,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u49 Z2524 49),Z7136,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3326⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R (R (R Z5038 u76 76) u106 106) u112 112),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨Z1504,Z6264,Z1504,Z1504⟩,⟨(R u100 Z2692 100),(R (R Z7312 u24 24) u88 88),(R u100 Z2692 100),(R u100 Z2692 100)⟩,Z3665⟩,⟨⟨(R u79 Z755 79),(R Z5267 u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1885,Z6548,Z1885,Z1885⟩,⟨Z2906,(R (R Z7544 u24 24) u88 88),Z2906,Z2906⟩,(R (R Z4016 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u100 Z183 100),(R (R (R Z4594 u38 38) u102 102) u106 106),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1083,(R (R (R Z5720 u38 38) u96 96) u102 102),Z1083,Z1083⟩,⟨Z2327,Z6866,Z2327,Z2327⟩,Z3203⟩,⟨⟨(R Z379 u24 24),(R (R Z4875 u38 38) u102 102),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u26 Z1308 26),(R (R Z6114 u24 24) u88 88),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2541,(R Z7195 u82 82),Z2541,Z2541⟩,Z3437⟩,⟨⟨(R u79 Z646 79),(R Z5091 u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1520,(R (R (R Z6358 u24 24) u88 88) u94 94),Z1520,Z1520⟩,⟨Z2753,(R (R Z7399 u24 24) u88 88),Z2753,Z2753⟩,Z3735⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5299 u107 107) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2004,Z6632,Z2004,Z2004⟩,⟨(R u113 Z2955 113),(R Z7578 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R (R (R Z4087 u38 38) u76 76) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24842 ok24842)
