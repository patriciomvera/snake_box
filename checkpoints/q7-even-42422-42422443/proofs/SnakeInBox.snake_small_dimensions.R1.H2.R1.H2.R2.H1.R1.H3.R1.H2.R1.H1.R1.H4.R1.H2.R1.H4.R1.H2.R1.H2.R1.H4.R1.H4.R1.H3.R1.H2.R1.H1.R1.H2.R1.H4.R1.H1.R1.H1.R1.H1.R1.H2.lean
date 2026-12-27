import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s26507 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408255) (lf 57349) (lf 57349)) (node (lf 1319067) (lf 1135023662652096556) (lf 1319067) (lf 1319067)) (node (lf 12027736550504384708614) (lf 8117233999950018412552) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1135039063399416036) (lf 655420) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9740061028098951421958) (lf 13825761358) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 8486322024707295297670) (lf 1117009263874179148) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102158438020455122562727954) (lf 7453223273088327909388) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 17249018041) (lf 945863679390810172) (lf 17249018041) (lf 17249018041))) (node (node (lf 13892968591) (lf 95667712540696) (lf 13892968591) (lf 13892968591)) (node (lf 12550824083) (lf 1004392886789505044) (lf 12550824083) (lf 12550824083)) (node (lf 104576584825608357357895706) (lf 91269397528596) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3187075)) (node (node (lf 12282159239) (lf 116558702215196) (lf 12282159239) (lf 12282159239)) (node (lf 33539064487979) (lf 1564788) (lf 33539064487979) (lf 33539064487979)) (node (lf 7852564549) (lf 8707755005684329529380) (lf 7852564549) (lf 7852564549)) (lf 3227973))) (node (node (node (lf 1335431) (lf 756694358065217564) (lf 1335431) (lf 1335431)) (node (lf 2214830105) (lf 837769591349788726) (lf 2214830105) (lf 2214830105)) (node (lf 129206509461643) (lf 107761266884616) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040911023) (lf 13556645962) (lf 16040911023) (lf 16040911023))) (node (node (lf 6198790635083801870468) (lf 83572547584016) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12416524425) (lf 136353267253326) (lf 12416524425) (lf 12416524425)) (node (lf 5704933397) (lf 108861046964236) (lf 5704933397) (lf 5704933397)) (node (lf 2072701) (lf 8707755023276515573828) (lf 2072701) (lf 2072701))) (node (node (lf 87970662170760) (lf 954846689524023320) (lf 87970662170760) (lf 87970662170760)) (node (lf 1499191) (lf 12819136548) (lf 1499191) (lf 1499191)) (node (lf 68725718605853) (lf 801722102901522452) (lf 68725718605853) (lf 68725718605853)) (lf 3195157)) (node (node (lf 101715631349897) (lf 100066832859176) (lf 101715631349897) (lf 101715631349897)) (node (lf 68723570860077) (lf 909832140437930040) (lf 68723570860077) (lf 68723570860077)) (node (lf 16577781959) (lf 108862791794726) (lf 16577781959) (lf 16577781959)) (lf 3490127))) (node (node (node (lf 4630683653) (lf 11275624488) (lf 4630683653) (lf 4630683653)) (node (lf 352291) (lf 864793388137316410) (lf 352291) (lf 352291)) (node (lf 59928551710733) (lf 7231952413996934955016) (lf 59928551710733) (lf 59928551710733)) (node (lf 7852679251) (lf 882803388868755506) (lf 7852679251) (lf 7852679251))) (node (node (lf 7453250302387237781643) (lf 116557896908816) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 24741897609229) (lf 138555109113976) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510330785941) (lf 8707691942095406694412) (lf 121510330785941) (lf 121510330785941)) (node (lf 1007727) (lf 8707773038774536716358) (lf 1007727) (lf 1007727))) (node (node (lf 1220629) (lf 9298239960631389061144) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 1004403883113906214) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778327) (lf 91270471270436) (lf 778327) (lf 778327)) (lf 3309863)) (node (node (lf 12550627467) (lf 116559507521576) (lf 12550627467) (lf 12550627467)) (node (lf 35738222010401) (lf 945866985240674378) (lf 35738222010401) (lf 35738222010401)) (node (lf 1117024664420122792) (lf 107763548586026) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3473755))) (node (node (node (lf 4765048839) (lf 878307492667850806) (lf 4765048839) (lf 4765048839)) (node (lf 1368103) (lf 1135012667535753280) (lf 1368103) (lf 1368103)) (node (lf 131405532717255) (lf 8707809033486695284744) (lf 131405532717255) (lf 131405532717255)) (node (lf 8121147447) (lf 8707746009480191049784) (lf 8121147447) (lf 8121147447))) (node (node (lf 85771370446980) (lf 756688305382555672) (lf 85771370446980) (lf 85771370446980)) (node (lf 11142328850567594819598) (lf 122604674252808) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 999917328870719638) (lf 7453376395475658784780) (lf 999917328870719638) (lf 999917328870719638)) (lf 1958079)) (node (node (lf 117108257235077) (lf 7084387479601361141788) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953526455) (lf 1564732) (lf 12953526455) (lf 12953526455)) (node (lf 1876163) (lf 120957285662756) (lf 1876163) (lf 1876163)) (lf 3178809)) (node (node (lf 121506572230805) (lf 102259682132012) (lf 121506572230805) (lf 121506572230805)) (node (lf 1614019) (lf 6567671468958578475016) (lf 1614019) (lf 1614019)) (node (lf 9224444023324234301610) (lf 108863597101106) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3178869)))) (node (node (node (node (lf 548869) (lf 837759150552727568) (lf 548869) (lf 548869)) (node (lf 1826977) (lf 16912449580) (lf 1826977) (lf 1826977)) (node (lf 15503909063) (lf 6789140484234552836104) (lf 15503909063) (lf 15503909063)) (node (lf 138554371817700) (lf 950332) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 9731907719) (lf 14228676692) (lf 9731907719) (lf 9731907719)) (node (lf 31338833174537) (lf 1135024762163740748) (lf 31338833174537) (lf 31338833174537)) (node (lf 133605361361107) (lf 91268860657676) (lf 133605361361107) (lf 133605361361107)) (node (lf 8389615707) (lf 108857020432444) (lf 8389615707) (lf 8389615707))) (node (node (lf 44531361882121) (lf 100065759117336) (lf 44531361882121) (lf 44531361882121)) (node (lf 133603213598867) (lf 14966489108) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510733439131) (lf 8117333085738890510356) (lf 121510733439131) (lf 121510733439131)) (lf 3326211)) (node (node (lf 1253401) (lf 117658213859356) (lf 1253401) (lf 1253401)) (node (lf 102816351084699) (lf 1004410480989077554) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876165) (lf 909817292467552292) (lf 1876165) (lf 1876165)) (lf 3162439))) (node (node (node (lf 1597579) (lf 878301993364799516) (lf 1597579) (lf 1597579)) (node (lf 4362346521) (lf 105565330604086) (lf 4362346521) (lf 4362346521)) (node (lf 1053955576127045770) (lf 120955406614536) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129856946257) (lf 14093533264) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 2885787659) (lf 85771570872336) (lf 2885787659) (lf 2885787659)) (node (lf 25841543503883) (lf 136353669906516) (lf 25841543503883) (lf 25841543503883)) (node (lf 64327135158293) (lf 120955675049996) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329235005) (lf 8117477227315245695044) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5570207763) (lf 7896134288639582126104) (lf 5570207763) (lf 5570207763)) (node (lf 93696104730989123407855638) (lf 122606552842276) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718491165) (lf 7748461254658811691028) (lf 68725718491165) (lf 68725718491165)) (lf 3473693)) (node (node (lf 828746454143238280) (lf 7822257249148155150376) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 68723839311901) (lf 1062972119954849848) (lf 68723839311901) (lf 68723839311901)) (node (lf 16175128745) (lf 129753513033766) (lf 16175128745) (lf 16175128745)) (lf 3342673))) (node (node (node (lf 11074084997) (lf 105564055535660) (lf 11074084997) (lf 11074084997)) (node (lf 1400995) (lf 9298023806540972556346) (lf 1400995) (lf 1400995)) (node (lf 59929625501773) (lf 8707691939896383438856) (lf 59929625501773) (lf 59929625501773)) (node (lf 16577880275) (lf 945853783786258482) (lf 16577880275) (lf 16577880275))) (node (node (lf 42333143965709) (lf 138548129792016) (lf 42333143965709) (lf 42333143965709)) (node (lf 59926403964941) (lf 1004384089891045384) (lf 59926403964941) (lf 59926403964941)) (node (lf 120960574963860) (lf 76971183144972) (lf 120960574963860) (lf 120960574963860)) (node (lf 2105591) (lf 945866980207509578) (lf 2105591) (lf 2105591))) (node (node (lf 10182981046450943836164) (lf 7084306414808068325404) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35737953558569) (lf 122606687518758) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827023) (lf 8707610890496253411364) (lf 1827023) (lf 1827023)) (lf 3260715)) (node (node (lf 1286173) (lf 119858042454056) (lf 1286173) (lf 1286173)) (node (lf 11806492703664705601568) (lf 1062972121162809418) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315742795) (lf 120957688315946) (lf 7315742795) (lf 7315742795)) (lf 3514795))) (node (node (node (lf 13355786375) (lf 1080971125167358006) (lf 13355786375) (lf 13355786375)) (node (lf 88859811120682653817520134) (lf 9298113881832055013440) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1071978770998050958) (lf 6272559594774731063308) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16712130775) (lf 8117477220718175928376) (lf 16712130775) (lf 16712130775))) (node (node (lf 5301739535) (lf 9297915701458217795608) (lf 5301739535) (lf 5301739535)) (node (lf 131403384938639) (lf 14966423564) (lf 131403384938639) (lf 131403384938639)) (node (lf 8120885333) (lf 8117477196528920117260) (lf 8120885333) (lf 8120885333)) (lf 8658067569)) (node (node (lf 14295474325) (lf 9150422815860589019164) (lf 14295474325) (lf 14295474325)) (node (lf 106115288719529) (lf 14966882372) (lf 106115288719529) (lf 106115288719529)) (node (lf 1892547) (lf 7231952429390097743908) (lf 1892547) (lf 1892547)) (lf 3522875)) (node (node (lf 121506840682637) (lf 105558217064492) (lf 121506840682637) (lf 121506840682637)) (node (lf 1613893) (lf 7453115184498247565320) (lf 1613893) (lf 1613893)) (node (lf 68727060930637) (lf 11946328114) (lf 68727060930637) (lf 68727060930637)) (lf 3309941)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878287699444989976) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1826971) (lf 11677564974) (lf 1826971) (lf 1826971)) (node (lf 13356277897) (lf 8707610875103090622472) (lf 13356277897) (lf 13356277897)) (node (lf 7449731119) (lf 115461874925636) (lf 7449731119) (lf 7449731119))) (node (node (lf 84122371432581) (lf 16107462768) (lf 84122371432581) (lf 84122371432581)) (node (lf 1333096278779002888) (lf 16912449612) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 8043744303020015894674) (lf 93467883945996) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980599019) (lf 115454224498748) (lf 16980599019) (lf 16980599019))) (node (node (lf 10035389081661512728584) (lf 837753098675372056) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 12013838485) (lf 1004410478975811604) (lf 12013838485) (lf 12013838485)) (node (lf 9224371956933029609626) (lf 107762072190996) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3293449)) (node (node (lf 2214797321) (lf 138548935098396) (lf 2214797321) (lf 2214797321)) (node (lf 1126004372998078634) (lf 1004418177570586674) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15369543845) (lf 90167738761252) (lf 15369543845) (lf 15369543845)) (lf 3293511))) (node (node (node (lf 872488965) (lf 10940022812) (lf 872488965) (lf 872488965)) (node (lf 12953329821) (lf 12214435894) (lf 12953329821) (lf 12953329821)) (node (lf 51132727140427) (lf 7231925392399170682888) (lf 51132727140427) (lf 51132727140427)) (node (lf 1657386792662171728) (lf 129756465823826) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 9597722763) (lf 9664036880) (lf 9597722763) (lf 9597722763)) (node (lf 129205167055019) (lf 131955757547606) (lf 129205167055019) (lf 129205167055019)) (node (lf 7852433477) (lf 801717704855011340) (lf 7852433477) (lf 7852433477)) (node (lf 114852675792886373586534460) (lf 1062957271447371844) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12013707411) (lf 9150539907251877609496) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669491) (lf 122606553006116) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103053717661) (lf 81369229656084) (lf 139103053717661) (lf 139103053717661)) (lf 3490079)) (node (node (lf 6107144219) (lf 105564391079976) (lf 6107144219) (lf 6107144219)) (node (lf 516155) (lf 1004418178778546244) (lf 516155) (lf 516155)) (node (lf 1974501) (lf 891803990382575654) (lf 1974501) (lf 1974501)) (lf 3342675))) (node (node (node (lf 11074183301) (lf 1335340) (lf 11074183301) (lf 11074183301)) (node (lf 55528357437477) (lf 116560715481146) (lf 55528357437477) (lf 55528357437477)) (node (lf 51132458639373) (lf 7453367386077380771848) (lf 51132458639373) (lf 51132458639373)) (node (lf 16309182643) (lf 909828284765143096) (lf 16309182643) (lf 16309182643))) (node (node (lf 81000834017453136196747268) (lf 7084252369413516525592) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 59927477723149) (lf 12818907144) (lf 59927477723149) (lf 59927477723149)) (node (lf 1761367) (lf 76973599064076) (lf 1761367) (lf 1761367)) (node (lf 2056439) (lf 1062970465587003472) (lf 2056439) (lf 2056439))) (node (node (lf 117108257235091) (lf 954848888547016732) (lf 117108257235091) (lf 117108257235091)) (node (lf 66524279136297) (lf 909832139498405930) (lf 66524279136297) (lf 66524279136297)) (node (lf 876647) (lf 8117333094534983532580) (lf 876647) (lf 876647)) (lf 3359023)) (node (node (lf 33537050976269) (lf 95662612267052) (lf 33537050976269) (lf 33537050976269)) (node (lf 1153027620231119008) (lf 14966227024) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16846266603) (lf 990885382684377130) (lf 16846266603) (lf 16846266603)) (lf 3244397))) (node (node (node (lf 13355901063) (lf 12483584058) (lf 13355901063) (lf 13355901063)) (node (lf 100616656707719) (lf 136352327729216) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535523155985) (lf 7453151215494289850380) (lf 44535523155985) (lf 44535523155985)) (node (lf 16577781975) (lf 1062950674377605176) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731956875) (lf 864774695634173976) (lf 9731956875) (lf 9731956875)) (node (lf 1071961176664227982) (lf 1004410478438940684) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 189124053745748) (lf 76973599227916) (lf 189124053745748) (lf 189124053745748)) (lf 8657969217)) (node (node (lf 3691192343) (lf 105563585773596) (lf 3691192343) (lf 3691192343)) (node (lf 12953526425) (lf 14966931530) (lf 12953526425) (lf 12953526425)) (node (lf 1925283) (lf 828752499174735908) (lf 1925283) (lf 1925283)) (lf 3408193)) (node (node (lf 990879889489084556) (lf 116553870311468) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11953940565910645915652) (lf 630578722407284744) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 68726792233005) (lf 111063023042616) (lf 68726792233005) (lf 68726792233005)) (lf 3449251)))) (node (node (node (node (lf 1335429) (lf 878307490654584856) (lf 1335429) (lf 1335429)) (node (lf 1564815) (lf 117659421818926) (lf 1564815) (lf 1564815)) (node (lf 1663051) (lf 8707628889501600137224) (lf 1663051) (lf 1663051)) (node (lf 16175194287) (lf 13288210502) (lf 16175194287) (lf 16175194287))) (node (node (lf 10268778629) (lf 16913031292) (lf 10268778629) (lf 10268778629)) (node (lf 11342766217) (lf 116562057658446) (lf 11342766217) (lf 11342766217)) (node (lf 1744981) (lf 97865930522636) (lf 1744981) (lf 1744981)) (node (lf 16846315707) (lf 990907372917112892) (lf 16846315707) (lf 16846315707))) (node (node (lf 720655664502898824) (lf 864774696439644184) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12349489300) (lf 1062972117538930708) (lf 12349489300) (lf 12349489300)) (node (lf 68725718605909) (lf 129752305074196) (lf 68725718605909) (lf 68725718605909)) (lf 3457297)) (node (node (lf 101715094462601) (lf 11274649640) (lf 101715094462601) (lf 101715094462601)) (node (lf 35738222026797) (lf 882810542673657912) (lf 35738222026797) (lf 35738222026797)) (node (lf 1892551) (lf 765703200144965670) (lf 1892551) (lf 1892551)) (lf 3244363))) (node (node (node (lf 1409392645) (lf 1116982328255512604) (lf 1409392645) (lf 1409392645)) (node (lf 864779649611399312) (lf 117659958689846) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 59928551710789) (lf 8117369107938839773192) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175194349) (lf 15838642284) (lf 16175194349) (lf 16175194349))) (node (node (lf 11476787339) (lf 9664299024) (lf 11476787339) (lf 11476787339)) (node (lf 1053937981793255562) (lf 136354072559706) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 51132995510293) (lf 7231952416195958210572) (lf 51132995510293) (lf 51132995510293)) (node (lf 140754468946140) (lf 945863681672626244) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 12013756563) (lf 131951596797976) (lf 12013756563) (lf 12013756563)) (node (lf 100617327796375) (lf 1004396186532397094) (lf 100617327796375) (lf 100617327796375)) (node (lf 138553297944732) (lf 7748515297854340235284) (lf 138553297944732) (lf 138553297944732)) (lf 3227941)) (node (node (lf 12550643867) (lf 11274911784) (lf 12550643867) (lf 12550643867)) (node (lf 1564859) (lf 1004418178912763974) (lf 1564859) (lf 1564859)) (node (lf 1876137) (lf 1062940778772955174) (lf 1876137) (lf 1876137)) (lf 3342681))) (node (node (node (lf 1105927) (lf 136352529055788) (lf 1105927) (lf 1105927)) (node (lf 10773348923200854310916) (lf 954868679756578880) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1695823) (lf 882780301540491272) (lf 1695823) (lf 1695823)) (node (lf 13724936101522781798484) (lf 7453367412465659838520) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 702640716170477700) (lf 9297861658262689251352) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 25841409253391) (lf 1004403881100640264) (lf 25841409253391) (lf 25841409253391)) (node (lf 5839052823) (lf 7748515293456293724172) (lf 5839052823) (lf 5839052823)) (lf 2023663)) (node (node (lf 86321931657349) (lf 6863008536317934354460) (lf 86321931657349) (lf 86321931657349)) (node (lf 66524816023577) (lf 12819251250) (lf 66524816023577) (lf 66524816023577)) (node (lf 106994141370981130044981282) (lf 107763145932836) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309875)) (node (node (lf 85837127663781805736280076) (lf 100060658843692) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 565315) (lf 122609640308818) (lf 565315) (lf 565315)) (node (lf 16040943787) (lf 8707854088174666743850) (lf 16040943787) (lf 16040943787)) (lf 3457393))) (node (node (node (lf 22541666230281) (lf 1116999922857476160) (lf 22541666230281) (lf 22541666230281)) (node (lf 6715398561535624495238) (lf 13825065036) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1513271052884082704) (lf 6789140486433576091660) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 2039929) (lf 8707854095871248138296) (lf 2039929) (lf 2039929))) (node (node (lf 11745222795) (lf 1134990677302935576) (lf 11745222795) (lf 11745222795)) (node (lf 11289920815357025861650) (lf 1004418175020449804) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1794139) (lf 90169885884436) (lf 1794139) (lf 1794139)) (lf 17249018049)) (node (node (lf 12282175639) (lf 981870486714155036) (lf 12282175639) (lf 12282175639)) (node (lf 16711622809) (lf 14966997074) (lf 16711622809) (lf 16711622809)) (node (lf 8929278100447367282850) (lf 8707745998485074772004) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522881)) (node (node (lf 270351) (lf 136347495530540) (lf 270351) (lf 270351)) (node (lf 1630279) (lf 6567707497755597504520) (lf 1630279) (lf 1630279)) (node (lf 110016824868412175078228012) (lf 12348981304) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3416479))))) (node (node (node (node (node (lf 90117) (lf 3506559) (lf 90117) (lf 90117)) (node (lf 1319063) (lf 14362001452) (lf 1319063) (lf 1319063)) (node (lf 14430101703) (lf 8707529810309797806088) (lf 14430101703) (lf 14430101703)) (node (lf 1135039063399416036) (lf 14093533244) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9740061028098951421956) (lf 13826023502) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1384489) (lf 1135023662652096588) (lf 1384489) (lf 1384489)) (node (lf 120410953392339) (lf 738667310071709708) (lf 120410953392339) (lf 120410953392339)) (node (lf 140754200477880) (lf 1062957271447273532) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 7600842263877932630150) (lf 6863008534118911098904) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16308986035) (lf 1004393986301149204) (lf 16308986035) (lf 16308986035)) (node (lf 104576584825607806998102042) (lf 93468420816916) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3219847)) (node (node (lf 14429642887) (lf 8855392004271011168284) (lf 14429642887) (lf 14429642887)) (node (lf 32439015923739) (lf 1826932) (lf 32439015923739) (lf 32439015923739)) (node (lf 7852564517) (lf 909817290051633188) (lf 7852564517) (lf 7852564517)) (lf 3260741))) (node (node (node (lf 1597575) (lf 878294296783290396) (lf 1597575) (lf 1597575)) (node (lf 2214830097) (lf 9150422830154240180278) (lf 2214830097) (lf 2214830097)) (node (lf 129207314768011) (lf 108860778528776) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040714415) (lf 120959835799626) (lf 16040714415) (lf 16040714415))) (node (node (lf 1138699) (lf 8855121781696298680336) (lf 1138699) (lf 1138699)) (node (lf 828755251310133384) (lf 117661971955796) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 64327672045651) (lf 111060070252556) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727732084845) (lf 891820486144081988) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 87970662154376) (lf 963853888912982040) (lf 87970662154376) (lf 87970662154376)) (node (lf 31339772796967) (lf 1004400584444756004) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718556749) (lf 828743699323617300) (lf 68725718556749) (lf 68725718556749)) (lf 3277077)) (node (node (lf 6789122479188201341064) (lf 9150404808059149271080) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 68723570860061) (lf 122607895183416) (lf 68723570860061) (lf 68723570860061)) (node (lf 16577781927) (lf 111061815083046) (lf 16577781927) (lf 16577781927)) (lf 3539279))) (node (node (node (lf 4630814725) (lf 13087604776) (lf 4630814725) (lf 4630814725)) (node (lf 417827) (lf 7822284280641524072506) (lf 417827) (lf 417827)) (node (lf 51132727140421) (lf 7453313342881852227592) (lf 51132727140421) (lf 51132727140421)) (node (lf 7852679219) (lf 8707746006181656166450) (lf 7852679219) (lf 7852679219))) (node (node (lf 1155085) (lf 117657408552976) (lf 1155085) (lf 1155085)) (node (lf 59926403964965) (lf 9298276037806919712880) (lf 59926403964965) (lf 59926403964965)) (node (lf 117112149942421) (lf 828739305035202572) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007679) (lf 8117513257211776352326) (lf 1007679) (lf 1007679))) (node (node (lf 83418980732527781374738436) (lf 9298275989428408090648) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076653869361651826838) (lf 1004411579695415334) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778319) (lf 747687702123823140) (lf 778319) (lf 778319)) (lf 3375401)) (node (node (lf 14698111115) (lf 9150539916047970631720) (lf 14698111115) (lf 14698111115)) (node (lf 11806208975238779568160) (lf 1004418179181199434) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925227) (lf 108863060230186) (lf 1925227) (lf 1925227)) (lf 3490139))) (node (node (node (lf 9597689991) (lf 927848737836482614) (lf 9597689991) (lf 9597689991)) (node (lf 30239724216359) (lf 113262583201856) (lf 30239724216359) (lf 30239724216359)) (node (lf 113813078204559) (lf 945830696323792904) (lf 113813078204559) (lf 113813078204559)) (node (lf 7986667575) (lf 882806689819557944) (lf 7986667575) (lf 7986667575))) (node (node (lf 85771571798148) (lf 7822176175558769311768) (lf 85771571798148) (lf 85771571798148)) (node (lf 96218744414351) (lf 1004384090159480844) (lf 96218744414351) (lf 96218744414351)) (node (lf 1108007568553951382) (lf 8707754992490189996044) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 9445859000902036996286)) (node (node (lf 14295441557) (lf 837755297698627612) (lf 14295441557) (lf 14295441557)) (node (lf 12416639145) (lf 778300) (lf 12416639145) (lf 12416639145)) (node (lf 1876131) (lf 129753378816036) (lf 1876131) (lf 1876131)) (lf 3309881)) (node (node (lf 121506572230797) (lf 954865381221548076) (lf 121506572230797) (lf 121506572230797)) (node (lf 1630403) (lf 6789032397843495747592) (lf 1630403) (lf 1630403)) (node (lf 1941613) (lf 111062620389426) (lf 1941613) (lf 1941613)) (lf 3195253)))) (node (node (node (node (lf 90119) (lf 10939924496) (lf 90119) (lf 90119)) (node (lf 1269911) (lf 1117024657037197356) (lf 1269911) (lf 1269911)) (node (lf 14430036103) (lf 738665111048454152) (lf 14430036103) (lf 14430036103)) (node (lf 138554573168868) (lf 108864805060676) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 92919001325703) (lf 14362894422) (lf 92919001325703) (lf 92919001325703)) (node (lf 31338833158153) (lf 14630469708) (lf 31338833158153) (lf 31338833158153)) (node (lf 120410819158163) (lf 7231871351402665394188) (lf 120410819158163) (lf 120410819158163)) (node (lf 8389615675) (lf 945864778902454332) (lf 8389615675) (lf 8389615675))) (node (node (lf 10035172900632860393480) (lf 9150404799263056248856) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 8929061901273685835922) (lf 1004400583371014164) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029675210) (lf 97866467393556) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3178761)) (node (node (lf 31337759285257) (lf 119857237147676) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001260109995) (lf 1004411580500721714) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876133) (lf 945846087204864036) (lf 1876133) (lf 1876133)) (lf 3211591))) (node (node (node (lf 1335443) (lf 837759151358033948) (lf 1335443) (lf 1335443)) (node (lf 4362346513) (lf 9150449851752004452406) (lf 4362346513) (lf 4362346513)) (node (lf 1053962173196812426) (lf 129751499767816) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 70926084186193) (lf 14764703824) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 5033271307) (lf 756683905188560912) (lf 5033271307) (lf 5033271307)) (node (lf 90068884478223274941366282) (lf 138552693194836) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6241820741) (lf 129751768203276) (lf 6241820741) (lf 6241820741)) (node (lf 68726792364093) (lf 8707773037675025088580) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5570453523) (lf 113259898847256) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407757334) (lf 1004410480049553444) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103053766869) (lf 8707691946493453205524) (lf 139103053766869) (lf 139103053766869)) (lf 3490077)) (node (node (lf 828750302635278472) (lf 9297996775047603634216) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 68723570745373) (lf 105015709433912) (lf 68723570745373) (lf 68723570745373)) (node (lf 2040039) (lf 11141021734) (lf 2040039) (lf 2040039)) (lf 3162451))) (node (node (node (lf 10000375941) (lf 10939367468) (lf 10000375941) (lf 10000375941)) (node (lf 1466531) (lf 954865381221695546) (lf 1466531) (lf 1466531)) (node (lf 51132727140365) (lf 828737106011947016) (lf 51132727140365) (lf 51132727140365)) (node (lf 16577880243) (lf 990889780731052082) (lf 16577880243) (lf 16577880243))) (node (node (lf 42334217707533) (lf 702645107706527768) (lf 42334217707533) (lf 42334217707533)) (node (lf 33538124849165) (lf 860277697908342792) (lf 33538124849165) (lf 33538124849165)) (node (lf 117112082825364) (lf 945832893065166860) (lf 117112082825364) (lf 117112082825364)) (node (lf 2105583) (lf 8707854105766852788298) (lf 2105583) (lf 2105583))) (node (node (lf 10182981046451145187332) (lf 92369446043676) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 35737953558553) (lf 12819185706) (lf 35737953558553) (lf 35737953558553)) (node (lf 843877) (lf 93469494558756) (lf 843877) (lf 843877)) (lf 3375405)) (node (node (lf 15944730714125) (lf 131952670539816) (lf 15944730714125) (lf 15944730714125)) (node (lf 11806492703664705568800) (lf 122609103437898) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315742763) (lf 129753781469226) (lf 7315742763) (lf 7315742763)) (lf 3162467))) (node (node (node (lf 11208351879) (lf 1116999922186387510) (lf 11208351879) (lf 11208351879)) (node (lf 100617059377319) (lf 117660629778496) (lf 100617059377319) (lf 100617059377319)) (node (lf 1071978770998018190) (lf 81373255860236) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16712130743) (lf 8707773031077955321912) (lf 16712130743) (lf 16712130743))) (node (node (lf 5301723147) (lf 783709901133545496) (lf 5301723147) (lf 5301723147)) (node (lf 855780147877691534) (lf 1004400582834143244) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5839167513) (lf 8707773006888699510796) (lf 5839167513) (lf 5839167513)) (lf 8658067521)) (node (node (lf 14295408773) (lf 9297996768450533867548) (lf 14295408773) (lf 14295408773)) (node (lf 106115288719513) (lf 13289119814) (lf 106115288719513) (lf 106115288719513)) (node (lf 1892515) (lf 828752496758816804) (lf 1892515) (lf 1892515)) (lf 3277117)) (node (node (lf 121506572181645) (lf 954868679756480556) (lf 121506572181645) (lf 121506572181645)) (node (lf 11953940565911115702338) (lf 630578719991365640) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 68727060930605) (lf 12348522552) (lf 68727060930605) (lf 68727060930605)) (lf 3342709)))) (node (node (node (node (lf 1106053) (lf 89620398571544) (lf 1106053) (lf 1106053)) (node (lf 1237135) (lf 116559910174766) (lf 1237135) (lf 1237135)) (node (lf 1630345) (lf 93467615510536) (lf 1630345) (lf 1630345)) (node (lf 16175194347) (lf 120959433146436) (lf 16175194347) (lf 16175194347))) (node (node (lf 92918464454789) (lf 16107724912) (lf 92918464454789) (lf 92918464454789)) (node (lf 101716168335525) (lf 1117024657037197388) (lf 101716168335525) (lf 101716168335525)) (node (lf 8929188018558074372242) (lf 7305676342096147333132) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980599003) (lf 120952453726268) (lf 16980599003) (lf 16980599003))) (node (node (lf 10035389081661512712200) (lf 102264782405656) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 12416491669) (lf 1004413777510744084) (lf 12416491669) (lf 12416491669)) (node (lf 9224371956382669815962) (lf 111060607123476) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3326217)) (node (node (lf 3825410057) (lf 819747494782402600) (lf 3825410057) (lf 3825410057)) (node (lf 1126004372998078618) (lf 1062972119552196658) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6912794663) (lf 945846089486581796) (lf 6912794663) (lf 6912794663)) (lf 3342663))) (node (node (node (lf 1409359877) (lf 13087506460) (lf 1409359877) (lf 1409359877)) (node (lf 10805780625) (lf 1116992771199696950) (lf 10805780625) (lf 10805780625)) (node (lf 59928820162635) (lf 7305712368694143107080) (lf 59928820162635) (lf 59928820162635)) (node (lf 13577380161132323242064) (lf 14093811794) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 10403029131) (lf 105562780467216) (lf 10403029131) (lf 10403029131)) (node (lf 129204361715851) (lf 136353804124246) (lf 129204361715851) (lf 129204361715851)) (node (lf 5704818709) (lf 7748434228663000907788) (lf 5704818709) (lf 5704818709)) (node (lf 139105067180253) (lf 107759924805700) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14161191059) (lf 9298113859841822457880) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 1004418176631062564) (lf 101717107859607) (lf 101717107859607)) (node (lf 138553297944788) (lf 81371645575188) (lf 138553297944788) (lf 138553297944788)) (lf 3522847)) (node (node (lf 6107389979) (lf 9150449844055423057960) (lf 6107389979) (lf 6107389979)) (node (lf 516151) (lf 107764958265412) (lf 516151) (lf 516151)) (node (lf 16175112361) (lf 990883183661121574) (lf 16175112361) (lf 16175112361)) (lf 3178841))) (node (node (node (lf 13221666949) (lf 1597484) (lf 13221666949) (lf 13221666949)) (node (lf 10773348923201055662114) (lf 9298113878533520130106) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 59928551661581) (lf 7748515291257270468616) (lf 59928551661581) (lf 59928551661581)) (node (lf 1126035163082014898) (lf 101160438956088) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 81000834017453136398098436) (lf 7822122132363240767512) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11068532865973856059404) (lf 14966390792) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 5839151175) (lf 7305793435686459179020) (lf 5839151175) (lf 5839151175)) (node (lf 2056431) (lf 120954064437328) (lf 2056431) (lf 2056431))) (node (node (lf 10537312403) (lf 10469343260) (lf 10537312403) (lf 10537312403)) (node (lf 66524279136281) (lf 105014769614890) (lf 66524279136281) (lf 66524279136281)) (node (lf 942183) (lf 97867541135396) (lf 942183) (lf 942183)) (lf 3408175)) (node (node (lf 51129237020685) (lf 11677319212) (lf 51129237020685) (lf 51129237020685)) (node (lf 140750441922720) (lf 990907379560972370) (lf 140750441922720) (lf 140750441922720)) (node (lf 15906726091) (lf 8707755008982864412714) (lf 15906726091) (lf 15906726091)) (lf 3309933))) (node (node (node (lf 13356032135) (lf 13087752250) (lf 13356032135) (lf 13356032135)) (node (lf 127005875314855) (lf 138551351017536) (lf 127005875314855) (lf 127005875314855)) (node (lf 62127843434513) (lf 666609716033650700) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577781943) (lf 101162855039032) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731956871) (lf 83567984345112) (lf 9731956871) (lf 9731956871)) (node (lf 8781505959233624260750) (lf 909832137485139980) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 189121772027928) (lf 8707809035685718540300) (lf 189121772027928) (lf 189121772027928)) (lf 17249050873)) (node (node (lf 5838921751) (lf 9150449837458353291292) (lf 5838921751) (lf 5838921751)) (node (lf 16711688377) (lf 1564752) (lf 16711688377) (lf 16711688377)) (node (lf 1990851) (lf 990882084149493796) (lf 1990851) (lf 1990851)) (lf 3440961)) (node (node (lf 990878240020267148) (lf 117653516156972) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 97926681115943859833552900) (lf 6051198663690790535176) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 110016824881924623630630988) (lf 12348686392) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 10939990040) (lf 1597573) (lf 1597573)) (node (lf 1826959) (lf 136351119769646) (lf 1826959) (lf 1826959)) (node (lf 50033081294923) (lf 97865662087176) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943823) (lf 120959567364166) (lf 16040943823) (lf 16040943823))) (node (node (lf 10268844169) (lf 1117024662070427760) (lf 10268844169) (lf 10268844169)) (node (lf 101716168319113) (lf 117661569302606) (lf 101716168319113) (lf 101716168319113)) (node (lf 6241820755) (lf 101164465455116) (lf 6241820755) (lf 6241820755)) (node (lf 16846250203) (lf 115456506216508) (lf 16846250203) (lf 16846250203))) (node (node (lf 720655664502898824) (lf 105563317338136) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 101167016476820) (lf 122605479559188) (lf 101167016476820) (lf 101167016476820)) (node (lf 51133398294557) (lf 9933062164) (lf 51133398294557) (lf 51133398294557)) (lf 3490065)) (node (node (lf 88520954912905) (lf 1116985074618040360) (lf 88520954912905) (lf 88520954912905)) (node (lf 35738222026781) (lf 1004410481391730744) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892519) (lf 101166210285606) (lf 1892519) (lf 1892519)) (lf 3490125))) (node (node (node (lf 2483134469) (lf 1135014318951071772) (lf 2483134469) (lf 2483134469)) (node (lf 1335331) (lf 131953610063926) (lf 1335331) (lf 1335331)) (node (lf 42336231399437) (lf 8707664918298619166728) (lf 42336231399437) (lf 42336231399437)) (node (lf 17248952557) (lf 97861904072754) (lf 17248952557) (lf 17248952557))) (node (node (lf 11476885643) (lf 1116971880478769168) (lf 11476885643) (lf 11476885643)) (node (lf 1053944578863022218) (lf 138553095848026) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 64327672045589) (lf 7453313345080875483148) (lf 64327672045589) (lf 64327672045589)) (node (lf 139105000063196) (lf 8707854102468317904964) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 14161240211) (lf 136349643374616) (lf 14161240211) (lf 14161240211)) (node (lf 135801968418983) (lf 12819152934) (lf 135801968418983) (lf 135801968418983)) (node (lf 138553297895580) (lf 8707745989688981749780) (lf 138553297895580) (lf 138553297895580)) (lf 3260709)) (node (node (lf 14698127515) (lf 1116985074618302504) (lf 14698127515) (lf 14698127515)) (node (lf 1564855) (lf 990900782491205702) (lf 1564855) (lf 1564855)) (node (lf 2040049) (lf 945847188998209574) (lf 2040049) (lf 2040049)) (lf 3359067))) (node (node (node (lf 2617319431) (lf 138549404860460) (lf 2617319431) (lf 2617319431)) (node (lf 11342749829) (lf 12885524544) (lf 11342749829) (lf 11342749829)) (node (lf 44535523139655) (lf 8707754990291166740488) (lf 44535523139655) (lf 44535523139655)) (node (lf 13724936103172250566740) (lf 882806687403638840) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 702640716170477700) (lf 756688303235072024) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 61026049810471) (lf 1004410478170505224) (lf 61026049810471) (lf 61026049810471)) (node (lf 135804116164807) (lf 8117450174931155845132) (lf 135804116164807) (lf 135804116164807)) (lf 2023647)) (node (node (lf 10537345173) (lf 7084369465202851627036) (lf 10537345173) (lf 10537345173)) (node (lf 66524279021593) (lf 14966734898) (lf 66524279021593) (lf 66524279021593)) (node (lf 1892581) (lf 108862657576996) (lf 1892581) (lf 1892581)) (lf 3359031)) (node (node (lf 85837127663780156267462668) (lf 12214255660) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 581699) (lf 129757338304620) (lf 581699) (lf 581699)) (node (lf 16846250187) (lf 101167015591986) (lf 16846250187) (lf 16846250187)) (lf 3482023))) (node (node (node (lf 9739988966106397196292) (lf 116561319460940) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8486322024707362447522) (lf 963886874261880908) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1728595) (lf 738667308729532428) (lf 1728595) (lf 1728595)) (node (lf 8121131065) (lf 1062950674914705464) (lf 8121131065) (lf 8121131065))) (node (node (lf 13892706443) (lf 6715398552731947221016) (lf 13892706443) (lf 13892706443)) (node (lf 12550856883) (lf 1062972117002059788) (lf 12550856883) (lf 12550856883)) (node (lf 51133398278219) (lf 6789140490831622602772) (lf 51133398278219) (lf 51133398278219)) (lf 17248952513)) (node (node (lf 14429659287) (lf 10469605404) (lf 14429659287) (lf 14429659287)) (node (lf 136902151184537) (lf 14765514844) (lf 136902151184537) (lf 136902151184537)) (node (lf 7852630117) (lf 882795694703280164) (lf 7852630117) (lf 7852630117)) (lf 3547567)) (node (node (lf 221199) (lf 138546787221548) (lf 221199) (lf 221199)) (node (lf 12027736550504854511682) (lf 666607515668217864) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 110016824881924623227781164) (lf 13153894460) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3506557))))) (node (node (node (node (node (lf 155653) (lf 10939293740) (lf 155653) (lf 155653)) (node (lf 1319055) (lf 16107044908) (lf 1319055) (lf 1319055)) (node (lf 15503843527) (lf 666607519426314248) (lf 15503843527) (lf 15503843527)) (node (lf 131957302051044) (lf 14764703804) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 84122371432583) (lf 1117005970372755534) (lf 84122371432583) (lf 84122371432583)) (node (lf 31338833174565) (lf 14362001484) (lf 31338833174565) (lf 31338833174565)) (node (lf 133605092925651) (lf 7748371178268217606156) (lf 133605092925651) (lf 133605092925651)) (node (lf 2056315) (lf 107759924707388) (lf 2056315) (lf 2056315))) (node (node (lf 1187857) (lf 7084369463003828371480) (lf 1187857) (lf 1187857)) (node (lf 102816619585683) (lf 860280997248581652) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510733439179) (lf 7231889370199221420052) (lf 121510733439179) (lf 121510733439179)) (lf 3285391)) (node (node (lf 14429905047) (lf 9150539909450900865052) (lf 14429905047) (lf 14429905047)) (node (lf 67623924949035) (lf 1004403883919212594) (lf 67623924949035) (lf 67623924949035)) (node (lf 6778560549) (lf 7748542328248197529636) (lf 6778560549) (lf 6778560549)) (lf 3293509))) (node (node (node (lf 1204363) (lf 89620667007004) (lf 1204363) (lf 1204363)) (node (lf 4362346525) (lf 864791189114060854) (lf 4362346525) (lf 4362346525)) (node (lf 1053962173398212802) (lf 111059801817096) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8855513644349823500462) (lf 129755928952906) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1006739467) (lf 9297843639466133225488) (lf 1006739467) (lf 1006739467)) (node (lf 1400875) (lf 9150548947436481200212) (lf 1400875) (lf 1400875)) (node (lf 64327135158341) (lf 9395896332) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727329366109) (lf 909834882237677636) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1204243) (lf 10201169944) (lf 1204243) (lf 1204243)) (node (lf 30239992635415) (lf 860288694903832612) (lf 30239992635415) (lf 30239992635415)) (node (lf 51132995575837) (lf 7231952420594004721684) (lf 51132995575837) (lf 51132995575837)) (lf 3293461)) (node (node (lf 720660063086346376) (lf 9297978760649094119464) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 35738221912093) (lf 945860937456959544) (lf 35738221912093) (lf 35738221912093)) (node (lf 15503777959) (lf 11140726822) (lf 15503777959) (lf 15503777959)) (lf 3211601))) (node (node (node (lf 9463472261) (lf 100066497314860) (lf 9463472261) (lf 9463472261)) (node (lf 1351843) (lf 105565599039546) (lf 1351843) (lf 1351843)) (node (lf 59928820162629) (lf 828737103596027912) (lf 59928820162629) (lf 59928820162629)) (node (lf 8255332403) (lf 891810588123512882) (lf 8255332403) (lf 8255332403))) (node (node (lf 15944059559947) (lf 131951059927056) (lf 15944059559947) (lf 15944059559947)) (node (lf 33538124898317) (lf 122604673818632) (lf 33538124898317) (lf 33538124898317)) (node (lf 121510330671253) (lf 882782497342455820) (lf 121510330671253) (lf 121510330671253)) (node (lf 115457138689183988937637950) (lf 1062960569982255178) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10182981046451145187346) (lf 756690502258327580) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 9076653868811560468630) (lf 1004413778718703654) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827035) (lf 7453232293481722200100) (lf 1827035) (lf 1827035)) (lf 3424553)) (node (node (lf 14698373275) (lf 9298113868637915480104) (lf 14698373275) (lf 14698373275)) (node (lf 11806492703664705601592) (lf 990902981514461258) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7449976939) (lf 111062083518506) (lf 7449976939) (lf 7449976939)) (lf 3539291))) (node (node (node (lf 10134560903) (lf 12215148598) (lf 10134560903) (lf 10134560903)) (node (lf 30239321546759) (lf 116561118134336) (lf 30239321546759) (lf 30239321546759)) (node (lf 1071978770998051014) (lf 8707854069482969071624) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16712130803) (lf 8707755016679445807160) (lf 16712130803) (lf 16712130803))) (node (node (lf 1171471) (lf 92369177608216) (lf 1171471) (lf 1171471)) (node (lf 131403384971431) (lf 1004392886252634124) (lf 131403384971431) (lf 131403384971431)) (node (lf 1108007568553853078) (lf 909804095912099852) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2105473)) (node (node (lf 10537312389) (lf 7822257242551085383708) (lf 10537312389) (lf 10537312389)) (node (lf 12416639129) (lf 1826876) (lf 12416639129) (lf 12416639129)) (node (lf 1925351) (lf 11006804004) (lf 1925351) (lf 1925351)) (lf 3391803)) (node (node (lf 88521223348365) (lf 12482723884) (lf 88521223348365) (lf 88521223348365)) (node (lf 1663171) (lf 630578718649188360) (lf 1663171) (lf 1663171)) (node (lf 68727060930667) (lf 11946033202) (lf 68727060930667) (lf 68727060930667)) (lf 3228021)))) (node (node (node (node (lf 155655) (lf 13087408144) (lf 155655) (lf 155655)) (node (lf 1269903) (lf 1135043453861691436) (lf 1269903) (lf 1269903)) (node (lf 8486466157489704943750) (lf 8707601867903835865096) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211023) (lf 111063828348996) (lf 7584211023) (lf 7584211023))) (node (node (lf 10268778631) (lf 1080981571400237142) (lf 10268778631) (lf 10268778631)) (node (lf 1333096278779019300) (lf 16107044940) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 133604958691475) (lf 747674509326467084) (lf 133604958691475) (lf 133604958691475)) (node (lf 8255135803) (lf 990900775847247932) (lf 8255135803) (lf 8255135803))) (node (node (lf 10035389073414974177288) (lf 9297978751853001097240) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12416606373) (lf 860288693830090772) (lf 12416606373) (lf 12416606373)) (node (lf 8191345281055680184474) (lf 101165002326036) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3211529)) (node (node (lf 1677893641) (lf 131951865233436) (lf 1677893641) (lf 1677893641)) (node (lf 138001260109979) (lf 1004413779524010034) (lf 138001260109979) (lf 138001260109979)) (node (lf 15906676933) (lf 990882084149657636) (lf 15906676933) (lf 15906676933)) (lf 3227975))) (node (node (node (lf 7158066364012550996100) (lf 864780749122306076) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10805813401) (lf 9298023804341949300790) (lf 10805813401) (lf 10805813401)) (node (lf 8634058124478159274122) (lf 9127755784) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132323242064) (lf 15838576720) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 2885804043) (lf 92368640737296) (lf 2885804043) (lf 2885804043)) (node (lf 90068884532266470469812234) (lf 9298239993616737894484) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7852499029) (lf 9396191244) (lf 7852499029) (lf 7852499029)) (node (lf 114852675792889672658288700) (lf 909834884653596740) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10134659219) (lf 9150512885654113337368) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957927) (lf 1004411579561197604) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733455517) (lf 828743703081713684) (lf 121510733455517) (lf 121510733455517)) (lf 3359007)) (node (node (lf 828750302635262088) (lf 864783492532666408) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 11658900734477227884572) (lf 122607895478328) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 16711999657) (lf 8707691956389057855526) (lf 16711999657) (lf 16711999657)) (lf 3277139))) (node (node (node (lf 11074117765) (lf 117658683621420) (lf 11074117765) (lf 11074117765)) (node (lf 1351717) (lf 12482871354) (lf 1351717) (lf 1351717)) (node (lf 59928820162573) (lf 990866690986704904) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846315731) (lf 97864320155698) (lf 16846315731) (lf 16846315731))) (node (node (lf 42334217805837) (lf 6715317487938654404632) (lf 42334217805837) (lf 42334217805837)) (node (lf 59927477723173) (lf 1004392885984198664) (lf 59927477723173) (lf 59927477723173)) (node (lf 990909030104334484) (lf 990868890009960460) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2105567) (lf 1062960570519355466) (lf 2105567) (lf 2105567))) (node (node (lf 86321931657363) (lf 9297915703657241051164) (lf 86321931657363) (lf 86321931657363)) (node (lf 66524816023607) (lf 1004400584847409194) (lf 66524816023607) (lf 66524816023607)) (node (lf 876645) (lf 7305676355290286866468) (lf 876645) (lf 876645)) (lf 3391789)) (node (node (lf 18143888187405) (lf 136350717116456) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115624272032) (lf 122609640030288) (lf 106115624272032) (lf 106115624272032)) (node (lf 7181262891) (lf 7231952432688632627242) (lf 7181262891) (lf 7181262891)) (lf 3309923))) (node (node (node (lf 13355835527) (lf 1135014320695902262) (lf 13355835527) (lf 13355835527)) (node (lf 96218610196615) (lf 119859653066816) (lf 96218610196615) (lf 96218610196615)) (node (lf 8781650092016033906830) (lf 6567707499954620760076) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880279) (lf 945857082321141816) (lf 16577880279) (lf 16577880279))) (node (node (lf 5301723143) (lf 819738698689380376) (lf 5301723143) (lf 5301723143)) (node (lf 1071961176664260774) (lf 860288693293219852) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8120885273) (lf 909804098328018956) (lf 8120885273) (lf 8120885273)) (lf 8658034801)) (node (node (lf 7822122132367603810436) (lf 864776895462899740) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 136901614297241) (lf 14966898758) (lf 136901614297241) (lf 136901614297241)) (node (lf 1990891) (lf 8117396144929766834212) (lf 1990891) (lf 1990891)) (lf 3350935)) (node (node (lf 720662262378037388) (lf 12885426220) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11953868503918561476612) (lf 8117197971152999383048) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 62129722466349) (lf 107764488110136) (lf 62129722466349) (lf 62129722466349)) (lf 3252619)))) (node (node (node (node (lf 1138821) (lf 107212584615960) (lf 1138821) (lf 1138821)) (node (lf 1564823) (lf 9150539919346505515054) (lf 1564823) (lf 1564823)) (node (lf 1613961) (lf 7231889363602151653384) (lf 1613961) (lf 1613961)) (node (lf 16175194343) (lf 129755526299716) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731907717) (lf 16644595832) (lf 9731907717) (lf 9731907717)) (node (lf 11342766245) (lf 1135039055815114828) (lf 11342766245) (lf 11342766245)) (node (lf 8929206032956583854226) (lf 765688907835981836) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16980598971) (lf 129749620490300) (lf 16980598971) (lf 16980598971))) (node (node (lf 79724190736521) (lf 9150422813661565763608) (lf 79724190736521) (lf 79724190736521)) (node (lf 101167016476820) (lf 122605479264276) (lf 101167016476820) (lf 101167016476820)) (node (lf 1810525) (lf 9932767252) (lf 1810525) (lf 1810525)) (lf 3293453)) (node (node (lf 84122774184073) (lf 864783491727196200) (lf 84122774184073) (lf 84122774184073)) (node (lf 1126004372998013082) (lf 122607492825138) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1958119) (lf 8707854084876131860516) (lf 1958119) (lf 1958119)) (lf 3162443))) (node (node (node (lf 2483101701) (lf 1080953531236483100) (lf 2483101701) (lf 2483101701)) (node (lf 12953329817) (lf 116560447045686) (lf 12953329817) (lf 12953329817)) (node (lf 44535388921869) (lf 801715505831755784) (lf 44535388921869) (lf 44535388921869)) (node (lf 1657395039200723024) (lf 129757136912476) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 11476770955) (lf 954842291477512208) (lf 11476770955) (lf 11476770955)) (node (lf 837765199679471754) (lf 138552827412566) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7852433429) (lf 8117369110137863028748) (lf 7852433429) (lf 7852433429)) (node (lf 141304224653533) (lf 8117513256112264724548) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12013723795) (lf 117657945423896) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 1062972118612672548) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510666338460) (lf 7453367392674450538516) (lf 121510666338460) (lf 121510666338460)) (lf 3178789)) (node (node (lf 10537361555) (lf 9298023796645367906344) (lf 10537361555) (lf 10537361555)) (node (lf 516143) (lf 122608700784708) (lf 516143) (lf 516143)) (node (lf 2040037) (lf 882796791798988838) (lf 2040037) (lf 2040037)) (lf 3211609))) (node (node (node (lf 13221798021) (lf 131952334995500) (lf 13221798021) (lf 13221798021)) (node (lf 88255274378863047984037892) (lf 136351925076026) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 59929625468941) (lf 8117450172732132589576) (lf 59929625468941) (lf 59929625468941)) (node (lf 13724936103172250681428) (lf 990893079265771576) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 86321394720907) (lf 85772107743256) (lf 86321394720907) (lf 86321394720907)) (node (lf 11068532865973856010252) (lf 1004400582565707784) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 5839151127) (lf 7453367388276404027404) (lf 5839151127) (lf 5839151127)) (node (lf 2056415) (lf 129750157590608) (lf 2056415) (lf 2056415))) (node (node (lf 117108525670547) (lf 1116978477548273692) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737953443865) (lf 945860936517435434) (lf 35737953443865) (lf 35737953443865)) (node (lf 942187) (lf 101166076067876) (lf 942187) (lf 942187)) (lf 3457327)) (node (node (lf 51131384569877) (lf 837769590141796396) (lf 51131384569877) (lf 51131384569877)) (node (lf 1153027620231119008) (lf 1062972121699680338) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15906726059) (lf 990885382684540970) (lf 15906726059) (lf 15906726059)) (lf 3342701))) (node (node (node (lf 1122313) (lf 12886237248) (lf 1122313) (lf 1122313)) (node (lf 100617059360903) (lf 9298239982621621616704) (lf 100617059360903) (lf 100617059360903)) (node (lf 62127843418129) (lf 8707529812508821061644) (lf 62127843418129) (lf 62127843418129)) (node (lf 16577650871) (lf 8707809059874974351416) (lf 16577650871) (lf 16577650871))) (node (node (lf 11745239183) (lf 10200907800) (lf 11745239183) (lf 11745239183)) (node (lf 1466419) (lf 122604942393356) (lf 1466419) (lf 1466419)) (node (lf 1549304248285167640) (lf 8707854071681992327180) (lf 1549304248285167640) (lf 1549304248285167640)) (lf 17249050865)) (node (node (lf 10268893331) (lf 9298023790048298139676) (lf 10268893331) (lf 10268893331)) (node (lf 12416524441) (lf 1826896) (lf 12416524441) (lf 12416524441)) (node (lf 1990819) (lf 7453367401470543560740) (lf 1990819) (lf 1990819)) (lf 3473729)) (node (node (lf 990879889489035404) (lf 119852807847980) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14295801989) (lf 6272559592575707807752) (lf 14295801989) (lf 14295801989)) (node (lf 110016382146554406048989228) (lf 115461069619256) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3219847)))) (node (node (node (node (lf 1138823) (lf 13087473688) (lf 1138823) (lf 1138823)) (node (lf 8191210140627507527822) (lf 138550143057966) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 99740291179273090748661770) (lf 101164197019656) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943791) (lf 129755660517446) (lf 16040943791) (lf 16040943791))) (node (node (lf 11342585993) (lf 684626313297985552) (lf 11342585993) (lf 11342585993)) (node (lf 12416524453) (lf 119860592590926) (lf 12416524453) (lf 12416524453)) (node (lf 5704933445) (lf 9395732492) (lf 5704933445) (lf 5704933445)) (node (lf 16846250171) (lf 1062970465587003452) (lf 16846250171) (lf 16846250171))) (node (node (lf 79724123619464) (lf 9150449835259330035736) (lf 79724123619464) (lf 79724123619464)) (node (lf 11946721428) (lf 1004393987374891044) (lf 11946721428) (lf 11946721428)) (node (lf 68725718605901) (lf 7231925398996240449556) (lf 68725718605901) (lf 68725718605901)) (lf 3522833)) (node (node (lf 101715631349909) (lf 7084369471799921393704) (lf 101715631349909) (lf 101715631349909)) (node (lf 68723839311931) (lf 891817741928415288) (lf 68723839311931) (lf 68723839311931)) (node (lf 16040911047) (lf 11140562982) (lf 16040911047) (lf 16040911047)) (lf 3408207))) (node (node (node (lf 4630618117) (lf 92369915838504) (lf 4630618117) (lf 4630618117)) (node (lf 303139) (lf 136351656640566) (lf 303139) (lf 303139)) (node (lf 59929625469003) (lf 801715508247674888) (lf 59929625469003) (lf 59929625469003)) (node (lf 140753663541484) (lf 990889780730888242) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 13624369291) (lf 1134986279256686608) (lf 13624369291) (lf 13624369291)) (node (lf 8633913991695749628042) (lf 136355548954736) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327135043605) (lf 828739302619283468) (lf 64327135043605) (lf 64327135043605)) (node (lf 140754468831452) (lf 990899677946413124) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 14161436819) (lf 138548666662936) (lf 14161436819) (lf 14161436819)) (node (lf 7010591510958326464662) (lf 14966636582) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 8707773011286746021908) (lf 1826911) (lf 1826911)) (lf 3309861)) (node (node (lf 12550627475) (lf 1134999473396219944) (lf 12550627475) (lf 12550627475)) (node (lf 1564847) (lf 1062972120894373958) (lf 1564847) (lf 1564847)) (node (lf 1974441) (lf 101166478721066) (lf 1974441) (lf 1974441)) (lf 3391835))) (node (node (node (lf 4764803079) (lf 11678277678) (lf 4764803079) (lf 4764803079)) (node (lf 15369314469) (lf 1080969471202000960) (lf 15369314469) (lf 15369314469)) (node (lf 61028331806791) (lf 8707773004689676255240) (lf 61028331806791) (lf 61028331806791)) (node (lf 2023543) (lf 7748515317645549535288) (lf 2023543) (lf 2023543))) (node (node (lf 79174300680324) (lf 6715371531134182948888) (lf 79174300680324) (lf 79174300680324)) (node (lf 11142328850567594852390) (lf 1004411577682149384) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 118211661586583) (lf 8707745985290935238668) (lf 118211661586583) (lf 118211661586583)) (lf 2023615)) (node (node (lf 117108525703317) (lf 7822239228152575868956) (lf 117108525703317) (lf 117108525703317)) (node (lf 11511308765289750265880) (lf 12819300408) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1925349) (lf 111061680865316) (lf 1925349) (lf 1925349)) (lf 3424567)) (node (node (lf 85837127663781805736230924) (lf 1116992771199516716) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 614467) (lf 5460866824533992112136) (lf 614467) (lf 614467)) (node (lf 16846250155) (lf 11945869362) (lf 16846250155) (lf 16846250155)) (lf 3506545))) (node (node (node (lf 9740061023700435124228) (lf 1597516) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8486285992611741450374) (lf 14227767372) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 50033618231379) (lf 7231862344203410636812) (lf 50033618231379) (lf 50033618231379)) (node (lf 13872528070710259515448) (lf 891820483057057852) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 11745222791) (lf 6862972505321892069400) (lf 11745222791) (lf 11745222791)) (node (lf 12282388627) (lf 105012756643852) (lf 12282388627) (lf 12282388627)) (node (lf 104575551798932480008470554) (lf 7453223277486374420500) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 1157563659344281792)) (node (node (lf 12282159251) (lf 1134992876326453276) (lf 12282159251) (lf 12282159251)) (node (lf 9150449853405433495704) (lf 14967079004) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 7315693637) (lf 7453376408669798318116) (lf 7315693637) (lf 7315693637)) (lf 3178821)) (node (node (lf 188431) (lf 13825065004) (lf 188431) (lf 188431)) (node (lf 12027664488512300269574) (lf 7231790284410349322248) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 139104396091627) (lf 13288128572) (lf 139104396091627) (lf 139104396091627)) (lf 3359103))))) (node (node (node (node (node (lf 286725) (lf 89619861700624) (lf 286725) (lf 286725)) (node (lf 1564833) (lf 16643981356) (lf 1564833) (lf 1564833)) (node (lf 13893165191) (lf 90169080578056) (lf 13893165191) (lf 13893165191)) (node (lf 138554573168874) (lf 15838576700) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 92918464454791) (lf 14228414548) (lf 92918464454791) (lf 92918464454791)) (node (lf 22542605918217) (lf 1117010363385823308) (lf 22542605918217) (lf 22542605918217)) (node (lf 118211795902611) (lf 8707601870102859120652) (lf 118211795902611) (lf 118211795902611)) (node (lf 8389615731) (lf 909835981346619452) (lf 8389615731) (lf 8389615731))) (node (node (lf 44531361898505) (lf 819738700165857304) (lf 44531361898505) (lf 44531361898505)) (node (lf 133603213631667) (lf 12819005460) (lf 133603213631667) (lf 133603213631667)) (node (lf 138003542139091) (lf 765693305882492948) (lf 138003542139091) (lf 138003542139091)) (lf 3293443)) (node (node (lf 7896026202252887867526) (lf 9298113862040845713436) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 94905178124558541550600218) (lf 122607492366386) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1941733) (lf 8117477209723059650596) (lf 1941733) (lf 1941733)) (lf 3342661))) (node (node (node (lf 1335435) (lf 819744752848519196) (lf 1335435) (lf 1335435)) (node (lf 2214797329) (lf 7822284278442500816950) (lf 2214797329) (lf 2214797329)) (node (lf 981897982089117834) (lf 9127460872) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1974385) (lf 13556940874) (lf 1974385) (lf 1974385))) (node (node (lf 1812045835) (lf 7822122127965194256400) (lf 1812045835) (lf 1812045835)) (node (lf 32438747504683) (lf 131955623329876) (lf 32438747504683) (lf 32438747504683)) (node (lf 46734814781461) (lf 115458116829196) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727329366077) (lf 7748542345840383574084) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3422724115) (lf 1116976278525280280) (lf 3422724115) (lf 3422724115)) (node (lf 65424633258023) (lf 1004403882979688484) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725718556701) (lf 828743700665794580) (lf 68725718556701) (lf 68725718556701)) (lf 3326229)) (node (node (lf 828750302635278484) (lf 7084387486198430908456) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 68723839311917) (lf 1004418177973239864) (lf 68723839311917) (lf 68723839311917)) (node (lf 1974503) (lf 120957419880486) (lf 1974503) (lf 1974503)) (lf 3244369))) (node (node (node (lf 10000343173) (lf 102265520603180) (lf 10000343173) (lf 10000343173)) (node (lf 1368227) (lf 9150449853951027707962) (lf 1368227) (lf 1368227)) (node (lf 44535388872717) (lf 7748461248061741924360) (lf 44535388872717) (lf 44535388872717)) (node (lf 7718199347) (lf 909824986633027634) (lf 7718199347) (lf 7718199347))) (node (node (lf 24740957921293) (lf 136349106503696) (lf 24740957921293) (lf 24740957921293)) (node (lf 59927477723179) (lf 122608834625599) (lf 59927477723179) (lf 59927477723179)) (node (lf 120960574963908) (lf 891789696731414540) (lf 120960574963908) (lf 120960574963908)) (node (lf 2105595) (lf 8707809069770579001418) (lf 2105595) (lf 2105595))) (node (node (lf 10182981044251920580612) (lf 6862945485923151052828) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1515577) (lf 1004418176765280294) (lf 1515577) (lf 1515577)) (node (lf 1827031) (lf 747687703466000420) (lf 1827031) (lf 1827031)) (lf 3162411)) (node (node (lf 8043618171440365453450) (lf 117659019165736) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 96718788228421268288241696) (lf 1062960575552520266) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8255283307) (lf 11409162282) (lf 8255283307) (lf 8255283307)) (lf 3318163))) (node (node (node (lf 11208302727) (lf 13087719478) (lf 11208302727) (lf 11208302727)) (node (lf 56628540203047) (lf 9150539929242110165056) (lf 56628540203047) (lf 56628540203047)) (node (lf 999912930287337614) (lf 1062924286635638792) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16712130791) (lf 909828285167910968) (lf 16712130791) (lf 16712130791))) (node (node (lf 3154255887) (lf 9150341748868272947224) (lf 3154255887) (lf 3154255887)) (node (lf 131403384971407) (lf 12818939916) (lf 131403384971407) (lf 131403384971407)) (node (lf 9076798001593970114710) (lf 7748542315054057996300) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8658067577)) (node (node (lf 117108525670533) (lf 102265050841116) (lf 117108525670533) (lf 117108525670533)) (node (lf 16711622839) (lf 13154902084) (lf 16711622839) (lf 16711622839)) (node (lf 1990887) (lf 801730898994544676) (lf 1990887) (lf 1990887)) (lf 3506491)) (node (node (lf 121506840682645) (lf 1116994970222805036) (lf 121506840682645) (lf 121506840682645)) (node (lf 1728707) (lf 7231754255613330292744) (lf 1728707) (lf 1728707)) (node (lf 59930564993069) (lf 129754318340146) (lf 59930564993069) (lf 59930564993069)) (lf 3277173)))) (node (node (node (node (lf 155659) (lf 734172511369134104) (lf 155659) (lf 155659)) (node (lf 1564827) (lf 954858784151928878) (lf 1564827) (lf 1564827)) (node (lf 1630405) (lf 91268592222216) (lf 1630405) (lf 1630405)) (node (lf 7584210991) (lf 13153992772) (lf 7584210991) (lf 7584210991))) (node (node (lf 11342520455) (lf 14631329882) (lf 11342520455) (lf 11342520455)) (node (lf 1333096278779019272) (lf 16643981388) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 8929206034056162730178) (lf 8707610877302113878028) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16980599027) (lf 945866977925742652) (lf 16980599027) (lf 16980599027))) (node (node (lf 10035389081661512728588) (lf 7084387477402337886232) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 12416606357) (lf 1004403881905946644) (lf 12416606357) (lf 12416606357)) (node (lf 9224371956933029675162) (lf 9932603412) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3260681)) (node (node (lf 3825410069) (lf 136349911810076) (lf 3825410069) (lf 3825410069)) (node (lf 855786745484361882) (lf 122607492530226) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15906676901) (lf 1062939679261327396) (lf 15906676901) (lf 15906676901)) (lf 3260743))) (node (node (node (lf 1089541) (lf 927848736091652124) (lf 1089541) (lf 1089541)) (node (lf 10805813393) (lf 954863182198439990) (lf 10805813393) (lf 10805813393)) (node (lf 44535388921925) (lf 801715504489578504) (lf 44535388921925) (lf 44535388921925)) (node (lf 1657395039200723052) (lf 950352) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 5033517067) (lf 79169937834000) (lf 5033517067) (lf 5033517067)) (node (lf 102816082649227) (lf 119861129461846) (lf 102816082649227) (lf 102816082649227)) (node (lf 6241820693) (lf 7305712370893166362636) (lf 6241820693) (lf 6241820693)) (node (lf 114852675792889672121417788) (lf 990899676335702084) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10403094675) (lf 116558433779736) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957911) (lf 1004413778584485924) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103053766813) (lf 882786895388966932) (lf 139103053766813) (lf 139103053766813)) (lf 3440927)) (node (node (lf 3959660571) (lf 7822284270745919422504) (lf 3959660571) (lf 3959660571)) (node (lf 532543) (lf 122609640030268) (lf 532543) (lf 532543)) (node (lf 1892521) (lf 882796790993616934) (lf 1892521) (lf 1892521)) (lf 3293523))) (node (node (node (lf 13221601413) (lf 119857706909740) (lf 13221601413) (lf 13221601413)) (node (lf 24741763391493) (lf 1135009369000869946) (lf 24741763391493) (lf 24741763391493)) (node (lf 59929625468997) (lf 1062924286098374664) (lf 59929625468997) (lf 59929625468997)) (node (lf 16846315699) (lf 882806686598266936) (lf 16846315699) (lf 16846315699))) (node (node (lf 81000834017446539126980612) (lf 6862891440528599253016) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926403915789) (lf 860280996443275272) (lf 59926403915789) (lf 59926403915789)) (node (lf 120960574849172) (lf 1062926485121630220) (lf 120960574849172) (lf 120960574849172)) (node (lf 2105535) (lf 990907372917112912) (lf 2105535) (lf 2105535))) (node (node (lf 10268876947) (lf 85767007600668) (lf 10268876947) (lf 10268876947)) (node (lf 31339772715033) (lf 860288695306485802) (lf 31339772715033) (lf 31339772715033)) (node (lf 942181) (lf 765702101975515172) (lf 942181) (lf 942181)) (lf 3457325)) (node (node (lf 33537319477261) (lf 138549740404776) (lf 33537319477261) (lf 33537319477261)) (node (lf 140750441922744) (lf 129757338239056) (lf 140750441922744) (lf 140750441922744)) (node (lf 16040960235) (lf 828755797709619242) (lf 16040960235) (lf 16040960235)) (lf 3178861))) (node (node (node (lf 11208417415) (lf 864793393975787578) (lf 11208417415) (lf 11208417415)) (node (lf 127005338443943) (lf 131954281152576) (lf 127005338443943) (lf 127005338443943)) (node (lf 62127843434573) (lf 7231790286609372577804) (lf 62127843434573) (lf 62127843434573)) (node (lf 16577880247) (lf 990893079265935416) (lf 16577880247) (lf 16577880247))) (node (node (lf 5301985295) (lf 837753097467297816) (lf 5301985295) (lf 5301985295)) (node (lf 1071961176664260750) (lf 1004403881369075724) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8120868889) (lf 1062926485121794060) (lf 8120868889) (lf 8120868889)) (lf 8658034753)) (node (node (lf 1237015) (lf 7822284264148849655836) (lf 1237015) (lf 1237015)) (node (lf 12953526441) (lf 13557555274) (lf 12953526441) (lf 12953526441)) (node (lf 1925315) (lf 8707691955289546227748) (lf 1925315) (lf 1925315)) (lf 3375425)) (node (node (lf 990879889489084564) (lf 1116998268757737516) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11953940561512599404548) (lf 8707493781512778776584) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 59930162339885) (lf 108863999754296) (lf 59930162339885) (lf 59930162339885)) (lf 3424633)))) (node (node (node (node (lf 1204357) (lf 878301993096364056) (lf 1204357) (lf 1204357)) (node (lf 1826967) (lf 9298113871936450363438) (lf 1826967) (lf 1826967)) (node (lf 13289160840) (lf 765686708812726280) (lf 13289160840) (lf 13289160840)) (node (lf 16175194319) (lf 13154287684) (lf 16175194319) (lf 16175194319))) (node (node (lf 92919001325701) (lf 16912769148) (lf 92919001325701) (lf 92919001325701)) (node (lf 12416524455) (lf 1135043453861691468) (lf 12416524455) (lf 12416524455)) (node (lf 8929206034056095482002) (lf 7748398199865981878284) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315739) (lf 7785283644) (lf 16846315739) (lf 16846315739))) (node (node (lf 88520417976457) (lf 9297996766251510611992) (lf 88520417976457) (lf 88520417976457)) (node (lf 12349489316) (lf 1004418175557320724) (lf 12349489316) (lf 12349489316)) (node (lf 51133398294605) (lf 120956211920916) (lf 51133398294605) (lf 51133398294605)) (lf 3326221)) (node (node (lf 101715094462613) (lf 927833887449907240) (lf 101715094462613) (lf 101715094462613)) (node (lf 9224227823600260169882) (lf 105015708975160) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2023655) (lf 1062939679798427684) (lf 2023655) (lf 2023655)) (lf 3195211))) (node (node (node (lf 4630585349) (lf 1080971123422527516) (lf 4630585349) (lf 4630585349)) (node (lf 12953329809) (lf 9150539923744552026166) (lf 12953329809) (lf 12953329809)) (node (lf 51132458688581) (lf 7748434226463977652232) (lf 51132458688581) (lf 51132458688581)) (node (lf 1657395039200706640) (lf 14764900444) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 13624254603) (lf 963849490866470928) (lf 13624254603) (lf 13624254603)) (node (lf 1053944579064422562) (lf 131956025983066) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 64327672045637) (lf 8707664920497642422284) (lf 64327672045637) (lf 64327672045637)) (node (lf 140754468946156) (lf 8707809066472044118084) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 14161207443) (lf 119856968712216) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669463) (lf 122606553301028) (lf 135802102669463) (lf 135802102669463)) (node (lf 1135028616763703452) (lf 882786896194338836) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3195173)) (node (node (lf 10537361547) (lf 927833887450169384) (lf 10537361547) (lf 10537361547)) (node (lf 1581247) (lf 909835989198389318) (lf 1581247) (lf 1581247)) (node (lf 16711983273) (lf 8707745999584586399782) (lf 16711983273) (lf 16711983273)) (lf 3277145))) (node (node (node (lf 7231862348606289805445) (lf 136350381572140) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10773348921001831055364) (lf 138550948364346) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 100344827939107644646129676) (lf 8707745983091911983112) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13724918087124272316500) (lf 1062950674377441336) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 86321394720901) (lf 9150287705672744402968) (lf 86321394720901) (lf 86321394720901)) (node (lf 1433647) (lf 860288693024784392) (lf 1433647) (lf 1433647)) (node (lf 7986667591) (lf 882782498147827724) (lf 7986667591) (lf 7986667591)) (node (lf 2056383) (lf 990907374527807570) (lf 2056383) (lf 2056383))) (node (node (lf 14295408787) (lf 95667980976156) (lf 14295408787) (lf 14295408787)) (node (lf 66524816023593) (lf 1004418177033715754) (lf 66524816023593) (lf 66524816023593)) (node (lf 942115) (lf 11006345252) (lf 942115) (lf 942115)) (lf 3162419)) (node (node (lf 51131384569869) (lf 864791188308672556) (lf 51131384569869) (lf 51131384569869)) (node (lf 1597507) (lf 115461539659858) (lf 1597507) (lf 1597507)) (node (lf 16040943819) (lf 1062942977796210730) (lf 16040943819) (lf 16040943819)) (lf 3285391))) (node (node (node (lf 22541666164741) (lf 13087801408) (lf 22541666164741) (lf 22541666164741)) (node (lf 127005875364007) (lf 9298276011418640646208) (lf 127005875364007) (lf 127005875364007)) (node (lf 12396716465226540220432) (lf 90169349013516) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 9150697582724241866934) (lf 945857084602859576) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13892722831) (lf 1116976278525018136) (lf 13892722831) (lf 13892722831)) (node (lf 11289920813158002606098) (lf 945860934504169484) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 189124053729304) (lf 1062926485658894348) (lf 189124053729304) (lf 189124053729304)) (lf 17249050817)) (node (node (lf 10268893319) (lf 954848888547278876) (lf 10268893319) (lf 10268893319)) (node (lf 16711622825) (lf 14094426194) (lf 16711622825) (lf 16711622825)) (node (lf 1597603) (lf 882795692287361060) (lf 1597603) (lf 1597603)) (lf 3506497)) (node (node (lf 270363) (lf 622636) (lf 270363) (lf 270363)) (node (lf 1026937276495052932) (lf 81372987424776) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 110016824881924623630434348) (lf 129754720993336) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3391869)))) (node (node (node (node (lf 1204359) (lf 1116999920173121560) (lf 1204359) (lf 1204359)) (node (lf 1318945) (lf 7084387493895012302902) (lf 1318945) (lf 1318945)) (node (lf 120410416439435) (lf 9127297032) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040911055) (lf 13288505414) (lf 16040911055) (lf 16040911055))) (node (node (lf 11342651529) (lf 7600743184681767469072) (lf 11342651529) (lf 11342651529)) (node (lf 11342749833) (lf 131955220676686) (lf 11342749833) (lf 11342749833)) (node (lf 7852433491) (lf 107761535320076) (lf 7852433491) (lf 7852433491)) (node (lf 16846119099) (lf 7453376426261984362564) (lf 16846119099) (lf 16846119099))) (node (node (lf 87970662170764) (lf 9298023787849274884120) (lf 87970662170764) (lf 87970662170764)) (node (lf 12349374612) (lf 1004396186398179364) (lf 12349374612) (lf 12349374612)) (node (lf 51133398229021) (lf 7453286327881157722132) (lf 51133398229021) (lf 51133398229021)) (lf 3178773)) (node (node (lf 101715094446217) (lf 819747496258879528) (lf 101715094446217) (lf 101715094446217)) (node (lf 33539064438813) (lf 1004411580903374904) (lf 33539064438813) (lf 33539064438813)) (node (lf 16040911015) (lf 107763280150566) (lf 16040911015) (lf 16040911015)) (lf 3457359))) (node (node (node (lf 2483200005) (lf 878301994170105896) (lf 2483200005) (lf 2483200005)) (node (lf 319523) (lf 138550679928886) (lf 319523) (lf 319523)) (node (lf 51132458688525) (lf 828737102253850632) (lf 51132458688525) (lf 51132458688525)) (node (lf 1990771) (lf 1062947375842558002) (lf 1990771) (lf 1990771))) (node (node (lf 13624500363) (lf 113259361976336) (lf 13624500363) (lf 13624500363)) (node (lf 33538124898341) (lf 138554572243056) (lf 33538124898341) (lf 33538124898341)) (node (lf 121510330785989) (lf 8117396131735627300876) (lf 121510330785989) (lf 121510330785989)) (node (lf 1056879) (lf 1062957271984472132) (lf 1056879) (lf 1056879))) (node (node (lf 7748434236364146507923) (lf 9150666008041444212760) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 1004400584578973734) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778331) (lf 8117513229723985657876) (lf 778331) (lf 778331)) (lf 3326245)) (node (node (lf 14698111123) (lf 113260972589096) (lf 14698111123) (lf 14698111123)) (node (lf 1581121) (lf 122608835002438) (lf 1581121) (lf 1581121)) (node (lf 2039977) (lf 11408998442) (lf 2039977) (lf 2039977)) (lf 3440987))) (node (node (node (lf 2617368583) (lf 13087653934) (lf 2617368583) (lf 2617368583)) (node (lf 1026913085091496068) (lf 1116998268757835840) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 100949364644900102929465358) (lf 1062924286098538504) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8121147479) (lf 8117450199120411656248) (lf 8121147479) (lf 8121147479))) (node (node (lf 85771571798154) (lf 7084306412609045069848) (lf 85771571798154) (lf 85771571798154)) (node (lf 11142328850567594852366) (lf 1004418174752014344) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1108007568553951430) (lf 882782500563746828) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1958111)) (node (node (lf 10268876933) (lf 9150404801462079504412) (lf 10268876933) (lf 10268876933)) (node (lf 11511308769138242289688) (lf 14966784056) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1990885) (lf 11006509092) (lf 1990885) (lf 1990885)) (lf 3473719)) (node (node (lf 86322065875085) (lf 864793387331960876) (lf 86322065875085) (lf 86322065875085)) (node (lf 680003) (lf 76974940848136) (lf 680003) (lf 680003)) (node (lf 15772246187) (lf 107764085456946) (lf 15772246187) (lf 15772246187)) (lf 3539313))) (node (node (node (lf 9740061028098481635332) (lf 963883583041880142) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8486322021408760414342) (lf 1080980466318344268) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 102158438002440724053245970) (lf 7305649320498383061004) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130745) (lf 107757508788284) (lf 16712130745) (lf 16712130745))) (node (node (lf 13892706439) (lf 7084333434206809341976) (lf 13892706439) (lf 13892706439)) (node (lf 16308953267) (lf 122604942688268) (lf 16308953267) (lf 16308953267)) (node (lf 104576584825608357357961242) (lf 738671708118220820) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3162371)) (node (node (lf 14429642899) (lf 113260167282716) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 15839256684) (lf 1531963) (lf 1531963)) (node (lf 7315693605) (lf 891802891542118436) (lf 7315693605) (lf 7315693605)) (lf 3195205)) (node (node (lf 86441664369572614215221262) (lf 14227767340) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12027736546106338197510) (lf 7748299118475156291592) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 139104396091621) (lf 13556596796) (lf 139104396091621) (lf 139104396091621)) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p26507 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x166c13f4ffd85d603f407a80a09ff701041f84ff982921fc67c383f08e8b1fc43a2475d8fe21d727fbcfef0cad3fd611981209fe7195c7f8c3f11fdf1e143f44fed824e279a7f5c23107a53fa611a83d29fcf1c943f44fe580d63f6c13e4fe38b1a0fda7f0c5fd0bfe15e2174c6e305d208727efc0730b4a10327eec24b0d2a1a3c1854fdb81fa03e401643f187b20fc27ecc01b0ac2038a7ebc3bb0cd605e41a04fd59a2e38140e88ca89fa7127c25a84b11a71124e1f384929fa30ef407a8ef89f9f05ec7e34fcd8ab6038a7e5c23303453f2634a839098030ac41c84be589d2271a4cec4ef09d224d2482c6150c2615e246fc3bb02f20cf23f7c7f10fdd2376482899d11be0d3446e499d86b20d4c4ce490586b60d441ab890497bb2f9460081d503ae2f72600cc0103a22fb2626c59b0b812f965fd8be503a631327e0c067008e0282676c43908a633b27c2c5911f09279e1ec8041028e3e1c1f844938ca2124a4d1c9a31f8125a61f383e1099525564f3897312d20e644aa4fc78a8e19c420484e49f8b385c68d84a71c65124e09e8492923b247448a839911ed3ed61f285df0af1279e7da89ef0736279a515c569004609fa1c9c3b9072526ce100820b0345268e4d983550696268a4d9c9b3069e28aa7e1c05507ed3f0648588e7069224727dfc13309293ef600d802301413eee185802d055e07041ca4fb980ce09fa247c5450a8e123a7dbc5a30b3e1b8a17bc24305ed3ed61cf83a5148d3ece1688c769f630f9c09984929f5f1a541c941f58dea07d21e8c6f707a13eb61f384929f57163c07147118f8e1c42713ce1f1c4e116c7174fa9848e166c13d4fa7876e08d41e8439587720e527d2c3b90d2a0e527d1c5df017e0aea178c3bd05e13e861db823107993e7e6488c9d058e32aa7cec2ed1f37188430e857887db0f641f64cf5848202a4156474785921d1a674c8c7018e263a66dcce91f36336c21c8cf49f3733a47cd843719b93e6e21e8ce999d633a42278cd49f3330740848c9a9f2f34340c68c1c9f2b05ec2714ebb887e10ec75d4f93807a3e3a7c8c201041606927c7c57d07e51d1e229857d0b960f6412080a9007a0ab43a383f28f0b1f1c3c24f8d8402082c0d54f8b825200fc2548f0b1f133c140a347258f8e1c927c3c7870e4f1db43934f8580aa038a758c5a51d613e0e07a811e9f031bdc1e94f7f8dd60f1a7bec23707a53dee1ec84450afa0fba7bcc57b0d4e17e27bbcefb0e693dd632184b5024e051c17b8f738eae1c7a7b8cf490de61b8a7b7c3e30a92151c2064f6d8cfe1a043714f6b831a12d40a347578fe61d5a091c1230bd617b4548412393ee17a4504411d8246081408e4f6981ee046a6bdcd7b0b0615fc75f4d7b9af215ec6bd41ad9ab20a1c6cf41a98352080c0d64f6782c6133a7b2c13d092d0ca61d983289ec700dc1f7807b1ec31c343bf4f5f8b16038a7aec03707dd3d6e1f1806d020210327acc58b1eaf01340714f55816e109a7a9c1bb036e109a7a8c5470c1600b40da821c8ea31ffc3a84f4f831a33e41438d009e9b08d47a5c17b03553d26348868f0af13d0e11b8eef81ea048212fcd5f1b4a0a1c61340e3848a097a06fc0df002a038a13ec24704f93b1605b84289d63091c7774ea59c5a10e47104ce599ca3ac47a18ea499cb339421d843919dd3396762845319c93d1e2ed8429084a009c34b857887ab0edc1ea4f45836214027a1c4410872335a234c549020211a27a0c0b708553cfe2c385d30c090b8611b812083fb0ecc131860f05c207f41954f3d809604bc0164f3b82f208d41b581aa83eb184c37141f383e608040fa4f39897a049c0a44f378b2601842004f35846606aa799c2551e6301f4797c7370e1b1fd43864f2d8c3218f2795c2cd04b1095e11e82569e531f4439c4f278062113408480ce9e4b1c043be4f17847a00ec78b4f23847a0afc12c4f218b960b242fa4723845a069a382c7830e0a1c8c0a44f1f81b2077c0f2821c9e3b0fbc2fc8f1b8f021f463f687d09e271a9c32c47479e261d1a78cc7050fce196278bc2cf04b13c5633a818506811e563ca8f138fe61df20cac19b032a0872788c581008212f41f94f0f8ae6157c1fb4f0d895204a40a44f0b8b060962784c675030a138a783c1491e0b1cec781c7d70e453c0630b863c9dff081410182f10db20d0a77cc61905e1354605a80d88bf70f946a845f78b360a5c199806f04fd15362fd854d0bed35462ef80bf08511af634e8390800f001c0028efe825f04bc096821c88d3188c23442ef877a0bba35dc2c71aa1002635d86c70d79000e00480031df13bfe32182f69dfb152423447418e821e463e387908f131fcc3ca47018e021e2277dc7f30e8d1c0e38187968f5b05ec10e478b8e0a1eb2381c7030f153be62e4841c85d70ef417547198fb61c62305c17f030600b2303c60b0aba181a77bc18102fa00b277ac54501ee03cc016848b0a1e14342ed84289de705dc0ba802c87a70edc1e94ef18b0e18f2777c07304fd0f261d783c88127021c049802c8217031c0854eed99220b3c6e54eeb98ee358c1648d4a9dd30b3c6564ee7845a05e40d541f1840a08340f84255847a0952772c6cf0d8e06e41c94ee38d9e1b34770c06b00de087276fc04f07ed34fe24e84ab1a7d3b761ec84b307d93b6e16882c719213b6616382cd1a95) (q (ReplayFast.packedGroup 6 0x42be1f383e50a1942b608082f0a157198c19450a988d228ac7e247a38e5e1e8a853c1730cc61f2a852c36907aa428e36486cb213542863958766a13f012c6a8509d82f63d7284dc26b05e2084c1a1509989063c227e2c1011f89425e38b8786a12b1b043575093809e3f8a835c3b920d542460238f930059423e7c980a0a11b0834090508b826a00b2752cea51c1d4226203846aa10f0f240ec872b0eed421682483f0a10738b41668d5e9efb1bec7be5081836a06dc0494f5181ae3d4282bc1af20ad41fe0da81b7005941f60de821ca0f705ec27250578746415a7c0c2371f0141e63de879ca0ef06e47d247d58e2e1f52087c6eb074e043a83acca9193e10dc6515073854e36fa838c66d0dc541be20d906d8c22117a835c6990726192e32586e2a0d308c4833c6fb07a5419636582f0a0c700f40685061a0c2114421f8e0ca0c3384c21d8e22a0bf1a741ca505d845a06aa82dc6d3072941660d790578d160e1a82ac5d5056d1eb62a387aca0a71bac828c3c90d5e413e3eb8770821f08ac065810e829b05640a6802ca09b1b1c36585110a1e28ac2458fdb05dd412e17582f10c3a0aea824c73f0f0d411e346841b0a01411677b8342a087027408e50418d3e144a81fc5130a22120c29d503d8466046281dc179068140e602580da821f0f2480d810e86131a640de8309072d40de07b8120992b0b3c64a5035840a084c0d2503382f20d0a818c09b1fe940be033827ca05b03dc2358413024140ae2cd827ca05306ec2885027841a046a812c76d0ff5408e79485f8a043100c2334637880611ac36c84e48c6318dc35f8630a03f089480ec6f10791406e38d8776a03303d417742d587920b543a78774a02f03d47e9501582f2069a31ac7d90c69404e7f7865aa023384c2238ca8a01f02dc070500d888a327a805c7790fbd3ffe37f877c9fe712c46f64fe583621a2423e84fe9fa718641774fc58c460bba38ecfd31f890446088871d0c693eee34484fe9f67084c0d54f9d84620f527c9c06300ca0872383c7070e613e3e2c385c08f9707fc3e54f8b821e18cc38ec71d0fbd3dfe30b846a9eeb00740504f6b8b023fca7b1c58718993d7620184e49e8f35642c08d649e8b18641764f3984963eea77ac0f11de90ba61de82e89e3f012c78f4f1d87b23c72791c2471ffd3c2e1de8f9c9dff090c7ba4edd87b23d8a75dc2471fc930060198f6a9347160c789410b8446042a46ec3bd1801200e2208eba9003114c7c941f58d2207d23ffc2cd1f651ff646e89a28ff30ebc7bf47f7847a3e2a3fac3d91f1d1fce1ec8f5c8fdb1bec31e47e78a7e3d123edc2071dfd1f2601f8f0a8f8f160c79147c387ca3d1a20ec0411e710f2e37986b885bf0ebc1e542ad876a0b7a120c24105590aae12082aa87f70f6c1fd440187b61002195c3b3065509a611f826887bb0f7420e42dd876a0b72129c23d04a5096611e825885f3090c17c43c7875e0f1a1e2c3af07890f0e1d783c287df0f641f7477b80823b721f5c3d907d50fce1ec83f288ff0f7c23f43fd87b60ff21ffc3db07fd13f629f84fc8a0314fc280445f8a86117a397c77b0e5d1de63bd87788ed31dec3b4471d8ef61c720ffc7c903fd1cae3e4872a8f371f243cd47a18f921e823b6c7c90f851c6e3e4871a80231db4008473f8eda1cfa38bc76d0e2d1c4e3b687128e0f1f1c38347158f8e1c523d7c7c70f5d1f663ed87d88f3f1f6c3cf47558fb61d523a7c7db0e9d1f5e3fc87f68f7b1fe43de47658ff21d923a6c7f90e991cce3ff87328e131ffc38447bb8ffe1eea3adc7ff0eb51f363eb87e68f6f1f5c3db476b8fae1daa3d3c7ed0f4d1e663f687988f6b1fd43da47a58fea1e922acc7f30ab11bfe3f986fe8f571fcc3d546c590021b123e5c8030d891cce3fe86c48ab31f2c2ac47318f9a15620ffc73103fd1cbe39981fe8e5b1cbc0ff47098e5a07fa008c70900211c1e38380108dff1bfc0084f2b847a15ec795500980a613141fb438787620e1a281c53f0a0513fe29f84fe89030f7c2404d3f896634fa7f1c3e11fc53f261dc8fc887a30edc1e84fb9848e3ee276fc3e11dbd3f0e1f08fc29f2b151c7ca4fb584923ed27d7c3b91f5d3efe1f38fbe9f0708dc7c14f5387ca3d4a7aac3e51ea93d963288f649e830f947a04f1187b23c4278bc57f1e2d3b161f28ec49e6f0f6c79b4f0f809e3c3a77cc3bd1df11af61dc86bc85db0ef417642f3877a0bca236c54908d90ad612482b48573092415c42b784920ada803c3e51dbd142e2a2850a87ef0f841fb442d87ca10b2213c3e5084d10961f2842488cf152423344658a921192235c54908d50cfe1dd833e86870eec1a1434587760d121cbc3b9072d0e461dc8390871f0ee41c7427f848e09fa13dc24704f50a0612382808577092415d449787ce125a248c3e7092109e6123827889cf151c27344e58a8e1392271c54709c50cf61dd833c86830eec1a0430b84960c2a15ec249057910361f1840c88530f94214442b87ca10aa24ac3e70929137e2a384de89c3151c27043cf876e0f3a1e6c3b70799144e2a285128a1f1514287450d8a8a1432288c5450a213f7e1f18fde9faf0db47eb4fa38b1e3d5a247c3e7091d28ae1248fa28aef15dc515500584623e02784c5471e113c561dd8f148bef091c2fb5003824e0bdc7b98148a0030484035827c9fff) (ReplayFast.packedGroup 6 0x2c1c5bb8b61025212f402087c722621fa2154cb8116ce2dfc5d58ae7223e44ac7d18311061a0aa45828b55169e010425e81290902051c0c5829f159d12060948641097a1c7c78187ab0f06120478884f9227e2d442178b5285532d747d183d9160e2ddc02084bd0c8204a414f8b070f2208fc10a820707760ef40d18ad100b6062c0a388ff0e3e447437f88ed055223ea5d5cb810b022d9a15ec2bd0b0a160c5d94afd894244ba57bc025002e0372576c017004a036a15ecb67057a2c1c5738b81008644ac57b825915da2dda57bd12316960afc5b04aed8c8212a409487350e7a1cec3d587250f9a11fc0a384ed0cad1f1e25486411e250af65b3830f0f22010c15e87eb0e7e095c1428b5c857b0c3c8aa863f22560af457b8afd15da129489242bd861e45542b6912b17ae45a415e8bab0f8e19ec5a747c78f8e19ec5cb47c7808642143e34bab80861e448a48baa857b0ee41de82bca2d344ac5eb80430f2245a48a4c28522912f5e258849d17ad45a618791550c7e2eac32b830f22562eac2528ba4a28b0b3c12a4f29804a0c2a2facf290be91c0e38183dc967704a40a34929a28a095a3c8cb3b07760ef44948fa9052a0a643c88b6722d2010c01b8acaa2d30eec1de8fa9052a2c842c283bb077a166c14080591f520a0c14c82570e7a1c4489d8ad0a2cf064c8a65165820a036a8b1cf6107e14586021908504a9457e01b83f11ec201f28aec04322911e461dd83bd1f520a5c5ae47318f221cc28adc35306b2275a7e6c3bb077a09e400983bb077a3f3413d51598aca18228a0c3b907760ef415b914105691cb63ae872ca2af156c2b28604a2ab0ee41dd915382620c2a8a8c5d31d89453e25e8feca29b017403f514b807e062c14590eaa293421412b514780ba062c03f42bd816a0af28a2c73d0f0a0fba8a1c5df017e0af2494c58912512e7633c8bc492531b7459d8b9d042a1394494820707760ef47d48415052e06ac2df8bc5978a2a125e9c5cd07b92f1e4938bc1978228ca5e2ca8f09da24925e0c34b06a6297a5ddc4010aa611fa3c7c47f0f171e2c3c74bb7803a03725d0c4ed118524a659d892916e52bce0c6807e92530eec1de892907ee004c13c85af050124a61dc83bb077a2f0457989291f520a542cd82970502007400f84290ada0c2c18d492992522dec2188b6e973b0eec1de85a500e60a02494caf31782085410c820707761b741de84bf09c63f7c7d48415052e16fc0d28121219e2e0433d8ba515ae2e845ce8b0d09a6063422d892895e72f0410a86d7041e1b7480484c30a1e138c7ef914315e62f4c5dd8bc509a6116c54d4af3889610c45e38bb715e52f1e2248431178d450e1dd83bd084a109c8a0c565003a0a025e0c6e104320eec1de846b080a101c1404bb78862085436e84e3041e1b5c28786cf0dc2086489f8bc11dfa3f7c5db84d3155e147435c8ab4a27f174c7a0513d803a036a39cc7350e7a1ce43c487150fa20f7406784730be944ee0c9807ea2731624804513781561cf438a80d0a26b421412c513381563c9a898c725225f063c0a349df8746277a896c4ed08fd44ae1dc83bb225304f4328830aa24f162476f51258cf6195a47fc3b9077a0edc48788ff054e23c2891c3b9077a4452890c9ef0696277288fc3b9077a415288ec34d0696446e0a38fe70cad446605480d0a22f0e042e58cf4a22b02d415a511380ba1002888c03f028e3c1412b510f8c8e04ac23f510d8d9e1b74341510b8cae44263e6873aa20f190c32b510587760ef40338278a2070ec43458732a2031d6c3b750ffa092095287ec249048e0bb2325c64f0c9543ee2ea8600a0db03bc83650f9846a0f32877c0350516160c875c07f1e5e095a80dc05b006e01fc7c1cf6107d93d0e0e2869f0a1d3b2e3798682812303c4079802c810b0244042802c8217042c80d82de82e7198c0b9832a8aef08dc07a857721de0bba2bbc23701ea3e0c87890eb21ee0d841db83d31e8615dc05a8249008a019c7dc8ecb005a15940de82baa1ef08dc1e6508b8b0a0fc2771c3730df20f520ecc1af0746076482c4ecb8aee1b343638ee3043a09fc8458ecaa1eb0d841e650f39dee00b417e8340a1e30bc4877c6cb07a543b630584e4a1d702747a14f3d816a092479e50e9816a038233ec66106a619f2871c4ed1569048e87181231409439e1a981710cc20caa872cc9b059e3552871c123157e17c454650e1819a32aa845c249055e422c1c950df89da13bc55146b18bd61ac286ec18509cd3ba66b28ee91c713b2e2b282ba9d5306d40f6413b99b6200c75484531d9504de09d81370439436e2458538941b17b42f48a0ca1b3120c26f50d782d207b286aca8f124a13bc53e50d38026007407050d1837207b2867c8c708e22a82866c3b903720872844c0ff0c2e4222865c1b90729432636386990d3a3bc42bc50c782ba0692862c623020211aa861c2c1164143066ab8c9d058236fa855c173215542fe1c383c90eca1dc285ec0b50e9d42ee07b809d02411d3e2ea82b88e97183c1cc82a705a61d2c3a787510eea0ab40fc901c8d7f0a9c1cc82d30e961d3c3a88775055a1afc1e450a1918e2af423a8a8e83b342840ec416181fa09d4178415182a2058401650b9808a036285bc48309c542b631190aca16b0bac10983448d5f1a2435750b3830a1392858cfdb05e1))) (q (q (ReplayFast.packedGroup 6 0xda61b490a504d61f6a927c36f07a920561b783ce9027204c40a857890b3215c42c857890a721444298578a49b0bfc81d4307860e0e4a925d247090a104c27182030241480612482472401492627788f4a48f121426f52458af21214784524382060872920c09b023948d6272923509bd48fe05c82b8a0f3411c83c906ea47b004c00e822f01c148ee1d48952a00340bc80050298a5e40a291cc185068948be04d922ea46f482c825523582fe1252919c20b06890ca60b8832887e7010c1f95231825e061a917c0f71fe91fd625884390fe948b60c28342a457010c12b41dd80860772914c22d01bd484e9098a06a44f08941d487f8a1ff1ef43b841dda1fe47820edc1db03ee0772912c6d30d961ada911c6cb1fd548867ef8f5b05d5487e037827e990f02dc06e4c7d98fa35e42238c86a43b17ac530521b80e609f2908c06f2421486602780e085d31b4c36f86cb0db217dc174521780b601f2905c0f9241544063778229220148560bc8f34a27b004c89e521389da280a908c33304fd44068739101078d483e1a688eca41b0d4c1ad8992a41702d4175520987aa08c406f411984260462903c23707a948160b1831e80fb00dc03e8f619ec21fca901c1b90725480607a82eaa3ff03d4117812098fb11142268c7ca3fb02d406e51fb93f627841ce89e89d9b3afc766843b19ed47e61ca90cb038203828fbc04501b947d611781eca3e7190c7b551f18c86049c17c51ef8d5231928f6c22f023147ae09384faa25b02ec15c4ef5841a3bd27c4c03b1f111ce62198738821708ac08550c98da6432278ec57d1e39034e2bd912c806300c406946b18dd21ac28f4c4b123b9473e2ca91ce956726745594b518b0a2d428a2c03b2289464e01f82568f9300f48c9423d847a1f22582c57d1609445e1639116a0df03bc83750478366411a7f2c51b1fc947862c291e085570b2415551e78df60f52138c18104e1237634e88dc90030f6440041fd86a219840fe51c5809247128f2c0f71efd478e37b8fe8a3c3010c1f751df809e403a3b4c4a90ed10aae05485cb055547762c083f0a3b7141421551d9a0960ad2859c6752165475e2ca85970dc50ca63308328a3ab162c15151d3816a02c417751d18376143a863c22d218d473e2e785870af14736036821c84e309c41a151cb845e03cc10e51c986ce0ddc13d51c7824e3c1a8e2c29f1ebd470e3c8828715a147062a480f704392ace49d84eb156546fe2ef80bf0a5e10aa8dec61b0af12d460218b50a37702d415d437b8df20dea8dccae3096a2bfa4bcc34d069624ea3b4c03f0ed113ee32182f6887f13ec21f89788e131eac23f46c389a6443a27fc4ff0d861c22783c03f1e0e095a8cdd093233546de23789bea36b12cc25a8bb4a3670d041ea87fca28f00cc8a351b1831a279a247c5470a8a123a8c7c5470a92463a8d7cb6d0a92151c7ef8b3c95fb04a457e51ad8952195a884d10904ad17ce3c087d10be52e7e0f585349683151c2a48b9f1fbe2d028d5c56d0abe18228d4c0b5057143ae02d90eaa34f2c5c7b28b0aa34b1c0479b51a382d2037a7e1c5911f85468622d8f6ea33f07243508536a33b175415d517b898245ea8c7cb1d1fbe2cb23d1c7a308bd2d262a3854916923f7c5df511980a63f8a382c70507d9425e88c90970fe941662a285491ea93dbe030859307fd1da632091871e19123e248848f003e159c7b746458392463a02fc6430e4e16041ec841d024e196432b82210362191417c82f70a4213fc1d181710f7e1f143ae87690e5e439c02f9058955f151c2a284ed155d466e36a86cd0a8a1adc2994f199e321e0a8acc55b22b146662c089e6a32f051c781878307d946562c69008a32710ec1f951918ada125a843d0870f0d10b62a28549017e177c216518f8d4214e244fc10908b6227a8c6c5450a92109c21280150aba0fda8c5c5470a8a3d928c4c147230f3f9c32c518582d207ba8c1c34106860bfc1398578a3031b5436686b8a2ff07ac06f504f8a8e230c2a38549153611c454246358c6a1dd2356d04f0d5945f624c849d15f245ee2a3854522f304cc2484b998c86049c1f8877d0f0e1e0c3ab872717312bae57c8aeb1ecb0f9c7b251778a8a15248bac5d3084945ce34f81c5072945c61d483a3121d41d62c087e10fd21d5c3c2800707e14146375868920a1418683090748c8b191434582f886f708d41bd83d49ee7049c32181471ee60be2813c201204d2e865d088c689031c943d78480a2df166c89247c9859e1f2239cc0ab0b921ce28b6c7af0eb145ae1658258a2d31a4c28551558baa18128a4c5d3085144fe2ef842aa26b02940ff40d3889a042406951318376144a86ec0ab0b924372897c05d07fd44b63e381d10fd21c947864cf58b960b2467a5125865a09fa88ec6950d6d437622083dc9f133e2478b50878e4e051a842c6d10d921ada789c0bd017e0e525ebc67521b92ece01280e09757010c8454ba585520c725ccc7cd172f0be420e8b55874619625a9c225210d2d461f987870e7e09625a7c58500860962586c585008644d2582c4390b9217e2567c00f05f123ee37782de857b113c3fa40ad9fe2196202fc23f015a017c00842a9857a0aa45904481a25a051a154c2a906222eac895830d170212045cc8b0d174a2e5c02084bd1fe21f1a240cb8105520c445d5912b16ce) (ReplayFast.packedGroup 6 0x12060948480933f267c996932b14bd4cb61a4835714654cae1a88a24a6530d541ab8930a42711342198cba9ddb484c47a4ceb8b3a15e2672cce519d61114226843319a9238647093291dda297a994c35706b62462660ccc1265211142268cb8a65332f42298e5a998339c4730844719814c56228844319793bb61aa89269dd701247d54dd7888610c47064cef9dd64c5477682c1195526ee4dd8dd719de0b046c741c78a12071a976d2ed096212cc68d52c38e8a1dca2ebc5d708493aae4f492c3129d33ae6758435088e3aaa675ccdd085e33aa993c1990439271e4e689c709da2392992cd5f161a383a991c4ed15414c867df852f25414c7e36986cb0d714c7603392faa34b46943be49298b0a010c4944ff18b02010425e8ff10cb54c6e22584511c1d4c664e591b7a36e26e298bd3171a3612dc6885317897612e470b530f86ae24ea6ebc9bb1bad28f6987834906ae28f22cfc59f04f5402e80592bea54f4a9c5384dad897e3f0a64ac4eb138d26ee4dd82c3192926ee64182c91a9d26b64f4834913b1267e4dd89ad069a267a46dc99511b60d644cd4d498b161652608cc111ade35246064c119b5a35241428c109b5b31241438dac9a930a2c1448d48a62b3bac1618eeca59311bc55049e593ca4b22989c1190349402e80592bca62326c44a583a5133118ce319901ca61f29c41a88a28a61b26c44d0834d139918ce805863297a702bc5e949e393d625441cd89e2a60708dc1e84d2d8b1a4962383c0610e0d34a6981837c91c323844dd8359135934966928d2d094a34a2985c35706a2275a984c28b181d4c1e09484a713cd2d3e5a7904923c14c1618f9303865a0c72797c03500f63cbc12c53018b0638e297fc2891a814bf600f827ea5f7167c13e52f99c7212f468c52f78b023b7297ac0371ed53d1e7a385830b0a385a979d2f3097a129c73b52f39cc612a472e52f18c82190c61b4bffa5e22ff45ff84a518094bc697884bd094e318a978cc590952314a977c71300f54b7e14392de80fb111403e52ed9c2e12d468852eb809613049504bb3802e2eca974c6410cb1304e6158c070586304a96cc28725b14b9e71682c31b8d4b9676e81aca5c710bc6ae52c787364b1a970c61b1e824a6a96fc05b1e614b6602d92d8a5bb0b9494352db8d961b6434152d98afe3cc601a8f3104ad4b5e24e84b118c54b5602084bd1ed54b4e02e805b1b41408e1679022a55f194495752d18afa35ea964d2c912e14b3e6af82cf19494b366e592cc9db310cc2228e0c9b87356c1618dc29b973b646e582bf1ac518962ec8624a56f36fc1648e069db70b1476d8dcaa52b4adc94a52cd9b7e381c1618d568eab1d5491252cb86b2249280fd0a511e118d63788635203d4b26522839f13d94b1e0d78b52a41f091412d802c9cd7429490788f691af330421a8e6a919b233446b52c594e22186430891aa5870e6c1d289e092f30e7c52048cd86b2233248ac019004e038240fc979122a0d6448448199032207a823c867110620cc43e8873111e198428f9046a583097430252bf8de20b7a953ca6b09da246a0eec58503b9241e1a68359120d20669538359103118ce37886328eab18e42e7832b8b0e181216ec32b0eaa0b724f2c9e512ce0e644a952bd8de218ba691c18d1a45437e378862f201640724f2c3a5073627924ced0df133a24ba95dc7cd0e1d460e1b1925f230549ae7e4926b1f5d4ae61f183e1082d4ade114822511a94ad695a839d0752259a95aca57073626424afc13d0995235e4af834b11ad42de185831c99b702741514a23a16e14e248ac979147921e648a834b1445207e43c881e8913122429d48038876399a3afc20b04260304779413b99b604ec401845508a23aaa134c06104d11d563aa875ea56711c454f52b1880642ca957c13d092949fe17d927f07250c561818314a37b1b648de861ea55b133c2418538a55704cc26348cd91a20d3446652a9921e0d3448152a790320d3440b487990f20d2c43552a585fe0c5a1e3c6ef078d4a8e4b88a45074629ca950c13302d94a7e55e893909da2ac294ec59d081934ee21d8d3aa53703dc23352998dde29ba4bfc46f12fd3cce01a8f32a52f09c4879411984060462876d12121d949a61019268a52b246c1108970a52729bc531846f14b54a462948521151501f62be807ca51f175c214528d8dc21b7c945c0b301620872944c05309860fda943c5d905714a160af815b01c14a0e0ef80e0a11b0804846528185f63ebc93fc20b068149f61f383e1098d49ee3ed84caa4f3005415c52778096038493ac02502d9499e1019266a09705bc1a24a1989da286207ec01d01fa412a939c61924b121862778a64903320641a98860a16b0924123824b216949c604f915aa49b0d9492650478a86411c34686c4a4df3d5c0718049023949b61a0833f030209f2896c391225a0e4a935c1c1057149a61098120a4cf084c08f5265890a138a924ca07249227fa8adc37522b5498e2e78602a4c306e417d8392a4bf091c125833ea4bb17648d4525b8da61b2c92d4fe58a823f9434486c58f7a1b122cac5950b81496e35b92598b9e18128dec403248d187e30f91bca4af0c0c1c95255803600a4070525383723eba329c6d30db212143295251809605b28adc163035144861f383e309bd42968ad91208fb7092c1f386510af1)) (q (ReplayFast.packedGroup 6 0x3e6c2bc85d505dd4ebe2e99388a75b41fc117821d023e035477b53ab8cd63b2a9d4c5cf0baa40629d3c8e5139a13bc4e048bf88ea11bc45f53a5888a10cc6ba53a1a15a4a3c9d053a39c8204f478453a18bf60bb2210c0fb08413a160a781a69a6708140d34d2f9d0a34bc2588d329d0b12cc25a8e84a73f42b42fd539d890e132a731c6f72239397672e849f1cc54e6e15c82b50bba0e4a1f7c447007a0fba645c44d19154e663538ff0a72f14ec29c929d8a0a132a86dd0db0a7549162ea929c94c711c4531514f8b02453a204c3e3081249129cac471137d4e4e07b80f1085131e68e980dc959f31e42238d6a89031284240424187022b3c120529da33a0adc05c82f08843108477e5239a3a618b28aec58522b944ee30b929c9f1338bc2588e0e9db703d41784e4d81ee4d4a22fc46f08bd39262ea91ba9c8f05e490f47f18fe20512722cedb1f3d1ffe3ff8d63059632aa720c67524711fde201934e8aaf016c2ab40c5818a114c2268e408aaf0a2489d440185ae0aaa1efd13f1f8a109a0a1c27f1f5201ac17740c5818a113422a8e4b22723482062c44d018a103c72240c58fee12642269397097e39249c9818d02520f7c01c805d09a6391c2ab855308021e4c39387130022050c062807a9c8f0634094803900ba134c23f8e470f611fde3fb80171acf16241fb47f79c9a4e547e1844d0fee359c724818d02523e22723c7270e26050c064807a8fef4e5c3fb844d0882391a9cbc44d08aa392a726c7f7089a110422a84a11c9a392c723d3911c8d39362268e488fef157c1fb80150ada4e547e1844d088211540c68d67059e392c72391db1c921fdc7265395889a4e4e20a8c34a723141424a538f84d60bc27aec66b1eb91cb60b8872d065141c62a39070a71b192c185538b8abe18025a9c0cd16a54e2626791db0995446e3208129223545ae2c1916aa67308bc0f741f9808e4ce2089c5c9086617e2086c10d03f2044a9c3c939124a11bc4955385840e08540d253838dd606c42908b52a66f19bc17f8344a6131be41b983cea5e71bec1e752578d32495a918c2371dc5407e37d92069dab08dc1b783cc9d7f0a141438c1c9cd74c246cd47398afe1ce2692d2f31a4933de7358cf719be11146784eb382564cda735ce6b088e114c76a4e6b9d7e11347594e598db24c741a14d8f8ba610aa65dc5ad0b6e15e2561d2310439293e2b885630c11200e4018cb9197a10bc65d48039006396c21a8e589007111c40149e1949e27ec1ce89e0949f0e9c1cc8a4e955b4abc18b4a879cd6407a53dd12109c608740998090941b111c2298d8e9417161c9c086008e7300ec1678738924f17b42f88aac9247283450585f1158524864908923150e13ac493492389d2248a490c92114f613b454053818aca15742e0537f8ad215842e0537d8ad6158c2e0537b8ade158430045e9849217a29bcd0b3209a486a9bbc66b06814dd617e833ca6e71b4c1c95371a0fe07b29b7c09f03514db601c81d101a117d62bf85f522893ca62b68f289cd70efc735536b845208ac45053698b9617e20e9c1d318d6075464e536780a23d7a383c23f0e0d1f2625287c91fde4ba2884c58322124ba20e1c66909bd06fe0e181bea67b011499e536582f608b40d253639e2a4abc7845361840a479a491c4ef12454d760e2904109264d729afc1c526bb1a7c1c9535b915a11d44e54d178d961b2468b535980a60fda0dfc1bf00594d5e1bc81a88847120c92390d909c21b44338820b0c1615e4211851288c708342318512a6ab138426f82130db211aa7b4c22f1ed13c5e0c982de8e731ce478b5041838a410234bc6970d3615e29a9c6171df94d462c184a30d524ba29a7c0f708d502f605e842a80570064015816ca4eb005493a534d8b2e19b42bc534b8ba2174c28547a78f4e1e329a4c0d5268f08bc08f47978f4a1e5a9a2c01f02d94d0e20191e4a68312f40a2533f89823efa99ec0b700594cee05880b71df94ce6099802ca66f191c17b53358dee0f3a999c3bb0cd61b8a89fc0bf227d3b8677082809eef3ddc12c53318ce21392997c01d01f209fc77c46498c9a1924371532d81f20bba23cc479262f1e9c3c0516d8c8604ac27d916d08fd42fe0a981651fb5199e33386650af1425e37c83731f39407611580e90de20446306847302213d761b690329a2f100c7ae821308d51e862d585b51e911db620190c4810719a4272408181060004040476588a6425a3a9ce370956385a2d0c5a10dc51a2615f8dea8c5b43f40168fdb00ce0bc22f4c24705e516ce0bc81a28b534c5c7098e37097a345a0fbc68b03ed0e1e2988008855b169c2d88f4883f71b4c363863c83ef0e6415386f10c1e07dc15681f903f642fa0fbc7530ea21d943b7838703ee40720a5c5a90b663d220a2c14b000a0512280c5870aca17447b685c088bf106c30686e90bd21474344862d0fba1db43d0850103f6117a995c20b042603024a3c39d128d074e0e981d71a1d33ae1f18ceaa56b0d541a48908934f25244da83a3134d4a8e95a92a2a5d712f458647698b061da23e3c57b0f8d034e01c80d2a5a307ac97552998bc64b42932c66d24c949363769298902b1bdc40a432986a60ca2923c66d248d47a601b91e8a28b15fc8a2522d8cde4932814c6932051486e33a922ca09b169490d4a5fa15e41323d1c5430f45) (ReplayFast.packedGroup 6 0x39441ea881681db1a8407583e322420f941f384e10da2082c289816e81d7222407680eb111503b644483e107ce20dc71984b11c2100461f083e7002221f4076883b111213a438e83c909aa056c41940ed80220f841f384cb01da22542768163103903b61f383e10996004443e80ef05ea03b4298852b111e058c41984f9062e220c1b9882910ed03b6008887d01da16ec9bd4023875e0ed4011885e87af183430788831bb2217a0b7c8630a7103b61f083e307ce05bc07683d7088213f466c416f87c60f9c0b7879d087633cc2698ce289fb134c66943d787c20f8c1f283e70f7903b6229843901d905be1f083e307ce3adc2698ea081db0f8c1f283e719c2134c673401190fa0f8c44591210db20f941f384e1042611b410586d10a261cb41d98dd117ae03bc00886ed01d621ac0e48539112a07241f283e70a260bd444188930c1a3ebc82340eb9b2a1eea008c0ef111620640e483e322421b641f283e709c2084c236820b0da2144c3968d951ba2145429a8499103a22540b783e107ca223c441841b190200442389267101900460d8853f04420ecc1eb80110f7e1f043e2875d0f3e1cbc873906d01d2098442f8fd1101900460d882430fce13f4360812b221e1e8c3d880eb01da004240ccd9510d61eee3dd881c81df206444580ef10f921ee0ae896890db13a444a483b91122046275881c81df0f941f383c9102203bc24c84eb09d214cc44a8899103a41041bd883b10e503be077886b906621a6444886382d225a241dc39d10ed204607788330a622044274888890230f940778833205214c41f083e7111213ac44a888f103a11f41bd88770b76224c408841b1106089c406883b088210e466c483b88ea08ac1f29029111e106c4418dd910be039c30786f10ae615842b785691f16032c429481187c20f941f38ea719ce12c441d479d87c60f941f38ec709a63b0226cc417013e4dfa077c0ef10c613b4274881d10fa0f2440880c9107e20321e4c79d09b210ec1e448639032222a41fc09b257120ee1f083e507ce3b2421d8eb8906f0f841f1849d093e134c75140ef90320f9c077888b09aa1e7426c83c9087621ec24e84b11d35135644481c907ca0f9c2758895103a0dec43b839b10e6410429a40ef9032222c07784d4902300a42b783e107ce20442698c8519b22c341d282bf00460ae464b4811805215bc1f083e319a631fc58682bf074a204464947bd9d4e134c74f43c987c20f8c1f383c889ab0f841f183e507ce223c820852b10e621f444c83a30f3a136421d83c99d02134c73e40ef903214541f183e5036203bc44a888b1106376442f83b509f20dec43b82250f7a136441b88930de20f2426a80e508cd20de1f191e5101a032443e44d987c60f9c66384d31995135629f83e307ce1ddc3b781ff09b2135474544f9844e0f841f184170b7e3ef2077c1b109f2072440c85150a722254445887d1052008c43b885f06f620741108373260603bc238880c9053106c3ce87bd8ae615842b7856910751e761f183e507ce3a1c2698e8e8c230f841f3882881df106c1da906f0c2203bc3ce87a30f7a135427e48199ba222541f183e71b2a1384101820b103a13bc44490d706511cb61f183e717ae219a1e3c34710310ca641b83e307ce138410983e522421b64236820b0da2144c5eb85730ac215bc2b4883310ce223c441822103620ecc19483530a7e1cb43ad80ef0ede217c01183c710770e9442948379b2a20723ddcdd109de225227fcd711b9e0b0466144d98f76150426984d909fd20be2c2922a867f19ac19f479588b60fbc3ca90dc9053058c265482383720e3a40cc3d51031205e1cd88769023008c15c46e78eaa4062273c58504a90da67b0807e84d31b4436386828463164c134422787c60f9494d411187c60f949df4023804615dc43b402390ee4f0c08882271066425c0c48321004615a41f183e71f423fac1b786c904fe43c427393c0844f089c9e3881c844f20441b890f882234f0c43b880d102e044437b93c506c208c41ea411187c60f9c3738bd706d20d844148111106e223484b84ed113504466ec8111105e21fc84b84ed1109044641d81111f42208a088c22700f2044241dc6e50dd23e7441d4231846220ca414c36125e51b9e1138dd91052218c4368231212e21ac3738fa106de20fc03c811120ce21a2088c0e90221205e43b93c321ea20a440b93c786e23e8287ad3c3106643d443b53c5a00a20a29e1d3c527860724014801b01b220340638899075632729e2c1c910ee2034014801b01b24f0c063881523c63ef440e884300f22f7a9e1c5690ade15842b98852a1eb08c487a46ed912a1bb444953c1912a2074276888a87a308c41e8516987ca0f9c8b447dd88e2220a293c8330a4e222238dc7dd0e3604326ecc62307c60f94080846c9ba319a48904d9587c60f9c6b9c17b09c11aee35d8e9d1ba20b0c6b946bb9bb21aec6ca4dd9857e0b346ec53bf8c2e1192857c1bb215d4ef6116815b03dd4dde17d93768f9316043e453bb836a054c0f753b986da40529dbceb121590dae11a86fb06d60f529dac52712f54c5e35a86b30dc5288e511853a9fd34c5c23b4d758df63fa266ac2fb0689320666a8c81007a35d266ac03b008633529d9c5cf0ba21b8a921d28b248543c6101821321e145862c29160a0fb0b8c83e919ca763)))) (q (q (q (ReplayFast.packedGroup 6 0x10821e2c01105ae03947ed405f8a7e017a1dac66d24950e162b3927a87071304990437fa5c24d3a16ec3bf11990b6e1a5910084cf3f1491042538da20d1211dc3e31a8235541448c06844b4b9c6af41ff89661fc200cc0e5049200640ff907310a107fe125824903fe3f24438417181ee3bf2013cc91057e31da00cc01903fe4014125824903fe3f2443888750732214200cc85102e2092c12481ff1f920394153882b048a009c00c8225074a0afc162886f1f02036463b4225922a18020b8c1ff004e00640b882251f02201c06c882504923244064884a844b05c4125824903fe3f24112884882e3092c12481ff1f9205c4129823b10dd094e125824903fe3f24013801904a603643468c9082e309240b8839f1b7d094e7c081fe82e3094c0ff80e504ce20d430782db073220b48f1838526060dbc1b0880f10720d1c410882704c605c433082dc85b709246df4267849609240ff8fc91efa08944164253804e006406c8831073e180211dc24b049207fc7e482258c2236fa0ffc1ff048a092452792cc83ff17a4125824905b6216c0ff837f07520e3c0dc882483ff1ab442d82db03fe15d42b185710ad608941ba8812844b0d8c4228383044a0ddc42b83470dd6201414180e5047608a43fc87730eea1fbc3ec910104ce19f42de86430b062154129860f257a1cd42f28558870709146ab42db8bd22122112c24b1bb907fe2f4884901ca20f411285e90aea092c12285630ae2091c2b5824910b6211c1bf86eb1b3a2d8c6ab8dbf04c60b6c1428845078a39043bb876f109a07fc88182290cbe204c7ae885886ff191c42441ff81ca0ed41258247049236746df8ddd04c60b6c16c8383108a440c0ff865d2095089644b824b04920e3c0dc88250bd208941d48848844b03941bf822504c620f21bfc6ed1089089612382451a86092c1248d99071e06e41c8868508fa0dfc2f48849107a213c41283490a4208949c184fd20a200ec2c18f7719e917a62f486c11efa0e149be46ed8496091c1248391071e1b4491946c19daa17a2356c24504960c5a346c82b018e20222f4c8970bd22144125824907560e844388823106117a62f488508cc70a1c60f45e9912e17a44488027003241a406c86008bd3158c2b886270bd6180c7034385849609141b98316864f37941c08dc681cb21742f488810d1a210435688910c1a150c12582470492480487e82eb1016198c36c86cb0da603941068205216a0e5c4328871064e493c43a43278766092c12382490de208ac6f28dc71b4a0e0c1c28325064e1f2a356c24704923d12346c85d048e09247a2885d24020a0c2f48245048e092400c88811122202c331825f00ea3ff49be837b203a21d2331c80b10ba17a423988808c8f0e7442346118c2220941cd88468c230e641d2882a8bd3040431185e88c03091412490c088fb071423e45738022409c06b907e8adf161496f45698b360a647dc456180221e82293c393071e17748d4451b97ca270227ec6eb0d5a0f1221bc4371bae388c2178e12886f388471584371c1d13e69788c3d0c8e318a277c4b1093e3ad226cc4ad0956126c75c41d383a63f5226ac225044622ca23ec24b04921a7c1cb41f98022084c07d80ff035607e40d343e78b0e18021f2c15b02c614d21f1cebf1cd50f862c981290e0d0f5e335834286d300dc1b443c98da21ae21e3c1b10a3e0e945a943299d9a33b4756844119bd089e11492be82df1d5476d41119b7a35541618df6821b36f46aa82c1193500a607a938e80471bec7ce401b8e121f82008c3e7003600446ca8dd107c2207444a84ef098e222200dc01b0c22043444c80290046224a014c5bb005104360088889021a20cc44583e107ce45a4447847d0a360442011c011003600a41eb8889021a0f941f385270dd20de4011888f04d2142a011c01100460434419888b07c60f9c23e8fe509ae3b0a014c01b0c2200a2088ceb509623b5a086c01b1116056c00890af07c20f9c0868d3f111e11f469c84af1d69043643d88888053222c43688888037222c008927d10750046194888b00220434088889300360f841f184d8803700a400d85bf108620fc40680db07ae008c2a083e507ce078c0b7837b10ce21dc33186f104560d2416f87730ede1d7439990ab0d0a0bd48988393111e1a3443941118652222c40880110052006c088886901b5044608688930ae615842b78569044e220c43e88530652222c41d80110ac200a42b7801b0bda0384302879d0a5a106c447410d8652222c08685bb103a13b444a410d90fa20fc00880290036036c1e381e920ce14c443b92b900ea027c1e481110b7604343ee880c821b0044061810d10190f263758898821b08ac08687190eea0b7c421835711290f1e4448329111613a42dd889486530f841f1841707ce13841018d9517ae44843648dd100220ca41e386d90ac200a42b7801b01ba02741e483d30c120df429880ef11110f2604e83c888db07746f643c98c7a4dfa194d255002105be0f581e9277103be72e84b1093a39da076c22d03da082c0d340eb81ee11b2008c0eb01da222c00883e107ce132c0b1881d09da22542df8fd881db03ac00883e107c60f941f3912109c237446ca872d0d921b4436c820b0406084c44a881d06a6144c236888f110621f4076841b113214c4419832905ea3ebc26588730626) (ReplayFast.packedGroup 6 0x2df42a385450b762b941fe8499093e12d48c6919b111a23345718b17162a2c4c2488739002e3f8c58c48cd88aa23345be488d88aa2df4599917b16010ff620785ab06e60ff4598888d10b62c021fec37706ce19e422a8b7d0dbe086c2a38545006a160c32b87e10fd61c0439f8257050e2db45ba8b3d00ba472413f82ef003e10b45b8845b07fa134c5bc84bf09212b961b9896925ea14645954ad9975e462c5c34519806a14624b4c45516fa46d44b48bb5163612748bd8bd892d346d422a8b7d0962127c588917b176123368bd9195179a2f545e1873915f114662a385451706233432186410a31217e104821712d205040d18ad906e62c9c42f803515ca2e6c577870f1e06135c5d381290942051a26bc45516fa1b342a386db097e135a577c03508aa2df444a8b4100ba01ec0828589174604245778edf209e12fc2698ba695cb16149838ba723162eb48a78b8492d325a45874ad5806a0a1c8754969842e1b342a382090db606ac26b845516fa45ec5d38373164e15142628bad1736190405686a102d214e21b9c37312d22d7a4d9c2170d9a082436d8311236525a6569819312d20dcc36d86cd0d062e0c33d893a92d30dcc10b82090355222e10b85470412222a482cae115be129456d488b8356208a441c2890a8a15240c9855720361c3c3898f030f0e2bf41f8857d16322c548ba842f16250dce14e8372909b495c2bc43739f0a08241898373061a1b341e982170a8e082436d8549034a0df41a28fdf082d0dce36a8211061a0e4c1898347049a08241bc83731f0a3d640f68b6525da220c33c89050a9e25a41f887830f9a21345ca888b15c2049c8d8484d8a9e190c32d8b0b15aa06344264969976a190c5c44905910619e446789691622241457849699ed6222c57f890583a2063446a48cf95b63dac57048cd96d23dac5c1489ba3162d3244cc5470a8a2b547b28ade912f15249c390a109da413a0eec2cf08a6077244ac03500b60a1c03f4893852e45ba447c88909e5222e4458b1a911b115489c8b7c91172eb41898b3685630ac41ca48899666134c8c7476585921d92442c03505164422441c883008200dc5644883962200cc56d488196662cec580487f8a8e152443d487d8082465a43dc59908191e2e26988710f16443a43bcf65177121d68e9802c901b1b3440647f180821fc2439cb03050e2b22382c0410e0921c62698f3690df2c7459a8b2d16562b94599880109a64692432c6410c862194599486d8b92172c597842d163d21ae2a38545171a3d945e148698a8e15145c98f6517a9219e32c85551ef121968c58b228a3314645ad48639e22010484343f3905e161482483f290bf06340c78ad89093212454c46c5971a2e3c22d8b8a891f2f642478bbe8a0716047fb83f289af1a0c411445d89a6116c26b845d0d8a140a42ecb9109a62e2a22ac4550a2a08241089181230a217222ac85f08a914667b28b7888ab11542a28a8b1522146453e485f8a2a460242ec4550a8a2a44545852112f521562b6855f0c09115622a885516e111568bb845490b7085c1048549028206340d2938690b31634302485780b601748d7485588622dd2428c013176d213e32086431762462c5c444558a8a15247aa845515f6112c5e744558892115457a484da2e2233c1ce88d09097005400e80bb01420684993484988e62a9a423c045211d2116800923d04f9210e1a3901f0ff920fe82690b2907b2a6c49585bb26451ece269818d025213cc3d987010f562eea41dc6430af61a9c2e586590fc23bec3ab8240907303ec07f8150906f0a747c248358252129c23f40ad8b0a010c25280ac9067130c88c4831a2e60c2a416c60f21bd20ae37d8f009053115470a48078a42201a413c64d034920964ff88f509d6280a411c99d15662aa2410c071239920762da85ab0af107160e2869f1e86124c1c94819817e177c15c4253a4c20bec32e8252902f08b44d981ec8c6718342f6863290270cd433b481181fe00b2407c3652029203610483d29017035c8fa4809845a056c0d2480783623eec87f9226900b11cc45647f983761fe234dcec50aba401c7aa869b016e013c8ef80dd1ea61fe6296933909864742000c001001a051a398c73107fd1fbe34986b68fcf02cc94145a180662bca2cec59d0b41004600893b08fbb00449d647cb802242c23e2c01119751f06008933c8d2f004434b44238022108a3dfc011269906fe00881be8f7b00449b8462d802218b23ddc0111ea11e8e008907e829700440a546678022199a3d0c011217d1e7e0089044855b0044156475f80221d7a3cec01123051e56008920e8edf00448404735802246f2399c011252d187e008861e8e5f00448e7408580220212048c01101211cb600890f2829b00440a641518022054238cc0111e791c1e0088f9a8ddb004486446eb80224242360c0111d751ab60088fe08d1b0044482467d80223ce2336c0111e1519860088f708cbf00447a4465d80223bda326c0111de5191e0088ef48c17004430540938022024a016c011005915e600885788baf17ec1ef85d72659025600880952472047a308c64d0a0e125a300c3d907de00f47ff45e98496091c1b288de870b157c1c244ef895a13ba2f2c57d0f29139e02184e68ad70d9c9bb4563a3862c8229fc03b22d513f637d8f2c88fb05f49ba44218c36)) (q (ReplayFast.packedGroup 6 0x453c093841d05f2196411081d880bf0ec41088581008212f41f887830f9a1df43c487010236104c5ba81cd085a21ac2e481cb0cb2154c02f845b00170f7400583fe80d308442c08041097a0fc43c3873f047a03441048069064a072e1d881ca864b08442c08041097a0fc43c187cd023619648e2886483971a9c56c4069847e08442c08041097a0fc43c187cd0f0e1c9c3be875700d22dd429e8643229e049c27d841d064a0be432c8221076609940e590570c0244d43b343b18422160402084bd07e21df43d58641260e0f9441a420981a20822155c5550cb108261088581008212f41f887830f9a1e1c393877d0eae046c2098b7508fe017c2f282090ad20c848f5886b085a073644d8b5681a308442c08041097a0fc43c087d10f0e1c5c3be87570e023bec2a4811b082605045ba83e908aa2df42a3853d0a8a172c05487471e420b241558f1d07621a2c314862b01a2033c16b80e70d4207240e681cb08e60ac429b8a9b214e017c26591eb1ede462c59f43ef84222dd4223844522ee416457d406980d20fbc108877b16ea046c2a4864480d30fbc5ba811b0a9201a4322c7b10f660a7c32247b396ea084421784450a8a152459a9175165d1ec65ba811b0f62027c04e85bd112d1ec65ba811b0a8e15244e3809b0e734e54456406980d22e0a322c5bb263115668e2811a80d3046c8e2806884132d142168b3880d30fbc034805f042216043be83d9023621942ac8b3510da191414c8b1d047e0822322c21107de219496a86790b021e0c3e687870e4e151c23f8b33138e462c0c486448ab30fbc3808b75023615142a49175165e116c8d08b1d053226da28cc29b1f5501a608d806910fd017e5638211097a16043c187cd0f0e1c9c3be8757008211fc5dc918b1716190c8a7805f155e4b521f7c211105e1cf43c2858500822dd47bd83ef1252146457d842f20b22f2228cc5490a8a45d41088b7522ba24a425e842f1795135e14f8fa287c319041f0447f842212f4020814107d211545be854508f63c3497484cb233d0f9627692d486e7151c0b18aa48563019c14c902a842f433c547421196d2105408d42098b26156208dc21102360ac456d411b8422046c1a38217041206ac22a8b7d0d9a151c36d83e915c21a0c33d882306e645ec1f242b18422046c1a38217041206ac36685470db62b8434182b110450dce1088ae115be2414320847e8423046c1a38217041206ac26b828b06e611545be85470a3212640c9915d0e722ed4262821112691ce608d84d710ae43ba28cc6db02360d1c3668683111502b632080ac89af0dcc26b8b01159a046c1a38217041206ac22a8b7d0d9a151c36d8683166e208c55988650cf6131497a8b2a89af0dcc566814109ae1ce48c58519166d1ce61b98acd0236064c26b91b5165600cc0a08b33110204a498388830e3e153c444870889af0dcc56680330236064c1a38217041206ac26b8b3309422bf4390870d0f6a155c44746d58212111c76e4645a29e2c8a08dc11b15a511fe1b98acd15b6010c46743e586e62b3424c82b115b6010c84587830f9a1df43ab8787158a2b24265847b1132190c8a788cf07a7017c55742b186e62b342c1849908aa2df426284bf15922b7c01f864102520ac423f84d3081e2b72158c49908aa2df42a287b10f561c9c3f08f0d0c8a4ba208dc11b1705084622a8b7d097e2f6459b8b1b0252134c01a818d028e2d24390870d1129046e42f845516fa151410883e5023504ae20b85990b81046e42f8211061e05041e9811b06e611545be85471566208c2628169056222345918b2b165204ac01b91e91ed616043be87830eae1eac3e682f9221e2d54247c4ed11a90ac610885470236208c22a8b7d098a0c3c24782b1101a151c559837d0a8e152436d8217068a3f7c1908b5b16da1ce45bc42b18a8e2acc141915d16d1084608d821b042e08240d282110b7a048444b8b7484230dcc1e9848f0236151c10b8209034a2acc41184cb0daa213c4e3885b050e0ac4108840f16862c0c02e87b28dab2c045998033031a04a4440871f0f5611fc26986d490b70dcc08d848f042e08240d285471046132c4278ab310b62c045998b23006606341968881163a1c7c38088710da9216e1b9811b07a6123c10b8209034a151c41184cb109e2acc14382b1081e216c0948c010e3e1eac23f84d310ba0cb45a1485b96160cb4439484f85ea0c7239cc4d322d91b562078b2c8a332c8c5808b2b092306348a7448f8236123c22a8b7d22f6151c10b8209034a208c25f8491031a2c22248cb09229e2da2247d18b16b50ff62af85c087a7046c1b9845516fa085c2a382090a8a153c31f88650c86190424781a509222acc411818d15aa0ac424b84bf024a279c42742b197222d1c19682118d9a082414b83d306f9046e1b986d504220d9c1bb811b07fa153c31f88650c8619042d5848f0922063456a851917222d1c12591252392207400f82b1061514662a385452316125c97e8b3e8923151c2a291a6891f11545be917b061e2e4208dc67906e611545be811b091e2c2459b85b520121462247c5bb10b62f4208dc373166e126422a8b7d023625a48c6919b232a2f445e58aff0e722f6a08dc49906f211545be8b09031a12848da919b237211545be919b231a086c1048549091e2f2c5e8811b113d0ff633c837308aa) (ReplayFast.packedGroup 6 0x2e844504af1a48a0bb2577c5d50af12bae012818695d344a42654ae585ae03941de85d505ca1c12571c3b10af12b861a9891a95bf0eac48f4add8032197c44a48cd8326233256dc2070432048256cc4010c061d543824ad38172040a566c22d03d92b268c381488d1f18243478578958f0f341e7820520c92b160a980909587393c728842f1ca52ace0488120955f10041ff8608954b409c8fa4a7b872a1a744264a338bf633924dbc0b50a4e0ad24d9cfc90d7a1b7a4b4c677080124d600c86f5055a1ada482ca2d06a6247a467c019041a08143d081ec8e0b199c30144b989721c12466c18f17f5227e6918c3e867709843c8823d0676226e2008578913319d40c283d30e59225e1ac9292912b1bcc35b486d8b1e21b2447c04d21d1213600c825d1099223613f87a30cba01a2316c01f0c59222e2be84451fd21fca444c1e903c601a2108c01901ea0844008488191020e9c1d289868423186480b908d04223922441c0dd23fe0382440ca69075625ba43fc70f1e06051243bc297189921ce05a88732071115630c91d3008a18b41de801908aa19742b44875847a0c723d3c7a708ed21ce05a81f503ca01bc10e4871830e01a2437cf07001a3cc23d6c22d0f59199e333811a90db4ea4302486b809e0372376c0190dd921a60d0819900d1219602291fc860b011403391a9016a159418282b490bf10bc49446ed8dda0e5242ec3d301b90c1600c802d050206f4182852690b70c0401648578f4601a2427c13100591aae35286ab1c1118d6306863481b3006439180d890970ee418083d300591c8e3268722908f4b3c71648359abe32941658e00905f1d5408d450b8d2e142a410c6c90db218f2384c12915fa134c384871e901b04d40c343c3a5860f0a3eecdc31c391ece8e2874f02191ec62c191928f1f43946fb47898f7e137a3bdcca51abe0b046e342c985921dec67182c11ba51dee16182cf19251d9e34b85108e8f36146c48d451afa134c09486410f1e21c2164cc7f1b020b246a64733826e00b238cc1bd00591c5e1a5835914651bae17b90d28dc7327c70784351c191b7e12e86088db73a94366ced91c4a10bc70a417d82fa04fa323c52d0c8d1b168b992ae8d5f053c0af83c48d1708cc07a80688a430d9482e41b183621ba41d585210d5e40947dd4661855e070482d82ee8c970f14179464980de01ac03446458b0a3fb2300c4bd22b9176e23789fc8b3b16047fd441d897a10747c391dc8ab304047bf40bb817601a22a8c3630e65143e21484270bb6143a2a4c1c100d1151e2a38193031a33ea2a3cc09031e2fca005c00b10411516005908e8a7b002c42345018016167223fc00b10951156005907c885b002c921440180164eca1ffc00b262d0fee00587dc87df002c56143e5801629ea1eec00b27190f4e005928a8763002c324437380163b82192c00b0a010be60059332832b002c0ca42f78016472a17ac00b23ad08f6005864a8443002c866421d80161c6209bc00b026d086e00586ea8423002c835420980163e4a0fac00b1e3d073600581f48397002c7db412f80163db208dc00b0cc10346005812e819f002c37140698016087202fc8e5192a2702007c6670d0500160078005019d002e22a8b7d023608441f48b7500be002c061803d0826072c06885e30ab22c04596917b0bca01a47bd8b2f10de1df421682b11df6100458f40d18396046c209821108aa2df436686db01a245ec0e68bd5177a2cd424e84d3053e0c4c5d4868317b626cc33d8372839b072c2a4811b00be002c209821116ea111c01e854522ea07340348b2d111a2cbc1f684d30156116c3be87010f120fec2a883dc83b319ec7b541cd82360344023829f1f55072e1088b750016111c0e58b5105962d920e5c21107d225a2005c05f0422002c0e5917d15c5072e24c805f08aa2df42a28b9f161101a602f8211093a2232005cae90016046c2098b6c801701a4108804321161df43ab870108aa2df482c80d122f6002c5e181cb10e22d120e5c45516fa45ec82c8bc30236011436f824700ce15a415883211d662e340988874801701a4108804321161df43c4870108aa2df406881eb023601145ba842f08b646845e9800b21d22ce2005cb75042210bc034804321161df43c4870108b6002c3ab80d102361b7c10d82b105de046c2b4832100ce091c02280b5005a049409882f716b5034602f8b0880d30844034857d0b02046c59b829f1f462f6a034c11b08264164022805f16ea084436f80690ad20ac419080d10f662cb45978b01111a0fac22d877d0eae1e247598bd316462c7c09880b50c59034608d82991eb101a608d841301a201a42ac8b2c81a3156458e4069a0b2046c8e28b7504221ecc59783eb1e4a468202fc05f1705002e2aa85530015017e5ba82110762017c21783ef01a221aa02fc05f0422160402084bd07e21df403480d116b501a63c487010a92046c2098b750a8e151412582f51eca21a45dc91750b0e21ac0e591a1039a2d1c2ea85690b360bfc2bc405f8422160402084bd07e21df43c4811b0826151c2a280690762017c06881cb20b22baa0e5cb750a8e15144358bd30d8a116c43b40d18422160402084bd07e21e0c3e6877d0eae1e1c321914f024e13ec96a83b307a5017e03482110b02010425e83f10f061f343c387270efa1d5c22a805f0c86))) (q (q (ReplayFast.packedGroup 6 0x16c42d383e1209a3ac480b81fb211a0c1c70a8e2d0c4e041436d847923c10f867e883e10bde103c3a38e4d0c8d1d1e08282c30bde103c2098e15185636a42c28287242d11de22d84770f2e2f4a2f7d1e5058616c42d385bd17063d647168b7f1042358c70e85ef0c8e013c20a83f7185649a42728703107a271c22d82871c4a36a42f391de8e0708cc8638b168c8f16f45c18f590db617ec96645ef858638742de8b831eb2358c4108e2d23ca169c31381050bde10546159269006a017427286471b52179c8ef8e2508b611dc41e87a903124bba323cc2b0f4e0a1c712851b1752271a2f7c2c30b7a2e0c7ac8d631c5a189c0828e1523c21dfc3d2847708b638941f085fb202d0f8640c8b9a85870b0c2de83e1209a3cb437a8413170618648e99017081e17bc2f886db1106177c02592ed27122aaa2f7c2c30b7a0f848268413211a07ec80b8eb10b62169c2f7830794560c1c7da45ef858616f41f0904d1e5a1bd42099269104247fc5c1861923a601cc20785a71c9a10344418a230096133c9768a7c87c30b0c2d385bd17061c0c1f084151706013c16180b50c8d0f868f285fb05862e0c05a92dd0c7a1bd42f785bd1eb2357c3f682610f22091c2d38627020a222c6038117022a0ac43168ba107c222344b045ef8586169c2de8b830bde1c0e80b88448bdf0b0c2f78b83016a10545c1804f0c8f169c2de85e701c117be8f285fb05860b343ee83e1082d179e8ff8844887b30946118b9318410f868f28569013642cc6fe8a491bfd0b0e2d885bd17063d643f9804f082a103c8f28b91175a1c0c1fb82c323be02dc7628427045e15c432381208587013c1fb8499058610cc2248d87201212fc3a38cfc8587013c1fb85e70bde0b0c6bf8d471a9e360c1ed80af087a363480484bf1b2233fc6c5803307c11c0e5cf8b830b621fcc20a85bd081e2e445d68f591a96208493485cb09ca1c0c80391df218e2f125cfcb830fe616f42078b91173e2eb67e885bd1eb2189c08288191aba357c6a08d5b08661e9a5c8c5bd17063d645c892cc9753431c8ef47f38fe62e6e5c185bd1eb24b323f9c7dd1fa216f45c18f5910322e449d28b910fba09245c19123016a3f4488a925d10322e842de8f5917361fcc6ac4ba793620e944a54ba3881600b23f9c2491706448c05a8fd1222a497440c8ba10fda16f47ac857d0fe61e1c38980370b7a041441092691a82016c2ab807d1dba35540c48f4f06fa0c3c1a2488b9ab2356c4458d5c973716f45cd47a7a342116c3d34b9197220b3408292d91b392e465c187dd1fa249741249123016a445440c8ba10b7a3d645c84ba19c9a1fb45c185bd008a045c08a84130136022441090ed005a06f4034865d06fa1ff46f88def1493116c41e47dd970616f47ac8a488e0735043ee87031ab92e7e7ac822497373d646034b95885e17362e68703815e116c38191a09727116c7f491e08587305c1618c0a9723301c61582cd183d29266af8e01059a38b24bac64d005a03440d3496b8bba0ada4b0ca4912d625841d08974971f017402d8db0971b00640164b8b877615e4339823d24d9222e22d888a971317740674b87a61e246a46bd21311ad2e166b78e7b1cc202b473a4b83823a47143ff4b7d9bd635541668df696eb0e4c5ba4b7995ce2dfc1678b2096e31fbc29d4425884a2dc42134b75856e0ad45b8c55d002a038a5b6cdbd1bee0b1c6f54b69993637dc1688dea96cb391495b8f9e94c32d2c5bf82c31641184630884ca9483165c33b496b87320e9c4b549e193c229041d08a6096c7327c1628dc094930e941d5839f14912d7e37a86b696b72d2c1638b7e96af355c6ce8c1f0ade37ea22ad08d04c21e4411791ff06e50c1622a830496ab2d2c15f8b2096a7355415f8dbc969b357c15f8dc6804f430401382cb058a352a5a2d11f16892d266f58c9b059635525a3c23d062d29562fe85ff0cbe0bb23ffc7ff1aae32741678e0694372ae45508a5520f2286a5a2cb4b21862b9a48cc6e3088e10bc65149078afe4c0238bcbc70e2e241c48c47178e2e2f02596c11716592d0e0c7819317ed2d061098d32967f161c3044b3d842617dc17840d981b201140d44b3b8df64822431c4bd10c52ce62f08578966f0dcc1514b35890e138250cd2690349122624485389203240450c8a1a966706a4598c1630a3502160428b2f81223fd2596c11501a2024a595c5810b0a4a646cb4b2989961c7449743738b360dca593c3b109951f9e02587e685cb0b9415141b18bd606c23e2c6990d3a1f12591c6dd042a139258fc5e10f7d2c6e0ab802c949f1b4458d47bb81aa293c3dd46038802180a58ec0d50f752c6e2f0867296331d3c2ea923f08fd2c5e1e980e095d700745754b1587623eb250ec6f905f1255e4ab8a110a52287228dc51b13992c4e8a08205247e15941b942ed8ce6033a13fc3bd05da0bbc035827e8c5b0074316488d81ae22320ffc04103fd2c4637982f8961f0b8c1a24b0b9906457466b49a58696269213fc1cb04fd29de2e886990af118b6009862c8ce341c4338857894d729ac5324905920a29da535c91b09d629aa570ca2915c229c2584c193031e300a581c40310452c06159857895ff01348fe4a258bda2bec57c47178e2e289257dcd3b1a792be66378c75087231c2512c35314492bd62c791548ce719cc337857895e7) (ReplayFast.packedGroup 6 0x270c4d7835911c529c65c3835506b629c259cc9b1139a0d644724acf959e35a2284c53b0a721424265483d94b625ec526883d151d1e7e92f879e966b144c25f8766964b37dc2228dec929b1f744a6844b19712b861d884e2903f207c5704b1f8a4a264429189808ccf44343334139827201a256bc79105122b424d5c791050a2c824d3cb7f08a62b9a4d2c4e5178925266f98ded088e326a4a3c949128d25363ee8e5e9087210c48f48e9934a23a24a4c9a707520e6c4d54947929a251c4a445258a4a14a45554a07a11a0e524e9c303072123c629489888ca7194c34648efa4ca15e2356cba510e919c630584e285b70b6c7ca46158d1a2ce221cc61517d210e45f7461588a610ec62e46118c22133a2d9c5ff0dea1ab432f9070842323d4503835913d9021604282110b7a266219fc2ff067d15d633880ce887b0eec37a8a550c790b0e47788f0823f0eec08f83fb162d021614182c3046615d44e98615087a2b5c2cd80850b661a2c3f390268d17391c11986490d1609f256bc57513a60a0c1618615203e16ec1088acb242a11da565c3e31aa9021612382c305063c8c009801d003e0212331cd570cc636724e9c2c3046615d414189d31eb20c4c98949d38aea158c93482c3046649041e9823313a525864b089ec93a74a140d24853a5fe301a30acf591ebe04640288fca8aeb026c16142db8da219c2161c2db05861bd41dd87550c7a18542d3857514a9185637a82110c7a3bc42d385fd10a50b0e161861913a60474934861505b60a0c42286150c261b641a29337049628b62d8857893a70b0c16d89d3030a499c30b86130b763b1431c84150db62f124e9c2c30c320a0c98e86d905b64cdc1a2824b0b621a323a3c0d501ae00b2161c74705b616ec20790b305851d1e4e98747202e08442dd82c3268617ec36d89f68e8f274c0fd88210b4e16c43a39269023a0b6c1dd908d0dd60a0c2dd821104fa4cdc1a1834519aa0064187911505fa15e42f080b7005a035c9249397099d274e2dd85b105b60eec31d8609080219d416148ed9aae2d446fd474785b616ec10884130e8d20fe41f88f08fef1fdc77642db9efa0b6c10889ec85b70b6c2dd82110586492447685a70dea480407a8f2d076a1ab2476c283077e0df44768fa913a5280e5a78dec88ab487c41084e485b716ec22a821112c20b6a22ac5bb08aa0a0c1df837d042223b47e8821113a7366c4ed826313a511562b4845491db0d541a488ec85b7084447a8a0713b60b6c13082631fa2274a4f7c15b26ad23e634a8b5e91df23e41ce88ee92c348ec50448cb82a60594016483f91f20ea4465480d8da22c7a3ddc37d0e8f42cc776470393fe281c2748a028bcf11142268cc48adf082c40683ef063910f63c8843d05120a1456542098cd2082223bd30b13de0d244ee443d8f222b5c1438b24885f10bc4f7835511ed10be1ab835b11e1072e3c881ca860b20fc72042c39dda084616185bd0422163c93742bf94860e7c4b74211860a0b0c21785fd0dea28b47be80190b7a189c082908d24d22b6c37584770c7216ec2d382ad04221ab452a8845217a41c459a8b4d031240c4381922f27263d1c20682bf087a4b4c97289b888ef0c141618a2d0b7a04146ab8c1f0b4e08445ab88451b3a2e3c70482870b063cc2182c305085e1bd47be8019058616f404d847716aa18e42dd85a714aa2cd223bc305202e28b408b82c30c7210541588413205a454452442118c76161c7e8859b042110be16187bb15b649a4846863b0b0e28b47be80190b7a16ec2d38211217a1bb423b8b4d12c208bc06a80d70bce0bdc30489e1005a174c2b782bf21261c0c0aa8b350ae612fc3a342bf885e0afc6ac8d5b1aba2e546a0442f9b8210bc6e2456f858618ec3dd8adb0b0e28b47be908d0b4e084485e86ed08ee258430485d324d20bdc06b801901aa00b4117903713c216f42f385bb081e103421b93a303d64d942b74477858628b42c387bb0c76169c10890bd0b762b6c93485bd0c4e04146ab8c1f1b7e38045ab91e51bfa45446ff8477085e10c44228dfb1c0a36748498703097e0a1c27089c696af103c8268b5696a70a1c6ce4b358ffa0df45a947bb860a405c1588a2d0586105408a8117008a18e431d85871efa02242dd85a7082640b48a88a4916aa00648d586090ba210048fc89610f760fec33b4a499b7e37ec7008d9d1bfa2e546ff4305945a045c16190bd060a3f42516ca490dea0b0c5a28f7d003216f492086390b76169c52a8a2c94930b0c01385d5167d28b61be87fd169127260df850c8183082c060865c936b1e8c1f74573803215cc0f7496387320e944b1438d871a04e4185488b998a334466580ad18f502f60df80bc91070c74868830a90e3369c7158dc91c46384c5ca8e1a908726d41a78a2c82db23944d8834b13410346068816c841308244384703a126013c381483d8dde4b1a3f9c9c90a3e252a0bfc17f16691f7698a8e6f088e32fa160cdcd19720b046b447a98c324c723d3cd5f1b4a0a146f9443d887a301a3d2c43714f91e5e7988d588eff30a42188c24835b06b4610474785fa05f22b7c5bd020a09ec421837d183a35546f6856f1b35191e038817b081917be2ad856524f2038a09bc0d1026e132a23cc65d0c9a0df21f0d0b317890b0e2dd85bd17063d641618d630bde104c2de840f0586)) (q (ReplayFast.packedGroup 6 0x371c41d8e2c88e722fc2394c0ba59a20925fdcbc517e717b494f4a4f8db2293a54eca9d17892fa635d89f693bb48341a789dc97cb01047fc4139a59a3bb209ac13502712f6e042860697b30eec3fe8b5c97af01140ef81e50a892bee3dd819495f32be457d844108a634d2558cab1154d20a68ed856d2721114626584cf271214148c8444f889e327c4148e12889f2f5c227845119552f5e71a845319511a6634c8dbc97ab355c8b08dfa941b35dc5068c8297372e6c8f04bd3a53a133a3e1d28f0f852f467078d5f1c5e4bac68a4bcf8032046a4afc13112bd2f3624484ca979745543364bc9a7020caa5d6c3bb0cd61002462cbad103110d64628bc9086a32aa5e4c44d0866328a462cca51c4211047164435886a389245fc8bf2566231254ecaf308ea4a7a0cac41503290f1e1e38a9c978f4be470a4bc1964615d2176c3bb05d924361aa8349121906565e08b5f03292f0e6f68d5517162c325e0c0d9032a3cfc18a4bbf8de6003a5ded3a1173d2eee91a88228f871f0c0674bb9a76e43125dbc75507fd2ed6958882291d323a44214bada18a17ea558c93909d62ac2239c8b914f211cc5464ba189323f0a0cac195238a17925cfd13f26be450a5cdcf251edd2716776817f249126be40c8cee87fb159c1fe49a99bf2343425e8dec930f26a44d7839d13891d4e4c3875297173fcc6fc4987896212b4709496f92ca261c1ce896e9627369470c8de50f1638a22e6cb4b16d617345b74805939620144df4b018c3e11aa56bcd57125237ea0cac19501b22a6e2ea832a90b7216c8ce4a5f85f60e4c3688cd49407355c5a78dfa93a72e7c5a78e0b1c1a367c70785cd1b8126ae20e8d52931337cc6f68d9b1bde36f45ca8df0864b0c9419549198ada4e2a45dc89d117613b445b483189960c7409e8831092d236e308882290e70bec1c8486d840607b23e5d14110e51ef6042886c8c6711bc31941f9840a07e2008c01900211ece00c87bc8f530b8c5894765810a496220ec04108391cb687e87ca8d3300f43b243858ada0e12336c0190cd9198656b8b5c8c9f1a644e945f593562d7207cc0f90cc114860bc8520871b193c1c644958a0a12fc2ae842b004a157c24a45b38bfe17f400c8578839709840e545418a82429a254c4a9223510f616785f4864b173c19243e1a4be1cb20caceeb0f510366042839723ee065420a84130b4e16ec06c8eeb07c210f42d985d50f53009c4fb45b3876e18e400c8b3f0b662f1221ec085072e03642098415032a0f8421e9149062910f67bf820520cd0f862d385bb0c72161c00c837d087a18242e9831507c10656042839723ee4bcc04284150826169c2dd80d90c72161c1cb80190f5223843d983e10ad22d745e285b30c1217540ca47b38826169c2dd86390b0e18ec00c91491b1e174c7bf85590d2e08643d985751dd91ea62d385bb0c72161c31d8019062a45242e9855917161ff44a441e383d2078c29e46e381860c7c18b81e503be0aa429e448f931e123c4c4452588e2433c54d892a887714944c0442d9406355218ac9190dc6388421d8ca484ef2c9c4114195900637bc6f98df11b3617346de417d9e2a09dc3ed40d9810a00640be86f51e0218f479686e1062a02640468a5f01b206840cc8b9b085a1e8c85c40d982fa1bd4796863d14be49742098821062a41ec04685bb010a00642d8868d0f521b848e2841503f640cc06c80b3016e02c40ca86db1f4e236a52fd1c5082a23b65af85e58ffe27da1cbc0151ee905f60428315013205f447685e5056205f42098821062a41ec0468099238a10542d885a70b7607ec042903314be036405980b70c2a4b341cb8ae982c61c0a06cc01901b242e252fc019016a354406cc14d01b123b60d081991736037246dc397133e04421cbc56d0e060e141cb8ae88bcb05f418a8099010a186463c417d8826208418a907b011a02648e284150b7600643ff817d05622ebc40c85e5033e06843de906716be1c0c24c896111d91796410862725e62d7c2f2417da38a1ffc2098821062a41ec04c84150b4e16ec0fd80191e5a156446d8fd31e8a083407c86c10ad20e54580819f065a2b340be89f719ca436c2138a5f0e052c065a081312075236e2098559238a1ffc20a88da93f32e849168b008bcb33bc81985e508ee4c32081c10300d127ce6ac8e15059e327a4d2ccf91a320b3c63548db946627da18ac085062a1eee0228bb701410c568e28415082616ec41087ff062a1eec5d690668f7716ec313842f16be1eec2f2cd55193637dc6f689a51b7910be21788da862b47143ff8415082616ec4108315103233942f289f911e613b44f990b309ca2ec61be820320cd0c568e287ff082a104c2d885a70b76021430c84fd0c5a028400a8047176215b415d87bb238a0c525d8cfb5175f33944fb49a58b0a478478d8f208bcb339441085e50df60f5410189a4975b080c2728eec8bcb339447085e49753132c18c912922e63d922f2cc9b1be637b46f78df70bca37c25d0c3650e592e7e6ad8d5d1a82357c2e68d4a97374a341e98b938d9e18f230ac0190c292ba6574831a88ff02e423f4b919df22e1e3578b4096732d7c5e24a7194e22ce25c1c4bf0a752a6e2768a9a96bf2d7c655900d19492d7e5af8e0f08a638b25afc44d088e38525a8cded16a23552592cb251be52d5e26483f691c7) (ReplayFast.packedGroup 6 0x29ac37c82f90595045e7cb841b036204dc128811709a210a45c58aa6885319e45c58aab09e217ac3db878307a9045e33c8ab108522aac08b85eb0df2312473d8e610d064bd433286411f6239d2214c4eb156a17ac73d84b11cc1045e55581170bd6395a128c5b503624d6209bc1371d9619ac02f8251256a4cd448d42519d961b4444a81371d9619942da866904a224bc21482091a4a0c7c7d6801701c510a688c8fb101dd094609b881b1d96199440e85d30baa4b6c35086790932094427b840f0f6a11943f19387058239ca20dc607026f06c402f8ecb0cd219ac09b834f059728d42758a38826f3b2c36888951d9619a433281b100be04dc7cb42099f0a0c7a09bc5e30d4216d47d8911901de221c40e85d3026e312c6238c43188202b43e48c091eae2f8a09bc8871562064403c88c1260615bc09b860d1531070e2f58c2a8363017c0d882cb093219e409186070412134433484f10d061edc37c878314de0d540e142cb836216ac2da805f275628ec1a78add1d96199444885b50b564b6c3338f3f22aa09447c2840f07462a7c18f8a8d02d244e4419898d26962adc20d851f1cd106c602f81b127560b2c1aa834f266a28a2165c2690b6a06c4127915504a23e1418f913907950b0632d854f0ca90946765866927562ea4765866527561a8413484990cf2055c0b58f5f062e0c2c8fc82c109fe0b2c2c0901323d1093e2d585b515b906c624c867900be048c303820909a219a427886830f6e1be43c181c306aa0d3c5848a73145205a484c8f0912e206c453641c398920f540c6840f1a56130c0e142098c0e048c2d585b525b609a433c820906aa064c1a78b0918ce055c0b58f5f181a304412782510d8210a462b840f0986316c2358c5f18c24a4c26986f905f228e2214c4991ed60fc4320878318c21f34260865b23de313a104c6070246312403b818d1a5605a40b58f5f09be0944214840f098640247328e751cf2134c1048a84885339ec24c8e6107aa3dac3c186410f9a39d432d84c11cae1aa421443d5989239ec8f48e6082db29cc50e8a3e80bf239402f89cd274e271c1fe850b02da19ec53883530326063c60286f7134205ac1ea8f09070600220b6c05f2702272c42088e5274e271c5e489b90bda05b2285d381139621044e68a0b139e17ac0b6867b0326319a0b6c49918920634695816b1ebe35bc8ae8e610b12103c261878880bf017c4728193108226e4285854725b64c0c2b0816c8a8f272c4dc85ed0c0e30aa285c9cb0bda22b49ad80cb0e3618c20b6cb1102d906c623d81b080bf017c08289b926b637ca02fc9cb11ca16ac2da88ad137217b402f840f0a8e46dc622818d0a15151e96d934e8a1726e44208e711a4e3cfc88c9195106605a428587f31cdd017e4dc89cb11ca16d420b87050e32325402f915d25b6151c0718f57002a005c02884511005151e2a38d6b159e05ac0b48c5c8e3319a42018ecb236e181c73847059cb6398498c8f3f24b205c2371c16b1635168e3198aa087ab3e3c1ea82031f8d15be30f81708a8b3ac490f808289bf048c3038d6e84f73c2475884df09c2168c90f4183a6f209e4826827b03064cc2292c0f5247d10a66b68e55059a39e21fdc6f91f390ed64a687dd1cb50b2e6048c3f05962f8a1d1c61f08c90e5e1c88393055e1c6219fd2bf05be493455e4339888e3a0a174c2e912de29a41d18a4285ff3f7435c42e992de0ea41cd8a5284a7298c45942218a4a2bca104c8f11569078e2378a98832b161c2d58704826f2ac48058a6a823f220450089eb0752254208bca6b074e2aaa06ccc7d1419028617f831c812b44fc2344089841621b2032c195082610547ac811f012a022400c80648113086437082150f222d9c891846b010620945b98b6b169629845ca915116dd01960ca8117023e0194044819518f602542d585b5082a01140508bb3162e49dc3e0820b25da03642b08755105e2c4410440d98a761e92050c0650112065463d8f59008a1e8c58e83fb0ade01a2032c19518f601141cb80a121721514032806704424764209811f032a0114050806501060e5c85c81e317ae3d6420a80d9012a16d418e86e3181619fc34083670c060e3435c4095832a045c24c811f032a3d6420a80c3026e006404a41378cf22d9c1548b2100862e048f98b58812b065457d81150112047c04a8f5901b2104c20a8045026e00b43e08747016a482c2d585b51dc64a54129881d05d22bac3358367105e09a496d86070bc10ba633490d9105e181c29c86db17d2274c54689571b96048c4168a5a84a70ed45758367067d025620a8195008a091c8828067056231ec0508137005a025405982e925b5047e0ca811f022f045c3dd411f823e06543dd808901b24e0419c8c7b18ea104c20a804504a646a49c0832b06724df47ac892116a2318c05b842901c2488c8164b5186fa1ff45c58b2502222d42490d0b307f6038405b86db124131ee10681150a79094e08f819501b20ce49be93811eb201147fe920b23fa0aec0708089022a094c1108b1d0add0ce61db83bb067131d60ca8afb022a104c06c937d0112105409b87c1023e011401680b527020cac7ac8c638db64b344e9433986fa2f6208fc19501b24df47ac804500ce15a415880a101ea047c1998339062d3176070933b26312bae0708aeb162d305e7008e2f1bca))))) (q (q (q (ReplayFast.packedGroup 6 0x2d0c47a4161805e3e5c47a413b827605f40178825133208ec0b592db0b5616ec20b83f513ee09f43358161023a10d446283eb08e63f1422ac46b085f03fc81543eb9abe309c1458df282c30b3c0b091d307c10b3e815884510a109f60a188c5086a070e7d48f23059e47fc869416b8b5601cc206904d1d623f14854866b055e05aa0bec13b0b5600bc0be81c304f905f609d86690b6a16ac017840f08160f7c0c1854504f605f430e83eb085b2d7c4fb43eba3a60f84025831e82d70f840b5831e87bf00bc13ec23b133104ee0178eed249209f49c0937d02763e147ac8f5f0b1600542e087bf0b3243644fb842b19c904ee13e802f13324924776823b0836060c13d848307d642cc7918013003a0c7c0b484c113ee0f7c070813a87d73bb420189f70bae1b6a13ec02f13323bb42d3827d1f0a103c11d90b308a909f620b802f0b62169c4cc866124923bb4201882104fa3d647af801513ee3304672842f0df61f0a13ec40b010a1984017827d209a3c8c27e842f085a0fac660427da4362b2c4ee827d11ed117e96d82490baa065220dc58918990406311810087c7021406f410182020bca1e8c4cb099e136c51142ed96863e5a133d15d180d00be1e882671f0a3d7c7ac9367002a0bb4017882316ca4ebc18a8bc4805f0bb41338f5f00264d9c7ac858b1f0a0f4401783e31f9a166c815827b04fe2d921f1d21b25da0f8c5a187fd00464cd449792ad16510f8e6cd8c1d1bda3e5c6fc84291292016c97b42ed805e0f4413383e3010a2bcc7af801726ce3d642c58f850032236c214841b167218e431d85d505d910a67cc8df287c73d7c0098f590b163e141f18fcd0b3640ac13d827f16be2da427e88e087c73d7c00a93671eb2162c7c2801907c62d747cb8b6904a218e431d85d5233a0e2c2ba43e3a436106a0a1c59b02850b3e7588f23082e0074435427d86b60d44484426787a200bc1f1826704fa4e9c4118661059e16c42d3827b03061ffc13fc619003218ec13f8ae284fb099c1f183d1005e006421489c7059e16c42d3827d08be106c24292a50af112162ea85df09fa10d4470445f9f8a117a13ec5a704fa0074844845f0e9e1ffa22fc0850ef608861108bc48853099c1f183d1005e16c42d3842908be131426f827b05c612140088ee90cf6239c0c982ca89bf486c77c93610ff913162d885a708be0b3c13d82e3090a00443ff445f8c320ef400c8cef05de09fc10988ee885300bc1f183d126f2106e97987fc84cf0f8c1e8802f010a099c9d38823059e060c214861905de08148f38a7084cf0f8c1e8802f010a106c4e382cf10a240ac133842985c61f2c18f4267810a18648e9886b0b4e099c20b441b810a106c3fe8bd926f2486c13a83eb87d60c7a20dc08516750fae00c816902d608e444c43e387a200bc00c8b5d169216c42d383e3274e208c565827b030618641f58b7d0af218ec1d843eb83062d745be827f8c3218ec2e885d5080219d413f43e38b62169c1f18b7d003215e431c863b168d0f8e1f185d10bba04421f1cb7d0c2615b42d385b11bf235542c18c1d010a006431d85d501be2bdc0b490cb06363e5c1858ad50676366a1eac05b0da90f462dd802e873f0e9c1cc8916819f033c2808676838f007400f81c700150d3e70a8dfb05a2327a194c00d10f90b3e1f18852859730ac60382cf17bd0006000807a84d300dc03d42519a1a37b46fc914f1bb508262f58942838742cc2a241b1912a1b44765416da43a297209bc20d05e5048e09a830a80bf45cc8658534805f00bc02f8f850b1604aa08bc5ed1249017e08b802f00be048c49c893b026e24f42f581b10cf6319c1458d96826f00bc091893b022e0ff402f813702da208c0e18a7106a21bdc4848009063e1fbc99f8f0883872e2c497416d80be00bc08b81370d42048c0b68a7126060f4473188a100120c7c46a8913018e13041cf80df111505b624c805f005e045c09b8123127205b426884f30f6e1e0c1ea92990bda0fac6f6416d8d4205b400484c117f62e120b6c4cb0636133c2958f64824705b408b802f00be048c1ad8193157a070c560412382da045c0918df683b7438c560416d822e00bc9c0816d063e0c5c09881b114e20f44731927524a20aec67741b1822e2df20b6c05f005e045c004853116fa29c41ad819326062af46748a8f01be17b45f74137a6fa0ff49c086610b12103c2ca85c1189a165c0b68823246a1a4c2ba86f7026d05b600484c5063d04de5388aca822f2f24017c16d022e00bc49781b1026e24f449c85eb00be076c1048bc683b724e42f5814103b605947af825083b723540ed892484a330ac1458d62805f05b496d8499036204dc08b893d127219e402f85b50b5613dc3dc87b70e4e1e0c128820909962494017866909061a0c49b86f908be246c49592b1256900be24c893d0bd6249418f80e31eae005400b802f08a22894194814523ba033466e4251893213dc3db8783127217ac02f816902ae05ac46a8f5f18221b041288c2b0516365c8f48d7883b70eac37485eb019a14a40ed87290e561f643fd90950c5d094620784c508d624949c385291da106c609b8117127a24e42f586071bed05b609b8606822f06c409b805f022e0d540c9834f0c0e0944334826925b61a0c0b686f914de28a42f58f1505f629141d08c4e84a30d3c1aa826925b6) (q (ReplayFast.packedGroup 6 0x2fdc6108c1b083a30b2349c3c505dd09ee13d88128d17232423a8abe8d0703ec4084385861e0e12337c13507b90f2636483c88c6b18d427141e7a5ae12742588dbb050e364a0f0c1e703c201a2335c2f51f1d19a632f86b88ccb19741a244ef87623ec226cc4d909dd19861be864f9e12208a277c4ef1d7a127476b44a59d9e3b4c2528eae8a1b06ec28641378032193c1c78707026d10ee21d8a7c8cb7004c9a24655821239fa118c7410461194e1bc80648c6b1b4436c86dd0ae918361b280648be71b1489445979b1e14d483045958d3a21ca2b5c0df02ca079442e45138d2e144a2a7c96312f225b21d5c3ab12c1151e45880c912a50eae2a38a73075625c22a3c3a7074a26422a2d3b51521043e1a6895881cf039c08745298cbe1ada285c12710c502ee64e8e010212307a05cc0b9017514061e9903888ef140423b88d08a030e9456f44ff86a6287a153ca17054e294a278ca370696299a26fc35306b2289a262c9e906962762242ca0914e60e6452b4477874e2362236ce091c0e1a94702445f8032194a21ec0bf177910b68918b8923750b7616e895b11a20d4c4b940c1842603021efc3ab074a24121d0c3c500d10e7e52d92cb151d0d6e18c81350f290c1e4f091fa85b71ce44dc42cf8afa17cc7bd427f8b7a004213ec39f123e0e844874253899613741e842519f8e15e43df8ae08493238c994892f06b6299a0cac8c1118613a44634183862e454c18f417d84a6296a0b5c4411ccd0576421890d11d105660ac80cd0196229a0acc977018e22d2086cf9704a100be1d282be802300bc086816b030600440b0811b00324b6c77e85d3032900460c1816b021a00bc0d4811b002205741bd903d003209240be822d02b206ac79f875e82fb20140be42498b0e17545df90fa82bb00bc08d8ff5030600bc0d4816102363e3406f822d0f5a05740d5909302ee08ee43d8416830700bc0c181a926ce00449668998830700bc0d4811b0492060c9b380110ffe26620bec9991396252c4d88ba70c6a26fa0b5c5bb021905861038215035504360be8bc902d600bc0d493670022043413f80271331043601781a900222cc4042816102d600bc0d4936700223d2c11680df13324c34086417d805e06a4008817d1e6a05ec598417d82d600bc0d49367002205f477380df059d05f613e802f035200440be823b166109f60b5802f03524d9c008827d059f33bc4cc427d805e09f413fcee707c509f6042816102d600bc31381a926ce00445988f4b04fa08b46778945133626544c988ab069a37dc6aa8c9b1b7a03242e5843c84fb00bc042823ba4523d2a0b5c02f035200440b5824904763e3c7e78b308493092408d81a9207a3cd402580b50c9908ee0178011023606a49b3816b0306266442381f5a6b626e20bec161005e06a49b3801102fa3f3c2e0858903ea266c4ca8993069a3554660846c83eb1e3c4f98ee90cf612c40b189c282d705ac0be41838492012c05a91230c9a07d20bec011166600ba0b5c085005e06a408d80111e96081c116909f02d616c42d382490baa18ec31c857907620b6a0b5c17b0c6e2084272840f146626e20b0c02f035200447a68b30823708147d940118cc205ac2cd81830b7616d4008811b0cd64b6c5e786068237166c7d492db15ca050a008c161005e3e34330816b0b361a2c0c1801100e6391c04185b5035608b489e824703524d9c0be8fd70cd61ffc96d811b02c615ac951849313fe382424f8e0282fb05840178f8d0cc205ac2cd868b1c8e06ac1168011227a01640d49367031205f41f589ed13b60d246fb8d55183a37e47cc857b1e5d05f60b5802f1f1a19842cd868b0022391c0d5822d227a05f40d44183805e05ac2cd8e47035608b47c686610d16004489e8073003a06a49b3818327023d8c11d827521660ae46778ae8847705ac00881830836166c0b0802f1f1a19843458f631c8e06ac116913d03524d9c3ff84771785060e008802f02d601cc0d48183082e058c88c4183802200bc0b5859b1c8e06ac1168f8d0cc21a2c89e8073003a004c12381a926ce1ffc41090ed15d10046017816b0b36391c0d5820503523c8c81580110b6a4b6c335859b048e0bbc0af89f8802305ac017859b1c8e06ac1168f8d0cc21a2c0d4936700223d8c20d818301be07ee677842c830705ac2cd8011083600bc7c686610d163d8c72381ab040a06a49b387cb11d900460b5902b1e4600bc2cd8e470356081412381a90b62186417780110306014c41089f8802318642cd82470c76004419d866f2075060e0178f8d0cc205ac2cd868b1c8e06ac10281a92056186417787cb0b623c8c0c181fb060e2eba0c1c02f1f1a19840b5859b0d16391c0d58205035240ac30c82ef0f9605f69b387fe82d700bc0d49367047505860178235035605dc79d81a926ce3c8c11d413b8cd22092017c13b0b0e05849378161005e04ec0428bc90b56161c3b2811d15b6117c80c8999059e08ea0b0c13b005e05840b581831f0a4d9c0be8999104a198422f860727562ea20c1c16102d604ec01781831e7e103c4cc83eb25b627dc23288be82fb19a40be418382d604ec20b83df1d6219ac0bececb0c0d05ae5e4813a82c304ec01785bb0b4e3bb492489990cc2058411d8f851f463eac9b38015275e0c544fb41618b0e060c13f827a827704ec9b3802f02c2) (ReplayFast.packedGroup 6 0x6b628084ef032a146c38180bb035a079c440459586660d9420b8eb10b4e18e437c85870c7615ac9c28f910b2a18e431d83711f563e8c1868015002e2b343a78b15071e0ba22cac019063a124c2ca911f0e3a2d845aa872a8b2b21d433b889a8ad70d940b184cf270a2c9c33b8aae866718e431d85a7003215ac0a184170c762cfc199837d0ed23902199cb3f0ba2174c31d83b71fd6419c20080df0402136c81f85390a3a131c26c9061066622d20a1c58704c248440a1879104a115ae31d85a7167e46ac2ea85d310a60df41dd87690b2a100419b886d1f4615ac18e486d862a0c1c05d88ba90a70edc1b08968828709843c885d508020cd40a1484f804e1c0a425c4cb0a560e144af84969093058c0ad853a905f06840618ba5105d033e12984cf019e132a41dd15d135633e2416c013003e059a2e6c7910b9a2dca40acf89264920360468826894f129c9924803831a307a28ec75f12f6264428e898a8ff72e1c7e942e98e3a132c21d82e90a7638123f9cbcd0a751e2e46084711531141e71e8e991d1a1e2c6d940cf8a72141c0674333866638aa3e4c75303a61b144bb47bb85c62b4a3d4c40516011e96388800d00fd145e28b8523157515ce1dd85728dd71bac4284731858e20ea384cb4516f11a5e10687a885cf1764173460d86c61832125c24b109d1946117888c8a87021456c445d8a861172327c3db0e6117ce36c880c8b2f1a5c59a45738dea29522afc22f0ae5153e88f8b188a93092c425454189421c2219dc24b06750ece1d98540872f0c0c1cb454789264de42f945139092230221fc5af0af106ee0dd855f1f6110863f9887a87bf2a1c16ec3df05b9059e20387be82af0e644b2415582ce055401640c18182055c5e443838996257c89591290d061524016415790aa00641ba9271013e06a40af814f2232161c79f87f308e63e246f98e2f0cf62aa2060c0c1179102b60568d5e8183181c40a842122ae00642a3858f2582096c2e9864f01be030488c865b24ea4a84289859721a9030621085470c9e037c2c7831122aa26cc96085d30626096c42a86070032055c3f98473087e03043d286510706418438b854f1ca5194606f86a10ca110fe00c860710aa174c21081570fe611cc06f91552012130c1e4934b10a6207c21f47a581822a1c40189f68183030414a833c8c9f163c96085d30626096c30386a110aa00640b48153205244643f98fbf08e6193c32881eb09b21e92328c81f0f91151e32880df0842181c00c882d0792151c2c680532232130c30291550ba6009c3fd8eec887f394c65e8e671cde10fc7364547905a194406f85471e7e1eea416c65101be21b4416924890db10848ca85478ca2037c24c8547105b2a6c013454781be0a0c2318b0b0a8e27da328c4210c0e05940b491190ca24c7c924882d10da0c3c14b9253248a009c643843721a921b642a860703062a6c83b482d8c0e0f240b4882d1045194621081692232181c29781eb2492009c32890d490c7153c755485381820d02416c60707760d8c4169281030a41542b58026908b175493590549087009c776481382d22c0a328d13f062910862108bc888eb3aa4441442188420a74328858d22aa10841b1860710aa0c7423a8101004e118c4fb854719491946210829d08420d8c42a8607063a2a6c080802708c62f42080caf701be41dc1854095812a040223ac31d20ee0c2c4028af707ee14c40f9446388ea27da214cb4d1c01108618f84211dd60042210c31f08423f0c24c82830b1e18142e986070d42215400c91c5081e0e8c2398df3184e34547178e19228e19ec95d82c08843181c40a86070d421084239881288430c7c8e288550b1e096c30285d322ae0064303865f24b20c6420b8efd0fe610843288403040a118c57b82fd12be3aa42cb871708511f267368e731cce396c3e48cbc90834e7c40c42e785ce48fa417c1990132217223ac8b108ea2812416c26b24351c1e1e2870705dd0c9e1938e00904b026440ec08d0059147e4c7851f1571206e7d2830a902734547178df31c1e19ec7f848119fce0b023ceca77072919ce0bc84eb8ce61e72214c429100622d444e84eb116d1d7e948875e900b005c02990b68ff719c499584e28ed30eec198840089d313a454246518ca204f43f9448b8ed238a209fc025027e122c21540bd841a02f423340ff88d2413407f47f38d06187c77e47ef9a2a38bc6138d5f1b4a160c0c68ad48fc711cc5b94729831a1ca2199cc29021232a20ddd17903760cca3eec83908d51f0e6fe8d9d1c061e2c6ee44a39c5e38ac2518e28887f075c21f47c1802e0c2a399c01908fe2b4c399465386ee194a3dfc68308d51b5624c86d4894f345471484a71c1d144e0df85128f77418486a47b9a4ea4a8433847ad8d061f04233479589622d9a04ec09d0f1f026c032466d898e1d0424b43098cda0c2438d47678772158c4a340ad9c5e383c0568e288ebf2a4428f8aba8dd3355c60f8b530dd11abe35782f08c6b0ef41d886f9167a18d23a0d2ab099d1ce677e84728e572d9c2b1916116411ca643f807e8e370f1417547199a822c346cf470582ca26d2357c6af20691be67ad82f08dd337ec70484b117a91b5618e85f30e3903fe233846501fe4bea199cfb122f2159c3b341038c920ccc08146c58d8a404471546c5a636327c2218ca48d83))) (q (q (ReplayFast.packedGroup 6 0x2a0c4f88a5914fe283c0fb8a4a887317b453a4427897e0fda212c02506024672210c923152e17ac5494409810a4ce4298860687cf1aa43558e3887b338d43538e3687ab2f840628c3a84672dc429a414d829a069a0cac19513ed05d62518b12829f05d4742409b8136006408e82330096053c5974233846628621e1c57f204645120cac19513fd0ebe2d58625025d0e8683d8702862b10e418a4385a5922af21c1c04d162d0dc600c92cd012226dc1809114869b28bc540834d14b10d165958d7a80e7091c039802c867300643ce43058032197c1e5410f874a0e6408742c992f625fc4c6428d8af617e478d8f1084d3355c6fd866322b9094e01b8f8304d108fe134803722c508e62b0889483f7160478c41c7a3be434c4e441b38c0e455c33441ad8c0e21548aa881a834327dc0ccc5db1409040e70a915d1ac502ee7168e011b8e0b1c60b409580321974081834480af00bc02b816306ea0d947b381990a5a025420980bb0303208483d40bb80ae058c0cc822d005e0dd41b28f670a5a02548e2882f21a207240c48499017628ac67289f71e8e26943f889f28177015c1b2816309960664116802f03f60dd47b3852d012a471441790d12252026420985690b62169c0e48379093202ec1de8619035a15643258427091a339430a868513ee0b244dd8a5b042e0ebc3778a85151629e452681b308b902ee0178b5f1e8e2d9405d89d913a2098c38c40958b4e08b40e484cb0312126400c90351f224e1420b90c726ca002c75881810c9a191c7b2913b1ebe4cec9a9809516be1fbc1d089af0d820424457419980ae058c2658f67005e00642d385b10332120c29c86f50a51066602b816306ea3d9c26580df06ca00640e391c5034206640468099063a0e0c1c2912b109620c411c8732838f015c0b184cb06ea00bc81a841703023d7c18e8f6517a633942f241818026005400b887b08a24d4a02bc1fb005e00642de85bb0b6201941be841700ae05a426785310a5a0604204802f0b7a01942dd837d256207241a381c7061a0bec11f8f550db60f5211fcb5f07a9071e1828e41063a2374130824d1eb210946728307047e0b6c0be828d26d60f0a0c0c169099e14b4265837d00323d940c0831c80af015c18783d903f600bc2dd85bd06fa0eec03284170b620d1c00c80df038e426433a8f09060a102c204847b09821b8c0e6844f056633bc1b841c787b207ec01785bb01be2f147768847091e0ce41d292a680af0f640fd85bb0b7a0df403285b10b4e132c18e838512be0cc417d87db077607342d8841701be015c12984cb092e2f4c0e343d98626133c01781fb0b7a0c342dd837d0776019420b85b1003206040c2867508120734511437193f6253c4f4880713e906067af8017002a004c43d84510c2203fc9a98469030208345ba41fb83f600bc37d837106de00642d880650c7a105c309845f070a33aa0fdd069005e1bec1b8836f09fa019431e84172276004c00e913d1ebe4a1c0fd423f9c7634c411f8e9687ab0c1c56b93050cc50ce62f38338874331dc64f8c6b0c8a326211cc50921b60e82067cb27019d06065278345042606049a9887a838f132c26780190472122486d8253038e1082030c0610c86193a19cc339199d0ec628e887086673a4c7698ed11c961cc46ea431598ae31442208be685d3457497142ad804a121c33842779c2e45746b2426781be07a442e425196aa2d820e0d2d322bd00be01781c106ee030211fc41d1cfd07062de802e833f35644378d10815f02bc709419d84ce30820cac5231411050e1d38a58817702ec6ac8d11238e377a05dd15d10763592057d15d1ac100be01785bb015e01940cf80190826181c2b08eeb0b0e20bc79f925922aa0c542e6812e815f00bc2dd80190cfe1a04057856101760c4c2c38f3f24b204bc5b38b6f16e6158c42f8b20817700bc33f8681015e16ec350867901760c92057c5bb0b0e19e41f389190c0643ec2e98bad07721e445b3823f07b22e045688b4b16de12c42c0805b23d200dc057877d0f061bfc3e681250616441c5ac40bb96ce2e047f88b06805f03040a185ff0bfa1bd400c85a70c720ab42d9802f1dd6079c20980651782023404c882f1dd60c740e083850e0500be31c81430b4e16cc00c86f50bfe17f42b982ad0d7202ec0178575076e1e445b3837d03122dcc5c08ad115ce16041ea402f8c72050c2d380190dea17fc2b9802f076e081c10a911f06fa06942b58b6106262d54381402f82861bd431c85a70b66006415686b90176105c2ff85fd0ae63ac431a823d076249ac422819d06e215ac01740bb81863e8c06f81eb0d5900be0178313109d00be38e8f91159a1c0c0ca8981005e02ea0cec37d200a037c13b83131085050e0a1819d03cf067c03241ad804a11fc325419d828618340ce81ad06f9070677580190e12009c23f885a835b026404681a11dd60c74306882f22b246ac23a81ad004a4cbc185854f03821bb20d6c019005a0c0409e82e8833b050c1b8806482870ccc00c837106ca169c31d8639035a05ec0a1841709de0c4c0ce830f02b6079c2c380190a0209442ea86bd004e4a8c37444ef82f618e431d858700324d949c28f9104a215b42e985d1207e037c06785390f9106b631c863b0b4e161c199836506e215ac20b8eb10b2a0c4c0ce819702b606b40f3c76716c1) (ReplayFast.packedGroup 6 0x27f209bc04d063d04c623282e708cd02be0d980190dee1bcc36786c70d92161c0758499013a021442a8f3f22aa0e0c14180cf087204c42078741099e131c3f385111f4a19b420584dd0e8e064414a80af04ee141433d81368323026c1a1843710c61c5c6f5413181d606cc36486c70d9e1bcc37b808510aa161c1c18019067a10e404e86e5019e161c04291551e7e0cac8ab801927524234934851109ca1bac0c882a305020d047b284c902621d1c04d80851dda067c2144191a4d21394042832b27523cfc2f1809b052a0d0c94f8bc51202183c31787df0ef20e7c9c392930efe064478b439f903e37ca0d9c587010a03ac195857103650e0e04e8085064a00420e5c09b010a4e1c9498359098103ae07581cb04c21e4435986b5010a0a5c335867f176d072e35986b501d6072c298809d00220214195858724b2027414a811d2752434c140833b062d0cf6042846e81d7021419e85310a56145404e809b1f0210041d885bf23aa0a8c8aa92591e7e03ac1c189e5183e37ac1cf8193270d0e7e04e83830f7a3e0404d839f13ca286c277c67b1c110e0e1dc8fa50402082c1c19026867b1004298833709de16fc8ca86b5240e145404e809b010a161c79f915519b60c4408e92691f92030c19e881f107a279456144ef866e14ac20784cb0b0e021492c83191eca44ac26d83fe89834a4c54785a31579100623f833787620cdc0428324876302741b5cadb03390cde04e8ada81a31c1406842e98ba621620b5c8d71ce205ac65e427b8c8246b20dec5bd098218ec1d884151f0a0044277856d0baa17f4200827b10660cdc0de8331063906f641980851f0a10542dd82e903790cde419808520d206f606f8b83037909ee1d884150022103c2dd827b216613846b98bb084f713bc2ea808507621054008863b098210042d385bb0ada19dc19886bd066e09ec20785d3277e17f428087030932021458982210f860dac86392a28a033e1401384292126037c863822089df0ec47c285a7098218ec31c8587003215e443a919509de1ae430443b1810a00bc0088065082647142d384c10a0217542fe87fb205e0ec21abc21702fa0d5c16d43b18baa174c18b831f240a151c0ad884926960ec2282cd5517861a246de45018c7618e42c38019168e15e2277c5d10d1d13062de808509822c8c2078413005e0042260c5bb0b7a0eec1db8085098200bc1be84151f0a4e142b18b3089830edc10a820700222f640d391c50bea2cc2257c4bd0b39129e2c49358894712bc0ea81448653160c01a828b04ad01f602d807c84a70ca4129448f8a0a44fa0ffc18d03fd123614e8f5889133c140a244838536067223fc09b08a10eb688b83810e921dac1d6442581562c143ea906287174d8c411430980321bcc2d685b70a510ab687682ad17450b3e22282ce85d329049b2837c84ab37dc64d86991bd900ee01d913704a9074e61d8c2f0d4e30f20dec02703a6254a0c1c183062e0c041c5867c832f011c0d341378a3e2a3a02bc08500ad02260cb808880a3163c028927315e101460de8049026e09fc028858f06320c0c5e541378b1e0c341748136837b163c18485d5037a186430241bd8b1e0c242ea8fab0e5a06f42128faf0dbd0e5e2c780191f460134241847f1c92175405a8695072e05bc06e439784da09bc1cb8578890701342c7848323a6181c04280dc89071864931447f809a163c3738af724e61a4a23dc643024e2b2223ac5bf08a111762df801088a3019400844398136410c032811c87a3026c0328120878f4b6c235438f9b6a322c6db4371876e0eec3fe4339813a40da182c2a103cd095601d825485ff0b8c3e542e9853a2bd47c28085005d0ae617f831c8467037c0b481c7a12600ba0b6c16d0be210e20e0c09b1dd906b68ca858d060906761bb80ce82eb0ae415a85dd240504e62ee82b8819f047400c80cf01360c3c189836f052e42340ce85870eca3b6c85e838f027208bc93b849902ea279413441758b0e1d9404282971e7e05c4187926906de006402591391066071c20784e102ea06840cfc3c7252506760678313061e0064025809b010a04e4102822f24ee038424c80b5016e4b3405d81a108a2119a09cc04b24d204845628b16819f0ddc08e829d010a16e42d780cf1e7e455484692690dd60ce484680850c0e1a848aa8283020a0d8c18e81ad22522ecc0e4855f0a62424c7a386d5015a067453e82e9033d033e2d785b900320a5c14e8283010a0dbc0678009244a14a476d86c9211a49a409c81c1046608bc06b847f111108ce0428233259a20640b886db25262b5c1d2897a8467026c04287f7034107066af8e2d1c020b345e84139a4d2026c02783f7097e138c29880e1016a04e2067c29d063a0dbc1b185b900320a5c1418085020a1bf484692690dd611d422e80cf045e035c444874723fe42ec09e83710342129a067c345003208cc24c81c107a2033c3f9861f10f5117684685a908ba4ce4267811e88eb49a4846831d0b5e16e400c8085009e1fbc23a847b045e22248ff847fa1760dc40d0447b809e0fdc29c91df0b2d11d60278b57267244a43ed80e1016a417a0e0c19d25a607043cb446f8c0a174c2b743c7813602145e2929f059211bc1e3445f874a4a4a22ecad71c0237ec2218e04878f1bc41e34451813602140d084031dd901c6038818683ef)) (q (ReplayFast.packedGroup 6 0x47140528005061a37a414e858b03ae04fc617803d00aa3f0c20784991866073c2138c3709f2006a0e7cc3503a600241638c38807b37a46188f59007904fe41b813e800300cc3928711000104fe09f830d1bbd04fe0028033061a37a40eb857b0b160a748e280a507d212f41f887830f6e0a3409f81cf0b3206340ff84f5039219e42e0893500ae10ec29d8e3c839f0fa420b413f800a0c346f484bd0066075c2bd83f10efa0a343c087d10f061f34380829d0d4e033c2a9813f2226073c7ac8cae839f114c0e7413f800a0c346f481d70d4e3fc433c84bd006615ec1f887830f9a162c14e85990b82189c14981ff061a37a400284bd03ae15ec1f8848d027d0a361868005006637a40eb857b03fe063498384bd07e21e1c3938c01024a3774268830d1bd2001425e81d707d2029418986a703aa0744067863f091a32cc65a84971f5a2f4c2958ce51521075e052830d03ae20dc72141d7861a37a42c08005238a02941868c3b053a07fc7ac828c803704a43e384d3003500f625e86a703ae2f841ea803c858f112454842ab896a0634019851a81570b442e480ab1ef21f549b6429385560b3a09fc7830f9a1e1c393877d0eae07446788cb1097a04fa146ce3f03a232da0e7c2d1039d07ee357837c83af2f841688c3a839f1a9c2bd8866837f1ed4279403d807a1554146413f8b02049c3218b96822738246ee850b1bf502fe1dc886316c102960528837022602fc01741138b1e49bc01740cf83f64772062c1d116c102fe56d8482814f02141cf40a580921462002c005014a0a742c58031837a00c2052c0050b160c4c122867f0d0220dc01785ab160e150a002c00506263462018d1570b8100161898d1b058e1a9c0898005006212c401ec57b0cb23fbc4004031862612346354005800a0c4c2468c6f1a360b1c1868c6d0a5200c46344005807a0c4c68d82c7019e0c34002860d082a15a4052843d088102962268d36800b0c4c0028bfd0626346c163830d17f214a45fa8031806200f2002c313018a00146884073a27e4d7c51540058626346c1638529007a00142268d070063177c03940058626346c06782c70a52164402a8113007a1a9c2bd82451f86126432c87e10fd21f943ab87150fa217e42a685c30b8a171c0398d0702123c9c018862b000a028c05280a7039e075c27d842b1a12103c1d984230a562a22039cfc300aa0c341898245017e17ec89f8b9f087a0f44311882d218a06fc1498073242204fa062c48d0626033c18680c51a42042408e88ae82270c4c68d830d0c86342a01ec48d0626346c16386a7019e15ec2f1830d02262be424a85550c8617e46368d1f1a3a1f4c01e87850fe9125618985e3091a044c57c8d1b058e1a9c067857b092a19643f487e50f0a1f442fc85c918e2200469a44958626044c68883130929110668e82411a09044e24683131a360b1c35380cf0a46190c20a85350b92346c2bd81131f86126432c87e50fa217e42208c72822715ec63581130fa61c548998bf68a6b0c4c689452997421cc2291c313061a342a120c6a70af6172c9b487cf1df61d5c3218240892b12c468d42c78626343a067c313019e343a14dc45b0b92193a067c0cf06260b447ac8c6a819f0c4c16882c706ee0a6c5838c6b019e2bfa163c3131a1e0b1c681441d980630ec633841d18ad07f63a8875b03f90f5e1b383d68343125425f83f7002a005c4144191834202140c8451f807e1ec488887a50e79146e09386432311127e298852f255d120624f92e884f71cec3e6873d007e1904240827a8a2305745964509806e155a0b3c5e90ce5008601081668a0b01ac3dd4501a3fa133e0428a9a898f0fa436d435b86b60c7a260c2470ca100ae01587b8896f01544024471808a1eb2237c22f1639059e009816688db0064383443f88ee20fa118c2311edd10a60de863c85770adc15d8b3d0171078e0f18aa6882316e421f440b837a0302200c897151d0f9e42a8f3f0e5e05c21ecc28300c90f4685685a521890e7e84980af0c0d0e0e09780108677011464342a782123cca10ecf150676486a07ec0df03be0c4407e8527136e0c4c0f5821d001205a47e18fa10ea60da45298a6914020e6415340fd82ba0c4c0ef81e502b60e0c1888019052a03f21c1c53d0021087618981eb037a181c0de83c91d96030207ec15303ca077c0ae804b0f4203f410e871a86d311b41f383d8854f36fc6fd8e091c0a12dc15342c384fa0b0a07ec64901fa4dcc39642198afa0da20f3c1eb001105765c081e702ba1e520f3c0c302ba0aa45b383830f22079c5909123170216045ac8b611696190c3988b7f0c0e0c4c3508b5d0cb20c8c83a41e782ba2d9c126915d03570a0c2b181e70be905760ae809b073e056c0aec1ab02ba086410383d087630df4008415d83561b5c1dc86cf07760edc0328b81073e07ac5bd8b610d7212b4354815d16ba0c4c2b18169130d0e7e1c186e120724cec3f141ab8b7e0e0c37082190356027404f8411164611ac5e288bf16e506ae0d58375073e16fc10a86dd1046103c272439f82d22b6c06f41aba21a105410a820703560eec1db881f16b90e0e0de86e117250cf61168019159a3aa44128f90836b08b400c81ef03e63e4405981b5008a2072173c6db14f909de0278c868367056c4f78379238a0c7a0cfc09b10c906464fb88b108e2) (ReplayFast.packedGroup 6 0x1c4c3cc800322cd033e60e8df31bee376c6cd8df91bde37c496982430c86164c2bd829a819303dc34d40ab822a02a4052804d0b16038c2d780ab082d031606284df125d03162788930815702940008245009a0244079811501ee026c20680ab273a02fe17692ed125d02ae01d80a5048a013404880f501e2084c102820d02a60f949cd900f0be502a601d80a5048a0134048813d01e203cc12580f701ea084c102820d010a02a47ac858b090616fc23e8549056a0f34055871d017e031499c80c91eaa1b6c1a68988819314bc0fb892703c638b2062d00f1492262415f810f12a902fe01d80a5009a03c4079824b048a024409e80a90b163d642418213040a152405583cd01ea0ad407b84cd00762c5c29685311eaa1b6c4f08a48815708141e680f1022a03dc04d808505da0fdc26492190a624e1c13e8e00815300ec0528245009a024407880f30496045404d8f59081e120c17692ed12be24ba052d2cd014a00ec08a808501ea03dc29280f1027202a401d855d0aca17041d780108153067415140a581ea083496680f127360ad417d86968147160c28f407b8afe2b5203cc2b71e520ad201ec09d024100ee01e8b5d00022e045908079160e160c01e8b5d07760edc25a803b0f621cf439d827b0e4a1f345bb912b16b2049c8839111180219e40c48ad105420df201dc03b082a158a03ccb2103560574384815d15ce00ec3c88b810b0610545688b7300b60a9a01ec03b068e01e401e80a300f62c1a051c03b082a2b4403c8b81068e1e441dd831102c22d64040c67b03260c8c485407b970219ec03c8141076e085401d8415040e0d1c0d18ad103160ee448e8b6080f30d1c886403d8f22098420a82a302c20dc201dcb6100761e4413083b90dc200f4922807905521e4410a83b9040e0eec5a58ae716b205741c08ba5160e00048e28b5d03462b44191818b120500f61dc83bd007a030c0ae911505522e945ad879107720eec0008b4b00f62d6201ec03b134e2d9a01dc03d16ce1e441dc8207041e0eec1de8b611696450c5b7905522460adc15a8b7f15ce170c2b680250afa0b441858b5901460c8c5ae808105a20ee41db831303562c8401d83c30752277a051c2d107720eec1db89d513ae0e6c1ce8424807b00f405280a316c22c1c0008b5d042a081c8e28ad10346062c47f83c1015223cc3c882d916c20ee416286bf122102a61dc83bd11d60e6447e40a3814a0a94103820f174a094405140a5854a2d9c1db815d014a06ac1288b2115ce139c054873d0e2a418c0e480be814b0c440ae879107720eec5b08ae716b20004162807b87022d7419189d4807b0a942f1807b02ba2d9401e831116c22e041208b58807b01ec0ae81ab16ce00f4590407b8bc60a94103820f00f62e9496680a3818602060f68953018a2c1a03dc001160e2d845ae807b16b244ac1548b7701a62e0203dcb610f220ee41dd83810646288203ccb67088e2dca01ec1dd15cd00e601987288037062c8cc40058d06119a000c837014a000403c8e148003000401e8005003600e401984bd0b022e6203cc005003600e401e857b00021a9c1554059897a2f9202ac443097100f601e88371c2d00f600280390036049c052831307d200f497c818d10fa123467b403d8afa00e4002801b024e063425989e680033824002801b007200f400084910c8600cc093831300b20a74697900302920634390870d0caa015202cc03d00f203240008005003600e42488033024e0a740c68059180101e60008005061a01e408940558642015202cceff0e420c843868055810201ec13280591e4636ba000c03d000a00e400d80a5053a01542bd840f1f8612640198127031a3004000851b0e3e042435287ab1d1202ac74940559d2a06340848000807b0294703829d007a072400280390066006c093824300aa33240268079019e3f0c207800109323a24082814707b6017406d871f01461bfa067c01b000a453c73f4079807206340024055853a00f401c801b000a01e40c6914f00aa18ac314857b0066049c7e180010932088c0838f730a36051c77f81af0d461c841d981be80f300f40e480050072006c03c8105031a453c41b80df198901e60028039031a001400d8127007200f40e4829d014a01e4067858b0af600cc8e28313000234bc28d81470d421c943f491070cf204ac02b853a800300cc0938fc3081e12640a380010e421d6438691eb00f60c8402c8f23171d033e7ac8ccc80f315ec019851509761a9422480090a3626f454a8079010a22f201ec837007902ae6d686c31d2100f614e803d00ab3d64662403d8af600140ff80398036471405280050072319c6278055007a30641c091f10eb21ebc3c284af18ae3f0c6d6849918c21b0c2078c5a807b02948e28039189e00141868313007a07240e8888f17dd015605291c50072313c002830d062631940ea803d906e107201cd1c5183e006c8e280a5000a0c4c01e80550c8615ec35380cf091a04fc5f381d105a200e41d684bb182a315424783150156314209fc6a70af63f0c6d6849900122f740f9803912fa2fb42248bea819f010425e80ce807300e40e8847a80ab4714616403da38a0c3427c800506260a7441b8bff00aa1a9c01e4055800a006c09391c518b215f45f281d1091a2fc201ec57b0cb21fa43c284af18a6034c7ac8be68037)))) (q (q (q (ReplayFast.packedGroup 6 0x8c202cc059007600043ff815b02d201b6127924880b3016449a81bd00b308c4064803b03e6127c000803d0d4207243ff8463014100ee01e80590076005c027804b009a032418f8fdd005e002444a849f200a1c741be9085070e3e5438192cd237e0b9a01dc059007a01b404a80c901e614c40f48123038e1bd401e9225210a23e40a4813f00760402091c095019203cc298806d0002016401e8115019247f496681011e1e1b544ff40f3812a0324036800100b200f400480f3022b140442a810081e71bd457b82b88143357c68a848b1c5d0256036803d024901b6036815b08a101b602c803d01920c7c7d18009244a2bfc0f4907700da085409186f50de60ff2036c31f1f46002401e82130435016601e801900b20834102821301e601b404a821b03dd025605881eb11960f24035879e80db03cc02c80b1040a083401e801900da07ac0a9830f0f420f24341809480db0d9c1b2800101e601640588205041a006406480a103de0cc417e852f0a6200b40368bba81e701641098205041a4014022804b009a1484064930503de0c7c24f83d70a62198202cc0f300b2012c09b405980320164079845102f20452079c03d01e6049611981e681e70d9c064832f041e0024048c03d08150166428803d887200f409c8009007a14c4893403d832e41dc01e80f3041a035c0ab816f00320244707812501aa035c0e480591a2a07ac0aa824b02660c9c287843709b2292a02cce2f0b0201620cbc03d01ea035c00c8091222a0c04929403d845e00f20b7c22f0671055e1178339045e10e406b8085013a0644090908d000600640488153277610247f18081029b032424f871c827302bc849412ba38a10540958139029a0f6206cc0d9050a09041c7414d868e03b419d86da82730a0c0328283068e04e487c822d133e056c4074139868e3d741fd89ad0ffe067c966412b8506026c08fc065068e0042086d03508d50396009801d1019021e56681b70679018e11680190426018c07d814c80ef05ec1168115032e3d2a030c5bf027100ae015823a8037006c4e089ff04a2006c04d810d010e01845098aab074e047c04d892f06aa089c3b8874d155617ac1d380f5013a1db486284690c462a8c2028407083213b403b89811ed2030c06a81cf05a60a941794077813624bc1aa82270ee21f5c3bb879b155617ac1d38087010a0724303843b14fa14ec63290530d62033403b86871ed6115a030c01b00c2027407285610eaa04e2030c09b04a2006c4ff810d010e02141df8249067e2aa44ce806114fa078c3b68a1280c31dd43ec80610c6104a60018120821b021455340938cea208a043c229125d01862f690d4803710e4072825114260274030809b24ee026c043836b00c204ac135816f010a024c040836b0eda11a424991df1a1e37ac7048dfb1c06307c094801a8127026c1b58061025609ac0b7815708d2477c049810c82df024c6f94157810a0202095c36b01ea0bac447812a826b45746f6411f953218cc53e4093877e16fc062406181ea026c1178093013a47b41b580d7246e09ac13681f70e8e1e8c0d5813500c20c6a049c0f50372024c13680f904c9024e07a82eb055e3b6c30e86210da606e41178393026a024c1b5884d05c9021e07a83bf02ae3b6c0b786210c3a047c13080f903722134103812b010e0daa130c3bf023e03d491b934682af03d4130826b04da055c9a48207845e232c13282070ede0daa132c22f1196202c06481350059055e1df809b023e055c34a8265074a1b9c2678895249109961df811f02ae1a5404d80851306234c4ae86f104520d2c16f86e70ee6133c3ae889521ce26120abc3bf13c60e940ab412b81ea3b6c09582ea84a30994128923114c9099613285771425099604d886084a3299c2bb8a14848b0e849244243889e46fc67242418482111c2298db88483323c2228c8c807700ec15d423d807621a2091c03b0245034601d80d0846300ec192422380762cda10dc03b04cd025601d809483c300ec0f04215807619ba107c03b1111081e01d835a826b00ec09a41f7807611ba0eec03b179d075e01d857483ab00ec58b41d380760dca0e7c03b0981073601d86ea801700ec00541bf807614f20d7c03b07fd06ae01d83ee834700ec1ee419d807641c20cdc03b07a5058601d91c082bb00ec17b4149807608f20a3c03b043504fe01d81cc825f00ec0974069807601a209ec09d1f8102e601d81df1196079400540679fae0bf47ae813d05624714033817906da00645c3831f25b6057c0cd80b90d2504f62df836d002103b60ad80ec827300ec1c141318a221e3a095c09d05c902e601d80b912e9045601d822d10ad044e0de8f2c821f00ec17a41099f6a0f4440c41078c2e10a2078c6f51e01034e0e884890a7d033e24e915c81930c7400083188157431440c81308153185c8628454814b0a54626408b8116068a040c1e314f9000e052800300c30a547ac400381520294122804d0122045407b809b000211f42c580e3050616fc055840f0192033c03080031b4630940408de280c3387c7138dab00c237a2001c0f1000615ec06940f1984e37940408da48007000c069ce1d1bce36a422d8061864608c2001c5c90006308c60d8c0f08b6164c12180608007000c6d0845b032619ec4964003800602046f040038866116c8d087930f1a) (ReplayFast.packedGroup 6 0x44e5d587870e7e3cac700410f9abe383c5af8847169d03be3c387130a1103ae00c883926a5033e0de86068127021404e930300be11742c39259013603ac0d780930136207a02fc1bd00bd01be26a897080bf1d5403786b50d66043c2c38019035e033c04d84cf2606027407592c51046075c10e819d0ba6492486a805f01de12dc7f140ef882e2b0c26d839901de2942067c0c100df1ad4359810f0b0e00642df92db0cce0be42ea85d308ba029c7dc8413131100fe2658f65019100b6037802d0b7a40ac2fb8112805b048414c82830bee04dc0168d0d02463554176803f019d048e09082830bee04dc0168122824317dc0908450826f0a54080413585320192091cd55135204d2067cc1d081e37bc9348df3229a1c2c38687010e6e095c2a5912f08b211ca016c5f7024200b409e8010805b0a6414a812100de17dc12385bf0b7216f4141812d0406082c09181850446033c029840f005a4a243c4856d056611b2067c0cf09ba105a091d269153a37ca090c5f70b3606247238283052a0a6460e8d551bf200d42c182570e7a1c443c291e91bda103c8a68dee819f35546fa80cf1bd9047e25a84a30d522042088c2e91a5a119205dc44908623892059c3a70909029e20a80108007162476f8003082a02cc934840f0b1248648ef8915016a029c05d85f309c902ee2c4800323be245420a80b3211a02ec7c285af0b2e486414a920b009e00042df80a724d2075411b80b50136021406181110a721d547d2865f0bc213ac7768bc5254e240494f85ed0e9637dc091811e8223162400191df122a1054059908d01763e142d78597000204442648f65063104462c4800323be245420a80b3211a02ec7c285af0b2e0a54053804f24d2075411b9219016a126420783110986053400492a30a3a141a05dc0b3014e013c001841524d2075411b821f243202d424c80850296103c09084c3017613842df836b013604441128eec822306440888dcb039502ee0088231061e4b340c880ba824302cc0018415243202d48698085029604840088231026e3c8c1b3841a826f026c04287ef03224e1c09b9318824302cc20a836b063d000e059814b010a00ec3038415045e0484001819124d242340ae91ff02d2103c00c80c90e8e05fc17e81d30fde3e142df81c08167052c20a80b3224e058c0d48001082a06a402780df218e47f42fb87ef032211cc0de92cc8167162476f81550166105406f8169019221440088f8511261fba0aac14b08e602cc00c814b082a103c2c485bb037a0884923868d0fda42cc1d840b3a24e468c059414da4ae417c20840b3829a16bc20a815500022bfc43580df016600ec7d08a7b05da0b0c7004155863e0a5c3f7414d8b7a11cc0a5c14b0032103c027827715ee00120a5c40f0b124a6c9a790070da60dfc3fc91de8273105408985bb0272052c02b8702829716f40328085037a1864089809918f200043ff41398226186459e81bd1042104c27241138b7a004408986c902922e442b4859b0c3218b400c85b1013204e20a4c5bd08a104fe1bd8064827733944bd4139a45a2e1c1f0857905663f4a09bcf4f1825049690d82730439048e954835909fd047e43c8a46822b16f408f40a18a620282086d2b1173904068e2801081e729f42748a8e81db19042a040c5899e4062056c36b0545021e042808681231f7408640878076037a036cf4102e1016667c8d19059a343a028d2cd0e0500f60ad8086807702b402c81eb0a6201440ad80c500da00ec3ff8b650622090c929896b112a435201dc03b007a048c048406d815a00f4298805902b601b42c381bd24b206bc09d80c0818b016489c80ac80b3048c02c803b063e097492d80c5015a1ad401e853100b20c7c7e180c9093e1c7401d825b14fa1b6c6438b5e818b00ec2df80c50076016418f825d007a048c05685310a5e030435b869102ce0e2a062c03d0246030401e8051200a02b42988059063e3f0c064849f0e3a072488e86b7034625ac1c68af7159a031412a40ad8012028401d803d0121028637a931f08510146050803b0032002498f80ad04ba0e5c02881f104de0bbc32f86b90dea4552056c0590076028498f83c92136002401e831f062e054c7ee83cb0d721bd406040a1814214c42978059007600f43508469020211cc07692250b9e4b0418f8aad232a02b2076c0a108d200f401d810108e6016400c900501da0c7c07981eb02b61bcc35a90a3106a27dc543816a81e70c7c18b87a102ca07840a482f105de01bc135818281db0284234803d0076040423985310d4207247e180ed04ba03cc467915505dd040637a811281e733947108e011c1e38b465282d1084903b60268af7072e2bfc1e2922505dd028629791bf1f8a175a048c5bf01810166050800101221ffc02c81f30a6203b4079803a812303b404840a182460164064803b06c600f4050804f024a04541c340a1807a00ec02c80ed000204dc09c853101824894064849f0a5e0d8c35081c90142144c53e86cd267646fc215856d020104e6076803d0182002209bc059019200ec1b1803d093204942d480590299049602791fd1e1e0402091c1bd0dea00ec00c814b0d6d016602c803b061201640f3803b070e0c4c3ff80f386ea492202cc059007a00ba076c377007501660b491188077016401d80ed08a2016602c8095837a)) (q (ReplayFast.packedGroup 6 0x5e2de80850ffe4b3402191a9237618642dd8b3d09fa011c1c4801705fe0b8c4498d2900d208b489e4017a59a1ffc02180190106005a023d2cd0ffe010c8dd91a90c32021431e8ee501bd010e96687ff0b7a021430985df010e011c02185f7000e18f407f86fb0a0a1f2c02c80df23fa05f40e48ee5041e013c0598ddd1bf638140938054808f011c309863d0df61ffc96680870bbe15942de8085000a21448fe9125008a013c36d805725da2a0c0a18268808f0f8c3ff40438ffe4b3405a8085008605d406f404382723be410290670c264b3402385bd1042010c0fd40838ada46a48dd8ef9041a495a017c02b005d01c66f78b9b1bd90186466889e80570cdc01540498322117c164402b97b61d542c3809d005616ac03086d103b900ae5ed802b01260f22015c08317b61d5404d847f0b5e03140158295050200ec057865b063d00ae21c847f17b61d540419303013a026c0428f3f015e000c0b8803b015a01c432d80490055020e0428bc9013a021404186c904e2497c1f380b9030a046443d80e481732f6c04e809b06860d0414a80af05fa00ec08e9251063d020e5ed87550b0e0494057809b104501b6036811c80e3026c06980be80bf2c7c02f4051927e082447b400b9dda0ab4924400582d2001408f801903d6012c00580510c1602dc00187530076181c173400b83ca077c0ad800b02020014041812d06ce000c03884168107002c0f2819b03be056c0808019025d014600c81e50252020a005c377000b047c025801903d60794005813300a2035405b819b03761374002801c80a3002c099801903be079405c400b801600640ef804b02a6014406a813106d61d1c23c81cc80a3054c00c81df03ca014405cc0b9028e0392028c001038e079c0ad81eb016202dc05a850d02424084411400b826e07940ef815b06de04041b08001023e012c187801903d6071c07281e70172002c05880b7016a0344810800300a104de0f281df02b60dbc080801901aa04be05c80e4823f16f408f4121a1aa492411286bb0a2e1e2a08fc11f025e04840ad85bb06f904be00c81e521660614094c19b017104860f29066823f056c08dc5bb10450396001841680a311cc1128195094a0cca01fc31f00024dbc052401381323e449de8099045a3e440f6809903524d9411681a5002601249ab9035002a0394407809b009e00bc791803f007614cc08d91d900a1046e8b9884126b900fe04c9365009e14b401f40e580320392089c41f0a65043e30c864a801300241b4844f13f5018e031811a815316f4054408b82ee022a077c55b01dd04063c781be8093000402440a580020402010c58b0149007e00f802081df159c3d440d381360dac1be40a78252047203fc5bd014d019e57b847080bf151421d404984b6012400840478bb21774097404384262c3a00bc5a71459004e00b801306ea0d8c0c340418f1629f201cc05f0c0d00d6826859f08d500c69aa8735090e1efa00ec473000d003607791e8800f38bc0038d15096a00c46af8583006a383c01c80410086309c12f818d03fe2f448a789e7039237940068893047e004c00e91651069010e020828300ca026c0c48039006a383c0188d5f0b06001c68a84b50fe2072406f802f021d010601a8e0f000e345401886011abd00e60038031063d00d67008035082a309a01ac0071a2a00c46af84b5031a000c0698ca4806300c46d28001026d00c60038d150062309c01a8041027900d60038d15000237cc0c7867b1c02047c7158031184e12d401a814515fa07447148ca51b5a383c26b93991c5900d60038d150062309c7818783095e04f2018c0071a2a00046f9818f0cf612d402d82891c0200c43b187e906be0b041d480388063001c68a8033000237cc0c7871100fd001e0188e2f062637cc33d936705060a5414f8da5184e064c1888de506460d743b087630eae1c4400385568063010c7148031093a126c01a8e0e8063010c7148d5f006237cc71786410b0619ec0908657184e1fa420a87851756383a01ad1391c5500c60218d5f00620a0c14b915d1c1e103c1878b12806338046af80471c5638bc2c180431c5219041828c27006a195c4d18e2d0b0e19e401840359abe160c01a87e90fd61e1439f91e904b2383c8ca9082808f357c0338e0f0a2a010c7148e2f0c82044c6f9867b0242140c61386c5086e011c04e8c8682270c1402180671c5e383c7148d5f184e47a43c187cd26a23802033c0431c52357c03381bd1c5e10543208c27006a04846f9811304be38bc88486a1019d04862c1867b22160ca2089c59b052e033c0d68f6280cf38bc6af8e2d0afe010c71486a500ce1fa42404067808638a46af8e2d0d4a105461388851be61ebc2078e190d860c3c6f240439abe048471580671c5a044c6f98e2f095a19ec35282c10fd21fac3c2873f0652309c021813d882a383a021c0430579044e03381211abe38bc0918305184e00d47158e2d095a044c707406780ce04cc067803b024600bc04d809d023a02bc928406780ce048e26184a680cf06f40908e2b1abe383c255812322ba0a0c1f580650ad2019c7b141239abe1e9c8ae41218242048c09e8e2f1abe37cc00c91951c1e010c7c4858722ba076440a917f0f4e18fc3bd859b15dd04f68ca802e8247026c04e92d10239048689c8d5f1c1e010c7c48e2d1c5e) (ReplayFast.packedGroup 6 0x124015837d00aa09d421c804f0052026c024802b06fa015419a8001087200bc00380850dfa42a49518077259a000c50285db1405015607a809d211a49a4014809b009200ac1be843914be48da027c085270240ac8dd86e6805700a401780190472012421c802b075600a41b38001013a070c3314045805200bc003809d0089012604e8237005200bc0538071008500ae0038085263211640248237005501264cc8085139600a401789b90bda4c44703402b805200bc04e9269211a029c0b08996805300a421c804f009a019c447806901c24cec36991f91f8a026c87b92950056100c12680490186021477692a7253e24042f686f10e9601944b3402b8872013c0268049005643dc0038061045e223c07080b72536064402a8b6c809f027421c804f00ce01a494d91df082d013e03480490136100c411849900d2100c024802b005243dc23f828301360214207806d009e2fcc081406d80562c9401440698052012401590f700aa01a42078b2480d310e404e80e480cf08bc030c02b005211fc003809d010a029c85d8198809316fc23f4045a4d242340538161032100a6034809d013643dc014822f0076011449280cf014e1312022c09b005200ec23f90f7003202744928045154a035c06a85510da249841838060808b08bc04e816502a62aca014c0290092019c940847f04e200ac0d8875521ee0064034809d013601544928863183e062c21c8d0f26760112033c02900564212024c47f21ee01a404d85bf0e2d00a6014809d183e01a404d8193124900a687b8007010a012423f90f7254601a404d807900da019c36c817107be00a417d8819072101b687b92a3013a1b4c34e869f00d901e623f90f7254600643e2847f0b6e43dc951808300f201f40b8809d0212281a041c09d0ada495c18182011dde44b203ec01908fe1b4c230861b0c4616dc89683030add01e603c809d082d01e687b92a3000e0214024809d25364d3c05591df0da6409c1ca4069813a0474001802b08fe01e414a8ded08fe0a0c04e8d9b1bee01a460e40799bda11fc14189291aa901de8dd85d9085901c607b809d05c100c62018030807300ac01c406b837a03c2034c007020a01f202ac0070136021402a938680cb0e9406682d4809f026c108404591961b8c93b403f8326086201cc1bd007100b62c281fe804706f468b8f00803b008c04c822d000e007400c81910c2e104c0a787be803b007400c802302b60234027401d807e0072011c5bd00c9007601685bb0236008c953801d010a2bcc5e280cb022a326a00ec08515e601145e291f723fa0cec57b80b1021e02849a98901003a0884073403f82b600fa016c135045a056c01681a680cf4a8c21f927f05ba4292031d33b23ed013e5a08076807b0de420a9139035100a63118028803b076c49e400b80024c2401083cf079a43dc56386c70402081400583110726007407e80c116ca00f200ec2b71032013c00e400b80020f341028201079e1b1c9848021158e43dc00c80c900160e54181806700c6001a033c58b082217bc2bc400b81924c240108001079e1b241e6820306862b1c03c9309004200041e786c9079a080c1a180c9225243dc7d0933521f2002c185891901be2d942718eec80174c240108001079e1b241e6820306860324033825b21ee3e8487c802515da03045b280190015019e2c583fd0f82038a031c5d90bbe1ce202ac401112e0e12027c61b1df9011e4d2818d059500f62318006805b166c2de8e47022a00b2017c02f0b7a0252017c007005e00ac01cc473081e044201ac15b045a022c40b80970f65005e5dc827900d600d2007c007013a11cc2098017001e00f420a8b5e802f006400b832a801f003c04e847308260064032808f00cd003e01e8415001e00bc5af809d003211cc04c800f011a104c04f8347009e4e0405e823d01f60152007c09d011a104c239801900c6011c04e809f03ea11cc20990c5056200f420a8039001e01a423e814f046a28f2034c09d08e6104c01e8019082a16d45af80170c09003e04e8415007a00e404f81f5013211cc20990c50562006434187bf01de1b2c30d80690b6a003a034cd491f1e0362031c09d013e07d4046809908e6104c86282b1007a006420a815b0e4606cc031802507fa2c042388587025600e202ac09901b9013e04e8473082600f420a8653011a00640d98039008f2bb42384039998200e41da403d813a001c01e809f03ea011c518804f06a20d24850813f14b5013e003809d007a027c0fa8047146211cc20990c51422098c00c8075051e1d0c3ad8173009e2a146b9817b03f218da027c653013a001c01e809f03ea011c51884730826431450890a103fa2a32023c007013a00f404f809908e6104c30690c505623d740bc90b30032105446f8e5901e6257c3df403d813a001c2398413218a0ac422c8415124a01942df829f0542428401e8353021a28c201ecd5500e2366a00bc55d0ada174c1d14009800206f400b80190b76002420a840f000e00f41fa81910c2e1efc04889c4807b00242dd840f000206f400b80468013021401e80df000206f400b893500ae14ec00440479042091201ec03d000206f400b85bb000e06447808d171dd900f600081bd002e00f404480850426056c00980dd016e4d4c021c191000d00f6404822d007a066c01e808523ed))) (q (q (ReplayFast.packedGroup 6 0x2d92016c00916d20d3c0168bdf05a2307a016c01d032600fc011805b0cf636aa015cd1b17ee3444686800d1a0100a600e80288033007400c8029819e1ffa00cc01d019e00ac014801d003100ae0a08001238a0bb200cc0090032032c492402980521ffc0008c9b031e002400e8cad0cf611d40114029803a033a00cc02b0bd60062012c9330bd6009200ec0110076012400e89250ffe00ec024801d000e000499a8a5b007601240188b6906b2013a00ec00f16bd005e01d801d000d002e08b8016800b00140054025800a2a9a011c00500a100860028420803b001401c401b800a05b200cc0050089005e0028940801f003c0118008801f001400b85e3001e44e42c48007089a000c5ef8c6b086a00cc0c681a1194e128400c8c770afe32b428f84a900f60a0c33c8c4d19110066002913918d6003c5ef8033081e00046508c9b01da32b200bc017000e1124219809f1c45005e00b8ca90892001a00bc44d000d00564018d0e80130014004800f1855002600b8009002a162480480071c6a112c05d809f1955005e00b8e15002a006424c801b012e358c010801d1bed008600a80610037005c70a8037003212641f687870e7e32ac00d8df70002358c71c853f1c0d006e00b8e150032126400d8d63003b0a2c1f9401b802e385401b801909320fb43c187cd1c7200542c0867b220e0c446f34019802e385453e84b11c71005e00a8589201238d420780150b12048c00280071c3a00540298e310936134c00b807d00322a1200bc00515464d540404015803600046b18017178e38e470a8015185634649758009003a32ac02384af0f0e1c9c9758253018e4d0200ec01b0002358c00a8c2b1a32005c70a8e390c020a1c6d48345031a07fc8a781c91bce434c4494017803600046b18d19002a30ac0c68005002e38d468c801b1c72241c2c48015185600cc56a8da9096a21dc33c803d095238c425f892e802f001468c801b1c72241c2c48015185612ec0518ad5000e0a0c6d48c4d00fa0d9c00b401b802a06a468c8c2b1bee062c00e801b081e387200dcd19002a30ac6fb805d0036358c483914a803b0024492401b800a0fe400a81a91a3230ac6fb818b000e006c14182891b5200849c390c5085e0f1a00dc0151856017468c85a10e1e1edc6fb818b1c7212d433d84f6802b001400740099c2a00246b180151a320074016801b21c100766b192eb1c71006e01681c90091005671c8e150012358c8f487870e7e0ca46fb806116bd002670a8b5f098e013403b4005801200a400281bd086a16ec00a801b1aea2f1200ac01504fe015c0218a5b000e16ec04486ef003a009447d87730b7a021c03a807f037a1d14148805501420014014813b14f203a40858b4e808700540038029000a16f40de88d70b760262014c0150052010a02bc5bd0b76018a014c029000a06f45b24029802a17ea002c029000a017a014c27f000b000c02b8015000e0124002802880c702640034061800a012202fc01d009101566f684151839013e03080150111010604980150321004e0af80128073023454840318022093a017c1bd15e9007e00f804880534bb4020402580ce00a40374011837a004404e40238072001a008c5bf037a00bc0078010803f00ec067401b829216f40de80110826060200ac06b0046009400f801500362d042098f7e8037009420a8617003606f42dd8b5f00ae03ca012c01f002a06a4018802500ad00c600f8015206a3dfc20781bd0b76007c00a903526a600c429d8049089e03ca018c809002606d40898054804b007c00a9035081e3dfa00fc1490b7a16ec00f837d004a015c5da40258b7a16ec0a4801f06fa4ac441185bd037a16ec207801f02920df47bf80a901f6185c1fa809105fa208404a401f837a20aa00ac107002a00c42dd8d171045005600a8617003e022a00ac1070df600c402f804f0dea1b1c0de85bb0c2e001c00a802501f602449a984031e26107c951851d0a72333474e844d1789017e01885bb0c2e017c00a80251026024202fc617003e026a027c617003e4cec0258b8d02a601a2018c6170062013c207808e809f00c40af8d668063041c37a815f02b6185c00f805f00624cec027405f82b614ec03185388063185c00f81070dea056c0de844f12f6017c37d86c9213a00c4702405f82b6017c3af806380ca107c075403182b64a8c0b181c514fa45e426c4029845600a200cc0190061006e00d8062814f006c8fb40a1803622e2037c01b00dd027e00d8276813b006c060409b8032232a04cc01b06ad025e00d80fc812b0064332404180360102049c01b08c5024600c87be811f00643ee408d80361a2a045c0190dc5022600d8216810f006c16d40858036427a041c01b02b101f600d847280f3006c57f40778036321a038c01b23f901b600c882680d3006c81c406780361352032c01902a1018600d90a080ab0064326404f8036036a024c01b01bd011600d88a28057006c45240299152006e00d822f0089006e014809d06d600ac04293810052026c02484390006006c000837d005e46a4966804f00aa0bec4f240558036027484680490872149c4f2404f805200bc0038e071bf61114501401b813a423400c809b00520124015800106fa10e416b8055065a09d40278faf26be495c07c80031a521b8c7df853709b2006a027c0290136) (ReplayFast.packedGroup 3 0x56c042800c800700043ff80852599000600080970019000600c80030002004403c8b6c800700440048347001a02949b7801d238a0bb42df80230b1616bc00280c900064bb401284cb0fb613bc00e82c308ee06e403c905e801b003400887fe801b02948e2858b0032003c8ad93590002003200cd1c5000206a4007400da38a029414a800d001e00d40d481630032006c2588082803738241688011001100661a78dfb005e2d8a006cc9f195a326c5ef800d1911003e00e80cf001200a400080a50b7e008400c800f124a2da400283590035006601480a5003a00642df8283052a471400080cf005600b41888ce500e6)) (q (ReplayFast.packedGroup 2 0x2400185f1124a00540c682cd180d000e000800d259a02d4053800b002e000a005c009000a00740008059001e301c0c6800a801f0024002801d059a00540054005800200443ff8049000a000400887ff259a02d4007822d002601b2007c00100224b343ff80b5014d0016000815b0006001400f8026800b) (ReplayFast.packedGroup 1 0xe0104002801d019e003400092cd016a029c000800d259a01c40258059000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26507 : (runProg 6 (evenMask 217) (s26507,get4 s26507 0) p26507).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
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
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h24 h44 h48 h86 h88 h90 h94 h100 h102 h104 h108 h112 h116 h122
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26507 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3882,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z742 79),(R Z5402 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1789 u36 36),Z6744,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2800 u102 102),(R (R (R (R Z7515 u24 24) u88 88) u94 94) u104 104),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R Z166 u36 36),(R (R Z4634 u48 48) u112 112),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z969,(R Z5800 u102 102),Z969,Z969⟩,⟨Z2108,Z6909,Z2108,Z2108⟩,⟨(R u116 Z3115 116),(R Z7691 u94 94),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4962 u48 48) u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1267 90),Z6104,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2319,(R (R Z7054 u24 24) u88 88),Z2319,Z2319⟩,Z3318⟩,⟨⟨(R u79 Z555 79),(R (R Z5174 u48 48) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1452,(R (R (R Z6398 u24 24) u88 88) u122 122),Z1452,Z1452⟩,⟨(R u49 Z2549 49),Z7263,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4122,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u15 Z759 15),(R Z5589 u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1913,(R (R Z6796 u24 24) u88 88),Z1913,Z1913⟩,⟨(R u127 Z2850 127),(R (R (R Z7539 u24 24) u88 88) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z188,(R (R Z4747 u48 48) u112 112),Z188,Z188⟩,⟨(R u116 Z1016 116),(R (R Z5833 u48 48) u112 112),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨(R u44 Z2140 44),(R (R Z6950 u24 24) u88 88),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3177,Z7739,Z3177,Z3177⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z5022 u102 102),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1341,(R (R Z6178 u24 24) u88 88),Z1341,Z1341⟩,⟨Z2358,(R Z7100 u104 104),Z2358,Z2358⟩,Z3413⟩,⟨⟨Z608,(R (R Z5243 u48 48) u112 112),Z608,Z608⟩,⟨Z1509,Z6462,Z1509,Z1509⟩,⟨(R u113 Z2634 113),(R (R Z7311 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4238 u48 48) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5654 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1934,Z6819,Z1934,Z1934⟩,⟨(R u49 Z2920 49),(R Z7590 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z244,(R (R Z4885 u48 48) u112 112),Z244,Z244⟩,⟨Z1082,(R (R Z5871 u48 48) u112 112),Z1082,Z1082⟩,⟨Z2169,Z6980,Z2169,Z2169⟩,⟨(R u63 Z3238 63),Z7774,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z459,Z5055,Z459,Z459⟩,⟨Z1390,Z6248,Z1390,Z1390⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7174 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3505⟩,⟨⟨(R u79 Z658 79),(R (R Z5294 u48 48) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1618,Z6606,Z1618,Z1618⟩,⟨(R u116 Z2695 116),(R (R Z7401 u24 24) u88 88),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4428,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z917,(R Z5724 u102 102),Z917,Z917⟩,⟨Z2015,Z6872,Z2015,Z2015⟩,⟨(R u63 Z3025 63),Z7650,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4928 u102 102),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1154 u24 24),(R Z6028 u122 122),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2237 u108 108),Z7001,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u127 Z3261 127)⟩,⟨⟨Z500,Z5127,Z500,Z500⟩,⟨(R u90 Z1421 90),(R (R (R Z6358 u24 24) u88 88) u94 94),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u113 Z2528 113),(R (R Z7211 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3581⟩,⟨⟨Z704,(R (R Z5354 u86 86) u102 102),Z704,Z704⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6718,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2750,(R (R Z7492 u24 24) u88 88),Z2750,Z2750⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4002,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u79 Z746 79),(R (R (R Z5414 u48 48) u86 86) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1799 100),Z6752,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R (R (R Z7521 u24 24) u88 88) u94 94) u122 122),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u100 Z174 100),(R (R Z4660 u48 48) u112 112),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z978,(R Z5806 u102 102),Z978,Z978⟩,⟨Z2115,(R (R Z6918 u24 24) u88 88),Z2115,Z2115⟩,⟨(R u63 Z3127 63),(R (R Z7698 u94 94) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z366,(R (R Z4987 u48 48) u112 112),Z366,Z366⟩,⟨Z1280,(R (R Z6116 u24 24) u88 88),Z1280,Z1280⟩,⟨Z2328,Z7078,Z2328,Z2328⟩,Z3327⟩,⟨⟨Z565,(R (R Z5179 u48 48) u112 112),Z565,Z565⟩,⟨Z1490,Z6412,Z1490,Z1490⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z7271 u122 122),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4140,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u15 Z764 15),(R (R Z5604 u48 48) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1920 u102 102),(R (R Z6802 u24 24) u88 88),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2862,(R (R (R Z7546 u24 24) u88 88) u104 104),Z2862,Z2862⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4764 u48 48) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1026,(R (R Z5848 u48 48) u112 112),Z1026,Z1026⟩,⟨Z2146,(R (R Z6955 u24 24) u88 88),Z2146,Z2146⟩,⟨Z3196,Z7744,Z3196,Z3196⟩⟩,⟨⟨(R u1 Z415 1),Z5030,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1364,(R Z6192 u94 94),Z1364,Z1364⟩,⟨Z2368,Z7112,Z2368,Z2368⟩,Z3455⟩,⟨⟨(R Z615 u108 108),Z5251,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1516,Z6488,Z1516,Z1516⟩,⟨(R u116 Z2680 116),(R (R Z7318 u24 24) u88 88),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4270 u86 86),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5662,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1938,Z6827,Z1938,Z1938⟩,⟨(R u113 Z2952 113),(R Z7612 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z262,(R (R Z4900 u48 48) u112 112),Z262,Z262⟩,⟨Z1086,Z5960,Z1086,Z1086⟩,⟨(R (R Z2185 u108 108) u122 122),(R (R Z6985 u94 94) u104 104),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u127 Z3249 127),(R Z7807 u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z484 u26 26),Z5062,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1399,(R Z6292 u122 122),Z1399,Z1399⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7186,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3522⟩,⟨⟨Z671,(R (R Z5303 u48 48) u112 112),Z671,Z671⟩,⟨(R Z1630 u24 24),Z6624,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2706 49),(R (R Z7407 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4460,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z941,Z5737,Z941,Z941⟩,⟨(R Z2027 u104 104),Z6886,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3050 127),Z7663,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4936,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1174,(R (R Z6048 u24 24) u88 88),Z1174,Z1174⟩,⟨(R u44 Z2245 44),Z7012,(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u90 Z504 90),Z5136,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1425,(R (R Z6364 u24 24) u88 88),Z1425,Z1425⟩,⟨(R u113 Z2532 113),Z7228,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3596⟩,⟨⟨Z712,(R (R Z5364 u86 86) u102 102),Z712,Z712⟩,⟨Z1712,Z6723,Z1712,Z1712⟩,⟨Z2767,(R (R (R Z7500 u24 24) u88 88) u122 122),Z2767,Z2767⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4052,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z750 79),(R (R (R Z5477 u48 48) u102 102) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1848 100),Z6777,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u63 Z2826 63),(R (R Z7525 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z178,(R (R Z4710 u48 48) u112 112),Z178,Z178⟩,⟨(R (R Z996 u24 24) u52 52),(R (R (R Z5813 u48 48) u102 102) u112 112),(R (R Z996 u24 24) u52 52),(R (R Z996 u24 24) u52 52)⟩,⟨Z2131,(R (R Z6932 u24 24) u88 88),Z2131,Z2131⟩,⟨(R u127 Z3152 127),(R (R Z7712 u94 94) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4993 u102 102),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u90 Z1322 90),Z6132,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2345,(R (R Z7085 u24 24) u88 88),Z2345,Z2345⟩,Z3357⟩,⟨⟨(R u44 Z583 44),(R (R Z5189 u48 48) u112 112),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R Z1495 u94 94),Z6428,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2577 113),(R (R Z7277 u104 104) u122 122),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4174 u48 48) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z787 79),(R (R (R Z5621 u48 48) u102 102) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1926,Z6808,Z1926,Z1926⟩,⟨(R (R Z2882 u24 24) u52 52),(R (R Z7555 u24 24) u88 88),(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4795 u48 48) u86 86) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1064,(R (R Z5857 u48 48) u112 112),Z1064,Z1064⟩,⟨(R u44 Z2150 44),(R Z6964 u104 104),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3203,(R Z7752 u104 104),Z3203,Z3203⟩⟩,⟨⟨(R u65 Z440 65),Z5040,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1371,(R Z6208 u104 104),Z1371,Z1371⟩,⟨Z2393,(R (R Z7121 u94 94) u104 104),Z2393,Z2393⟩,Z3465⟩,⟨⟨(R u15 Z622 15),(R (R Z5264 u48 48) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6548,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u116 (R u100 Z2685 100) 116),(R Z7344 u94 94),(R u116 (R u100 Z2685 100) 116),(R u116 (R u100 Z2685 100) 116)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4298 u48 48) u86 86) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z877,(R (R Z5689 u48 48) u112 112),Z877,Z877⟩,⟨Z1942,Z6840,Z1942,Z1942⟩,⟨(R u113 Z2958 113),(R Z7635 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z272,Z4910,Z272,Z272⟩,⟨Z1096,(R (R Z5974 u24 24) u88 88),Z1096,Z1096⟩,⟨Z2189,(R (R Z6991 u94 94) u122 122),Z2189,Z2189⟩,⟨(R u127 Z3253 127),(R Z7828 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z489,(R Z5081 u86 86),Z489,Z489⟩,⟨Z1403,Z6318,Z1403,Z1403⟩,⟨(R u49 Z2514 49),Z7198,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3536⟩,⟨⟨Z688,(R (R Z5318 u86 86) u102 102),Z688,Z688⟩,⟨(R Z1655 u94 94),(R (R Z6652 u104 104) u122 122),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2731 113),(R Z7440 u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4498 u48 48) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z951,(R (R Z5748 u48 48) u112 112),Z951,Z951⟩,⟨Z2034,Z6893,Z2034,Z2034⟩,⟨(R u127 Z3061 127),(R Z7671 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4941 u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1180 u88 88),Z6064,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R Z7021 u104 104) u122 122),(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R u44 (R Z2263 u36 36) 44) u48 48)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u15 Z518 15),(R (R Z5144 u48 48) u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 Z1432 90),(R (R Z6372 u24 24) u88 88),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u113 Z2536 113),(R Z7237 u122 122),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3615⟩,⟨⟨(R Z721 u94 94),(R (R Z5383 u86 86) u102 102),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1736 u36 36),(R Z6730 u122 122),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2773,(R (R Z7504 u24 24) u88 88),Z2773,Z2773⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4080,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z754 79),(R (R Z5495 u48 48) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1871,Z6791,Z1871,Z1871⟩,⟨(R u127 Z2841 127),(R (R (R Z7532 u24 24) u88 88) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u100 Z182 100),(R (R Z4720 u48 48) u112 112),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u116 Z1006 116),(R (R Z5819 u48 48) u112 112),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2136,(R (R Z6946 u24 24) u88 88),Z2136,Z2136⟩,⟨(R u127 Z3163 127),(R Z7719 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z400 u88 88),(R Z5003 u102 102),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z6164,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2354,(R (R Z7093 u24 24) u88 88),Z2354,Z2354⟩,Z3395⟩,⟨⟨Z599,(R (R (R Z5204 u48 48) u86 86) u112 112),Z599,Z599⟩,⟨Z1502,Z6454,Z1502,Z1502⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z7296 u94 94),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4182,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z810 u112 112),(R (R Z5639 u48 48) u112 112),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1930,Z6814,Z1930,Z1930⟩,⟨(R u116 Z2886 116),(R (R (R Z7566 u24 24) u88 88) u122 122),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4872 u48 48) u102 102) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1072 u86 86),(R (R Z5864 u48 48) u112 112),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2154,Z6972,Z2154,Z2154⟩,⟨(R (R Z3226 u94 94) u122 122),(R Z7758 u122 122),(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z5051 u48 48) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1381,Z6236,Z1381,Z1381⟩,⟨(R (R Z2398 u102 102) u112 112),Z7131,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,Z3491⟩,⟨⟨(R u79 Z647 79),(R (R (R Z5281 u48 48) u102 102) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6580,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u116 (R u100 Z2689 100) 116),(R Z7381 u104 104),(R u116 (R u100 Z2689 100) 116),(R u116 (R u100 Z2689 100) 116)⟩,Z3732⟩⟩,⟨⟨⟨Z88,(R Z4308 u86 86),Z88,Z88⟩,⟨(R Z889 u26 26),(R Z5718 u102 102),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1977,(R Z6847 u122 122),Z1977,Z1977⟩,⟨(R Z2990 u26 26),Z7644,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z294 u86 86),Z4920,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1141,Z5984,Z1141,Z1141⟩,⟨(R u44 Z2198 44),Z6995,(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R u127 Z3257 127)⟩,⟨⟨Z496,Z5115,Z496,Z496⟩,⟨Z1413,(R (R Z6350 u24 24) u88 88),Z1413,Z1413⟩,⟨(R u49 Z2524 49),(R (R Z7205 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3560⟩,⟨⟨Z695,(R (R Z5343 u86 86) u102 102),Z695,Z695⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6672 u122 122),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2739 113),Z7484,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3829⟩⟩,⟨⟨⟨Z158,Z4548,Z158,Z158⟩,⟨Z964,(R (R (R Z5792 u48 48) u102 102) u112 112),Z964,Z964⟩,⟨(R (R Z2056 u36 36) u48 48),Z6905,(R (R Z2056 u36 36) u48 48),(R (R Z2056 u36 36) u48 48)⟩,⟨Z3071,Z7683,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z340 79),(R Z4951 u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1260 u26 26),Z6080,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2295,(R (R Z7039 u24 24) u88 88),Z2295,Z2295⟩,(R u127 Z3297 127)⟩,⟨⟨(R u79 Z544 79),(R Z5160 u102 102),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u90 Z1436 90),(R (R Z6380 u24 24) u88 88),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u113 Z2540 113),Z7255,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3619⟩,⟨⟨(R u15 Z728 15),(R (R Z5388 u86 86) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1765,Z6735,Z1765,Z1765⟩,⟨Z2778,(R (R (R Z7511 u24 24) u88 88) u122 122),Z2778,Z2778⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3885,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z743 79),(R (R (R Z5404 u48 48) u86 86) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1796 100),Z6746,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2801 u86 86),(R (R (R Z7516 u24 24) u88 88) u94 94),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R Z167 u36 36),(R (R Z4636 u48 48) u112 112),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z970,(R Z5801 u102 102),Z970,Z970⟩,⟨Z2110,(R Z6910 u104 104),Z2110,Z2110⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7695 u94 94),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z349,Z4979,Z349,Z349⟩,⟨(R u90 Z1268 90),Z6108,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2321,(R (R Z7068 u24 24) u88 88),Z2321,Z2321⟩,Z3320⟩,⟨⟨(R u79 Z556 79),Z5175,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1464,(R (R (R Z6400 u24 24) u88 88) u122 122),Z1464,Z1464⟩,⟨(R u49 Z2550 49),(R Z7265 u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4124,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u15 Z760 15),Z5596,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1917,(R (R Z6797 u24 24) u88 88),Z1917,Z1917⟩,⟨(R u127 Z2852 127),(R (R Z7542 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z194,Z4748,Z194,Z194⟩,⟨(R Z1017 u88 88),(R (R Z5839 u48 48) u112 112),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2142,(R (R Z6951 u24 24) u88 88),Z2142,Z2142⟩,⟨Z3182,(R Z7740 u122 122),Z3182,Z3182⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z5023 u102 102),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1343,Z6184,Z1343,Z1343⟩,⟨Z2365,(R Z7107 u94 94),Z2365,Z2365⟩,Z3417⟩,⟨⟨Z612,Z5245,Z612,Z612⟩,⟨Z1510,(R Z6468 u104 104),Z1510,Z1510⟩,⟨(R u113 Z2635 113),(R (R Z7312 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4240 u48 48) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5656,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1935,Z6821,Z1935,Z1935⟩,⟨(R u49 Z2921 49),Z7595,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z247,(R (R Z4890 u48 48) u112 112),Z247,Z247⟩,⟨Z1083,Z5872,Z1083,Z1083⟩,⟨Z2171,(R Z6981 u122 122),Z2171,Z2171⟩,⟨(R u63 Z3240 63),Z7783,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z481,Z5056,Z481,Z481⟩,⟨Z1392,Z6260,Z1392,Z1392⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7177 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3508⟩,⟨⟨(R u79 Z659 79),Z5296,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1627 u24 24),Z6608,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2700,(R (R Z7402 u24 24) u88 88),Z2700,Z2700⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4440,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z922,(R (R Z5728 u48 48) u112 112),Z922,Z922⟩,⟨Z2016,(R Z6873 u122 122),Z2016,Z2016⟩,⟨(R u63 Z3037 63),(R Z7651 u122 122),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4930,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1167,Z6032,Z1167,Z1167⟩,⟨(R Z2238 u108 108),Z7007,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u90 Z501 90),(R Z5129 u102 102),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1422 90),(R (R (R Z6359 u24 24) u88 88) u94 94),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u113 Z2529 113),(R (R Z7213 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3586⟩,⟨⟨Z706,(R Z5356 u86 86),Z706,Z706⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6719,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2753,(R (R Z7493 u24 24) u88 88),Z2753,Z2753⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4034 u48 48) u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z747 79),(R Z5415 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1800 100),(R Z6757 u104 104),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R (R Z2805 u86 86) u102 102),(R (R Z7522 u24 24) u88 88),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨Z175,(R (R Z4680 u48 48) u112 112),Z175,Z175⟩,⟨Z984,(R (R (R Z5807 u48 48) u102 102) u112 112),Z984,Z984⟩,⟨Z2116,Z6922,Z2116,Z2116⟩,⟨(R u63 Z3128 63),(R Z7699 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z374 u24 24),Z4989,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1287,Z6120,Z1287,Z1287⟩,⟨Z2342,(R (R Z7082 u24 24) u88 88),Z2342,Z2342⟩,Z3351⟩,⟨⟨Z579,(R (R Z5183 u48 48) u112 112),Z579,Z579⟩,⟨Z1491,Z6416,Z1491,Z1491⟩,⟨(R u116 (R u113 Z2571 113) 116),(R Z7272 u104 104),(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4142,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u15 Z766 15),Z5606,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1922 u102 102),(R (R Z6804 u24 24) u88 88),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2873,(R (R (R Z7548 u24 24) u88 88) u104 104),Z2873,Z2873⟩⟩,⟨⟨(R u1 Z201 1),(R Z4768 u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1046,(R (R Z5849 u48 48) u112 112),Z1046,Z1046⟩,⟨(R u44 Z2147 44),(R (R Z6957 u24 24) u88 88),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3197,Z7746,Z3197,Z3197⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z5032 u48 48) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1366,Z6196,Z1366,Z1366⟩,⟨Z2380,Z7116,Z2380,Z2380⟩,Z3456⟩,⟨⟨(R Z616 u108 108),Z5257,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1520,(R Z6490 u122 122),Z1520,Z1520⟩,⟨(R u116 (R u100 Z2681 100) 116),(R (R (R Z7319 u24 24) u88 88) u122 122),(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4278 u86 86) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5673 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1939,(R Z6828 u122 122),Z1939,Z1939⟩,⟨(R u113 Z2953 113),(R Z7614 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z263,(R Z4905 u86 86),Z263,Z263⟩,⟨Z1093,Z5962,Z1093,Z1093⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z6986 u94 94),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u127 Z3250 127),Z7813,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z5069 u48 48) u112 112),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1400,(R (R Z6294 u24 24) u88 88),Z1400,Z1400⟩,⟨(R u49 Z2509 49),(R (R Z7188 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3527⟩,⟨⟨Z676,(R (R Z5307 u48 48) u112 112),Z676,Z676⟩,⟨(R Z1631 u24 24),(R Z6628 u122 122),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2707 49),(R (R Z7409 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4464,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z948,(R (R Z5739 u48 48) u112 112),Z948,Z948⟩,⟨(R Z2028 u104 104),(R (R Z6887 u24 24) u88 88),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3051 127),Z7665,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4937 u86 86),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1176 u88 88),Z6052,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 Z2246 44),Z7014,(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u90 Z505 90),Z5137,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1426,(R (R Z6366 u24 24) u88 88),Z1426,Z1426⟩,⟨(R u113 Z2533 113),(R Z7231 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3602⟩,⟨⟨Z715,(R Z5366 u86 86),Z715,Z715⟩,⟨(R Z1733 u36 36),(R Z6724 u104 104),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2768,(R (R (R Z7501 u24 24) u88 88) u94 94),Z2768,Z2768⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4058 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z751 79),(R (R Z5490 u48 48) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R (R Z6779 u24 24) u88 88),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u127 Z2834 127),(R (R Z7527 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z179,(R (R Z4712 u48 48) u112 112),Z179,Z179⟩,⟨Z998,(R Z5814 u102 102),Z998,Z998⟩,⟨Z2133,Z6937,Z2133,Z2133⟩,⟨(R u127 Z3153 127),(R (R Z7714 u94 94) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z379 u24 24),(R (R Z4998 u48 48) u112 112),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u90 Z1328 90),Z6140,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2347,(R (R Z7087 u24 24) u88 88),Z2347,Z2347⟩,Z3359⟩,⟨⟨(R u44 Z585 44),(R Z5195 u86 86),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R Z1496 u94 94),Z6444,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2610 49),(R Z7282 u122 122),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4176 u48 48) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z789 79),(R Z5623 u102 102),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1927,Z6809,Z1927,Z1927⟩,⟨(R Z2883 u24 24),(R (R (R Z7556 u24 24) u88 88) u122 122),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4855 u48 48) u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1065,(R (R Z5858 u48 48) u112 112),Z1065,Z1065⟩,⟨(R u44 Z2151 44),Z6965,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3211,(R (R Z7753 u104 104) u122 122),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z441 65),Z5041,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1375,Z6212,Z1375,Z1375⟩,⟨(R (R Z2395 u102 102) u112 112),(R (R Z7127 u94 94) u122 122),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,Z3467⟩,⟨⟨(R u15 Z634 15),Z5266,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6566 u122 122),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u116 Z2686 116),(R Z7349 u94 94),(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4300 u48 48) u86 86) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z886 u26 26),Z5692,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1943,Z6842,Z1943,Z1943⟩,⟨(R Z2961 u122 122),(R (R Z7636 u94 94) u104 104),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z273,Z4914,Z273,Z273⟩,⟨(R Z1100 u24 24),(R (R Z5976 u24 24) u88 88),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u44 Z2191 44),Z6992,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3254 127),(R (R Z7829 u104 104) u122 122),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u90 Z491 90),(R (R (R Z5084 u48 48) u86 86) u112 112),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1404,(R Z6322 u104 104),Z1404,Z1404⟩,⟨(R u49 Z2515 49),(R (R Z7202 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3538⟩,⟨⟨Z689,(R (R (R Z5323 u48 48) u86 86) u112 112),Z689,Z689⟩,⟨(R (R Z1656 u88 88) u94 94),Z6658,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u113 Z2732 113),Z7459,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4500 u48 48) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z952,(R (R Z5749 u48 48) u112 112),Z952,Z952⟩,⟨Z2040,(R Z6894 u104 104),Z2040,Z2040⟩,⟨(R u127 Z3062 127),(R (R Z7672 u104 104) u122 122),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4943 u86 86) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1181,Z6070,Z1181,Z1181⟩,⟨(R (R u44 (R Z2264 u36 36) 44) u48 48),Z7025,(R (R u44 (R Z2264 u36 36) 44) u48 48),(R (R u44 (R Z2264 u36 36) 44) u48 48)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u15 Z531 15),Z5146,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 Z1433 90),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u113 Z2537 113),(R Z7244 u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3616⟩,⟨⟨(R Z722 u94 94),(R (R Z5384 u86 86) u102 102),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1737,Z6731,Z1737,Z1737⟩,⟨Z2774,(R (R (R Z7505 u24 24) u88 88) u104 104),Z2774,Z2774⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4106 u48 48) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z755 79),(R (R Z5504 u48 48) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1873,(R (R Z6793 u24 24) u88 88),Z1873,Z1873⟩,⟨(R u127 Z2846 127),(R (R Z7535 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u100 Z185 100),Z4724,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1010,(R (R Z5824 u48 48) u112 112),Z1010,Z1010⟩,⟨(R u44 Z2137 44),(R (R Z6947 u24 24) u88 88),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3164 127),(R (R Z7722 u94 94) u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z5008 u48 48) u112 112),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z6168 u122 122),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2355,(R (R (R Z7094 u24 24) u88 88) u122 122),Z2355,Z2355⟩,Z3397⟩,⟨⟨Z602,(R Z5206 u86 86),Z602,Z602⟩,⟨Z1503,Z6456,Z1503,Z1503⟩,⟨(R u116 (R u113 Z2624 113) 116),(R (R Z7308 u24 24) u88 88),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4188,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z811,(R (R Z5647 u48 48) u112 112),Z811,Z811⟩,⟨Z1931,Z6816,Z1931,Z1931⟩,⟨(R u116 Z2896 116),(R (R Z7581 u94 94) u104 104),(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4874 u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1074 u86 86),(R (R Z5865 u48 48) u112 112),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2155,Z6974,Z2155,Z2155⟩,⟨(R (R Z3228 u94 94) u122 122),Z7764,(R (R Z3228 u94 94) u122 122),(R (R Z3228 u94 94) u122 122)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z5052 u48 48) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1382,(R (R Z6238 u24 24) u88 88),Z1382,Z1382⟩,⟨(R (R Z2400 u102 102) u112 112),Z7135,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,Z3493⟩,⟨⟨(R u79 Z648 79),(R Z5283 u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6586,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u116 (R u100 Z2690 100) 116),(R Z7387 u122 122),(R u116 (R u100 Z2690 100) 116),(R u116 (R u100 Z2690 100) 116)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4310 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u90 Z904 90),(R (R (R Z5721 u48 48) u102 102) u112 112),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1978,Z6854,Z1978,Z1978⟩,⟨(R Z2991 u26 26),(R Z7645 u104 104),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4921 u86 86),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1142,Z5992,Z1142,Z1142⟩,⟨Z2229,Z6997,Z2229,Z2229⟩,(R u127 Z3258 127)⟩,⟨⟨(R u90 Z497 90),Z5116,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1414,(R (R Z6352 u24 24) u88 88),Z1414,Z1414⟩,⟨(R u113 Z2525 113),(R (R Z7206 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3572⟩,⟨⟨Z696,(R (R (R Z5348 u48 48) u86 86) u112 112),Z696,Z696⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6712 u122 122),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2743 113),(R (R Z7489 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3830⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4596 u102 102),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z965,(R Z5796 u102 102),Z965,Z965⟩,⟨Z2083,(R Z6906 u94 94),Z2083,Z2083⟩,⟨(R u44 Z3087 44),(R Z7687 u122 122),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z341 79),Z4953,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1262 90),Z6096,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2300,Z7041,Z2300,Z2300⟩,(R u127 Z3299 127)⟩,⟨⟨(R u79 Z545 79),(R (R (R Z5161 u48 48) u102 102) u112 112),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1439,(R (R Z6386 u24 24) u88 88),Z1439,Z1439⟩,⟨(R u49 Z2546 49),(R Z7256 u122 122),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3620⟩,⟨⟨(R u15 Z732 15),(R (R Z5389 u86 86) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1786 u36 36),(R Z6737 u94 94),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2779,(R (R (R Z7512 u24 24) u88 88) u94 94),Z2779,Z2779⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3911 u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z744 79),(R (R (R Z5412 u48 48) u86 86) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1797 100),(R Z6747 u122 122),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R Z2802 u86 86) u102 102),(R (R (R Z7518 u24 24) u88 88) u94 94),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z172,Z4644,Z172,Z172⟩,⟨Z972,(R (R (R Z5803 u48 48) u102 102) u112 112),Z972,Z972⟩,⟨Z2112,Z6911,Z2112,Z2112⟩,⟨Z3124,(R (R Z7696 u94 94) u122 122),Z3124,Z3124⟩⟩,⟨⟨Z353,Z4980,Z353,Z353⟩,⟨Z1273,Z6110,Z1273,Z1273⟩,⟨Z2326,Z7072,Z2326,Z2326⟩,Z3324⟩,⟨⟨(R u79 Z557 79),Z5176,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1465,Z6404,Z1465,Z1465⟩,⟨(R u49 Z2551 49),Z7266,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4126 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z761 15),(R Z5599 u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1918 u102 102),(R (R Z6798 u24 24) u88 88),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2855,(R (R Z7544 u24 24) u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z195 1),Z4750,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1023,Z5841,Z1023,Z1023⟩,⟨Z2144,(R (R (R Z6952 u24 24) u88 88) u104 104),Z2144,Z2144⟩,⟨Z3194,(R Z7741 u104 104),Z3194,Z3194⟩⟩,⟨⟨Z406,(R (R (R Z5025 u48 48) u102 102) u112 112),Z406,Z406⟩,⟨Z1355,Z6186,Z1355,Z1355⟩,⟨Z2366,Z7108,Z2366,Z2366⟩,Z3418⟩,⟨⟨(R Z613 u108 108),Z5246,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1514,Z6470,Z1514,Z1514⟩,⟨(R u113 Z2636 113),(R (R (R Z7313 u24 24) u88 88) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4262 u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z5659 u48 48) u112 112),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1936,(R Z6822 u104 104),Z1936,Z1936⟩,⟨(R u49 Z2930 49),(R Z7598 u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z249,(R (R Z4898 u48 48) u112 112),Z249,Z249⟩,⟨Z1084,Z5874,Z1084,Z1084⟩,⟨Z2180,(R Z6982 u94 94),Z2180,Z2180⟩,⟨(R u63 Z3247 63),(R Z7801 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z482 u26 26),(R Z5057 u86 86),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1393,Z6264,Z1393,Z1393⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7180,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3510⟩,⟨⟨(R u79 Z660 79),Z5297,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1628 u24 24),Z6614,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2701 49),(R (R Z7403 u24 24) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4454 u48 48) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z925,(R (R Z5734 u48 48) u112 112),Z925,Z925⟩,⟨(R Z2024 u104 104),Z6879,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3045 127),Z7658,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z300,(R (R Z4933 u48 48) u112 112),Z300,Z300⟩,⟨Z1168,Z6036,Z1168,Z1168⟩,⟨(R Z2240 u108 108),(R Z7009 u104 104),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3264⟩,⟨⟨(R u90 Z502 90),Z5131,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 Z1423 90),(R (R (R Z6360 u24 24) u88 88) u94 94),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u113 Z2530 113),(R (R (R Z7214 u24 24) u88 88) u122 122),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3591⟩,⟨⟨Z708,(R (R (R Z5359 u48 48) u86 86) u112 112),Z708,Z708⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6720 u94 94),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2755,(R (R (R Z7494 u24 24) u88 88) u104 104),Z2755,Z2755⟩,Z3845⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4036 u48 48) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z748 79),(R Z5417 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1817,Z6762,Z1817,Z1817⟩,⟨(R u63 Z2814 63),(R (R Z7523 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u100 Z176 100),Z4684,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R (R Z992 u24 24) u52 52),(R (R (R Z5811 u48 48) u102 102) u112 112),(R (R Z992 u24 24) u52 52),(R (R Z992 u24 24) u52 52)⟩,⟨Z2119,(R Z6925 u104 104),Z2119,Z2119⟩,⟨(R u63 Z3140 63),(R Z7701 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z376 u24 24),Z4990,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u90 Z1316 90),Z6122,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2343,(R (R Z7083 u24 24) u88 88),Z2343,Z2343⟩,Z3352⟩,⟨⟨(R u44 Z580 44),(R (R Z5187 u48 48) u112 112),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1492,Z6420,Z1492,Z1492⟩,⟨(R u113 Z2573 113),(R Z7274 u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4146,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u79 Z785 79),Z5607,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1923,(R (R (R Z6805 u24 24) u88 88) u122 122),Z1923,Z1923⟩,⟨(R Z2880 u52 52),(R (R (R Z7550 u24 24) u88 88) u104 104),(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4780 u48 48) u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1048,Z5851,Z1048,Z1048⟩,⟨(R u44 Z2148 44),(R (R (R Z6958 u24 24) u88 88) u122 122),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3200,(R Z7747 u122 122),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z434 65),Z5034,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1369,Z6200,Z1369,Z1369⟩,⟨Z2381,(R Z7117 u122 122),Z2381,Z2381⟩,Z3460⟩,⟨⟨(R Z617 u108 108),(R Z5259 u102 102),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R Z1525 u26 26),(R Z6492 u122 122),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u116 Z2682 116),Z7341,(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4290 u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z864,(R (R (R Z5676 u48 48) u102 102) u112 112),Z864,Z864⟩,⟨Z1940,(R Z6835 u94 94),Z1940,Z1940⟩,⟨(R u113 Z2955 113),(R (R Z7617 u104 104) u122 122),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z267,Z4908,Z267,Z267⟩,⟨Z1094,Z5964,Z1094,Z1094⟩,⟨(R Z2187 u122 122),(R Z6988 u94 94),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u127 Z3251 127),(R Z7817 u122 122),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z486,Z5072,Z486,Z486⟩,⟨Z1401,Z6300,Z1401,Z1401⟩,⟨(R u49 Z2510 49),Z7193,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3528⟩,⟨⟨Z682,(R (R Z5308 u48 48) u112 112),Z682,Z682⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z6632 u104 104),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u49 Z2719 49),Z7424,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4468,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z949,(R (R Z5743 u48 48) u112 112),Z949,Z949⟩,⟨Z2029,Z6888,Z2029,Z2029⟩,⟨(R u127 Z3056 127),(R Z7667 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4939 u86 86),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1177 u88 88),Z6054,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2252 44),(R Z7015 u122 122),(R u44 Z2252 44),(R u44 Z2252 44)⟩,(R u63 Z3269 63)⟩,⟨⟨Z507,(R Z5139 u102 102),Z507,Z507⟩,⟨Z1430,(R (R Z6368 u24 24) u88 88),Z1430,Z1430⟩,⟨(R u113 Z2534 113),Z7234,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3613⟩,⟨⟨(R Z718 u94 94),(R (R (R Z5369 u48 48) u86 86) u112 112),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1734 u36 36),Z6727,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2769,(R (R Z7502 u24 24) u88 88),Z2769,Z2769⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4060 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z752 79),Z5492,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z6783,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u127 Z2837 127),(R (R Z7529 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u100 Z180 100),(R (R Z4716 u48 48) u112 112),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u116 Z1000 116),(R Z5815 u102 102),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z2134,(R Z6939 u104 104),Z2134,Z2134⟩,⟨(R u127 Z3154 127),(R (R Z7716 u94 94) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z380,Z5000,Z380,Z380⟩,⟨(R (R u90 Z1335 90) u94 94),(R Z6144 u104 104),(R (R u90 Z1335 90) u94 94),(R (R u90 Z1335 90) u94 94)⟩,⟨Z2348,(R (R (R Z7088 u24 24) u88 88) u104 104),Z2348,Z2348⟩,Z3378⟩,⟨⟨Z593,(R Z5197 u86 86),Z593,Z593⟩,⟨(R Z1497 u94 94),(R Z6448 u122 122),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z7288,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4178,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u79 Z790 79),(R (R Z5634 u48 48) u112 112),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1928,(R Z6811 u104 104),Z1928,Z1928⟩,⟨(R (R Z2884 u24 24) u52 52),(R (R Z7562 u24 24) u88 88),(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4869 u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1070 u86 86),(R (R Z5859 u48 48) u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u44 Z2152 44),Z6967,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3217,Z7755,Z3217,Z3217⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5043 u48 48) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1376,Z6228,Z1376,Z1376⟩,⟨(R (R Z2396 u102 102) u112 112),Z7129,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,Z3488⟩,⟨⟨(R u79 Z645 79),Z5267,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6568 u122 122),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u116 (R u100 Z2687 100) 116),(R Z7355 u104 104),(R u116 (R u100 Z2687 100) 116),(R u116 (R u100 Z2687 100) 116)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4302 u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z887,(R (R Z5703 u48 48) u112 112),Z887,Z887⟩,⟨Z1944,Z6844,Z1944,Z1944⟩,⟨(R Z2988 u26 26),(R Z7639 u94 94),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z275,(R (R Z4917 u48 48) u112 112),Z275,Z275⟩,⟨(R Z1102 u24 24),Z5980,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u44 Z2193 44),Z6993,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u127 Z3255 127),(R (R Z7832 u104 104) u122 122),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z492,(R Z5086 u86 86),Z492,Z492⟩,⟨Z1411,Z6326,Z1411,Z1411⟩,⟨(R u49 Z2518 49),(R (R Z7203 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3540⟩,⟨⟨Z690,(R Z5340 u86 86),Z690,Z690⟩,⟨(R Z1657 u88 88),Z6668,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2733 113),(R Z7470 u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3817⟩⟩,⟨⟨⟨Z141,(R (R Z4538 u48 48) u112 112),Z141,Z141⟩,⟨Z960,Z5751,Z960,Z960⟩,⟨Z2046,Z6899,Z2046,Z2046⟩,⟨(R u127 Z3063 127),Z7676,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z4948 u48 48) u86 86) u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1235,(R Z6076 u104 104),Z1235,Z1235⟩,⟨(R u44 (R Z2266 u36 36) 44),Z7032,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z539 79),Z5147,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u90 Z1434 90),(R (R (R Z6376 u24 24) u88 88) u104 104),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u113 Z2538 113),Z7249,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3617⟩,⟨⟨(R Z723 u94 94),(R (R Z5385 u86 86) u102 102),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u100 Z1753 100),Z6733,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2776,(R (R Z7506 u24 24) u88 88),Z2776,Z2776⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4108 u48 48) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z757 79),(R (R Z5505 u48 48) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1894,(R (R Z6794 u24 24) u88 88),Z1894,Z1894⟩,⟨(R u127 Z2847 127),(R (R Z7537 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u100 Z186 100),(R Z4742 u102 102),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u116 Z1011 116),(R (R Z5828 u48 48) u112 112),(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨(R u44 Z2138 44),(R (R (R Z6948 u24 24) u88 88) u94 94),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3165 127),(R Z7728 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z5010,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z6172,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2356,Z7097,Z2356,Z2356⟩,Z3399⟩,⟨⟨Z603,Z5236,Z603,Z603⟩,⟨Z1504,Z6458,Z1504,Z1504⟩,⟨(R u113 Z2632 113),(R (R (R Z7309 u24 24) u88 88) u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4190 u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5648 u48 48) u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1932,(R Z6817 u122 122),Z1932,Z1932⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7584 u94 94),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4875 u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1075,(R (R Z5869 u48 48) u112 112),Z1075,Z1075⟩,⟨Z2156,(R Z6975 u104 104),Z2156,Z2156⟩,⟨(R (R Z3229 u94 94) u122 122),(R Z7765 u122 122),(R (R Z3229 u94 94) u122 122),(R (R Z3229 u94 94) u122 122)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z5053 u48 48) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1388,(R (R Z6240 u24 24) u88 88),Z1388,Z1388⟩,⟨Z2401,Z7150,Z2401,Z2401⟩,Z3495⟩,⟨⟨(R u79 Z656 79),(R Z5284 u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6596,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u116 (R u100 Z2692 100) 116),(R (R Z7399 u24 24) u88 88),(R u116 (R u100 Z2692 100) 116),(R u116 (R u100 Z2692 100) 116)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4354 u48 48) u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u90 Z905 90),(R Z5722 u102 102),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1983,Z6861,Z1983,Z1983⟩,⟨Z3018,Z7646,Z3018,Z3018⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4924,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1151 u24 24),Z5996,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2230,Z6999,Z2230,Z2230⟩,(R u127 Z3259 127)⟩,⟨⟨Z498,Z5120,Z498,Z498⟩,⟨(R Z1418 u26 26),(R (R Z6354 u24 24) u88 88),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u113 Z2526 113),(R (R Z7207 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3575⟩,⟨⟨Z697,(R Z5350 u86 86),Z697,Z697⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6713,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2744 113),(R (R (R Z7490 u24 24) u88 88) u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3831⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R Z4608 u48 48) u102 102) u112 112),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z966,(R (R (R Z5798 u48 48) u102 102) u112 112),Z966,Z966⟩,⟨Z2084,Z6907,Z2084,Z2084⟩,⟨(R Z3093 u52 52),(R Z7688 u94 94),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u79 Z343 79),Z4954,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1264 90),(R Z6098 u122 122),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2317,Z7045,Z2317,Z2317⟩,(R Z3316 u112 112)⟩,⟨⟨(R u79 Z550 79),(R Z5164 u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1445,(R (R Z6388 u24 24) u88 88),Z1445,Z1445⟩,⟨(R u49 Z2547 49),Z7257,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3632⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5393 u48 48) u86 86) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1787 u36 36),Z6738,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2781,(R (R (R Z7513 u24 24) u88 88) u94 94),Z2781,Z2781⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3986 u86 86),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z745 79),(R (R (R Z5413 u48 48) u86 86) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1798 100),(R (R Z6750 u24 24) u88 88),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R (R Z2803 u86 86) u102 102),(R (R (R Z7520 u24 24) u88 88) u94 94),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z173,(R (R Z4658 u48 48) u112 112),Z173,Z173⟩,⟨Z973,(R Z5805 u102 102),Z973,Z973⟩,⟨Z2113,Z6915,Z2113,Z2113⟩,⟨(R u63 Z3125 63),(R Z7697 u94 94),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z360,(R Z4982 u102 102),Z360,Z360⟩,⟨Z1274,(R (R Z6114 u24 24) u88 88),Z1274,Z1274⟩,⟨Z2327,(R Z7075 u104 104),Z2327,Z2327⟩,Z3325⟩,⟨⟨Z562,Z5177,Z562,Z562⟩,⟨Z1471,(R Z6408 u94 94),Z1471,Z1471⟩,⟨(R u116 (R u113 Z2568 113) 116),Z7268,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4138,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u15 Z763 15),Z5601,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1919 u102 102),(R (R (R Z6799 u24 24) u88 88) u104 104),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2859,(R (R (R Z7545 u24 24) u88 88) u122 122),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z199 1),Z4761,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1025,(R (R Z5847 u48 48) u112 112),Z1025,Z1025⟩,⟨Z2145,(R (R Z6953 u24 24) u88 88),Z2145,Z2145⟩,⟨Z3195,Z7742,Z3195,Z3195⟩⟩,⟨⟨(R u1 Z414 1),(R Z5027 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1356,Z6188,Z1356,Z1356⟩,⟨Z2367,(R Z7111 u104 104),Z2367,Z2367⟩,Z3420⟩,⟨⟨(R Z614 u108 108),Z5247,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1515,Z6472,Z1515,Z1515⟩,⟨(R u116 (R u100 Z2679 100) 116),(R (R Z7316 u24 24) u88 88),(R u116 (R u100 Z2679 100) 116),(R u116 (R u100 Z2679 100) 116)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4266 u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5661,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1937,Z6823,Z1937,Z1937⟩,⟨(R u49 Z2932 49),(R Z7605 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z261,(R (R Z4899 u48 48) u112 112),Z261,Z261⟩,⟨Z1085,Z5918,Z1085,Z1085⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z6983 u94 94),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u127 Z3248 127),Z7806,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z483 u26 26),Z5061,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1394,Z6272,Z1394,Z1394⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7181 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3517⟩,⟨⟨Z669,(R (R Z5299 u48 48) u112 112),Z669,Z669⟩,⟨Z1629,Z6622,Z1629,Z1629⟩,⟨(R u49 Z2705 49),(R (R (R Z7404 u24 24) u88 88) u104 104),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4456 u48 48) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z935,Z5736,Z935,Z935⟩,⟨(R Z2025 u104 104),(R Z6883 u122 122),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3049 127),(R Z7660 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4935,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1171,(R (R Z6046 u24 24) u88 88),Z1171,Z1171⟩,⟨Z2241,Z7010,Z2241,Z2241⟩,(R u63 Z3265 63)⟩,⟨⟨Z503,(R (R Z5134 u48 48) u112 112),Z503,Z503⟩,⟨(R u90 Z1424 90),(R (R Z6362 u24 24) u88 88),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2531 113),(R Z7220 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3595⟩,⟨⟨Z710,(R Z5361 u86 86),Z710,Z710⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6721,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2763,(R (R Z7499 u24 24) u88 88),Z2763,Z2763⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4050,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z749 79),(R Z5474 u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R (R Z6765 u24 24) u88 88),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u63 Z2815 63),(R (R (R Z7524 u24 24) u88 88) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u100 Z177 100),(R (R Z4696 u48 48) u112 112),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R (R Z995 u24 24) u52 52),(R (R (R Z5812 u48 48) u102 102) u112 112),(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨Z2130,Z6930,Z2130,Z2130⟩,⟨(R u127 Z3151 127),(R Z7706 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z377 u24 24),Z4991,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u90 Z1317 90),Z6124,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2344,(R (R (R Z7084 u24 24) u88 88) u94 94),Z2344,Z2344⟩,Z3355⟩,⟨⟨(R u44 Z581 44),(R (R Z5188 u48 48) u112 112),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R Z1494 u94 94),(R Z6424 u104 104),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2574 113),(R Z7276 u104 104),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3647⟩⟩,⟨⟨⟨Z35,Z4160,Z35,Z35⟩,⟨(R u79 Z786 79),(R Z5618 u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1925,(R Z6807 u94 94),Z1925,Z1925⟩,⟨(R (R Z2881 u24 24) u52 52),(R (R (R (R Z7551 u24 24) u88 88) u104 104) u122 122),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4790 u86 86) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1063,(R (R Z5853 u48 48) u112 112),Z1063,Z1063⟩,⟨(R u44 Z2149 44),Z6962,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3201,(R Z7750 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z5038 u48 48) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1370,Z6204,Z1370,Z1370⟩,⟨Z2384,(R Z7118 u94 94),Z2384,Z2384⟩,Z3463⟩,⟨⟨(R u15 Z621 15),Z5261,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6512 u94 94),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u116 (R u100 Z2683 100) 116),(R Z7343 u94 94),(R u116 (R u100 Z2683 100) 116),(R u116 (R u100 Z2683 100) 116)⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4294 u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z876,(R Z5679 u102 102),Z876,Z876⟩,⟨Z1941,(R Z6837 u94 94),Z1941,Z1941⟩,⟨(R u113 Z2956 113),(R Z7633 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z270,Z4909,Z270,Z270⟩,⟨Z1095,Z5970,Z1095,Z1095⟩,⟨(R (R Z2188 u108 108) u122 122),(R Z6990 u94 94),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u127 Z3252 127),(R Z7819 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z5079 u86 86) u102 102),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1402,Z6302,Z1402,Z1402⟩,⟨(R u49 Z2511 49),(R Z7195 u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3531⟩,⟨⟨Z685,(R (R Z5309 u48 48) u112 112),Z685,Z685⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z6648 u104 104),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u113 Z2727 113),(R Z7433 u122 122),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4470,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z950,(R (R Z5747 u48 48) u112 112),Z950,Z950⟩,⟨Z2033,Z6891,Z2033,Z2033⟩,⟨(R u127 Z3057 127),(R Z7669 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4940 u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1179 u88 88),Z6056,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 Z2258 44),(R Z7020 u104 104),(R u44 Z2258 44),(R u44 Z2258 44)⟩,(R u63 Z3271 63)⟩,⟨⟨Z512,Z5141,Z512,Z512⟩,⟨(R u90 Z1431 90),(R (R Z6370 u24 24) u88 88),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u113 Z2535 113),Z7236,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3614⟩,⟨⟨(R Z720 u94 94),(R Z5371 u86 86),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1735 u36 36),Z6729,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2772,(R (R Z7503 u24 24) u88 88),Z2772,Z2772⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4072,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z753 79),Z5493,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),(R Z6786 u104 104),(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u127 Z2840 127),(R (R (R Z7530 u24 24) u88 88) u122 122),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z181,(R (R Z4718 u48 48) u112 112),Z181,Z181⟩,⟨(R u116 Z1005 116),(R Z5816 u102 102),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z2135,Z6940,Z2135,Z2135⟩,⟨(R u127 Z3162 127),(R (R (R Z7717 u94 94) u104 104) u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z390,Z5001,Z390,Z390⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z6148,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2353,(R (R Z7091 u24 24) u88 88),Z2353,Z2353⟩,Z3380⟩,⟨⟨Z594,(R Z5200 u86 86),Z594,Z594⟩,⟨Z1499,(R Z6450 u94 94),Z1499,Z1499⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z7292 u122 122),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4180,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z792 79),Z5636,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1929,Z6812,Z1929,Z1929⟩,⟨(R (R Z2885 u24 24) u52 52),(R (R (R Z7563 u24 24) u88 88) u122 122),(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4870 u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1071 u86 86),(R (R Z5863 u48 48) u112 112),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2153,Z6969,Z2153,Z2153⟩,⟨(R (R Z3225 u94 94) u122 122),Z7757,(R (R Z3225 u94 94) u122 122),(R (R Z3225 u94 94) u122 122)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5047 u48 48) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1377,(R Z6232 u122 122),Z1377,Z1377⟩,⟨(R Z2397 u112 112),(R Z7130 u104 104),(R Z2397 u112 112),(R Z2397 u112 112)⟩,Z3489⟩,⟨⟨(R u79 Z646 79),(R Z5277 u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6570,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u116 Z2688 116),Z7360,(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3729⟩⟩,⟨⟨⟨Z87,(R Z4306 u86 86),Z87,Z87⟩,⟨(R Z888 u26 26),(R (R Z5704 u48 48) u112 112),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1949,Z6846,Z1949,Z1949⟩,⟨(R Z2989 u26 26),(R Z7641 u94 94),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z284,Z4919,Z284,Z284⟩,⟨Z1129,Z5982,Z1129,Z1129⟩,⟨(R u44 Z2197 44),(R Z6994 u104 104),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3256 127),(R Z7839 u122 122),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u90 Z495 90),(R (R Z5098 u48 48) u112 112),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1412,Z6328,Z1412,Z1412⟩,⟨(R u49 Z2522 49),(R (R (R Z7204 u24 24) u88 88) u94 94),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3553⟩,⟨⟨Z691,(R Z5341 u86 86),Z691,Z691⟩,⟨Z1659,(R Z6670 u122 122),Z1659,Z1659⟩,⟨(R u113 Z2738 113),(R Z7472 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3823⟩⟩,⟨⟨⟨Z155,(R (R Z4540 u48 48) u112 112),Z155,Z155⟩,⟨Z961,Z5752,Z961,Z961⟩,⟨(R Z2053 u36 36),(R (R Z6903 u24 24) u88 88),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z3068,(R Z7677 u122 122),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z335 79),(R Z4950 u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1259 u26 26),Z6078,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R (R u44 (R Z2268 u36 36) 44) u48 48),(R Z7036 u122 122),(R (R u44 (R Z2268 u36 36) 44) u48 48),(R (R u44 (R Z2268 u36 36) 44) u48 48)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u79 Z543 79),(R Z5158 u102 102),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u90 Z1435 90),(R (R Z6378 u24 24) u88 88),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u113 Z2539 113),(R Z7250 u104 104),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3618⟩,⟨⟨(R u15 Z726 15),(R (R (R (R Z5386 u48 48) u86 86) u102 102) u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1763 u102 102),(R (R Z6734 u24 24) u88 88),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2777,(R (R Z7510 u24 24) u88 88),Z2777,Z2777⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4116,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z758,Z5587,Z758,Z758⟩,⟨Z1912,(R (R (R Z6795 u24 24) u88 88) u94 94),Z1912,Z1912⟩,⟨(R u127 Z2849 127),(R (R (R Z7538 u24 24) u88 88) u122 122),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u100 Z187 100),Z4743,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u116 Z1012 116),(R (R Z5832 u48 48) u112 112),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R u44 Z2139 44),(R (R Z6949 u24 24) u88 88),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u127 Z3166 127),Z7733,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z5011,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z6176,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2357,Z7099,Z2357,Z2357⟩,Z3412⟩,⟨⟨Z605,(R Z5238 u102 102),Z605,Z605⟩,⟨Z1508,Z6460,Z1508,Z1508⟩,⟨(R u113 Z2633 113),(R (R Z7310 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4204,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5649 u48 48) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1933,(R Z6818 u94 94),Z1933,Z1933⟩,⟨Z2912,(R Z7586 u94 94),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4879 u48 48) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1081,(R (R Z5870 u48 48) u112 112),Z1081,Z1081⟩,⟨Z2167,Z6978,Z2167,Z2167⟩,⟨(R u63 Z3234 63),(R Z7768 u122 122),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z455,Z5054,Z455,Z455⟩,⟨Z1389,Z6244,Z1389,Z1389⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7159,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3496⟩,⟨⟨(R u79 Z657 79),(R (R Z5288 u48 48) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1606,(R Z6600 u122 122),Z1606,Z1606⟩,⟨(R u116 (R u100 Z2693 100) 116),(R (R (R Z7400 u24 24) u88 88) u94 94),(R u116 (R u100 Z2693 100) 116),(R u116 (R u100 Z2693 100) 116)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4356 u48 48) u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z913 u86 86),(R Z5723 u102 102),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2001,(R Z6867 u104 104),Z2001,Z2001⟩,⟨(R u63 Z3024 63),Z7648,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4926,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1153 u24 24),Z6008,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2236 u108 108),(R Z7000 u122 122),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u90 Z499 90),Z5125,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R Z1420 u26 26),(R (R Z6356 u24 24) u88 88),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u113 Z2527 113),(R (R (R Z7208 u24 24) u88 88) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3577⟩,⟨⟨Z702,(R Z5352 u86 86),Z702,Z702⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6717 u24 24) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2745 113),(R (R Z7491 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3832⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4628,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z967,(R Z5799 u102 102),Z967,Z967⟩,⟨Z2107,Z6908,Z2107,Z2107⟩,⟨(R u116 Z3106 116),(R (R Z7690 u94 94) u104 104),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u79 Z344 79),Z4955,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1265 90),(R Z6100 u122 122),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2318,(R Z7046 u104 104),Z2318,Z2318⟩,Z3317⟩,⟨⟨(R u79 Z551 79),(R (R Z5168 u48 48) u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1447,(R (R Z6394 u24 24) u88 88),Z1447,Z1447⟩,⟨(R u49 Z2548 49),(R Z7258 u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3633⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5399 u48 48) u86 86) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1788 u36 36),Z6742,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2790,(R (R (R Z7514 u24 24) u88 88) u94 94),Z2790,Z2790⟩,Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26507 ok26507)
