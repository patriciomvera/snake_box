import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s32930 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506497) (lf 9002776801278559600660) (lf 90117)) (node (lf 10805780625) (lf 5756068777307456864272) (lf 10805780625) (lf 10805780625)) (node (lf 1597507) (lf 927853685504589876) (lf 1597507) (lf 1597507)) (node (lf 136905372803303) (lf 1098983323579875366) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 83572078723204) (lf 3506553) (lf 7231970443788607258660) (lf 83572078723204)) (node (lf 7315169293) (lf 9298167898639304491024) (lf 7315169293) (lf 7315169293)) (node (lf 131405532717255) (lf 1135030259721961536) (lf 131405532717255) (lf 131405532717255)) (node (lf 13724936103172250566708) (lf 945864779774967878) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 99516071190675) (lf 927848736091652124) (lf 9002893911361545863218) (lf 99516071190675)) (node (lf 134702591025331) (lf 9150593950447406153752) (lf 134702591025331) (lf 134702591025331)) (node (lf 16711868569) (lf 1004392885984198664) (lf 16711868569) (lf 16711868569)) (node (lf 16980599019) (lf 7453223270889304653832) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698111123) (lf 927848737836482614) (lf 14698111123) (lf 14698111123)) (node (lf 136351858475188) (lf 963869282075574312) (lf 136351858475188) (lf 136351858475188)) (node (lf 12987084341976450695200) (lf 1004393986301149204) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658034753) (lf 891794094777597964) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1335435) (lf 3195219) (lf 846758101054357524) (lf 1335435)) (node (lf 125356406513826) (lf 112159850037264) (lf 125356406513826) (lf 125356406513826)) (node (lf 5839118407) (lf 9150666023434607001652) (lf 5839118407) (lf 5839118407)) (node (lf 16846250155) (lf 1004406082942500914) (lf 16846250155) (lf 16846250155))) (node (node (lf 9887580933094851559428) (lf 107212047712272) (lf 9002902910864219226148) (lf 9887580933094851559428)) (node (lf 8781505959233624260750) (lf 1080947480969150488) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 925713) (lf 1080983771027472474) (lf 925713) (lf 925713)) (node (lf 16443547829) (lf 990907373118521426) (lf 16443547829) (lf 16443547829))) (node (node (lf 3691192343) (lf 13086752808) (lf 8560181064089500958776) (lf 3691192343)) (node (lf 9002857885867424759972) (lf 810733699129049116) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 138003542139035) (lf 1004418174752014344) (lf 138003542139035) (lf 138003542139035)) (node (lf 114852675792889672658419772) (lf 6936741458422261956616) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 103914386186389) (lf 1116999922454822970) (lf 103914386186389) (lf 103914386186389)) (node (lf 138001260109995) (lf 113254932676648) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892515) (lf 122605479493652) (lf 1892515) (lf 1892515)) (node (lf 3178765) (lf 828753594659684364) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074084997) (lf 3293533) (lf 6272640672762163413028) (lf 11074084997)) (node (lf 1035927981061849222) (lf 819734301314039824) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 565257) (lf 8855446061760190873654) (lf 565257) (lf 565257)) (node (lf 16040943791) (lf 990893079467360312) (lf 16040943791) (lf 16040943791))) (node (node (lf 7600842263877932630150) (lf 89620398538776) (lf 8117396146029278461990) (lf 7600842263877932630150)) (node (lf 6863008549520194945170) (lf 8855256894083166552088) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1728709) (lf 8855446074954330406990) (lf 1728709) (lf 1728709)) (node (lf 16577781943) (lf 134155384815724) (lf 16577781943) (lf 16577781943))) (node (node (lf 84626873552489231146975240) (lf 112161864310830) (lf 8117513251714218213436) (lf 84626873552489231146975240)) (node (lf 135801968320663) (lf 112160655540252) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709890977997) (lf 122606686879756) (lf 123709890977997) (lf 123709890977997)) (node (lf 1056887) (lf 8117396129536604045320) (lf 1056887) (lf 1056887))) (node (node (lf 221199) (lf 131955087138928) (lf 221199) (lf 221199)) (node (lf 4362575925) (lf 1080981565829988392) (lf 4362575925) (lf 4362575925)) (node (lf 7852564549) (lf 1004411579561197604) (lf 7852564549) (lf 7852564549)) (node (lf 3490079) (lf 1044936275599491084) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208351879) (lf 3285391) (lf 765702103854563364) (lf 11208351879)) (node (lf 3154468875) (lf 1008918476381487120) (lf 3154468875) (lf 3154468875)) (node (lf 8043708269824413548682) (lf 117661435084864) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16577896691) (lf 1004411581708681284) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161191059) (lf 963877532842246168) (lf 828755797172748330) (lf 14161191059)) (node (lf 33538930286629) (lf 981896879154085912) (lf 33538930286629) (lf 33538930286629)) (node (lf 65426781003847) (lf 9150666047623862812768) (lf 65426781003847) (lf 65426781003847)) (node (lf 141303956283625) (lf 6567707497755597504520) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 101715631349897) (lf 112163273736244) (lf 1098987168515063878) (lf 101715631349897)) (node (lf 66524279136281) (lf 9298086840443081441308) (lf 66524279136281) (lf 66524279136281)) (node (lf 14832738461) (lf 115461539381260) (lf 14832738461) (lf 14832738461)) (node (lf 2056415) (lf 891787500258377736) (lf 2056415) (lf 2056415))) (node (node (lf 1826959) (lf 1080981571400237142) (lf 1826959) (lf 1826959)) (node (lf 1135011022429913244) (lf 1116988373153087534) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 6912794663) (lf 860285396503117862) (lf 6912794663) (lf 6912794663)) (node (lf 3162419) (lf 1099005860212703244) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 286739) (lf 3227973) (lf 8560090972305744085012) (lf 286739)) (node (lf 303139) (lf 918817896531165200) (lf 303139) (lf 303139)) (node (lf 680003) (lf 1080976072835465268) (lf 680003) (lf 680003)) (node (lf 131957033582820) (lf 1004406082405629994) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1006739467) (lf 3391869) (lf 8560136017098110894116) (lf 1006739467)) (node (lf 61026049777679) (lf 702645109048705048) (lf 61026049777679) (lf 61026049777679)) (node (lf 999912930287337614) (lf 963883583645859918) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16980549875) (lf 1044943972181205062) (lf 16980549875) (lf 16980549875))) (node (node (lf 86321931657349) (lf 1008892084880695324) (lf 9003056040948131495986) (lf 86321931657349)) (node (lf 99517816152213) (lf 9298275989428408090648) (lf 99517816152213) (lf 99517816152213)) (node (lf 16711950489) (lf 1004400582565707784) (lf 16711950489) (lf 16711950489)) (node (lf 16846315707) (lf 738665112927502344) (lf 16846315707) (lf 16846315707))) (node (node (lf 8043618171440365453450) (lf 1008913531129298998) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1531963) (lf 100059853537320) (lf 1531963) (lf 1531963)) (node (lf 843877) (lf 1004406080929234964) (lf 843877) (lf 843877)) (node (lf 17249050873) (lf 747687700647411724) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1089541) (lf 3342675) (lf 8560172037099036901396) (lf 1089541)) (node (lf 1368103) (lf 1080943082922639376) (lf 1368103) (lf 1368103)) (node (lf 1035945575865442498) (lf 927841584031465526) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8389533805) (lf 1004413779524010034) (lf 8389533805) (lf 8389533805))) (node (node (lf 5301723147) (lf 878301992559493136) (lf 990882085223497764) (lf 5301723147)) (node (lf 16107552912) (lf 6715425574329711493144) (lf 16107552912) (lf 16107552912)) (node (lf 63228026216531) (lf 1135030265090900064) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121147495) (lf 122609640243282) (lf 8121147495) (lf 8121147495))) (node (node (lf 10268893319) (lf 119859854393384) (lf 8560280143281303289912) (lf 10268893319)) (node (lf 9002857885867424645268) (lf 9150395794262824747036) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8191345281055680184474) (lf 1044957718224109576) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067245757) (lf 765686710691774472) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 121508719763613) (lf 113262784528448) (lf 121508719763613) (lf 121508719763613)) (node (lf 9224227824150620029098) (lf 138546787123240) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990851) (lf 1004393987374891044) (lf 1990851) (lf 1990851)) (node (lf 3277077) (lf 846770192460890124) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221798021) (lf 3440993) (lf 7305658340891777351716) (lf 13221798021)) (node (lf 57727112241189) (lf 9150404794865009737744) (lf 57727112241189) (lf 57727112241189)) (node (lf 12175328519692063694914) (lf 1080966172667019322) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1974385) (lf 122607895412792) (lf 1974385) (lf 1974385))) (node (node (lf 9731956873) (lf 878300893584719896) (lf 8560136018197622521894) (lf 9731956873)) (node (lf 8929061901273685835922) (lf 918836588765986840) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16443400341) (lf 9298239990318203011150) (lf 16443400341) (lf 16443400341)) (node (lf 66528440393785) (lf 765686706262343688) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10330428900450345598984) (lf 981880387217866798) (lf 1098981670956924988) (lf 10330428900450345598984)) (node (lf 9076653869361651826838) (lf 1080949679992602652) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980353243) (lf 122607492284428) (lf 16980353243) (lf 16980353243)) (node (lf 1007711) (lf 7231970428395444469768) (lf 1007711) (lf 1007711))) (node (node (lf 1319063) (lf 963883583041880142) (lf 1319063) (lf 1319063)) (node (lf 8389140541) (lf 1117012562409111592) (lf 8389140541) (lf 8389140541)) (node (lf 15638241477) (lf 1004418176631062564) (lf 15638241477) (lf 15638241477)) (node (lf 3260709) (lf 103361341259788) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13356032135) (lf 3539313) (lf 7305712384087305895972) (lf 13356032135)) (node (lf 1053944579064422562) (lf 7896134284241535614992) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 121509793849541) (lf 136353133035584) (lf 121509793849541) (lf 121509793849541)) (node (lf 16577880275) (lf 1004418178778546244) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161240211) (lf 1080971123154092056) (lf 882798992701292586) (lf 14161240211)) (node (lf 64325255864357) (lf 1135019266484961304) (lf 64325255864357) (lf 64325255864357)) (node (lf 12618104422856248573974) (lf 122604673818632) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136905641238713) (lf 7305577260705321746440) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6789122479188201341064) (lf 963869282075574307) (lf 1098993765584830546) (lf 6789122479188201341064)) (node (lf 31339638497305) (lf 8265123215508996046876) (lf 31339638497305) (lf 31339638497305)) (node (lf 1826911) (lf 122610311200780) (lf 1826911) (lf 1826911)) (node (lf 2023615) (lf 8560280116893024223240) (lf 2023615) (lf 2023615))) (node (node (lf 2214830097) (lf 1008926174237950042) (lf 2214830097) (lf 2214830097)) (node (lf 532543) (lf 819754092523339828) (lf 532543) (lf 532543)) (node (lf 15638257831) (lf 860290894061338662) (lf 15638257831) (lf 15638257831)) (node (lf 3359031) (lf 6567779561946705330196) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204357) (lf 3162443) (lf 7231952420594004721684) (lf 1204357)) (node (lf 1351843) (lf 6641530507245635469328) (lf 1351843) (lf 1351843)) (node (lf 1728707) (lf 8855364995867386429492) (lf 1728707) (lf 1728707)) (node (lf 1925227) (lf 1004418177033715754) (lf 1925227) (lf 1925227))) (node (node (lf 5033287691) (lf 3383707) (lf 8560172045895129923620) (lf 5033287691)) (node (lf 11745452199) (lf 9150287705672744402968) (lf 11745452199) (lf 11745452199)) (node (lf 794703) (lf 1117005970976735310) (lf 794703) (lf 794703)) (node (lf 16980582645) (lf 1098987168514957382) (lf 16980582645) (lf 16980582645))) (node (node (lf 10268876933) (lf 1116999920441557020) (lf 8117414170323392626744) (lf 10268876933)) (node (lf 103916265447573) (lf 927827290380107804) (lf 103916265447573) (lf 103916265447573)) (node (lf 50033349713947) (lf 846751503112175624) (lf 50033349713947) (lf 50033349713947)) (node (lf 9298289549712696230074) (lf 6936723444023752441864) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 18143888187405) (lf 1135007172595253302) (lf 18143888187405) (lf 18143888187405)) (node (lf 94905178124558541550600218) (lf 1080963973643681832) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892581) (lf 1004413777510744084) (lf 1892581) (lf 1892581)) (node (lf 17249018081) (lf 846766893925957644) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4630585349) (lf 3359067) (lf 8560181044298291658772) (lf 4630585349)) (node (lf 56628540137479) (lf 6715425569931664982032) (lf 56628540137479) (lf 56628540137479)) (node (lf 8486466157489704943750) (lf 1135007169977516086) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584210991) (lf 1099000916571226162) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956871) (lf 963877532305375248) (lf 1098968476817391652) (lf 9731956871)) (node (lf 92487031301390908245950482) (lf 8264952076524132401176) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12470512453668770955282) (lf 8043744299713359953998) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 7986667575) (lf 1044957723861254236) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429642899) (lf 131954482479144) (lf 9003056044246666379320) (lf 14429642899)) (node (lf 93696104730989123407757334) (lf 7600878299267658596380) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810525) (lf 1099000913752653832) (lf 1810525) (lf 1810525)) (node (lf 139104664395965) (lf 8560090965708674318344) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8117414157133615939732) (lf 136352529055808) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1548349) (lf 123158993305640) (lf 1548349) (lf 1548349)) (node (lf 1876069) (lf 1004403882979688484) (lf 1876069) (lf 1876069)) (node (lf 3424537) (lf 1044928579017981964) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617319431) (lf 3539297) (lf 9002758795676143108132) (lf 2617319431)) (node (lf 31338833158153) (lf 927820693310537744) (lf 31338833158153) (lf 31338833158153)) (node (lf 120410416455883) (lf 7896134307331279798330) (lf 120410416455883) (lf 120410416455883)) (node (lf 17248952553) (lf 1004413780195098684) (lf 17248952553) (lf 17248952553))) (node (node (lf 1543675923) (lf 878304192119652376) (lf 8560181054193896308774) (lf 1543675923)) (node (lf 31339638579221) (lf 927825091357048856) (lf 31339638579221) (lf 31339638579221)) (node (lf 2007237) (lf 9150566962934502342742) (lf 2007237) (lf 2007237)) (node (lf 113643749955258445950943288) (lf 882780298318807048) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 101715094462601) (lf 1116988376039227438) (lf 9002902928456405270596) (lf 101715094462601)) (node (lf 31339772813353) (lf 963882480913006620) (lf 31339772813353) (lf 31339772813353)) (node (lf 139103053766813) (lf 122608163454988) (lf 139103053766813) (lf 139103053766813)) (node (lf 115457138689183988937637950) (lf 8560136001704948105224) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1269911) (lf 1008919579315667022) (lf 1269911) (lf 1269911)) (node (lf 68723570810909) (lf 1135030259721961512) (lf 68723570810909) (lf 68723570810909)) (node (lf 15369543845) (lf 1044957720103157796) (lf 15369543845) (lf 15369543845)) (node (lf 3309863) (lf 107759387836428) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1677860873) (lf 3309941) (lf 9002812838871671652388) (lf 1677860873)) (node (lf 4093992997) (lf 9150512881256066826256) (lf 4093992997) (lf 4093992997)) (node (lf 14765629642) (lf 1080977167783411776) (lf 14765629642) (lf 14765629642)) (node (lf 16309182643) (lf 1044957722250641476) (lf 16309182643) (lf 16309182643))) (node (node (lf 29139004497941) (lf 783715955829489692) (lf 1044928579286925354) (lf 29139004497941)) (node (lf 64325524299797) (lf 9150512885654113337368) (lf 64325524299797) (lf 64325524299797)) (node (lf 16577650839) (lf 122608834625599) (lf 16577650839) (lf 16577650839)) (node (lf 17249018041) (lf 9002677715489687502856) (lf 17249018041) (lf 17249018041))) (node (node (lf 3959644171) (lf 1008913530995081268) (lf 3959644171) (lf 3959644171)) (node (lf 66524816023593) (lf 9298167905236374257692) (lf 66524816023593) (lf 66524816023593)) (node (lf 778319) (lf 12818677772) (lf 778319) (lf 778319)) (node (lf 9445859000902036996286) (lf 1098953083654602760) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 4362346521) (lf 1080987066810892384) (lf 4362346521) (lf 4362346521)) (node (lf 1564859) (lf 837768491032854580) (lf 1564859) (lf 1564859)) (node (lf 16577781927) (lf 1004411579695415334) (lf 16577781927) (lf 16577781927)) (node (lf 3391803) (lf 8560027921910960783380) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204359) (lf 3211601) (lf 9002839851673342902292) (lf 1204359)) (node (lf 1351717) (lf 9297861653864642740240) (lf 1351717) (lf 1351717)) (node (lf 13758931077) (lf 9150566944242804670516) (lf 13758931077) (lf 13758931077)) (node (lf 7181262891) (lf 105014769844266) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476885643) (lf 107212852977692) (lf 7748524313849688014884) (lf 11476885643)) (node (lf 16040452263) (lf 83567179005976) (lf 16040452263) (lf 16040452263)) (node (lf 6510206993) (lf 1080981572004216918) (lf 6510206993) (lf 6510206993)) (node (lf 16712114357) (lf 1044957722653294666) (lf 16712114357) (lf 16712114357))) (node (node (lf 12147925125) (lf 100066497314856) (lf 7305793459875714990136) (lf 12147925125)) (node (lf 103915996881045) (lf 1080949679992406044) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510733439179) (lf 891817738707189768) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366109) (lf 8560036922513145774088) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51131384569877) (lf 981891933633462330) (lf 51131384569877) (lf 51131384569877)) (node (lf 103916399583387) (lf 1008908577555300392) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876131) (lf 1004423673115541524) (lf 1876131) (lf 1876131)) (node (lf 3285391) (lf 1044925280483049484) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483200005) (lf 3539291) (lf 9003001981259928535060) (lf 2483200005)) (node (lf 127005875364007) (lf 8264952072126085890064) (lf 127005875364007) (lf 127005875364007)) (node (lf 860231) (lf 8265069186607118663734) (lf 860231) (lf 860231)) (node (lf 16175194343) (lf 1004411580903374904) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892706443) (lf 1080953530431176720) (lf 765703203366191142) (lf 13892706443)) (node (lf 100617462112403) (lf 918834389742698520) (lf 100617462112403) (lf 100617462112403)) (node (lf 14698569875) (lf 9298122896727891165262) (lf 14698569875) (lf 14698569875)) (node (lf 16712130743) (lf 127550597431391) (lf 16712130743) (lf 16712130743))) (node (node (lf 7896026202252887867526) (lf 878300895061114926) (lf 882808888305942588) (lf 7896026202252887867526)) (node (lf 101717107859607) (lf 8264979100320919928860) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725987057693) (lf 105014366601228) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153060609606779068) (lf 7231952413996934955016) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 270363) (lf 119860459233370) (lf 270363) (lf 270363)) (node (lf 4094124085) (lf 963883575726948392) (lf 4094124085) (lf 4094124085)) (node (lf 7047258149) (lf 882795693293994020) (lf 7047258149) (lf 7047258149)) (node (lf 3440925) (lf 846777889042399244) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9597689991) (lf 3309923) (lf 7231889378995314442276) (lf 9597689991)) (node (lf 10920940896786378440712) (lf 1134986279256588304) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 120410282221707) (lf 9150593969139103825978) (lf 120410282221707) (lf 120410282221707)) (node (lf 7852679219) (lf 105015977803836) (lf 7852679219) (lf 7852679219))) (node (node (lf 5570453523) (lf 112163273506840) (lf 9002812842170206535722) (lf 5570453523)) (node (lf 64325524299827) (lf 1116976278525181976) (lf 64325524299827) (lf 64325524299827)) (node (lf 16443482261) (lf 8855446081551400173658) (lf 16443482261) (lf 16443482261)) (node (lf 136905775554745) (lf 74774038544392) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10805780629) (lf 878301994975412276) (lf 9003056050843736145988) (lf 10805780629)) (node (lf 35737953558553) (lf 1117004868243882012) (lf 35737953558553) (lf 35737953558553)) (node (lf 139103322218701) (lf 108858027065356) (lf 139103322218701) (lf 139103322218701)) (node (lf 2105567) (lf 8560172030501967134728) (lf 2105567) (lf 2105567))) (node (node (lf 1237135) (lf 1135020368882270286) (lf 1237135) (lf 1237135)) (node (lf 139100906021021) (lf 918833291707449390) (lf 139100906021021) (lf 139100906021021)) (node (lf 7986815079) (lf 1098983323445657636) (lf 7986815079) (lf 7986815079)) (node (lf 3359023) (lf 115455969345548) (lf 3359023) (lf 3359023)))) (node (node (node (lf 84122371432581) (lf 3408249) (lf 8117396144929766834212) (lf 84122371432581)) (node (lf 7315365931) (lf 9298122862643030704144) (lf 7315365931) (lf 7315365931)) (node (lf 5302214727) (lf 1008926169741606976) (lf 5302214727) (lf 5302214727)) (node (lf 68727597867061) (lf 1098986074036666436) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10182836929063844724740) (lf 837759151358033948) (lf 8560136024794692288562) (lf 10182836929063844724740)) (node (lf 93091568025198314593222676) (lf 8265123213309972791320) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 2040023) (lf 122604673400840) (lf 2040023) (lf 2040023)) (node (lf 8389615707) (lf 6789140484234552836104) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537361547) (lf 878304194132918326) (lf 10537361547) (lf 10537361547)) (node (lf 136901614297269) (lf 1008901980485435432) (lf 136901614297269) (lf 136901614297269)) (node (lf 1827023) (lf 134148203995148) (lf 1827023) (lf 1827023)) (node (lf 8658067553) (lf 801722100888010764) (lf 8658067553) (lf 8658067553))) (node (node (lf 6510092321) (lf 1135030264486920288) (lf 6510092321) (lf 6510092321)) (node (lf 11806492703664705601592) (lf 1008905279020466228) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8121098345) (lf 1044940128051331110) (lf 8121098345) (lf 8121098345)) (node (lf 3350935) (lf 8560036929110215540756) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155653) (lf 3522881) (lf 6789203541226405904404) (lf 155653)) (node (lf 15100813465) (lf 684626310882066448) (lf 15100813465) (lf 15100813465)) (node (lf 565315) (lf 963882482523619380) (lf 565315) (lf 565315)) (node (lf 136905372803301) (lf 1099000915765919782) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 83572548509830) (lf 3539321) (lf 7453331372673524531236) (lf 83572548509830)) (node (lf 7315365901) (lf 702645107438092312) (lf 7315365901) (lf 7315365901)) (node (lf 113813078204559) (lf 1117024657037197376) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104933028083) (lf 1004418178912763974) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10268876947) (lf 963877533110681628) (lf 9002902918560800620594) (lf 10268876947)) (node (lf 103915996995749) (lf 9298167903037351002136) (lf 103915996995749) (lf 103915996995749)) (node (lf 2040033) (lf 860278797419986952) (lf 2040033) (lf 2040033)) (node (lf 16980599003) (lf 7748371176069194350600) (lf 16980599003) (lf 16980599003))) (node (node (lf 12550627467) (lf 981884785264377910) (lf 12550627467) (lf 12550627467)) (node (lf 1116994424628740248) (lf 1008905279020367912) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 17248821469) (lf 1004396185324437524) (lf 17248821469) (lf 17248821469)) (node (lf 8657969249) (lf 1044916484389896204) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1597579) (lf 3227987) (lf 9002857866071852417044) (lf 1597579)) (node (lf 125355399856260) (lf 927820693310341136) (lf 125355399856260) (lf 125355399856260)) (node (lf 47834057990151) (lf 9298276004821570879540) (lf 47834057990151) (lf 47834057990151)) (node (lf 15772246187) (lf 882810542271004722) (lf 15772246187) (lf 15772246187))) (node (node (lf 1171471) (lf 783715955024183312) (lf 909817291930681380) (lf 1171471)) (node (lf 16174669969) (lf 1116976278524985368) (lf 16174669969) (lf 16174669969)) (node (lf 7584096273) (lf 1135026966556016730) (lf 7584096273) (lf 7584096273)) (node (lf 9298276040563618513076) (lf 1044950569250971730) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5838675991) (lf 13691543592) (lf 891813888537444408) (lf 5838675991)) (node (lf 9002857885867424759956) (lf 918833290499489820) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 138003407855819) (lf 990866691188293640) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672658288700) (lf 7231889363602151653384) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121506572230805) (lf 1135014320964337722) (lf 121506572230805) (lf 121506572230805)) (node (lf 138001260109979) (lf 123151745286184) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990891) (lf 1098959680724262932) (lf 1990891) (lf 1990891)) (node (lf 3293453) (lf 1044926379994693644) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221568645) (lf 3318163) (lf 6789149506826970382372) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 918834389205827600) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7046995977) (lf 9150593966940080570422) (lf 7046995977) (lf 7046995977)) (node (lf 16040911055) (lf 1004423675531460664) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187857) (lf 107212584583192) (lf 8560118003799113007142) (lf 1187857)) (node (lf 8929061901273753084066) (lf 9150404799263056248856) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 2007251) (lf 9150593980134220103758) (lf 2007251) (lf 2007251)) (node (lf 16577650871) (lf 666607512983797768) (lf 16577650871) (lf 16577650871))) (node (node (lf 10330320810210796666888) (lf 112163273687086) (lf 9003002003250161090620) (lf 10330320810210796666888)) (node (lf 7010591510958326464662) (lf 927827290380304412) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103322218715) (lf 105014769303564) (lf 139103322218715) (lf 139103322218715)) (node (lf 1056863) (lf 8560117987306438590472) (lf 1056863) (lf 1056863))) (node (node (lf 778263) (lf 136353133650040) (lf 778263) (lf 778263)) (node (lf 35738221977629) (lf 1117010363385823272) (lf 35738221977629) (lf 35738221977629)) (node (lf 7852564517) (lf 1004413778584485924) (lf 7852564517) (lf 7852564517)) (node (lf 3522847) (lf 101162317971468) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355835527) (lf 3375473) (lf 9002776810074652622884) (lf 13355835527)) (node (lf 102816082649227) (lf 1080976070419546128) (lf 102816082649227) (lf 102816082649227)) (node (lf 8634004080183119200394) (lf 119860458373184) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846332147) (lf 909834883244310596) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013723795) (lf 981891931351760920) (lf 846770195682263082) (lf 12013723795)) (node (lf 33538930286613) (lf 1008918476918358040) (lf 33538930286613) (lf 33538930286613)) (node (lf 47834326425623) (lf 9298240000213807661152) (lf 47834326425623) (lf 47834326425623)) (node (lf 17249018101) (lf 6789068426640514777096) (lf 17249018101) (lf 17249018101))) (node (node (lf 10805780617) (lf 927840484519739427) (lf 990902975944425546) (lf 10805780617)) (node (lf 35737953542185) (lf 8043744272225569259548) (lf 35737953542185) (lf 35737953542185)) (node (lf 16980353181) (lf 115455096930316) (lf 16980353181) (lf 16980353181)) (node (lf 2056383) (lf 909801898767892488) (lf 2056383) (lf 2056383))) (node (node (lf 8191210140627507527822) (lf 1117010368419266646) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 138551150198940) (lf 1008918478394753070) (lf 138551150198940) (lf 138551150198940)) (node (lf 16040927463) (lf 1004400584578973734) (lf 16040927463) (lf 16040927463)) (node (lf 3277107) (lf 134148204101644) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260741) (lf 801722104780570644) (lf 77978150488493595035746308)) (node (lf 319523) (lf 7895891089861657165840) (lf 319523) (lf 319523)) (node (lf 1614019) (lf 1117004869854494772) (lf 1614019) (lf 1614019)) (node (lf 136355080093924) (lf 1004410480452206634) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 2885787659) (lf 3416479) (lf 846766897147379748) (lf 2885787659)) (node (lf 11142112669538808283150) (lf 918820096091324440) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1071978770998050958) (lf 981897982155374670) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 139104664576181) (lf 1044957722384859206) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 99516339658901) (lf 1008895937198424092) (lf 1098976173398786098) (lf 99516339658901)) (node (lf 134702322573477) (lf 837755296490520604) (lf 134702322573477) (lf 134702322573477)) (node (lf 136354475983000) (lf 828737102455177224) (lf 136354475983000) (lf 136354475983000)) (node (lf 16846250203) (lf 9002749773083725561864) (lf 16846250203) (lf 16846250203))) (node (node (lf 1286173) (lf 1080971125167358006) (lf 1286173) (lf 1286173)) (node (lf 32439015923739) (lf 112162400288808) (lf 32439015923739) (lf 32439015923739)) (node (lf 942183) (lf 882786897200971796) (lf 942183) (lf 942183)) (node (lf 17249050865) (lf 765702099425329164) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 872488965) (lf 3359063) (lf 882786898073387028) (lf 872488965)) (node (lf 30239724216359) (lf 1116971880478474256) (lf 30239724216359) (lf 30239724216359)) (node (lf 963883583311200390) (lf 1008906378532094006) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13429788193594314408036) (lf 1004418177570586674) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5301723143) (lf 112161125957648) (lf 9003001990056021557284) (lf 5301723143)) (node (lf 16107552912) (lf 810731500105793560) (lf 16107552912) (lf 16107552912)) (node (lf 12470512453668972421186) (lf 1117024662674407536) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8121147479) (lf 1098993765584724050) (lf 8121147479) (lf 8121147479))) (node (node (lf 12282175639) (lf 123156241842216) (lf 990893080339775544) (lf 12282175639)) (node (lf 1499191) (lf 9297969746852769595420) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675162) (lf 74774039224328) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067049149) (lf 6789203534629336137736) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 121508719730837) (lf 117658683621440) (lf 121508719730837) (lf 121508719730837)) (node (lf 9224227824150620029082) (lf 113263388508200) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990819) (lf 860280998322323492) (lf 1990819) (lf 1990819)) (node (lf 3293461) (lf 882798990016725004) (lf 3293461) (lf 3293461)))) (node (node (node (lf 882795696851320965) (lf 3473761) (lf 8117315080136474017828) (lf 882795696851320965)) (node (lf 31338833174537) (lf 7896044212248988041232) (lf 31338833174537) (lf 31338833174537)) (node (lf 12175256455500754599946) (lf 1116994970222854202) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584194665) (lf 1099000916973879352) (lf 7584194665) (lf 7584194665))) (node (node (lf 10805715081) (lf 819744752580083736) (lf 846767996659007526) (lf 10805715081)) (node (lf 1482805) (lf 9150422813661565763608) (lf 1482805) (lf 1482805)) (node (lf 1810629) (lf 9298276019115222040654) (lf 1810629) (lf 1810629)) (node (lf 70926621122665) (lf 801715503818178568) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10330428900450345582600) (lf 1008901984982138926) (lf 7748524331441874059332) (lf 10330428900450345582600)) (node (lf 9076653868811560468630) (lf 1116978477548437532) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853149) (lf 105015708942348) (lf 14832853149) (lf 14832853149)) (node (lf 974959) (lf 7305757404690416893960) (lf 974959) (lf 974959))) (node (node (lf 1319055) (lf 981897979403911246) (lf 1319055) (lf 1319055)) (node (lf 68723839311901) (lf 1135026961187029032) (lf 68723839311901) (lf 68723839311901)) (node (lf 15638241445) (lf 990896932388569124) (lf 15638241445) (lf 15638241445)) (node (lf 3309861) (lf 1098981670956531724) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1122313) (lf 3178869) (lf 8117369123332002562084) (lf 1122313)) (node (lf 1053937981793255562) (lf 8043708236831480463376) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 120960038027460) (lf 138552156323904) (lf 120960038027460) (lf 120960038027460)) (node (lf 16577880243) (lf 990899676537126980) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161436819) (lf 1116999920173121560) (lf 8560181056392919564330) (lf 14161436819)) (node (lf 64325255864341) (lf 7896134288639582126104) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430134471) (lf 105013293342740) (lf 14430134471) (lf 14430134471)) (node (lf 16712114361) (lf 8117233999950018412552) (lf 16712114361) (lf 16712114361))) (node (node (lf 1269787) (lf 963877534721294388) (lf 1044956067077619804) (lf 1269787)) (node (lf 66524279119913) (lf 9150566931048665137180) (lf 66524279119913) (lf 66524279119913)) (node (lf 794719) (lf 127556167467020) (lf 794719) (lf 794719)) (node (lf 1958111) (lf 990866692060708872) (lf 1958111) (lf 1958111))) (node (node (lf 4362346525) (lf 1008926176385433690) (lf 4362346525) (lf 4362346525)) (node (lf 516155) (lf 918834391621746740) (lf 516155) (lf 516155)) (node (lf 16040911047) (lf 1004406082137194534) (lf 16040911047) (lf 16040911047)) (node (lf 3424567) (lf 6789140490831622602772) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335429) (lf 3244363) (lf 8117396136133673811988) (lf 1335429)) (node (lf 1368227) (lf 702640711002193936) (lf 1368227) (lf 1368227)) (node (lf 1613893) (lf 9150512901047276126260) (lf 1613893) (lf 1613893)) (node (lf 7449976939) (lf 1004423674591936554) (lf 7449976939) (lf 7449976939))) (node (node (lf 5033517067) (lf 3408255) (lf 882795694166409252) (lf 5033517067)) (node (lf 11745452175) (lf 9297861658262689251352) (lf 11745452175) (lf 11745452175)) (node (lf 925775) (lf 1135020369486250062) (lf 925775) (lf 925775)) (node (lf 139104933028021) (lf 1099000917913403462) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12147957909) (lf 1135014318951071772) (lf 8560136028093227171896) (lf 12147957909)) (node (lf 134702859493557) (lf 963856087935942684) (lf 134702859493557) (lf 134702859493557)) (node (lf 67626072694811) (lf 1004406080123928584) (lf 67626072694811) (lf 67626072694811)) (node (lf 2072701) (lf 7231871349203642138632) (lf 2072701) (lf 2072701))) (node (node (lf 51129505521685) (lf 1135014320695902262) (lf 51129505521685) (lf 51129505521685)) (node (lf 103916399648939) (lf 1116992771199516712) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925349) (lf 945837291984273428) (lf 1925349) (lf 1925349)) (node (lf 17248952545) (lf 882795691481792524) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1409392645) (lf 3391835) (lf 9002902902068126203924) (lf 1409392645)) (node (lf 88859811084653856798556166) (lf 810727102059282448) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 581701) (lf 1008918478931623990) (lf 581701) (lf 581701)) (node (lf 7449960495) (lf 1004406083345154104) (lf 7449960495) (lf 7449960495))) (node (node (lf 11745239183) (lf 981891930814890000) (lf 6789167522324991524902) (lf 11745239183)) (node (lf 92487031319405306755432466) (lf 9150395792063801491480) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14698602707) (lf 8265105228598277226574) (lf 14698602707) (lf 14698602707)) (node (lf 16712130803) (lf 120953527591004) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159239) (lf 136350381572136) (lf 1098979471933669432) (lf 12282159239)) (node (lf 101717107957927) (lf 8264961085922410414108) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057755) (lf 105013292728332) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153060609606975708) (lf 801715507710803976) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 990895282853224602) (lf 113263389204558) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 4362575931) (lf 131955086458920) (lf 4362575931) (lf 4362575931)) (node (lf 7315726437) (lf 860290893927120932) (lf 7315726437) (lf 7315726437)) (node (lf 3490073) (lf 93465736462348) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4764803079) (lf 3162467) (lf 6567806592340562624548) (lf 4764803079)) (node (lf 57728185999397) (lf 963849490866372624) (lf 57728185999397) (lf 57728185999397)) (node (lf 129206509478091) (lf 8043744288718243676218) (lf 129206509478091) (lf 129206509478091)) (node (lf 140753663541480) (lf 1004418178241675324) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1812111379) (lf 89620398735384) (lf 8560280133385698639910) (lf 1812111379)) (node (lf 64325255864371) (lf 981868287690801176) (lf 64325255864371) (lf 64325255864371)) (node (lf 1613973) (lf 9298140915524447191126) (lf 1613973) (lf 1613973)) (node (lf 13872528070710259515448) (lf 891787497707765768) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10268893321) (lf 1135002774548742190) (lf 909834884116725828) (lf 10268893321)) (node (lf 31339772813337) (lf 981896879422521372) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101305037) (lf 107764957872140) (lf 15101305037) (lf 15101305037)) (node (lf 2105595) (lf 846751503984590856) (lf 2105595) (lf 2105595))) (node (node (lf 1269903) (lf 1080977171206242382) (lf 1269903) (lf 1269903)) (node (lf 8389107741) (lf 1117024657037197352) (lf 8389107741) (lf 8389107741)) (node (lf 1099005867796758692) (lf 105014367191076) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3424553) (lf 1098986069003108364) (lf 3424553) (lf 3424553)))) (node (node (node (lf 2751602697) (lf 3342709) (lf 6936804524210208047140) (lf 2751602697)) (node (lf 2885984269) (lf 9298086833846011674640) (lf 2885984269) (lf 2885984269)) (node (lf 120960038027460) (lf 1117005965339246656) (lf 120960038027460) (lf 120960038027460)) (node (lf 9224480056519836713138) (lf 107764958199876) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 29139004465157) (lf 878300893853155356) (lf 6936804531906789441586) (lf 29139004465157)) (node (lf 64324987297813) (lf 9298086838244058185752) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116066455) (lf 115461539487826) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712016057) (lf 6125057697579801018376) (lf 16712016057) (lf 16712016057))) (node (node (lf 6107127819) (lf 1080971125033140276) (lf 6107127819) (lf 6107127819)) (node (lf 66524816023577) (lf 9150666010240467468316) (lf 66524816023577) (lf 66524816023577)) (node (lf 1843423) (lf 7248535564) (lf 1843423) (lf 1843423)) (node (lf 2105473) (lf 738671705165299724) (lf 2105473) (lf 2105473))) (node (node (lf 6509830169) (lf 1080987068958376032) (lf 6509830169) (lf 6509830169)) (node (lf 1564855) (lf 9150422829054728552500) (lf 1564855) (lf 1564855)) (node (lf 15503777959) (lf 1004413778718703654) (lf 15503777959) (lf 15503777959)) (node (lf 3440955) (lf 738671709997269012) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1335431) (lf 3244369) (lf 7231970434992514236436) (lf 1335431)) (node (lf 3557105701) (lf 810727101253877776) (lf 3557105701) (lf 3557105701)) (node (lf 15369543813) (lf 8855446060660679245876) (lf 15369543813) (lf 15369543813)) (node (lf 16040943819) (lf 122606955888682) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624369291) (lf 107214597963811) (lf 8117459195324550135844) (lf 13624369291)) (node (lf 131403384971431) (lf 112160386908184) (lf 131403384971431) (lf 131403384971431)) (node (lf 7583948817) (lf 1117010369023246422) (lf 7583948817) (lf 7583948817)) (node (lf 16980549861) (lf 111057922941002) (lf 16980549861) (lf 16980549861))) (node (node (lf 6641530511650192507012) (lf 107214597963816) (lf 8117450199120411656248) (lf 6641530511650192507012)) (node (lf 134702859460773) (lf 1116978477548240924) (lf 134702859460773) (lf 134702859460773)) (node (lf 121510733439131) (lf 1004411577682149384) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727329366077) (lf 747672312182259720) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 51131384569869) (lf 1008908582051905594) (lf 51131384569869) (lf 51131384569869)) (node (lf 138001394393259) (lf 1080966172666970152) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925351) (lf 1044916484390510612) (lf 1925351) (lf 1925351)) (node (lf 3293443) (lf 90167201529868) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630683653) (lf 3195229) (lf 1044916484659019796) (lf 4630683653)) (node (lf 819750800901554310) (lf 9150395787665754980368) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 581641) (lf 8855364996966898057270) (lf 581641) (lf 581641)) (node (lf 16175194319) (lf 1004413779926663224) (lf 16175194319) (lf 16175194319))) (node (node (lf 11745222791) (lf 1080971122617221136) (lf 6936804525309719674918) (lf 11745222791)) (node (lf 133602945179827) (lf 7600878297068635340824) (lf 133602945179827) (lf 133602945179827)) (node (lf 120410953375891) (lf 8265123242996786741326) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880279) (lf 127558314983528) (lf 16577880279) (lf 16577880279))) (node (node (lf 1253401) (lf 878301994572759086) (lf 9002893916859104002108) (lf 1253401)) (node (lf 135802102669479) (lf 8855274910680699322396) (lf 135802102669479) (lf 135802102669479)) (node (lf 1567320846489067610) (lf 90166329114636) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 1139548161054572732) (lf 7305739390291907379208) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 270359) (lf 123158993854560) (lf 270359) (lf 270359)) (node (lf 4094124061) (lf 1008919572671741992) (lf 4094124061) (lf 4094124061)) (node (lf 7852630117) (lf 1004410480049553444) (lf 7852630117) (lf 7852630117)) (node (lf 3490077) (lf 882806686598234124) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10134560903) (lf 3178861) (lf 7305676355290286866468) (lf 10134560903)) (node (lf 10920940896786378424328) (lf 927853683088670736) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 129207314800843) (lf 9298167921729048674362) (lf 129207314800843) (lf 129207314800843)) (node (lf 7986896979) (lf 122608163848252) (lf 7986896979) (lf 7986896979))) (node (node (lf 10134659219) (lf 927831143637172248) (lf 6936804527508742930474) (lf 10134659219)) (node (lf 29140480991253) (lf 1134990677303099416) (lf 29140480991253) (lf 29140480991253)) (node (lf 16443285653) (lf 9150593986731289870426) (lf 16443285653) (lf 16443285653)) (node (lf 16712130793) (lf 1098953083653816328) (lf 16712130793) (lf 16712130793))) (node (node (lf 101715094446217) (lf 878304193998700596) (lf 1098986069003436100) (lf 101715094446217)) (node (lf 66524816023607) (lf 1135019266753396764) (lf 66524816023607) (lf 66524816023607)) (node (lf 123709890863261) (lf 122608834625548) (lf 123709890863261) (lf 123709890863261)) (node (lf 2105535) (lf 882780301003620360) (lf 2105535) (lf 2105535))) (node (node (lf 1564823) (lf 981902379597906006) (lf 1564823) (lf 1564823)) (node (lf 139100905971869) (lf 9150395804158429397038) (lf 139100905971869) (lf 139100905971869)) (node (lf 7047274567) (lf 1098968476817285156) (lf 7047274567) (lf 7047274567)) (node (lf 3408175) (lf 1044956066809085964) (lf 3408175) (lf 3408175)))) (node (node (node (lf 684626317392527492) (lf 3424633) (lf 8560118002699601379364) (lf 684626317392527492)) (node (lf 7315218445) (lf 8265123208911926280208) (lf 7315218445) (lf 7315218445)) (node (lf 7449731143) (lf 1135026961187029056) (lf 7449731143) (lf 7449731143)) (node (lf 13724936103172250681444) (lf 1098986069003329604) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10182836931262867980292) (lf 878304192388087836) (lf 9002857882564526833714) (lf 10182836931262867980292)) (node (lf 103916265447603) (lf 9150566928849641881624) (lf 103916265447603) (lf 103916265447603)) (node (lf 1761433) (lf 666607518017028104) (lf 1761433) (lf 1761433)) (node (lf 8389615675) (lf 6936714436824497684488) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550643867) (lf 100066497396790) (lf 12550643867) (lf 12550643867)) (node (lf 136901614297241) (lf 819754091852234792) (lf 136901614297241) (lf 136901614297241)) (node (lf 1843297) (lf 134155384815628) (lf 1843297) (lf 1843297)) (node (lf 8658067521) (lf 828743699054886924) (lf 8658067521) (lf 8658067521))) (node (node (lf 10805813401) (lf 1117024662070427760) (lf 10805813401) (lf 10805813401)) (node (lf 96718788228421268288241696) (lf 1080962874132135988) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 66528037642281) (lf 1044957720237375526) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375425) (lf 6567806583544469602324) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 155655) (lf 3547567) (lf 6936777493816350752788) (lf 155655)) (node (lf 15100813457) (lf 6641512492847125954576) (lf 15100813457) (lf 15100813457)) (node (lf 581699) (lf 981896881033134132) (lf 581699) (lf 581699)) (node (lf 1117024664621465828) (lf 1004403883382341674) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 83572548509828) (lf 3187075) (lf 7748479277853414228004) (lf 83572548509828)) (node (lf 1351139265865924644) (lf 6641530511643681980440) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 131405532717199) (lf 1135039055815114816) (lf 131405532717199) (lf 131405532717199)) (node (lf 16712114419) (lf 990900776048754758) (lf 16712114419) (lf 16712114419))) (node (node (lf 10537312403) (lf 981874339434151964) (lf 8560235103986494619698) (lf 10537312403)) (node (lf 103915996995733) (lf 9150666008041444212760) (lf 103915996995733) (lf 103915996995733)) (node (lf 1843353) (lf 1004393985495842824) (lf 1843353) (lf 1843353)) (node (lf 16980598971) (lf 8117306057544056471560) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698111115) (lf 981891933365026870) (lf 14698111115) (lf 14698111115)) (node (lf 136351858475160) (lf 1080962874132037672) (lf 136351858475160) (lf 136351858475160)) (node (lf 15101304993) (lf 1004400583371014164) (lf 15101304993) (lf 15101304993)) (node (lf 8657969217) (lf 81371108376588) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1597587) (lf 3277139) (lf 7305793440084505690132) (lf 1597587)) (node (lf 1026919682161262724) (lf 963849490866176016) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 127008023109831) (lf 8264979114614571089974) (lf 127008023109831) (lf 127008023109831)) (node (lf 1126030764498567338) (lf 1004410480989077554) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 3154255887) (lf 878297594512916496) (lf 945846088949710884) (lf 3154255887)) (node (lf 1425552) (lf 1134990677302902808) (lf 1425552) (lf 1425552)) (node (lf 1513271053890732048) (lf 1080987069562355808) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 2023543) (lf 1044957723190165586) (lf 2023543) (lf 2023543))) (node (node (lf 5838921751) (lf 113262784528424) (lf 909828287046959160) (lf 5838921751)) (node (lf 9002839869819446395028) (lf 8043591149838238384156) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 138003407790235) (lf 1004423672310235144) (lf 138003407790235) (lf 138003407790235)) (node (lf 114852675792889672121417788) (lf 7305676339897124077576) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121508719730843) (lf 13691805760) (lf 121508719730843) (lf 121508719730843)) (node (lf 138001260044443) (lf 131948912050216) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925315) (lf 1099000914557960212) (lf 1925315) (lf 1925315)) (node (lf 3326221) (lf 91266713174028) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11074183301) (lf 3375457) (lf 6936723459416915230756) (lf 11074183301)) (node (lf 31338833174565) (lf 7600878292670588829712) (lf 31338833174565) (lf 31338833174565)) (node (lf 860169) (lf 112162668806202) (lf 860169) (lf 860169)) (node (lf 16040911023) (lf 1044957721445335096) (lf 16040911023) (lf 16040911023))) (node (node (lf 9346855575561) (lf 783715955561054232) (lf 828753598149492774) (lf 9346855575561)) (node (lf 8929043885775664726162) (lf 9297978751853001097240) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728661) (lf 9298167932724164952142) (lf 1728661) (lf 1728661)) (node (lf 9150697582724241866934) (lf 738665108095467528) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10330428900450345598996) (lf 927837191689322542) (lf 1044938474891575356) (lf 10330428900450345598996)) (node (lf 9076653869361651925158) (lf 981870486714056732) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709890977949) (lf 122606955347980) (lf 123709890977949) (lf 123709890977949)) (node (lf 1007735) (lf 828737105475076104) (lf 1007735) (lf 1007735))) (node (node (lf 86441664369572614215221262) (lf 138552156323875) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 68723839311925) (lf 1008926169741606952) (lf 68723839311925) (lf 68723839311925)) (node (lf 6778560549) (lf 945860936114782244) (lf 6778560549) (lf 6778560549)) (node (lf 3178789) (lf 882808885621522444) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208417415) (lf 3457393) (lf 6789203550022498926628) (lf 11208417415)) (node (lf 129205167055019) (lf 1117004867438575632) (lf 129205167055019) (lf 129205167055019)) (node (lf 8634058123378647646346) (lf 123158993305664) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16443662547) (lf 1004413780731969604) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161207443) (lf 1008895936929988632) (lf 7305793452179133595690) (lf 14161207443)) (node (lf 64325524332597) (lf 1080976070956417048) (lf 64325524332597) (lf 64325524332597)) (node (lf 12617996332616565440534) (lf 9298276029010826690656) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 141303956283577) (lf 6936642379230459625480) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12416458905) (lf 927840490224205876) (lf 990907373990936658) (lf 12416458905)) (node (lf 35737953542169) (lf 8265105201110486532124) (lf 35737953542169) (lf 35737953542169)) (node (lf 139103053652125) (lf 122609640030220) (lf 139103053652125) (lf 139103053652125)) (node (lf 2023663) (lf 8560235080896750436360) (lf 2023663) (lf 2023663))) (node (node (lf 1318945) (lf 1135024762163740739) (lf 1318945) (lf 1318945)) (node (lf 1135011022429913244) (lf 8265105211006091182126) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 16577798375) (lf 860288695038050342) (lf 16577798375) (lf 16577798375)) (node (lf 3309875) (lf 6125057704176870785044) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1106053) (lf 3293509) (lf 9002812830075578630164) (lf 1106053)) (node (lf 352291) (lf 9150269686876188377104) (lf 352291) (lf 352291)) (node (lf 1630403) (lf 1135019268364009524) (lf 1630403) (lf 1630403)) (node (lf 136355549880550) (lf 1004411579963850794) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 5033271307) (lf 3506557) (lf 9002857874867945439268) (lf 5033271307)) (node (lf 11142328850567594852366) (lf 8043483061248158040088) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1071978770998018190) (lf 1008919579919646798) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16443662517) (lf 108858899685446) (lf 16443662517) (lf 16443662517))) (node (node (lf 10537345173) (lf 1008913529384468508) (lf 7231970454783723536440) (lf 10537345173)) (node (lf 134702322573461) (lf 85766202261532) (lf 134702322573461) (lf 134702322573461)) (node (lf 1794139) (lf 1004403881100640264) (lf 1794139) (lf 1794139)) (node (lf 16846250171) (lf 6272640657369000624136) (lf 16846250171) (lf 16846250171))) (node (node (lf 15944730714125) (lf 1116992774085738550) (lf 15944730714125) (lf 15944730714125)) (node (lf 67623924949035) (lf 927841584031383592) (lf 67623924949035) (lf 67623924949035)) (node (lf 942187) (lf 1004410478975811604) (lf 942187) (lf 942187)) (node (lf 17249050849) (lf 801730896981164044) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1409359877) (lf 3424599) (lf 9002893894868871446548) (lf 1409359877)) (node (lf 30239321546759) (lf 1134986279256391696) (lf 30239321546759) (lf 30239321546759)) (node (lf 1035941177349128326) (lf 1080963973643763766) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1957999) (lf 1044957721042681906) (lf 1957999) (lf 1957999))) (node (node (lf 5301985295) (lf 112163273441296) (lf 1044925280752042020) (lf 5301985295)) (node (lf 1966224) (lf 918833290231054360) (lf 1966224) (lf 1966224)) (node (lf 12470404365078690807826) (lf 1135039061183922288) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8121147447) (lf 1099000918718709842) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429659287) (lf 123158389325864) (lf 9003002001051137835064) (lf 14429659287)) (node (lf 31339772796967) (lf 819740898383806492) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029609626) (lf 122604674187272) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224719037) (lf 6936777487219280986120) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 846764701413228692) (lf 123156241842240) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 9224227824150619963546) (lf 117661435084840) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1597603) (lf 1004396186398179364) (lf 1597603) (lf 1597603)) (node (lf 3326229) (lf 891806189405683724) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1105927) (lf 3490145) (lf 8560036937906308562980) (lf 1105927)) (node (lf 57728185999399) (lf 8264979093723850162192) (lf 57728185999399) (lf 57728185999399)) (node (lf 12175328513094792527882) (lf 1135009369000771642) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13577380161132323242088) (lf 1004410481660166204) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 87970662170760) (lf 878301993096364056) (lf 9002857875967457067046) (lf 87970662170760)) (node (lf 33538930286643) (lf 9297996766251510611992) (lf 33538930286643) (lf 33538930286643)) (node (lf 2007261) (lf 8265123247394833252438) (lf 2007261) (lf 2007261)) (node (lf 66528306077753) (lf 828737101985054728) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 84122774184073) (lf 1008913530592428078) (lf 8560181070686570725444) (lf 84122774184073)) (node (lf 1515577) (lf 1134992876326354972) (lf 1515577) (lf 1515577)) (node (lf 139103053766861) (lf 122607894986764) (lf 139103053766861) (lf 139103053766861)) (node (lf 974943) (lf 7748479262460251439112) (lf 974943) (lf 974943))) (node (node (lf 1564833) (lf 981897981551394894) (lf 1564833) (lf 1564833)) (node (lf 4094074909) (lf 1080987063388209192) (lf 4094074909) (lf 4094074909)) (node (lf 16443547845) (lf 990882084351082532) (lf 16443547845) (lf 16443547845)) (node (lf 3326245) (lf 891820483057057804) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1677795335) (lf 3228021) (lf 8560090981101837107236) (lf 1677795335)) (node (lf 1053944578863022218) (lf 8265069165716397735952) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 120960038027460) (lf 963883575726948416) (lf 120960038027460) (lf 120960038027460)) (node (lf 16846315731) (lf 1004423676336767044) (lf 16846315731) (lf 16846315731))) (node (node (lf 7748434236364146507923) (lf 1135014318682636312) (lf 891806191956049962) (lf 7748434236364146507923)) (node (lf 33538661720085) (lf 8265069170114444247064) (lf 33538661720085) (lf 33538661720085)) (node (lf 16577650887) (lf 122606687084582) (lf 16577650887) (lf 16577650887)) (node (lf 17249018089) (lf 8559955857719852957704) (lf 17249018089) (lf 17249018089))) (node (node (lf 3959660571) (lf 981891933230809140) (lf 1098999263142969436) (lf 3959660571)) (node (lf 66524279119897) (lf 8855446047466539712540) (lf 66524279119897) (lf 66524279119897)) (node (lf 778331) (lf 127550328922124) (lf 778331) (lf 778331)) (node (lf 1958079) (lf 1044909887589253128) (lf 1958079) (lf 1958079))) (node (node (lf 6509830173) (lf 1117012567442522202) (lf 6509830173) (lf 6509830173)) (node (lf 516151) (lf 8264961099116549947444) (lf 516151) (lf 516151)) (node (lf 16040911015) (lf 882810541465698342) (lf 16040911015) (lf 16040911015)) (node (lf 3506487) (lf 6936714443421567451156) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1597573) (lf 3260747) (lf 8560117993903508357140) (lf 1597573)) (node (lf 1400995) (lf 918820095554453520) (lf 1400995) (lf 1400995)) (node (lf 1459221259480481796) (lf 9150548929844295155764) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7315742795) (lf 1044928579018416170) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476787339) (lf 3441023) (lf 9002893903664964468772) (lf 11476787339)) (node (lf 16040452267) (lf 810731499300388888) (lf 16040452267) (lf 16040452267)) (node (lf 647185) (lf 981902380201885782) (lf 647185) (lf 647185)) (node (lf 16712114405) (lf 1004418179181199434) (lf 16712114405) (lf 16712114405))) (node (node (lf 10537312389) (lf 107214061027368) (lf 846777892263657528) (lf 10537312389)) (node (lf 101716973625493) (lf 981870486713860124) (lf 101716973625493) (lf 101716973625493)) (node (lf 104576584825608357357961242) (lf 882780300131205128) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732084845) (lf 7748380183268449107976) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 33537050976269) (lf 102265520652346) (lf 33537050976269) (lf 33537050976269)) (node (lf 103916399648923) (lf 1135007169977434152) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990885) (lf 1004418175557320724) (lf 1990885) (lf 1990885)) (node (lf 1157563659344281824) (lf 891802890870751244) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 2483134469) (lf 3440987) (lf 945837292856688660) (lf 2483134469)) (node (lf 88859811120682653817520134) (lf 918833289694183440) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047012421) (lf 1080976072969682998) (lf 7047012421) (lf 7047012421)) (node (lf 7449731119) (lf 882806688410271800) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892722831) (lf 1008895936393117712) (lf 6936741474914936373286) (lf 13892722831)) (node (lf 92487031319406406267060242) (lf 9297969744653746339864) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 14430134419) (lf 8855401038958056620110) (lf 14430134419) (lf 14430134419)) (node (lf 16712130791) (lf 122610311331932) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429642887) (lf 136352529055784) (lf 7305793462074738245692) (lf 14429642887)) (node (lf 101717107957911) (lf 837755296893321244) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555816989) (lf 81370235961356) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153060609606975676) (lf 9002812823478508863496) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 990895282651873428) (lf 113263389466702) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 35738222026781) (lf 136353133035560) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852597349) (lf 1004406082002976804) (lf 7852597349) (lf 7852597349)) (node (lf 3375389) (lf 882803388063301644) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617368583) (lf 3228003) (lf 6789167521225479897124) (lf 2617368583)) (node (lf 57727112224777) (lf 1008885487811166224) (lf 57727112224777) (lf 57727112224777)) (node (lf 113813212455051) (lf 8265105217603160948794) (lf 113813212455051) (lf 113813212455051)) (node (lf 1990771) (lf 990896933999181884) (lf 1990771) (lf 1990771))) (node (node (lf 3422724115) (lf 107212584779800) (lf 990883184735125542) (lf 3422724115)) (node (lf 33538661834789) (lf 1008889885857677336) (lf 33538661834789) (lf 33538661834789)) (node (lf 2007189) (lf 8855446079352376918102) (lf 2007189) (lf 2007189)) (node (lf 13872528070710259417144) (lf 990866690986311688) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12416393367) (lf 1135014320159031342) (lf 8560235113882099269700) (lf 12416393367)) (node (lf 66524279136309) (lf 1008918477186793500) (lf 66524279136309) (lf 66524279136309)) (node (lf 16980386013) (lf 107758515421196) (lf 16980386013) (lf 16980386013)) (node (lf 2105591) (lf 9002857859474782650376) (lf 2105591) (lf 2105591))) (node (node (lf 1564827) (lf 1080977173353726030) (lf 1564827) (lf 1564827)) (node (lf 103916399665309) (lf 1135039055815114792) (lf 103916399665309) (lf 103916399665309)) (node (lf 1892455) (lf 90167202013220) (lf 1892455) (lf 1892455)) (node (lf 3522857) (lf 1044943972181000204) (lf 3522857) (lf 3522857)))) (node (node (node (lf 2751668233) (lf 3252619) (lf 7231952429390097743908) (lf 2751668233)) (node (lf 7315218469) (lf 8043744265628499492880) (lf 7315218469) (lf 7315218469)) (node (lf 14765629636) (lf 1135020364117164096) (lf 14765629636) (lf 14765629636)) (node (lf 2007157) (lf 107759388057668) (lf 2007157) (lf 2007157))) (node (node (lf 10182728842672787832836) (lf 819744752848519196) (lf 8117396152626348228658) (lf 10182728842672787832836)) (node (lf 93091568025198314593337380) (lf 8043744270026546003992) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798001593970114710) (lf 127558314950719) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445854497302812360888) (lf 6272631650169745866760) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6107389979) (lf 1135014320561684532) (lf 6107389979) (lf 6107389979)) (node (lf 66524279021593) (lf 9298275991627431346204) (lf 66524279021593) (lf 66524279021593)) (node (lf 1827035) (lf 14966161420) (lf 1827035) (lf 1827035)) (node (lf 8658067577) (lf 747678904554258444) (lf 8658067577) (lf 8658067577))) (node (node (lf 4362346513) (lf 1117015865977405536) (lf 4362346513) (lf 4362346513)) (node (lf 1564847) (lf 9297996781644673400884) (lf 1564847) (lf 1564847)) (node (lf 9076870068535266164902) (lf 1004418176765280294) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506491) (lf 9002749779680795328532) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597575) (lf 3260753) (lf 7305757411287486660628) (lf 1597575)) (node (lf 88255274414891845003001860) (lf 819734300642836496) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026932878448541828) (lf 9150593965840568942644) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040943787) (lf 1099000916034355242) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624500363) (lf 878285499884830736) (lf 8560181053094384680996) (lf 13624500363)) (node (lf 131403384971407) (lf 927825091356852248) (lf 131403384971407) (lf 131403384971407)) (node (lf 925793) (lf 1135024767532761174) (lf 925793) (lf 925793)) (node (lf 139104664461493) (lf 122609103372362) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1237015) (lf 107214866432040) (lf 8560172056890246201400) (lf 1237015)) (node (lf 134702322458773) (lf 1134992876326158364) (lf 134702322458773) (lf 134702322458773)) (node (lf 138003542139083) (lf 1004413776705437704) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329235005) (lf 9002758780282980319240) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85837127663781805736280084) (lf 1008913531397734458) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 138001394393243) (lf 1135009369000722472) (lf 138001394393243) (lf 138001394393243)) (node (lf 1990887) (lf 1044957719029415956) (lf 1990887) (lf 1990887)) (node (lf 3318163) (lf 1098968476816801804) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630814725) (lf 3244381) (lf 9003056024455457079316) (lf 4630814725)) (node (lf 1035927981531652258) (lf 9297969740255699828752) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7047012361) (lf 8043744286519220420662) (lf 7047012361) (lf 7047012361)) (node (lf 16175194287) (lf 945857083193573432) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892706439) (lf 1135014318145765392) (lf 7231952430489609371686) (lf 13892706439)) (node (lf 102816619585683) (lf 8043600154838469885976) (lf 102816619585683) (lf 102816619585683)) (node (lf 8929206034056095482002) (lf 8855419053356566134862) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880247) (lf 1099005860212703327) (lf 16577880247) (lf 16577880247))) (node (node (lf 13745439023113) (lf 837765199141748782) (lf 8560181066288524214332) (lf 13745439023113)) (node (lf 100617327796375) (lf 9150422815860589019164) (lf 100617327796375) (lf 100617327796375)) (node (lf 1567305453124927516) (lf 122606552645644) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 1153060609204125884) (lf 7453313342881852227592) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 778273) (lf 123158994116704) (lf 778273) (lf 778273)) (node (lf 8389107771) (lf 1080977167783411752) (lf 8389107771) (lf 8389107771)) (node (lf 7315693637) (lf 891817740586237988) (lf 7315693637) (lf 7315693637)) (node (lf 3359007) (lf 891813885987192844) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208302727) (lf 3244397) (lf 8117333094534983532580) (lf 11208302727)) (node (lf 1400875) (lf 963882480107700240) (lf 1400875) (lf 1400875)) (node (lf 120410416439435) (lf 9298276008120105762874) (lf 120410416439435) (lf 120410416439435)) (node (lf 8255332403) (lf 1099000917242314812) (lf 8255332403) (lf 8255332403))) (node (node (lf 10403094675) (lf 927848735823216664) (lf 7231952432688632627242) (lf 10403094675)) (node (lf 64324987412517) (lf 927853683625541656) (lf 64324987412517) (lf 64324987412517)) (node (lf 1098999269451923604) (lf 9298167939321234718810) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 136905775456441) (lf 6051198663690790535176) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10268876937) (lf 98966985769012) (lf 1044943972449714246) (lf 10268876937)) (node (lf 31339772715033) (lf 8265069172313467502620) (lf 31339772715033) (lf 31339772715033)) (node (lf 139103322218653) (lf 111063492804620) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056439) (lf 9002893888271801679880) (lf 2056439) (lf 2056439))) (node (node (lf 1826967) (lf 1008923975214694486) (lf 1826967) (lf 1826967)) (node (lf 103916332548252) (lf 9297969756748374245422) (lf 103916332548252) (lf 103916332548252)) (node (lf 7047274535) (lf 1099000915631702052) (lf 7047274535) (lf 7047274535)) (node (lf 3440943) (lf 120953527566348) (lf 3440943) (lf 3440943)))) (node (node (node (lf 684626317392527492) (lf 3449251) (lf 828752498637864996) (lf 684626317392527492)) (node (lf 4093943821) (lf 8855446040869469945872) (lf 4093943821) (lf 4093943821)) (node (lf 61028197556295) (lf 1080987063388209216) (lf 61028197556295) (lf 61028197556295)) (node (lf 13724918087124272316468) (lf 1099000917779185732) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10182836931263069331460) (lf 89620667170844) (lf 7305793456577180106802) (lf 10182836931263069331460)) (node (lf 101716973740197) (lf 9298140881439586730008) (lf 101716973740197) (lf 101716973740197)) (node (lf 16711950551) (lf 1004384089891045384) (lf 16711950551) (lf 16711950551)) (node (lf 8255135803) (lf 7231862342004387381256) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698127515) (lf 112163273752630) (lf 14698127515) (lf 14698127515)) (node (lf 136901614280857) (lf 98960341893160) (lf 136901614280857) (lf 136901614280857)) (node (lf 8657838173) (lf 1004392886789505044) (lf 8657838173) (lf 8657838173)) (node (lf 8658034801) (lf 846758097832804364) (lf 8658034801) (lf 8658034801))) (node (node (lf 10805813393) (lf 1135039060579942512) (lf 10805813393) (lf 10805813393)) (node (lf 11806492703664705601568) (lf 1116991671687970868) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7584161833) (lf 105014501408806) (lf 7584161833) (lf 7584161833)) (node (lf 3408193) (lf 6936741465019331723284) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 155659) (lf 3178821) (lf 7305712375291212873748) (lf 155659)) (node (lf 1008894837687255184) (lf 684626312492679184) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 614467) (lf 1008918478797406260) (lf 614467) (lf 614467)) (node (lf 1117024664621465828) (lf 860290894329774122) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1138699) (lf 3219847) (lf 8117414159328276348964) (lf 1138699)) (node (lf 1433647) (lf 6862891440528599253016) (lf 1433647) (lf 1433647)) (node (lf 1071978770998051014) (lf 1135043453861691456) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 136905641320629) (lf 1004423676470984774) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12147925139) (lf 981891931620196380) (lf 9003001997752602951730) (lf 12147925139)) (node (lf 134702859460787) (lf 9298239960631389061144) (lf 134702859460787) (lf 134702859460787)) (node (lf 2039961) (lf 1004396184519131144) (lf 2039961) (lf 2039961)) (node (lf 16846315739) (lf 8560027915313891016712) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698373275) (lf 1008906383028650038) (lf 14698373275) (lf 14698373275)) (node (lf 136351858458776) (lf 1116991671687872552) (lf 136351858458776) (lf 136351858458776)) (node (lf 1153045214564941984) (lf 1004403881905946644) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8657838145) (lf 1098959680723648524) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 7158066364012550996100) (lf 3293523) (lf 7748515297854340235284) (lf 7158066364012550996100)) (node (lf 1026919682161262724) (lf 1008885487810969616) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 118211393151111) (lf 112162400370742) (lf 118211393151111) (lf 118211393151111)) (node (lf 8389501035) (lf 1004411580500721714) (lf 8389501035) (lf 8389501035))) (node (node (lf 5301739535) (lf 878300893047848976) (lf 8560280132286187012132) (lf 5301739535)) (node (lf 1966254) (lf 918829991696121880) (lf 1966254) (lf 1966254)) (node (lf 1728595) (lf 1117015866581385312) (lf 1728595) (lf 1728595)) (node (lf 8121147507) (lf 115455969452114) (lf 8121147507) (lf 8121147507))) (node (node (lf 10268893331) (lf 117660831105064) (lf 945857084065988664) (lf 10268893331)) (node (lf 9002857884217955877012) (lf 8264952078723155656732) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9224371956933029675210) (lf 1044909887320743944) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792886373586534460) (lf 8560054936911655288840) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121506840682645) (lf 113260637044800) (lf 121506840682645) (lf 121506840682645)) (node (lf 7010609527555859234970) (lf 136347495432232) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925283) (lf 860278799299035172) (lf 1925283) (lf 1925283)) (node (lf 3178773) (lf 828755793682972684) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221666949) (lf 3408225) (lf 7231871364596804927524) (lf 13221666949)) (node (lf 22542605918217) (lf 8264961079325340647440) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 1008908577555349562) (lf 1663051) (lf 1663051)) (node (lf 16040714415) (lf 105015709368376) (lf 16040714415) (lf 16040714415))) (node (node (lf 1140957193) (lf 878297595049787416) (lf 9002839861568947552294) (lf 1140957193)) (node (lf 8929061900174174208146) (lf 837753097870065688) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16443482323) (lf 9150666037728258162766) (lf 16443482323) (lf 16443482323)) (node (lf 2039929) (lf 747672307484426248) (lf 2039929) (lf 2039929))) (node (node (lf 10330428896601853558792) (lf 927848737299611694) (lf 9003056046445689634876) (lf 10330428896601853558792)) (node (lf 9076653869361651925142) (lf 1008892084880932892) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832853197) (lf 105015306240012) (lf 14832853197) (lf 14832853197)) (node (lf 1007727) (lf 9002839845076273135624) (lf 1007727) (lf 1007727))) (node (node (lf 1319067) (lf 138552156905596) (lf 1319067) (lf 1319067)) (node (lf 4362575901) (lf 1080983764853276712) (lf 4362575901) (lf 4362575901)) (node (lf 16443580645) (lf 945846088077295652) (lf 16443580645) (lf 16443580645)) (node (lf 3227941) (lf 1044938474622779404) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355901063) (lf 3482023) (lf 6936777502612443775012) (lf 13355901063)) (node (lf 837765199679471754) (lf 1135019265948090384) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8634058124478159274122) (lf 131955086458944) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443662515) (lf 945863680263340100) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013756563) (lf 1008913529116033048) (lf 8560172049193664806954) (lf 12013756563)) (node (lf 31339638464533) (lf 1117004867975446552) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104422856248672278) (lf 9298276037806919712880) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712114409) (lf 7231790284410349322248) (lf 16712114409) (lf 16712114409))) (node (node (lf 12416393353) (lf 927848737702264884) (lf 1044950569519480914) (lf 12416393353)) (node (lf 66524816023605) (lf 9298122869240100470812) (lf 66524816023605) (lf 66524816023605)) (node (lf 9298167940976811278492) (lf 120959097602060) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2023647) (lf 945830695786921992) (lf 2023647) (lf 2023647))) (node (node (lf 2214830105) (lf 1135024766928781398) (lf 2214830105) (lf 2214830105)) (node (lf 138551150149788) (lf 9150593962542034059310) (lf 138551150149788) (lf 138551150149788)) (node (lf 15638257863) (lf 1004403883113906214) (lf 15638257863) (lf 15638257863)) (node (lf 3424565) (lf 6272631656766815633428) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 6936804515414115024916) (lf 1138821)) (node (lf 417827) (lf 9297843639466133225488) (lf 417827) (lf 417827)) (node (lf 1663171) (lf 8265069185507607035956) (lf 1663171) (lf 1663171)) (node (lf 136355549880548) (lf 1004413778987139114) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 2885804043) (lf 3359103) (lf 7305793448880598712356) (lf 2885804043)) (node (lf 11142328850567594819598) (lf 8264843990133075312664) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8781650092016033906830) (lf 1080977173957705806) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104933028069) (lf 122608834936902) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 99516071190661) (lf 1080971123422527516) (lf 7305757431078695960632) (lf 99516071190661)) (node (lf 103916265447589) (lf 112160655343644) (lf 103916265447589) (lf 103916265447589)) (node (lf 51133398278219) (lf 846751500964691976) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846119099) (lf 6789149491433807593480) (lf 16846119099) (lf 16846119099))) (node (node (lf 51129237069845) (lf 1116999922186387510) (lf 51129237069845) (lf 51129237069845)) (node (lf 94905178124558541550665754) (lf 1008906378532012072) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 106994141370981130044981282) (lf 1004411578487455764) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018097) (lf 828752495148040204) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 2483101701) (lf 3490135) (lf 7748524305053594992660) (lf 2483101701)) (node (lf 56628540153895) (lf 6715398548333900709904) (lf 56628540153895) (lf 56628540153895)) (node (lf 1035945575395639430) (lf 1116992771199598646) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584211023) (lf 122607492759602) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731956875) (lf 927831143100301328) (lf 9003056033251550101540) (lf 9731956875)) (node (lf 1466419) (lf 8043591147639215128600) (lf 1466419) (lf 1466419)) (node (lf 12470512451469747699730) (lf 1135043459230433400) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7986798647) (lf 1044956066809110620) (lf 7986798647) (lf 7986798647))) (node (node (lf 12282159251) (lf 131952334995496) (lf 1044936275868319800) (lf 12282159251)) (node (lf 93696104730989123407855638) (lf 918834390011133980) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956382669815962) (lf 1098953083654496264) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224522429) (lf 7231925392399170682888) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 990879889489084564) (lf 136350381572160) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 9224227823600260169882) (lf 119860458373160) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8929278100447367282850) (lf 1004400584444756004) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375385) (lf 990885382684229644) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1006706695) (lf 3514795) (lf 747687705345048612) (lf 1006706695)) (node (lf 57727112241161) (lf 112159850233872) (lf 57727112241161) (lf 57727112241161)) (node (lf 12175328519691862294538) (lf 1135019268766662714) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194345) (lf 1004411581171810364) (lf 16175194345) (lf 16175194345))) (node (node (lf 1204243) (lf 837759151089598488) (lf 8560172046994641551398) (lf 1204243)) (node (lf 31339638579237) (lf 112160387104792) (lf 31339638579237) (lf 31339638579237)) (node (lf 1810581) (lf 8855419057754612645974) (lf 1810581) (lf 1810581)) (node (lf 13872528070710259515496) (lf 846751500762972168) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10268893333) (lf 1080959579020197934) (lf 891820485607211076) (lf 10268893333)) (node (lf 35737953558581) (lf 927853683893977116) (lf 35737953558581) (lf 35737953558581)) (node (lf 121510733389981) (lf 105015977410572) (lf 121510733389981) (lf 121510733389981)) (node (lf 909407) (lf 8117414143935113560072) (lf 909407) (lf 909407))) (node (node (lf 1826977) (lf 1008919577168183374) (lf 1826977) (lf 1826977)) (node (lf 8389107765) (lf 1117015860944044072) (lf 8389107765) (lf 8389107765)) (node (lf 16443547813) (lf 1004423674189283364) (lf 16443547813) (lf 16443547813)) (node (lf 3162407) (lf 1044942872669356044) (lf 3162407) (lf 3162407)))) (node (node (node (lf 22541666230281) (lf 3277173) (lf 801730900873592868) (lf 22541666230281)) (node (lf 8633913991695749628042) (lf 8855364976076177129488) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13758972100) (lf 1008919572671742016) (lf 13758972100) (lf 13758972100)) (node (lf 16846315699) (lf 1044942872669577284) (lf 16846315699) (lf 16846315699))) (node (node (lf 1220629) (lf 107212853018652) (lf 990885383758381098) (lf 1220629)) (node (lf 64325524299813) (lf 8855364980474223640600) (lf 64325524299813) (lf 64325524299813)) (node (lf 14430036119) (lf 107764958093380) (lf 14430036119) (lf 14430036119)) (node (lf 141303956185273) (lf 666607518889443336) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6107144219) (lf 1008905283517022260) (lf 1099005860212736104) (lf 6107144219)) (node (lf 35737953443865) (lf 9150593952646429409308) (lf 35737953443865) (lf 35737953443865)) (node (lf 778327) (lf 127558314950668) (lf 778327) (lf 778327)) (node (lf 1827007) (lf 9003056017858387312648) (lf 1827007) (lf 1827007))) (node (node (lf 2214797329) (lf 1135026965952036954) (lf 2214797329) (lf 2214797329)) (node (lf 516143) (lf 9150404814656219037748) (lf 516143) (lf 516143)) (node (lf 16577781959) (lf 1004410480183771174) (lf 16577781959) (lf 16577781959)) (node (lf 3359035) (lf 7305649324896429572116) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138823) (lf 3293515) (lf 828743702544842772) (lf 1138823)) (node (lf 1466531) (lf 8264843985735028801552) (lf 1466531) (lf 1466531)) (node (lf 15369609413) (lf 8265123228703135580212) (lf 15369609413) (lf 15369609413)) (node (lf 7315742763) (lf 1044957720505810986) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624270987) (lf 3506559) (lf 7453376408669798318116) (lf 13624270987)) (node (lf 11745419407) (lf 819738698689347608) (lf 11745419407) (lf 11745419407)) (node (lf 7584096335) (lf 1008923977966157910) (lf 7584096335) (lf 7584096335)) (node (lf 136905641205941) (lf 1044946171204460618) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12147990677) (lf 107214463729704) (lf 9002857885863061717048) (lf 12147990677)) (node (lf 134702591025317) (lf 1008892084880736284) (lf 134702591025317) (lf 134702591025317)) (node (lf 104576584825608357357895706) (lf 1004410478170505224) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 70926889558125) (lf 8117315064743311228936) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 51129237020685) (lf 927843788759089210) (lf 51129237020685) (lf 51129237020685)) (node (lf 138001394393267) (lf 102258876825640) (lf 138001394393267) (lf 138001394393267)) (node (lf 1876163) (lf 990873288258060308) (lf 1876163) (lf 1876163)) (node (lf 3162371) (lf 990882084149297164) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630618117) (lf 3490139) (lf 990873289130475540) (lf 4630618117)) (node (lf 100617059360903) (lf 7600869285471334072336) (lf 100617059360903) (lf 100617059360903)) (node (lf 4765294601) (lf 1117004869988712502) (lf 4765294601) (lf 4765294601)) (node (lf 16175194347) (lf 1004410481391730744) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745222795) (lf 1008913528579162128) (lf 8560054953404329705510) (lf 11745222795)) (node (lf 102816619602099) (lf 819738699360550936) (lf 102816619602099) (lf 102816619602099)) (node (lf 16309248211) (lf 9150548944137946316878) (lf 16309248211) (lf 16309248211)) (node (lf 16712130775) (lf 1098999263142862940) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429905047) (lf 810743601377476654) (lf 8560172059089269456956) (lf 14429905047)) (node (lf 135802102669491) (lf 918836589034422300) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718605853) (lf 122605478772748) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513900345000124) (lf 6936804508817045258248) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 990895282853224596) (lf 117661435977814) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 68723839311931) (lf 138552156323880) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047258181) (lf 882810541331480612) (lf 7047258181) (lf 7047258181)) (node (lf 3391773) (lf 1098976173398310924) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4765048839) (lf 3260771) (lf 6936741473815424745508) (lf 4765048839)) (node (lf 57728185999369) (lf 1116971880478670864) (lf 57728185999369) (lf 57728185999369)) (node (lf 129207314784459) (lf 8265123232001670463546) (lf 129207314784459) (lf 129207314784459)) (node (lf 7852679251) (lf 1044957721713770556) (lf 7852679251) (lf 7852679251))) (node (node (lf 5570207763) (lf 112161126023192) (lf 1044926380263669798) (lf 5570207763)) (node (lf 33538661834773) (lf 1080947480969347096) (lf 33538661834773) (lf 33538661834773)) (node (lf 14832672917) (lf 9298239994716249522262) (lf 14832672917) (lf 14832672917)) (node (lf 136905775554793) (lf 1044909887320064008) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 88520954912905) (lf 819754099167117364) (lf 1044942872938086468) (lf 88520954912905)) (node (lf 35737953558569) (lf 1080976071224852508) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101304989) (lf 122608700391436) (lf 15101304989) (lf 15101304989)) (node (lf 2105583) (lf 7305793433487435923464) (lf 2105583) (lf 2105583))) (node (node (lf 1826971) (lf 1117005970372755534) (lf 1826971) (lf 1826971)) (node (lf 139100906021045) (lf 1135043453861691432) (lf 139100906021045) (lf 139100906021045)) (node (lf 7449944167) (lf 122606553235492) (lf 7449944167) (lf 7449944167)) (node (lf 3391789) (lf 108858899480588) (lf 3391789) (lf 3391789)))) (node (node (node (lf 84122371432583) (lf 3375481) (lf 7305739405685070168100) (lf 84122371432583)) (node (lf 4093992973) (lf 9150548910053085855760) (lf 4093992973) (lf 4093992973)) (node (lf 1695823) (lf 981902372551442496) (lf 1695823) (lf 1695823)) (node (lf 68727597867123) (lf 122608700719172) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10182836931263069331474) (lf 878301993364799516) (lf 9002839868166017318962) (lf 10182836931263069331474)) (node (lf 93091568025198314593337364) (lf 9298122867041077215256) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1843415) (lf 74773166129160) (lf 1843415) (lf 1843415)) (node (lf 2056315) (lf 6567779555349635563528) (lf 2056315) (lf 2056315))) (node (node (lf 10537361555) (lf 837769597188259894) (lf 10537361555) (lf 10537361555)) (node (lf 101717107974297) (lf 112161863352360) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827031) (lf 134153237331980) (lf 1827031) (lf 1827031)) (node (lf 8658067569) (lf 765693303332175884) (lf 8658067569) (lf 8658067569))) (node (node (lf 6509830161) (lf 1135030262339436640) (lf 6509830161) (lf 6509830161)) (node (lf 11806208975238779568160) (lf 112162266153012) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1908841) (lf 1004423674323501094) (lf 1908841) (lf 1908841)) (node (lf 3522875) (lf 6936723450620822208532) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204363) (lf 3162451) (lf 8560136008302017871892) (lf 1204363)) (node (lf 98967120789636) (lf 79169132494864) (lf 98967120789636) (lf 98967120789636)) (node (lf 1630279) (lf 9298167918430513791028) (lf 1630279) (lf 1630279)) (node (lf 16846250187) (lf 1004403883919212594) (lf 16846250187) (lf 16846250187))) (node (node (lf 1946296333) (lf 878287698908119056) (lf 891802893421166628) (lf 1946296333)) (node (lf 131403384938639) (lf 1008889885857480728) (lf 131403384938639) (lf 131403384938639)) (node (lf 794641) (lf 1008926176989413466) (lf 794641) (lf 794641)) (node (lf 16980549813) (lf 1099000918181838922) (lf 16980549813) (lf 16980549813))) (node (node (lf 1677910035) (lf 10939269160) (lf 882806689282687032) (lf 1677910035)) (node (lf 6936804533563976614036) (lf 6862999529118679597084) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510733373595) (lf 945830694914506760) (lf 121510733373595) (lf 121510733373595)) (node (lf 68726792364093) (lf 6789167505832317108232) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85837127663781805736280076) (lf 1116994973108994106) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 102816351084699) (lf 13690732584) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892547) (lf 81371108990996) (lf 1892547) (lf 1892547)) (node (lf 3326211) (lf 765703198936973324) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10000343173) (lf 3277149) (lf 1098959680724369428) (lf 10000343173)) (node (lf 1035923583015338118) (lf 6863008529720864587792) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 860229) (lf 8265123229802647207990) (lf 860229) (lf 860229)) (node (lf 16040943823) (lf 1004418177973239864) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892968591) (lf 878287699444989976) (lf 7305739406784581795878) (lf 13892968591)) (node (lf 133603213631667) (lf 8264961083723387158552) (lf 133603213631667) (lf 133603213631667)) (node (lf 1810643) (lf 9298140911126400680014) (lf 1810643) (lf 1810643)) (node (lf 16577781975) (lf 1099005867393450088) (lf 16577781975) (lf 16577781975))) (node (node (lf 31337759285257) (lf 95668450885678) (lf 9002902924058358759484) (lf 31337759285257)) (node (lf 135801968418983) (lf 9297996768450533867548) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101305051) (lf 105014500835340) (lf 15101305051) (lf 15101305051)) (node (lf 1056891) (lf 7748461248061741924360) (lf 1056891) (lf 1056891))) (node (node (lf 221207) (lf 131955086876784) (lf 221207) (lf 221207)) (node (lf 68723570860061) (lf 1117005965339246632) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693605) (lf 891802892548751396) (lf 7315693605) (lf 7315693605)) (node (lf 3440927) (lf 990893079265738764) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355786375) (lf 3260781) (lf 8560054952304818077732) (lf 13355786375)) (node (lf 3959808043) (lf 981896878617214992) (lf 3959808043) (lf 3959808043)) (node (lf 8634058124478226456770) (lf 113263388508224) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7718199347) (lf 891820484734795844) (lf 7718199347) (lf 7718199347))) (node (node (lf 12013707411) (lf 963859940656201752) (lf 8560118005998136262698) (lf 12013707411)) (node (lf 64324987412501) (lf 963882480644571160) (lf 64324987412501) (lf 64324987412501)) (node (lf 1761367) (lf 9298276025712291807322) (lf 1761367) (lf 1761367)) (node (lf 16712130745) (lf 6124985639985762959368) (lf 16712130745) (lf 16712130745))) (node (node (lf 12416393365) (lf 107214463828020) (lf 9003056051943247773766) (lf 12416393365)) (node (lf 66524279136297) (lf 8855364982673246896156) (lf 66524279136297) (lf 66524279136297)) (node (lf 16980353229) (lf 122609103093772) (lf 16980353229) (lf 16980353229)) (node (lf 2056431) (lf 8560181037701221892104) (lf 2056431) (lf 2056431))) (node (node (lf 1564815) (lf 1008923977362178134) (lf 1564815) (lf 1564815)) (node (lf 138551150198964) (lf 8264961095818015064110) (lf 138551150198964) (lf 138551150198964)) (node (lf 7449927719) (lf 860280998456541222) (lf 7449927719) (lf 7449927719)) (node (lf 3506479) (lf 127550597431308) (lf 3506479) (lf 3506479)))) (node (node (node (lf 79174032212100) (lf 3473785) (lf 9002839860469435924516) (lf 79174032212100)) (node (lf 7315365925) (lf 9150593946049359642640) (lf 7315365925) (lf 7315365925)) (node (lf 43435743043599) (lf 1117015860944044096) (lf 43435743043599) (lf 43435743043599)) (node (lf 13724936101522781798452) (lf 1004413780866187334) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 86321931657363) (lf 112163273539612) (lf 8560172053591711318066) (lf 86321931657363)) (node (lf 101716973740181) (lf 8855446045267516456984) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101255833) (lf 738665112055087112) (lf 15101255833) (lf 15101255833)) (node (lf 16980599027) (lf 7305649318299359805448) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550627475) (lf 927841589735833654) (lf 12550627475) (lf 12550627475)) (node (lf 101717040857240) (lf 112162266054696) (lf 101717040857240) (lf 101717040857240)) (node (lf 6510321697) (lf 860278798225293332) (lf 6510321697) (lf 6510321697)) (node (lf 8658034785) (lf 882786895388639244) (lf 8658034785) (lf 8658034785))) (node (node (lf 15100813469) (lf 1135043458626453624) (lf 15100813469) (lf 15100813469)) (node (lf 11806492703664705568800) (lf 1135006070465888308) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8121032745) (lf 122606687453222) (lf 8121032745) (lf 8121032745)) (node (lf 3440961) (lf 765693307761541140) (lf 3440961) (lf 3440961)))))))
set_option maxRecDepth 524288 in
private def p32930 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1076205841c8a4f15d42934467881e119a230c40f08c1117e207845e891315e424444878af2121a246c57909190d161f9834486930fcc1a4434b87e60d2a1d7c3f1075d0ea61f883a8874f0fc41d342418426090211ec2130479090e109824284db08541365187842a461a160c21705810b1610b82c4897b104425e423b842608ea217c40d085d13d62bb84f486870fcc1a1434787e60d1a164c21705910b0e10b82c2858f085c163426f842a09ba218c40d086110b6206842c88531034214442b881a10aa231c40f08c511962078464a4c718ec8c4452f8aea14ba295c5750a5514a62ba85288a5b15d4296517b881e45ea2c3c5730b0d496e2069262a46f0dec92d521d842a48722d6c5ad246d0c762e7831ca42f084490b41b7842e06da8dfc3f3237d469e10991a6a4e7171c35147b190fa1ec2938c5f3047d49be2ce86a28fc31f84442886b0cf91f4e43e87d2a4db1fb4417c84f105d1fae43e87ea844b08ec11e800d0b220892935c80d10e149a6149809504d5499e3d58870a4cb06148d6429f8ee20a7c0f1526380d217cc2185261842e1c1437f82c8817702ec05b8026a4bf00542cb8222a4bb167c00e91e4a4b70fcc35c812b068d49662b587870b01495e10885e9232e0034120525583d60ed40b6819ca4a7061405781e2a47707e491d5251840205a2927c705075149362f4860aa49718e431b85aea4930fcc095834290f721f443d5247a48e492454c835b152d49261b983611711491e1ba835f06e22ada921d24311860dcc490524386ea0dc446a4eed9ea23b5c0ca8eec9dd7490c775819903363b0a775ceeb032a3b52922c5e90c0d490e7728ecf032e3d3a920c29104d148262e89208a47f0ac48ff880697271d543ae873295872e4c561523d8f16476c2f885ae926b24d44d8836f11d548ee2b587870b0247841fe5239881e188c2d752378b3e007412043ab87e20eaa617c1c703a205a25c9cc2f06de0d645c94c2f974e0d746175235839e07740b44ac395862a8c1ab8ad880f7005400e807aa46717c49175231803201ea917c05d048117c62f885ed0ee10ac610782b0a45b07ec0b4522b8e0a0eaa8edc78b23b526a649288dd06de26a2914c03f02ba0202913c349025604cc0405225881a179c2165223842617a411e43ad87e20eb2910c3f10e0a0eb290fc17b03654876311809d04d9089e10885cf0616089a8c1c6450c8216ba5f7d183243a487c5f4837317dd487e1ac836117f948768c18ab315520d6c555521b994232b42998ca4a43300dc20ac5bd08292036421880ca42f17440248224a42b173c35147ab90861eaa909c6510c9e1dc2908c3750cf9483e2018197237a475c906c80f0f5b1fe43d6520b8ebe1d4c2e58652a413012411152078b36167438852058b261654388518b8be6462a245c573016a122a8fcc77b07f50c76108831d23f1480e8f387890ee1480620685790aee10c2377c6dd0dde1dc28ffc8850fc147f63148ca8a3f7084418a91f9808a08928fbc20123eb02d406651f3a3e609441259046a3e742f41239074a12b42542e185bf22b5425684985bb212947c607584bc865f0fb419751df87d2477a11fc21300d20a6411f51ef8666462a8f6c4a3092e296a8f5c7fb0fb322443ec51e9839a077c06647b791161eda8f3c7010dfe16ba8f2c213047d462e109918aa3c705bc28b51a58af202fc8d251e190022136427884ca3bf07e41ff51dd87e21c348edc6370ee147662ba83f10e1e1dc20dbc67101d60b120dac1b5038e06da8ebc2df01aa03ea8eac36f06ba309a8e9c5b9043947463828770a39f1e2c39951cd8e061cca8e5c82b11221eba8e4c7190cfd471e2018414a38b04ec07c485d90ea21728e1c5990b2609aa8e0c71b0cfd1e663cc886f0cfd46fe3618137068d20462cc859506060e4c163415790222214403414d82ae05340f151bd8b8200ec20a51bb81ae03ea8dcc4090cae035c25851b781f61ea63e486e190c21ea236bc6d70dc21dc28dac1230d5646ce0a491b18daa46be3d9884f110146b6381852aa357172c11040858422085477a4083810a003404151a98db61bb43b840dd881e03728d3c5e90672019412040dd8c46027423140db81ba036c0f151a58c8e122a39ec27920b91cee39d87530e79460610b830d2301468e2bc848aa3432214408519f863a46762e79192a33704b40f148258f3220923f1c7990fc5087e1088315043d466640988751045465e2e5822290b72044442885aa32b172c2e89156902f084410f479d8f3a205a111c21104451f3e44287cea327084411351918b9617447e74131826204d4013518f826604bc01341298252049c013518d8e0605f4295518b80d209028c4c57508a2122a1fec3e907f9461e04a829304dd46168c28367069e0d8c5c95185a30a30bc1a88ba6a30b0d541b58b88a307460c8c2836d06aa2ada8c2d183185e0d4c56c518386ce0d3c1b28ac2a303037c33382c4a2fb07240e881b2a2f705e40be8464a2f316d4366867a859b0b348bc917d211a0b3c87d42cda2f60b9416682e120e145fe3ad875302f60eaa8bec2d305d2419a8bcd17922f745ec16c82ef20c945ee83f82d521ed45e683990f305ba445a8bbc49d092632328bac36506ce23aa8b9d17322ea00ac0178f72a2eb45cc76e80351d8545ce016803300723b128b8c1f907f5) (ReplayFast.packedGroup 6 0x1284610878b0e721c1424f8bf3183a0ed42828083170e0e1c559807306de3cda98dd17114764c6c605531d8aaa307298dc5592633127c60e51719846302c51d9319262e30745948bfd03d64a2440087f9094230843c9858703964c748b8931aa63b14dc60c9263263712546095319a62e30742a98c0aa62f2ca45fe931583d64a24400884d0a724962989c18707554c46102928d8f1a4a32987c5cf0441470e40b8221001e470a26dc1b50e76136c23a52c383fe1e4c961530d83fe156c975530b87fa067c3dd8800a613157c23a42bd846e0af401353078b96182a976c16d25d94c160bb8179004d4bb61df92eca60704840a4530183c60cf415052ff82f6488297ec7550eba1ce297dc50501054be63828738a5ef1aec3b8466b8cd61dc297ac63505194bce0229192a3c70504298853323c606ca944c3cb25114bc60a085310a6a1ce43818c18a5df05b4976c6fb07214bae3c98586a33715dc8cd52e987fa1c94973c86f0ff94b9608480ff004d4b8e12f8390a5c3215c41684e8a50b1e3494252b782fa4ada96fc115035d4b763c6855925214b6e0e991aca5631f34407529b83b205a294bc3fb0f660522721d18f06913056387852e97b704ac1a3414187624ac460a8c1d0282302c72183d917fa07e495087fb0fde4a6c5f982a317b6097c94b8c1925b305d437e83909c87305460e8e432537127c51d4e439652302c60a8c1d253614d472152d78d121cca0a0cc23182a30749588c0b028228ec24c8c13253614cc60c9263017e0a9294dcc152536307296ac1750a2d050660583e71846305460e83df07e205ec0a085331c874a5c60c414183fa0ec460a8c1d17fa07e495087ff0f622e1c96a806b019215840d780ef021a2acc1c3836f0282390c08e81e2a5ab07f460a8c1d23ea124460952d382560d22968c5e9259f01748f252cd84d60eba0dcc1b907214a3e3c9928ea59718f432952c98bd24792963c16701054b160918148a5131dec1fe4c15a5621e4c5c383b1258a302c2ac92910b0e28ec0f2820317fa2acc1b7928900de1ffc3d88149024613dc60a52c5a5621e4c1f381ff2587155c2c352b382fa14b2958d2b325614af62f9842ea567302c95e855b03fe4acc3c687571842124c2508c13147602d424691f500be48a4960c1af02f60f7a95fc1d301994af6959878d07cd4ad695a8b2917fa4a9c40087f90926304c245844708a2306495dc16f0a6e4ae637c8516a5673084959849d18394ade228852ca56730849598c0b0ab2161c10292b5894228ea959cc0b07ce4ab4958cc1d093a3082957c45123494ab60ff855b0b0d4aae10292a98aa6161a44bc1870e1e14b2446c89711194a9e0f592a58f0a0ff2951c25f05194a162ae9284a5431e1c1fe529f8082464a94ec69b0e654a6e1d8927ea533134423a5297893a12446108c13252b02d493152938b8e182a434c80310d14a461028586a51f0814946c5550b0d4a2e02091f8a5130dbc1fb528783f604340d7528583fe161a3d9c7b310014a0e91d8c1ca503476c03f527fa4762ff293ec557035d49ee31a828ea4f3209440552778df21452929cc19088e213a921c5810e4a49064378846a47b20044269258a46703bc0d751718c76498c8b891a2a44f20343e0520f808a47e62e59192a3c705f460c51db80b2016c0f1479b8f361f028ebc1c510b1474e31d848ca39318ec32951719832111c37c884e9587010440b49358a72160244bc84d0b012256109923c853f0fd414f489387e6489a448c2132465223e2dd91c8911715d492948898e02476a443d24312692216109924090fb491c561487587d247e220ac4030829219e01d920e909f15b48f148438412474a41bc03b23ad0ffe1f483fe851b0fbc146433187da0cc211ac20b046908ce1058232851f0fbc147428b87de0a2a226c40708990876104821c856b083c15a42b3841e0aca402c3e922e10fee1f483fa87f30fa41fc43f787d20fda257c409095d12ae20484aa895b102425645178ada145a3dfc8050f7d200e40288028fef20143fb47d5900a1f520e2c84f03891eee42787ba8ff3213c41b47b3909e1eca005c7f900151f363fc87cc8f4b1fe43d2479b90861e6a420c84310811e8e42187a2904f210c413486590ce21923f3c87d0fcd20b643e882c90df222c4444833911620ca3f8c88b0fe11f5e44587d690ab224442a479f91221e7a418c891106120ae448882a8fdf22443f747e991221fa2430c86110dd20fe430883e907b21d441e481b90ea206a409c8751025206644388188f8722143e14797910a1e5a40fc885103d1d46449875090b3225c3a84857912a1d4242ac88f0ea1163e42b858e90a721542c747c390a6163a3e0c8590b1d07163e081c48f7f1f0c0e247bd8f7e07123cfc7bd0389002e3cf800a8f371e6c00547978f2e002a93ac47508c90e3e1f5838e87230fac1c845158ada1452273c56f09cd13962b784e489d315bc274444b880e112a227c407089d112620384488963102425845818ad61602934c21524d149962ba9264a4b307e492c524f87e2493a8d6c575235948be109922ea473085491c522b87e248aa8f7c5f323dd47c63c391dea37b19c48f851ab880646f28c6c211235515462a8918c843f011410f42a187ea0a82110c2110441123e2bc848e84cf0854133426b842a09aa134c21504d1)) (q (ReplayFast.packedGroup 6 0x1db43ad87e51a054e6623c844c9abb350c9ba8d5ca72f142c32b86c70cf94e560068222a7270fd4152539187e20fcc9c7c0df05914e368d78144a6ef4ddc5bd4e2387e20fcc73c93891c454dd61f883f526d3188c04e826e9bcb185c3e147e59bca1f92908c00d083938065738dfd986e0d641b08c689bf3035c32b84ae9bdb15c405681c48f53035416d87a89bd3132c2c34de587e60fd49114de180720b9c09f87a89bbf13ac6d3c05f085d35fe40691c69a070fd49ba47e58fca369a075c3f107e603ac33882c897c3010c20e47e5a71a37949b483f10eb61da41fa8de9063638043f28d031bf21bd43668c4b17c2097c6ef8d3f84d2099c2c9800f0445340e3f28d3f26d237a418c8d7f00660c6c70083031bc24e346f282cb03b6073490491971bda01042e08d0302d2484409f8a988fcb34fc9b48de9063235fc019831b1c020c0c6f0938d1bca0b2c3f29369063638042e0938e9bd334fc6f482831bf94e369b4830f062e0bf418a8de91c0237846bf8d3f271a4e3e9048deca71b065420188370dc2202c90c8dfc8fcb196406a938d05621f948ff87ab10d603e41b9867ca71b0d6c1ac938aa423196406a938d05621f948ff87ab10d6484407c538d86ba0d7c9c5c0f924ce19f29c4c66705854676022919c90871bac1c147a981f21ea4421538780724e1607c87a904394e0e27593818bce10ba9becab1155e14cc55a536fa6de08729b9c8610cf94dbe33e936d90c21f229b4d3691b4f369c6fe82811a7d4da698793811bc2485c6f6937d26da0fcc700936f1afe4dcc01d936917d2196415887e523fe1eac43580f90cfa04ec1b9837f1bc94e061f883f326ff0b0c160859526e300448c95369a6d20b7c6f0536f9c020fc41f98c23008a4dc46f0919305a6172c6f2936f07014df69bf8e010b8617049be537fa7024dfc6d353818b6208829bfc5c509a237b29becda7242e37b29bdc6590cf94dd632982a6a6e70fc41f980cf01aa0b046f0536d87e64dec1bf834d26ea369c9b9936d0de6059c2808df91a06095421e8b810d6204949a6926da4da13a29bdd36d1bca4ddc2839372a6ef4ddc1ab835d15554dde54a835916f94dd69b9936d03b607349bb831d0b9e35fc8c980411a061bac9ba8de4a6ef4dcc1f9937726f3141c1bf5377a6da4dc46bf937303b61d6c0e687691bca1bd42e591930082340c9bac169027e2a541ab8aaaa6e74db41f98141070237941ad835f16f94dc670083f3008a464c2e58df926de05041c086cd1bc94dbe3ad83f30ed24dbc37a536da6d237841f883f326da369c16782db05ba0b546f28d7f1c0237a41bf8381021a1a441f0536da6d237841f9936d1c020b7c1698d7f1bca4dbe0af837ea6db4da46f083f3063a35fc1688de50dd60e029b5c04123394da61f883f305860b0461185950cce00446bf91931c020bcc6d3536787e60fd402e823aa6cb0f1443a536387d61bec42a53618fd21fea335c66f0cd54d7e3c99290a6bb1a2434d9182a6b71aac3675359812e11ba9abc1fd03654d560c3870f0a5530863bc8c20a6a702bc058802682ef05e40bb935180f201dc013416d82da1bec1c7534f8d820d2a9a6c6b1024a0cc29a5c1230d56139a9a4c4c309e9331e24e8cc696bf12742488b5ea68f0d8409086ad06614d168fe8ca4a65321dc0b683bf0df64ca29a1c5f917ad4d0609b84f4a67f14cc54940e983e60522072c0e901ca078a99ec17b07aa06b299dc1f1078a1dec1b283faa6730fc40bd81e2a66f15142c3533582f60eb2999c561083211d2998c07126054b7e584853315f5478e2b092df23c6009a663c491198d4a0e135863f25054cbe32380bf09194b66935867aa5430ecc12f92d88dfb07e412f83b30dfa05d49508391265b1fc43fe51eb99561274653428da3d60a3297fc3d925fd4cae0fc92a0a6531fbc1c852d58dfa4b52993ca7114fe12546614a71893e1244538532582f648aa991c34f1491183e0e992690759183630685910c1d4c862c9800f263b119c23947ed824a1ac40e287ed065d4c660818111004d4c5e41284b0a48349040c082c0a57301c40a45241836e490416152b58c4209b2931c6f90e494906337852aa3c705dc08281ae9847037c1604c218b0249043914c1d89661d742954c198822103c2944c1382f606c2605c56103a24a1a5fec451170d2fce0c081e2970f1d4c3ab8ab38a5a28ee0e991a289b7074c296414182822acc5c384db256a28ec0fe8bfd0766487c5f944db95662e1c0a08c131846136c6054c1398164c5c98c8c13016a308431d91a3088e2acc5c39253183a05045fe81f9254220043fc81fd24c606cc8f18c1902d64ae298ccab3170e3084929849118394c5e95a8a3aa5e314cc92c52b598422acc5c3931924a707fc9754c219842128451d8493182602d455981fd170e127460e85870eae12340a091f5036a48a602f9228970f302c2b08ab2965300fc8ed80269567302c5948bfd24a630745c38ab3040a161c3c68c2307961e4c61087572569494e6058bfd16520f1c98b8c23170e2ca45fe81eb02824a8440087f9093a30843c5873908e24bc437b870324a549fe29c923a970f2e1c98e853117fa2ca41e3927ea63f1ec498dc7ff07fd2e1e5c38c0aa507188c8d151718bde10ba5c3cb2917fa308c1e585310aa64a0a559d171263628ec5fe8b290282) (ReplayFast.packedGroup 6 0x35ba167d2331b3a087c16753eb9d624a649f2937d2466367475f82cf1cae0bbc10f8dd0a7cb48cc6ce8eb10ae615d494c8117151948ce0e78eb10ae615d494c8a8d03ae48ca9bec5730aea4df294cc7610eb21ccc9f28d9d1d62073c0eb8d6f035e065c94c8a8aa7d315dc2ba93bea7cf15dc2ba8579085210ac2cd801708cd4f9626a93e38ec21d6439952df87260f72933c31d0e65467607c8ad3a4ce19fa55ac73906261cca557c3db15a50b3e16787610eb21ccc3ac8767059e1bd475f8eb10ae615d48ce93e325be2ad42998679155d2ad67228ab506d62a929f1cb03156219e4580519d9d6215cc2ba8a8d157b073c0eb8a85822e06ba167ceb10ae615d41678a85157a1a7c546ca8d233a2be429c8afca33b14d429b8b02957b0b3c5428e451d62073c0eb8abd15a7045c0d84abd83ba1d9c2ba83db060e0d1c8ce8abd15a60d6c34c8afaa33b15cc2ba919d15aa2afc1ad8699160146762998adb158a0d6c34c92de950b3ac42b981cf03ae15d45588aaf0a6a2a1426a81ae859f3914165919d1ba20b8417382cf1cae3674716866701be35bc16393e187264f7e1398e16a33b3ac49f093e327be0b2c8ce53e3859615cc2ba8a8d27c637442e78d6f032e4bcc6ce53e3a7ca39129f0ce451d624f849f18dd127cb0b9c26a8d9ca7c739141658d6f233a36740cb869115220dac54153e18ec21d6439c83d9059639140ee87670d221a245f793df068e041416353df839e075c0d753dd9c2e4f6e13d8ebaa5eb02b497a53d98aee15d464a853319394f5e3b0875927ab1a7c39953d3a77e13729e8c041044d4f3e01e803b1ba2087c6ce53cd8aee15d4299853916c54f1e90680f4a78b4f149e351df8f0e477c9e5c0ad0c6a0a329e4c0d70cae1e6a9e3c5770af24f1c65ac49d092232d29e3c5730aee15e466accb3092633529e2c76b0eb2194a973d2e70e45038607084bca7870b6c6a453c18aee15d406780d701aa35946a4867109794efe20891bca76f0c3c11053b385e608729d5cd5b24b6350299fc05f08551c9e3bc8726a5d31aac091878106e60ffc3ff87b1105a21ec0a492bf89d210f436a52bd8e1e061c1d651d187960efc56351998ef61be4974465d8cba1bec1594f0180d24af277bc3d724552a36546933f151d35fe3c591d088ef071c95f40478f224a42014c0430092011c008800f094e10649d9865708ee35fc76e80d71dee0b2c77082f11df6132c782819723320b1c33780291e02118c232850d0a5612c40e3917b104620f48fa8a15093e14f2014c0490086011c76e84cb0cae00a422393aaa3333c14253839326aa3bd42328f010a1e186425891991a053bde0248043008e3b7401493b70f5646ec0cb8ef6a76f01240218f090cae21c44478ef69aff00a49d993b70832010c00782811afd4ef61c4826ca773015c11953b78086011c9db53a38de6182a23bc0430092011c23b80d7274511de0218049008e11dc9d1d3b71db911de9d993a30b36184432b8043009200349de8f01011a4ee4411881308ee11329dec28100524ecc20c8043001e35fe6bf84cb1ed54eee14891e49a07023468153b980860124258850f1ded4ede1408eeea7474e8c021862305023ca61398f28a7470124021862327453bde2658f049dc33b8416e82df1db93b8677082f31ded4e8e9d18f08a767010c9d98f70a76b1bbc30553b3808601241408f0aa7630b1c9d7c5a304d94eb61c9921ca757035c7808f05011a065c28784b11052208c3d28813107a028422593a9893214f29d1c27b1de911de23b8479085a3bfa9d0c75f0a4d4dfe3b28652a47f0bc40ca91ba9ec71c0c2934d7f85e6195c06b819723761e9c40f84b10a1a143c1398f631e5235de311846482ab05940aa81e290e70bc4439819510e21eac8dd4d61866609026aec7ad01f1352e3ae87551a8f1a7439a4d338d864d02182cd39060a4dfc6a743059aa634e41828d7f1a96351c6998d5d1aed352e2e2803d0fca351c6998d4b01aa0b6c1968245043a1f148ff82b10cbe130c6b04d7f9a72354c1828d471a6635749d18d769abb0b6c06a85c5007a100c3f283f107ea19646b88d7f043a09d46a18d5d04ce185404391c7274248fa9d3c3fb274b491c3694d7f9afe1f2a9d1c31307e20fcc1ef869107014e86105822d045e1e6a9cfd2890f3e1fea985c1eb26154e6e06c865f09614e466f68858a6ff09fc6b852479006220a8e0c4331b7939e60f883fe9c471e04369888310060ffa047c78107fd0156105808f00aa002a6b5c50f0961308e0ae8082860b0c146118d389acf1e5c3d34c2387e20fcc9bf8d6b060635c46118d6701d6354c69982cb1ac2353c4398871101a46aa6b5cd7707e20fcc333830b0585308e1f883f30612308a6b3cd670b82354a6b3c3051ace35dc2de83f107e6199c161830b1ba5359e1578db71c460c2c73c4305860a17142df8e72860b0c146998d671aa64e6c3f2803d048a0b9c10e87cb0f9221843d580eb07e635ac6b080d701f204ec8e08d770cae491c33e51c182760fcc373887c9acf352c1f883f307ea35c413f82751a9e350c17d8267003e0b02439c65723810c166a983f307e2308c17f82cb0fca00f418288730f9a08741228d4a860b0fcc1f88c23060a0b2c9c88655230235dc6a7867f0e3a133c6b3539d8d9a19f29cdc43f1aa5340e287844e8fcb))) (q (q (ReplayFast.packedGroup 6 0x2ae27180c500120154055865d0886347232ec0c50156138c004805526fa10d473f40ab818a1854760858d018a138c004803700aa16dc8e38807103e143c25880cf23420234225880b107e218440787a50cba00fc0ae80ab0cfa0b2c08d818b27520282055c15d0ae615dc055465d818a138c00480550c2a110c6964009898a01547328e7d1cd216d432b879f0cba143c2038d03102a1e7441287c1001212c23cfc5770af217742ed87259bde496c730465d8c2a39da0adc03f02b6145e02e80808a2315dc2bc8e0324b63a4a070c5770aea0382271c05509a610fc7364423808a205a167c5770af217742ed8df724b63a1a062c4d51b3236446d085770aea03146ca8665097a00441418d89050235f4054c5cf0151031630a84071a064684403921909a23632054c31b2325015602a8d6f0152367418e82ce8153108c9e38e711ade00dc02a84e31d62130c75280d7018a471c40391a1103e12c48ce858d1c2e340c05440c5a78e031473844e3899a0152263c0112461108e6b78055098613347528eb10a1e213c74c418f8d9e21ec42b40c58b7a3aea054c1911d31024e32b8ad32375015602a93171ce1015602a8093279e3912049c09302761d642b985770ece0d34048c6f50a15015675f85c10826024c8e3880b10c202a402a84a70cae063c07780d70cba19ec33e82eb01e20bc426e80910e2e3aea048d1c7100e207c257880f0a621be420180c50ac2138c5818e991ade024c09187a519ea15cc2b48579012202344848b5d0f2e108c2638e8a89c714445818e98818b14c437c809302461e9467a85691ade03140f985810122211c288886f1d32138c39240c58ae615e464684211d164f9c263808d1d3102460f98581109221143d888310f3e052428b8091018a02820c7c18f0cbb1b1c049851582760c362b985770a15063e6ce8ebf00aa195c2e091c71016218433d92331a5101560548ebf0b82471c4058861100e47fc407809319ea15dc2b485751d4a10448de8e2d00aa13146ce40558cb21eb42e0840305be20dc06a867f0cfa079c0b7865d05660ac429b8515077e048441a88390fd61fdc3df934700aa4bba054cebf0b82471c4058861101e1eb440391ff0806024c67a85770aea0c347528411237a38b41078659097e3ac42628d9d05be20dc06a867d03ce063c15880a90a7219fa054c5730aee15a42ba8579199a32ec092934b015220b43de430d9d7e17048e38807103e195c25880d71b3a0c34694c4cf1d610c360498ebf0b82471c40588610cae0c3475d44a986ea46d2186c5c1027615cc2bb87190cf602ae363850a81272c0c74c8ebb0c2a4f1c73880ab1d6212a4752850f0002024c75f86570962001c001844f02ae1052049c4a91d4a02ac7588b031d32143c9e38e711d7600049cd8e2d1a5236741868e5701263742000c61510462094409880b089e000420a4e579a520c746ce40939a5236749e38e7101563ac42548ea516063a642878ebb0c2a00f420a88072342207c227939b012638b470b866701be0b1c1c9827f1cad34a69e38e7101563ac42548ea516063a6475d86150076105440391a11a0635ba254c0ab1d623aec9e38e710aee15d420891bd1c5a13146ce803b01aa105440787ad01ea065c6b740ab96063a64055808d1add11362c9826c8157113440391a11d762c0c74c8615089e133c6ce84a901563a92263c5770af2496c2158dfb009a082c00544a9a78e39c401d844d101e1eb42bb8575082246f42638e2d25323afa23fc05f2401113675d93c71ce2105401d847e81573aec9e38e7101564f1425493dd1a5211344038415007605746ce444d9d764f1c73885bd16063a6430a84070aee15e48d0844d08f23a2c92d805f1bf6480410585d50f854f769e384411ce14f6e0288796a78f134498bcebf09823a9432b8b031d32132c26993c71d62367440a850f01ae4c5a9e3c4c11d4a134475f8b031d323aec3b087590ae615d42658eb10e66143c38c93c7092233729e3c6150a1e11229bec5770af24cfa96cc79910152c8e6038b230a6a301294cc0d505be03e28ced3db1add35762bb85750af2118422f801f0b4612f2271c19109c52c266ae880e960735bc427c19127b9138e13d8e1688ff133c6ce42cf9ba20a0475d41918aea15e4079c09d0c46119a055c573059e14c405584cf099612fc2668b031b3a39c47528ebf01ae00ec32b91ab100e203c40f87ad096203e437c82eb01e6213c41c88311d7635bc40188450e2e06449b2858115a911f627184e108fe11f48eb40f3859e132c079844708dd2c0e26784cb097e13346ce8e711d4a3afc01d91ab01ae4f1a055c0ab01e71dac3ac85730ca603cc5718afd892e2b92079c57915b902ae16784cd01e502a605480ab0f2d03ce2b982cf0abe2c0c2b08a9303da15d457e92991b3a3aec9e28ebf0b762c2436384cb097e46747388ea501e6105425492d8961315cc58182cf0a624f1458486ab0efe16048ce884905d621ec36a5299899e0b3a8cec4cb097e39c4752803b0b82035c32b919c859f15cc0e781d70aea3ac494c8a8d035e13547588ebf059e48ce38c8eba859f48cc6ce8eb10ae615d494c8a8d1ade4f949be8ebf0af22bf408282cf1ba20b7471693e91d4a143c74c93e1058e168c233809d27bd4f86758929927ca4df475f82cf1ba20b7471693eb27c2) (ReplayFast.packedGroup 6 0x110c73084d10a2220d433f84b10a6e132c7434d2981ae03546948e8b0ce21b2a727cdf1081a0b3c6828255005e16e410e87c910c215cc2bb8de1270a379c09d850b0d8e1bac28888350cf939161678d0505960bcc17382db0a22379c36586eb1c8a110c2688dee9c8b0ccc1c0447f8aee15e473f42cf9c8a4df4167847f1c9e395c6e082811d1d39c62b081ae9caf0c6c9b5447fa6fa11fc2c88e4504fa33b46e04d298aee15d406780d7097a3a2a167c47f0b3e144441a937d059d20d62bb85750cae196474591bd0d950b3e2fb879f1a52370428885b500720bcc1678de70d9a094c9b742cf9be201742888d291b820b3c8ff82f3233e20d411d42cf8b6a1f1443582cf1c1b00e46ccc2f3043a17fc33e4d2988fe1644676c041044511fe2fb847f1be2017467686cb27d239c47458de71a52370470b804127a2144417586cd1b3248247304d998cae035c2db803b0cfa21c404087ab238934a667686cb1ce2379c23f8df10bee34a472b82e91b3202aa694ce4508fe38347308ced0d9639c46f382530b724fa47458035043a1f2443084d11a521442706cced0d9639c46f382530b724fa4745840908fe00f410e87cb101a391490c8e8e99db11fc6f8805d03ba1d9c1578ced068e0902678d1ff041e1f0c1598611277933b623f8df1259e33b46788dc09ac32f342488bbc99db37c441ace45052209cc70642cf8bee1e7a062c5f70baa17742ed80c5059e341423f8d611c2e02ac41a8ced0d960b746cc4ced8bee17542ee85db059e341423f8d61015639c46f38ced1b3139c623f8ea49ac317742ed82cf1a0a031416585d51be2395c41a929f26d6165428882eb05be379c6b086ca9caf0b6c17386cb1d3a379a6b0cdf106660b1400c8d608f3f002472246cb8aee15e472b42cf859e110c3cf42cf8bb617741678de70d9633b606285f705d20bac75f42cf8bee17642ea8e710bb6177416786cb89a21442167c0c50bb60bc41799231106903162ed85dd0baa17dc062843f0f3e39c46f8858b1a0a0b3c2ecc4d30155162e0b385898086145a167c5db0bba3ac4288843f0f3e33b42ec85d70b12162c2b4802d059e20d48d087c50f961f2440f87ab10c21b2c2608e8a8d97035c25780f9096219f433f81230d961be497042cf8bb6177421f879f09823a2c2ee85db018a10fc3cf85d51ce248c475885110b12480426582cea463393c1879216a403066438e8092a343095410e519f86560ccc71380d5056133c66f881670082145a676c5770af233c492d8ceca33b4db410e4ebf9c2e20d2752cdf11d3b01746b04e99807203e273fce4f24b637aa72bce2724b6378a062c5dd0bb6379c73f93e9018a341472b802d1d16035c74c4e8b8aee15e46fa925b1d05395e72b85f71c35395e2ee85db1bce1d643b385f70a221bd436681411d1602ac0898e569d171d643b385f70dea03142b9857701de48d428540c58eb215cc2bb87670bee3a940488e7f1d3a0314268879f27d2176c9be8e831d16035c2ee85db099a0b3c75f80fb032e391275fc5891d771b8440591c69d4b39fc9f485db26fa3a0c74e80c51d16035c2ee8de7027603e43d588711d4a1444758c4d1087e1e7a752c5890b164e72745ce8b007220d274ec15d1cad3a2e2fb8e17007648243cf4e7f8bba176c2ea81dd0ece0d1c73f80c51d1637c474e802d245e346a74ec5dd0bb63a2c6f881dd0ece0d1c2ea922f1cfe03142ed85dd1bce3a2c71380d51a0a3a6609f85db0bba16242c5844301f21e7c3d584d110e24e742884e8b8baa39c273fc5dd0bb6395c0ae84451a0939c62bb8579085134162bb85791a36496c6824e5789aa17dc3ac85730aee1d9c0484de78aee15e471c925b1bcd39162bb8579275538b612482551a0920d62bb85791069386e26a80aa8367133c0d94e1783660024709c4cf1a6d37966a281911abd20e610685b31bc906ce3b087590156499c0558009036635a46ba8719063a35ea0d9c0ab001235a402288390eb21d9c022919f043e1bd402a8573039e075c2ba8d7b1a9a06cc3668ce519be14d45ba4e0b86ca37ce0a28dd18f660fea6b7ce9d0a1e3aa2581c30f102d242602282228013242400481911b0609ec5814909960624240048d6f0322367613d8dac9adf002458184cf09a601542d981911ade09ec7098e0b080613147089219101621846ce86570cf536760c8831d1c3919ee38c867a9b3313542884d6f89a601540c88d6f1b0309ec7054d6f8d8e15cc2bb843508864f9c285815d1a352c0e02a8b03001134a632b939c9a07195c33e4cf5899e11d2581cda127ce3a3c21a84d31ced271621f8e4c921300240c88857850209cc70d4157a6fa3702004c009099e055a427c04510730c6440b48358bba176c3fbcda924b637023cec1f90f0e48f41ff4157801201540ab84cb086a363232ec1670a15055e0ab800889c711bc2b3415780aa363c9be8cfd0996110c6c64009801202aa062c5770af217742ed8d8124b6363a055c0550872363c9be844519f9002626984e3018a01543b08759098a002420185b7006e02ac0ab8e951d3e195c8e388070cba1f0c39984731d3a1c644e2465d8aee15e42ee85db1be6496c73f4157806e01542db808d02ae110c32e4157806e340c0ab91c68cbb01542db84c51a424df48e38e83100e46849cc40ab898a02ac74a86151d51)) (q (ReplayFast.packedGroup 6 0x7b45095487812a09aaa42c49119254dae090936aa907124456e548187920dcc43a547f8ac211d2a16c49117554f1643d886f0cf251fa9c6d38d0a15454626084f4a207440c8ac843922a14e362598d32a15f4e34369506d856e46fa804c137069522362bd93c48e4f079c3ba8539111a1c9a092c12509cd401e804900720da42ba770cee1285951fe39087450da551f602f8488a0db0b7c179906ca8f710cc8485479838e14aaa3bc1fd246551d629c83cb23c151ce2b18736a8d7048ca355471856e3bdaa37c2b71dee07441a5546d82420cbaa35c42128d31aac274546790de21e2803d0091fe13fbe8038feea8cb0f6c39b508f888610f48475463807a471a637c49318dd518635683610da9517e35085d2a8bb1a8420b85d29ba307c407883c31ba2051aa2dc0e703c544b621991568e3f1c7c38d912ca8b312cc28551af829246bc3695457826e0d22a2ac03d0439514e87890e9086a43b2a28cfdf1fa210d47eb544f9eda455c21b915ca77317849dc542381ce508aa26c1eb079621d2419c8330ff9512e2b09286a82f1bcca0b54498de61832770c2191dc23bc416d8f349a8f0e4c192414b8ebe1d5c6a34147829606ec0a3419d837e0672a23c7eb065d5116363860ca8871584239544187260f8aa1fc50b097e13d2a1eca4106aa28caa1dc781252d50e62988474a86f0dd456b543580ca09025c8caa1174a0d645c8529783e24a5a834c2df1fcd3fbe8508fef05be41a2a19c30f158550c60c383aea85f01a48f24c7198e2124463e53318dd60e1a8d8c6ad23624cc2a16cee11e154d863c081f126c150ae0f8942987f6509e92386d4a80b1d7c3ab940487cb061c0be83e4a84b019c277842ea8470e5416354218ebe1d5c2ac8732a83f1dd433c86d2a83b09aca0dc00f002e0202a0cc6ad0242475aa0bc6eb0ba5505602e805b0695503e83a940f1df1504e856909f086a424aa08c20703c51b263648854a6c34d1c9b083faa81f10dc83b540d873209b2a05c6b12813108427440df81be0b1206dc0db0235501e21e8443229d478692c91e1100950162aa8732a807039425e540182260ca29ffc6ad0da94ff602f92249acf359c07d53fb81c60b129fcc1fd03594fde02f842ca7eb487423753f38cb2035415953f197520f4c58653ef81aa39fa9f6c09904d51fb62b787ec857b085c15e539d8b6a4e7233dc5bb0cf54d9e01d91c690e716ec43947a980721ea2998c1ef266122469b3889091c307b447051a18b7246822d6c0390b5935fe1f88d7ea47f00cc91f53eb806e471a6f6c3ef1bd94a762af929c844b08441124a018d862802953c3c7254d05b61df816ca66f07fc99b528983d64a2295bc54f256d48662019218900b1e1c40253e78082465a0d9c0ef03654f9605a91d28aa315d42a84dfb88fe37ea9f0c965092225ba9efc439087e423a9eec217042a4f461ef83e7279f05ec1d753c78026005492553c5975612645d853bd8b8e1b9c92653bb8bc617943b853ab8bd24eea9d4c5c917c14e662a59398865f1ab4197539b8a8a494a9ccc4b3270b05f42954a6b94d6127c24a8cba94d729ec2488a6aa6db0b9c1758f0aa6d701d41ae80e8a6971d943af867324954d062cf85970c0929f6033842a94df07440e481ae94db29bc536849509423302536ca6f14da124c53e53178c36119a537c49f093a124453752ef8bd610b2970c06303c54a7e94f8a61092a323294fc49f0922296a94cd299093e1274531529994c21284652526d892a31ba933c49518713d7e0fe80b103c53d5e92d8f571ebe10e47ac4f579eae496e220925a9eaf3d7c7ab515f86f208f2881c433087e457a819c5dd0465401e80382dd05b640ca803d00705e6440a804d26722120bcc804526785ba0b6c81e525b888a10ec8a64f5f887e10cc7af523d8cd60b1a919c579016a078a918c1f102894806109840d0be6479a500c4c32681238629a858091bf237c47085ae907b07ac0fa81f11401208e41e8822a38b2f9c0528a7ea37b18fc2d751b78a8211445fe852d8b0e071c0e5852d0ebe468a8cfc09b0a3e119275fc7570ebe1cca5f9c20111164d442ba8bf29d6307f48fa4ea583da067274ec03905e6024a745ce9f0322387273fc6590561395e17982df1b5d393e2bb8b509c8b14cc5744d6b81ae35aa6fbc81f095d379e06b80d51c5537862bb85750cca12f26a2c6670d4534a601c91b7043934160c882751a8920d669e81971b9d1e7e2e7831b04411c9641588768d97173c18b82208b5b0b9c10e451186260e1a23fc43902790b3e2e78cec827b04f42da85110b6e13442d6413d859e34142fb813d0e4a385c01685770af21e7c2e880491bc2144426584c11d161b2c09f8de71a52496c6fb883508fe0c3c8c94d299d0e48c441ac2f124011b2e3cf813d0e4a485c3cf84c11d16102c6f08511106a17dc09e87251c2e34a41678d05005a0b2c07c87a70f5647fc40f8871095e19f43668de705fa1b2c15881251cad3786268879e8fef031c050479f8b5a0b3c2218d048e4b15dc2bc87f6827b17dc09e879e8b5b15dc2bc8724827b34a41678d05005e09542dc85770af2391410e87c50f961f248ff881f0f5621846f0938501f6393c6f3813d24b616b43658e571d16110c2608e609caf197c15884af269a1ac493645ad8af215dc92d82cf1a0a4fa41998e8b0b5a) (q (ReplayFast.packedGroup 6 0x3340f282050402556aabbc2510496413aabad57520f9556e3b2945b06921d7c3ab862d2ade1a4ca8487350bee0ec4aad55759f8609cc870552b850254aaa4ac75f0eae0c3ca4a54478ebe1d5ca23505784f60a0c82b552984f6555aa23c61d297a0f5ca9494469d9354d48614ea59d4a3b22a95c2472a553a9613d82811de9311ea9a8765188e3a92861d0c321ae42b41238f6ca187430c78482491e35430e12a90c2988f516c17d82a7069602ccab6838496732ce46235573878e2c62434c8692a1555c610282a701660332ab7d45b054e0d24059887d2adb0804066556b98fe0d7c615556997462e3c1ad8bceaacf01d40a44d619ac2124c24e8bbaaacb3b4c21a8ed6a5d307c4974556389f210a2ab0c27d04e23e7aaafcf171e0a09247b4555d9f32091c7d150c784a2091c863505184964142aadcb912a062e8424b8ba28f37015c3cd55599d8e092476b55579f32093c7c45555a14e093c82555538116065c050555195362ed41b98b9ea187413c12790ac9e33014402990489e1f0ca419983269de7430c7878f071de6093477c4f0f9e1e094c1228f189e1f3c3c7a150c3a186095c12582512099430e8619043049e41ea861c255048e430aaa7c5ed23c955362f6829923c93c3e1248f0ea1c70e14871554ba18a09d485955498cb219fa793c34910f93c3679382491e19551e32b867eaa8b55147a88efb04923c42aa2d5452112093c8225545848e0954864553d98de48eca9e954389262eea752c75f1d4955064dd953f893a26faa9ecbcd24762e92a5dc68b05f652eaa9dc68b05f61bcca5dc30f2976174c8c15539870a0bec804553789262eaaa9ac299054d54ce2ff85fd195554c6a98824f04aa4102a98d05f048e42daa97d52f1ea210fc7a4552f888a54b622091369d933b2413a8ec4aa5709d47cf50f184e643c2794ced91e523c2214dc29b29a14c8e10b9322aa530c0439a55278b7a4252623cc47168d549678f82751df1548e3af8757295b1a7ca56468b8ebe1d5c39a814b0d15548634e85d2a1c7331c1924a8f951e438aa66c75f0eae533255ac75f0eae2ad2a8fcc67093a3192a8ecb5709262d3a623c3bb188d54663af80cd08ee02bca689518aa37044c617551987ae0eb28a8d1510a155376897828120f545d621f84392231438e8ba94dc9f8f3f1c14090889f933f2487182732115545e1dd8c4496770f1c1d98b3a9d4b1d5ca5c4c7182de14d47524c6f98e2127463754bb8ebe1d94a5d55158f0a0ffaa89c35b06e62ae2a39c3db0ebe1d5ca39414383e2050aa88cc4106b22bfaa87c4371fa9543608b83288c9b21943264b39878e0ecc59c550b8f0a1932a84c7570eca541e34986f4aa0b114424455038f0a193443492a4a88f493ca23922aa8b707240ec80cc99c317e43264a8fa2ea07c40f58a8e98b7316c1db83cb1671316e62d83b516e112d625a850a998f516c164468b8d16460a62eccc719c2124c6614b3d98ba0edc1e58b3c98bb2dd41da8c5caa03152439954ff82fa4a1a51bc491146d53f62ac8474a9f7491ca0f54f994b20f4451954f780ae08d2a7ac117036953ce08b94a2926b1dd449a51d78ade1aac8eb543d83e2079c5094b458a662d12991d45b004d150e2a18732946328c4a1e8a5694634c8c1b3835b14614c8e9918140a9e3042c1944a3d8d5a0d6ca144a11947a0f141e58a10947b28641e18a3c94e71244539526da4da295296bc75f0eae4b5aa77c9bd092226d2a41d48315c553b624e849315d9516e3b6876b01c6516aa75c78107f553a65a38c47077e3202a73c5eb086141be7f982df20dd539639a84cd0e71538e33382c4a9c302d42444c7d8efe1e0463e500b85ba402aa14c781285150ae3c0942aa9bf32b429c8b56a2eb07e40f681f3151143de00f82c6a1e717ac2144c7b85ae43da4d8d117201e0b7c879495f969a14d463d48d591aa45d40a08373119123564af89b106da2352a6ecad503ce2d1a6f9c1231be5536e6338c65092e317aa6cc69b1d7d535e30d8462a42b199c90a488d911a2882a6ac00d001e0302511ca270922288aa69c0630859534630e826aa99f02640f1548f8252523c01354cd8e660c6c39c54cb86060eba77bc2b71dee07441a354658d3e5192a64cc650922317a9a5c4cd097e4d2aa63c55726bd53162ae935e8f770dcc3dd54c3802e10b2a60c533180952fe208935513dd52f630e8268a9771a2c33954b98d3e1cd2a5bc53109b93fbe2f186089dc33b8421d8feea91f04040b452bf86ee523a0cec0f1078606723ddc1230d5607c43c083cb10ea4a5c3ff882d10f64afa0cec1e707f61ffc40087b10f760672a5ac365028151ce34f9472912b1db43af876b0eca492c44a8215042e52a2a59c347068a04cc8f254b1875252be9f683aaa88f060c13547bda88e1ef2a56c55f0e6552a6a54834aa9570dcc99d8679274952a60e883aea94f12dc2288526a15f03c485754a582f60f5415b83aaa94715840da54058d3e5012a50c213042e0d12a4fc75f0eae1cd20cec19d028952763af875707b61cd2989c2b72625526e2f18604a37b190c8de54998ab64a42a4bc3651be5522ea45946a9be707c46f95495862e1cd2a49c5f927fd37ce07883c31be519c610b84110ce216baa48c2bb068d4ffe1ad93fea91f0aec5ed548da13a10dc848548b8d5620ac43b86d4a913) (ReplayFast.packedGroup 6 0x1c0c264873281ff042407f83f50176078c0bc92e4aafb17e45c2555588ce11c2aa8c2130541018e031842aaa7707d41fe5535825605a2a91c40f081611aaa90c5f90da9546692383f8aa1304340d854e980fe016402f848ca99b09b415054bb8852527621780632345525602f807ea84f509c1ff5491878a1dec973933aa8e7187c22f546d8d221bd2a2bc691287b158c39d542f8ebe1d4c329525581de4952a02c6030c02479a9e5c12b070d4c961c38346a6034f2c99540fd88fe015207bc0fd000603da95fc5e70c112c2e1db8b0a957f0dbc1ab8abe972f2c345d483bf172d316e62d94e88f071e0c3bc8c84a44f2d1c640853718f148565e88537162d468611f9126a2eb04a45f95127a2ea447421991209d3b170c74e4873806621ca892c1ef2879448e185921498fb1df463e50e38d7a5242663c36128d92ad601791a08d3b1af495f468b8d86515a2f6c5f3285d176e1ec932488fb15c423e451b87ea4c0214fc6470c760a9a0a5d405029508feabe823f0bda31a211fc35706e230da0a5c68b0196032428d8765047e057403b954d25a6052c2f193e70c9e2ad4304414b8eca08fc28d868b019601dcaa692d30eda03243b5815303c601e4a84829f04225334904822324be2fcc2c885b10b261a740a583b107ae548c298815d09f612fc6d38cc7013602642ed4cc784da11942edd5192246176a2f6c35f184d176e2f685da853f1d9411f851b0d16032c03b954d25a605740648ab5053e548c5f0429f8a361a2c06480cb0eca08fc03b954d25a60574a84876d0ed6054c0f180790ebe1d5c34f87350e660c9414f83b107ae14c404d8099198e11bc2ce84fb1b4e54648719123aafa532491d9554a1c755d42f6d1752b090a7e3af8757053d08fe11f864f054e191ca919176847f1d5c3af869f0e661cd41eb949d0d164f1ca0d80cb0192146c3b6876b2a12133c285823f0a92132c0c481e323b604dc040804121c6168c136957520b210fcac2429f8e6a0c941eb8cc70b524c8a11fc75f0ed61d5c3b2941b278e21f42858ef728ae04dca3985ed047e4b3c14f84f50966062255ac5950d3a0ca419283d7198d1866aa88619156a31a230cc37106ea2b3a2edd0e12246405c8999127225e447c892820d080a176c8d586570c32489a9b0c28120a94d2e0be9356a1834304894824920f12ad61b78ae68a371a7c9b0868b06fa1d7c3ab873505f6525455a851b0de64d2a9e3c011003202029a5d5710ebe1d9426584bf2a4219cc9a593c7003a02029b0c68b0ebe1d5c39a81670a3618f4345942d26c13f267c58fc8a6c31d94a0293608a371a7c28d84cb156943c62f185c90c11146e153868b02ce5124a02868b283654d4065875f0eae1cd455a876526c2146c0408013002a12fca5d451b8ebe1d5c39a83d7293a2ad43b6876b003a006c00c91db2a76146c0c45059a1e20a0413d9058a1e33eac13a8f929f5309643e987fe9f173e2c7d45057a15a43c47ef4f8b850609e413f8f8a9f53415c7c882751f51415e1409056ab0f192c7e354b9a196422c1249144a2ef52e48bb8491191d55e604c839f01ce0622ab8c01300360202ab5c05f25dd54663218da729c152e68bb8ca4a27b10cc21f913c8f6705243d983f6a88f17ac24093f6a85b0174aa75361aa72142a950cf8904ee4102764c19701f6001c0504b79aae255d2345c68b251e1a2c3278b791d9218f431d863928b64a840899250a54314c4a84875f0eae1d9434f943f0a161cd4a91823f28ae0ec443e915f290653243ce8be31866329c1159360a2bf50b45d84b798d164a3c8af815f08ee4a84345863d22be0804327834d292a2ad42988377047a511ca8c863b0ebe1d5cab58b79076252e25bcd5290a62563c0f5879d07ee55e43fd854d0fde2de28afc68b0c9e1a7c345863d0c761d7c3ab945b156a525439a94470762457cac395292b1f2e8c2488ba0ab0f14c4ac3515f8c7a18e43b2823f22be50fa950c3db27f12de65cc8b7925422f12ac3d5232af155ee1b88b00aaf348eca948bb0aad755aca94d529218555ae58b879d16193fc67758ff103360954aab4ff9840a47d27f8d5451dda55740ca8ff1048e3fe2aafd56b2aab0d5c1b88c42a1a7557caaa8255048e434a11ec5ed047921a64349514aadf30ac1ae8ad4985b30b41ae8ad6988f42ec79b824720e51a2ea028c47292a556ca8492090eca1a2ca9a95792ade55ecac3958d9e8610fc79c555b8bc654f62e586088d17311ca66853124be084415386472a7a1a2a623d405188e556ca9a95792b0755dc75295832a5655c682a827b1f1d556e15386470eae1d7caad86930e6614c439a953d876254f2aadc60d188e55e4a9a87652ab63a94ab784452b09556e62382a70166191cabc95352ab655d2764c75f0eae4f52623cc472ae23b24a9a95790de654a2ab8d571188e1a4c3af87570e6a0ec455a8531054e191ca9e55299d4a54aca949530ab1709f47d94ec9854e191c05980cd040a311c6b086f31d91562676b824d1d8d2e2e54d8b9f06b22e2aac3d58704f642cc12790deab0f3e841278fc0ab0b437c13d8fc0ab07092c1289581a08255fe13d8f88aafb2ed45cf835b17153c6eabe8f6d049a3c6aabec2570496435aabdcf45223e110c8975579852a0a9aabbd57920fa55dc7845579aaf255dc1228f1aaaf33d1412390c4aab7))))) (q (q (q (ReplayFast.packedGroup 6 0x1ef42a984fb09f2206c31d844108ae347c40ac05f19fd112e2b8856d0ad6112a29ec56d0ad613dc64f453b81ca12b475188411b35129627b84a48a33110469344a58a7612b401e841b0a7a151c28f840f0ae215a42b584cf09f613e42a5851919f620844128819101620ec324882310be33ac4dd84a50f7a205242fc53d095a1464420ccfb104a20fe40591aa904712b428c8cfb104a202c26780e5104614f241dc0e5007a12b4aa0881b104746ac6cd481b8c0a526c3de883a8a33152c27c84fb099e14ec256853d0b82147c28c80e5007a3a8c6c9803b1046206c302949b1077179c22b481b904633cc2b4881b102b030c40a482389da10cc74048158c76205422b481b8c9215c42b591c71036129229dc5470a7514f62a3853c902b13bc24194108a7b12b428c84f70996399c67d88211032152427d853d1ce91ef62f286bb0b5d14f62b58ae30ae214f432484a5018601c40418d148a7b15ac9a24457ab2a50fa20dc41b08ae116c29dc5710ad613dc646444b89ee32ea20dc5710ada15ac27b8cbb08a6327a072c0e5087e106c6aa4449852217b220dc0e5083610fc01e84451a2a0a046768db881cb132c072841b0c9612b42b8856b0892134c2608d971d42195c67d8821103e206443584a5103a11140618e41258e348a224c445095a16d420d864b0e32208c22585710ad614ec41d883f1082206442f8871094a18ac061858d22f2368c021805f00fa13040b38e3c81cb112c256841b087e192c2da85f70ade15ac6778e6b10461c64733844909d6398c2228d15288e039464e8c9719321e34329444b889612b420d843f0872397c74288231b31112e21f84390996397a20dc41b087e39d2072c05f0ada15a42b7856b09d6377c99f859d08a2120c66684bd01ca141400887bc8837106c256856d0ad635cc40a844b1d3611a475984d30982367c75381970a7a33ea40ac4ad102a20946ac485b904e21c220dc03d087e111420d8e74903b0bac9ce441b883a2f8467b80291b4500f62568591007a172420d8eb9087211147468d2b008634ba20dc41b0b921304751882309963aba224c6150892216c315441b8c96111421c85911b16106c6d1881d1b331304740481d80be369c2658d990a7620fc40e4da38982347a6ccc4eb1d41362e2e885b11b16132c32b8cfb1052207c3e6886b104638342698d969b17132c2608dcd1046371a6bcc78f0ca535b602f80809ab333ec2608ea69a77010ca4a4d2f80be369c27d808089570104a4a403d807a12b2225c5710ada112a01ec5b10b2215b42b7803d1a5e110421f84331a4e3a246d384eb1d46195c25588251016471c01b8d6c9a5f00f473784391cbe111468a85911b4e13ac73384fb0b62355402f8cff1b7200d432b856d0ade12ac414881f0f9a21ac6cc92291b1533fe020808099f7195c2b6856f0955208e2b6856f0cae14ec41184aa8a7715b42b5853a807b00f473a85cb1b720a046aa403d888210cc01e8d2e8f7b081403e403d8b9615b42b58d3b19fe00f43de8d1f098a33ec8d5880b107e12fc29d8d228f7b15b42b787bc9a77172c69d8d591b7d1ef632b87bd082935661408d588a771c6429d4d3b8b9616446d384eb1a76371c2c88da709d60a046b14d3b8b6215b42b786570956209440591c7243200f469d4d2f8b9616c42c8856d0ade3a346ea8d2b1b4e00f42758ea70cae471c3ded279095511262b8856d0c2a112232fc2530b59112e046844a895b197c6d187bd1cf600ec220843f086634bc75e8e910bce017c6d384eb1d5612b4412880b238e16c42e28ddb0082182c28080808f7b1ef46bc481d8ae215ac40e84a5018601fa3dec65f1b4615b42b584cb09823adc7558197095a14f6411853c895b15b42b780d70959197e3de865eab6f1e4c8e447bd8f7a34bc21992291d211ef6220865f89a639ea158c65f0561113e30a844e81a3034c06880d50f7956d6020805d00fd56cea5e9369234556c61f986b90ee112a60f7806f095135de04e8d76ab5301a4ad455af87b61ceaad6c6030c0216baad3c7930c76161c0e5848ca91b065c049508fab4e423ca4655ab943601c454a55a98be610b2ad3cf071dfa10d477f4a0580ea01cc50252b587364ad2ad2c59b0b26182aad1c421197d19b62108b608cd319b43348770ab430c3c8c6559f8bd2090240dc81b1011198633186610ee1529e38394a6ab3b1c141d7559b87920ff2525ca79076e292a93dc0ad24f531c61e58c708d671ad435985aeab331aac36a559786f64b4aacac1d90919564e3ff91f0a8d3048ca3452b983de4ae23a0c74107fd37b63c487328a270dcc8f844e78c6a0fbc2b687ff10021fec4168ded10aa144c2735591a7ce03320d5c78b0c764f9475881ab0aca194c23a85e70b92369c834c4f90c153e367b982df1f19414e8349052835718ec3c58653016a4f94758805f081a18ec8d185790f16179c6d381ab2b2656442e3860b0d6e1b5c44492030e0600842325593807e02040a681770b4e45eaac8c1fd2b2a56440d795930e6556569fc87352b271c048bd55918e5606943b884f303c506ae9f393a90ec64dd4ac895930e661cd40d583052b2a0a0470c559584e60c12ac9c5c70d22182aac8cdab1a7209ec6e9558f83fa0332ac2c5c1106e19645694dd186ca3742972c42921e615462f7877082f34eec30241098aa2) (ReplayFast.packedGroup 6 0xf2c1db8b6322fe314a242c56b090215b401e80010ade33343a687430dc614b426884848a5b1b8c66d878b19ba31e427d8af929561a3460b44858ada15ac2b78ccd000216542ce874d037a070c3a186050a3201ac27d8cdb0cea2be48d7868d06da305a240c0010cca00f43ab87530406114440d9385000215bc346848109ee14145348b50890315bc2b58c9700021a1434686750e9a06f40e187430ad613ec225cb5515c6301c653836d215d080e24384b7234505e60bc848c807b206c000844b090a109424082030ad615b401e89e90e861d3429689eb0cea06f40e184d109f613e457c8cdb193e114c2d785c70d42146460b806b06da46ba296c68d0d121a1427d8c1719ba336c57c94ab18f112162b6856b040600f422580010cea1d340de81c30e86280461f84850d1a1a1427d8c1719b62be41aa84d1107646ba242c203089600f42b6856b090a12044f489eb000246f424681d9193e114c2d786bf2691121600085cd0b8e1c1a240c2030ad615b401e8001193e1344235403d88961204259803c8903112c10184510902074c2428c1d10811206228845b0896080c000856b103212043af86631376103c000856b0b5e17342e3885f194a1a8434a8519180e329c27d806b0bf22b8c1b6853a8903112c2b484b30a5607440ea84810ee213b4246444b8a5a080c2b5856f0ada33340008a4b0406112a525c451098600f2296c2030ad615bc2b6852d1999080e101881b899a0002101c4f70b0e080c94880010cea1d342b681bd03861d0c2b7881b14ea31dc57a850300e2292c668481b8b0e080c0e39291000219d43a681bd03861d0c2b791b71036318456f80710a06326c525c373235d206e00086750e9a06f40e187430ade294c5058503098629dc8d6935506e6292c40d4a7b8ada15bc63b837315e929a60e187430ade300c630949715bd28ee0c3870f075527762f38da690bf171c329483b888210ec72f45199076146473746d187fe491c3684841816a077c0ec85690ee221042068425000215ac4dd853d0b8e194c94c484189ea148c243483b887e111468a482386c246ba40dd1af088a50aa40cc643084a1232383c81b087e10e472f452f8302009a26dc63b1fdd12de0e984830a5d12b61b091b08837121c244876502f3076427a40e5890e12243af84da807b149c294875f147500de0c38c148003106c072856d0ad612dc00084fb09f22062000c41b096e03942b8856b000213ec27c8aed1076330a000c03d006e106c25b856b0002468c24381d3081a13ac38385290a8e26ea000c03d006e12dc07284ad0ada15a43ab875f0eda18ec27c84b302f2149c74b8ea3099633ec73780011d7120860e98488896f15bc2b5841b006e15c465991a517ca15b466680e5007a12dc8d18487017202f4217859b0bce325c2a3889718aa09bc12f8e14896f15bc2b589dd0ae232cc2b68ccd13be1d7c8de84b70a4e14b62a38c968837140c27b841b0a7e15b42b785531929106e27b856d0ade14b420d8c948a5b00dc4108b870a59208601b889709ee03943a68571037a15bc65b8c5118da32242828aeb06e650a429d83b700e232e496e8a688e0f121c8d184eb084a074c297853d8e0e1c2c2d744578c76468a01bc53d09ee14f401b856b01ca13ec27c8ae3194e115c5d8453d8ad615bc29e8037192d14f60728037094b1d340de87430ade318428185051936208456f40378ae215bc420853d08a2039401b885f094a32dc2b58cb318da12b43a681bd104632e42828aeb06e650a438d8eb2894b15bc2b58571196614240238aeb14d201c4252485f8ade15ac2b8853d08a22104659803701ca12b4281856f0ae215ac6598c6d0e9a06f465b850510462bac65c83730e3a50a2420c4f7108214f422885710ad613e466148418a7a13dc072856b08a215c427d8aed1077115c5dd48238f1a473229ec037083613dc29e482186e6509a40dce89086639ba29ec56d0ad614f401b841b01ca13ec40ccaf90ad615b466d8bc508af01d422b47bd816a123229ec03709f2106a252c0831a45106e072856d0ade15ac6668c770836333c9af879314ea161c1018af5094a140c66844a586e601c429d441b8ade15b42b58ccd18ee15c465880e50e9a06f420d8cd10a0a128457a8a7506e64b74a14853b19a601ac1e58eb116c5106e2b6856b0ade333402384a114e900de2b6856f0ad600dc20d84a50aa63332252c5710ade15ac2a084511965115e1ba853a889715bc2b58c96883700dc2b6856f0ad6325c29f8c94806f039401e856d0ad215ac20d84a5006e206422b845f08ca003c04b841d1cde33bc29e848d0896161464f453d8ada15a42b587570ebe18ec0bc84fd193d115e234803701ca39bc252803d0ae215b42b5845709ee32ec66c84a114f602d429e4457806e11a4252841b081e13dc0728e6f007a15c42b6856b13d232ec3de863b1036179c30084fb08ad206e2b5856d13d216bc677856d0ad215ac5e2860b0a021bb43798af90cd638d48df835d187d206601b84a50836039401e81d30136119423384691cde14f431d848d084a41a229ed2bf1fde123229dc74d037a070c3a191b289031d9424084f4806f12fc2678036889713bc24181e2806f12b42e084a50a7a112c67d8825101646ac8e380371a69112e20d84a50a7600f46b18ea70502371c225840f0422)) (q (ReplayFast.packedGroup 6 0x149c73d88e28e4719d4266840b081e34d4391846b13711c8e391925913491c8e69a8779108e214443788030e4607cc4d28e7b8792520471a89ec8e4734d447186f91ce61c8a289c513134939d61b989a4937314cc4dc4e7387922692737c3cb1349235e1e588d68c5b18b424349998df61be44cc4e6d87d22692735c9eb006e2672733c62f0c6227446aa894c9cc7155c4804e5f8aae2442720c26b074d38f6206840f091138d637c877b0e4505b6996816c9c2b027c9854e0d83ae1dc2443c34d2492377c44347e18b8a515206cc5c10cb21f8406c4ddf8d720d126edc2c5065608d2493c9270842249246cc2b7068a0d0c3ae88d8928718c431789431aaa26d26eac5e129ed373e3ae87349327264c69989e6916714c429c853311653736206840f29c1371e206840f1a8d35ce4838d73122536fe205840f0abe11aa6dcc40b081e510a5f2c54b1a692e1e5f28b869b6f19e484644e38816103c2714da3aaae0954aae4d9f881a104409081231b3726246cccd3313bd365e85582db220d22ce44f8d351165364e3048f569ae735cc4fc4d8b91ee34cc4814d738a6a27ba6b4c77d0bf612a26b1d0ab20d60b4c83c4907920e14dc29c89ea920f24342998906934b26946acc40b081e11ba2a2c5451a693556323840d081e02fc2474d53881a103c31d848e8e7b354c39e90a89aa709c413f90ee9a8f18ec2434d3582fa3062695c2b70e91248648b83c11241349e6a383289a4b07ec99c4d2386ea0dc456d4d1f8022003c0d281889a2b34541778b869a2b34547fa82d91fd1345616b82f120e133ee679834899ef0adc1c34cf38bde1b0c6d34cef829a06ba675c07922e933863c4946c99bb026c2334cd98bde1adc6d34cd18a461372667c49118352e2631d956a86a70d941a98b8881d304841b080e8999b0db45be4cbb8d061a3c2d74cb787ea02dc04d81e289cb048c0a491cb09c932ce32c82b29963287c1ad8a1c993b18eca734c95816a115a641c5e918a931e62af83e698ef159423a4c5786be2fa262ac12b2869314e361900898a3003c8cb4c4f8b9647ea61fc61f0a3a119261ec09d0c4609aa60ec829095d30563d580f697cb0b7417782f320092e1e5c382db05da43ea5c3d02305aa40325b4c6b92b2d2d8e3559520960b18ec213848c95fb099c05c95b295f31a443994231a3fe082c32c80d50f861e5c1188e7e95eb16742ca860a95db15dc97b4a7b8cd60b2253bc387237d29d632b80d7271506060c084b90a510a5e14b91e494d30e5416447bf87da04843df4a4b95c62bf456e48d983a20eaa46bc77b02de14dc985487f8d7a0d241a582bb070d21e62b295ae812b099c04a94ce90ef190c6d3487591b2235c01342b1856252d457342b186ce0dcc5564147828e07c498f40d981b20ac2434c765285a0d22432d137087244d2420cf9b04e23eca41dc3c90766313a411c6292331206e2de85b70b8245ba3f4c371286d1e6e582836f19051d3e10a95508e9b0fd43c9863d0ee11d2635c83468e8717242f3860a8e0f4164874909304e63f42371c0490ba21072368c2490f51077e0ef8db71aa60a0473941df8eda077c3ad81cd07ea0a9c329959105491a8637392928a5b01148cb45198a5a14647364665841a022c3cb45198a3248246e7466384161e6a29dc5770af2112a297c471253d14b62bc843f0866110402a8e8727fa349228ccd6905023ad2252d3eb24d6551a242c5c3233a551a240c77b06ce21d43ff93c50ff90cbe32b84b083872a8458c80f1170906f62f680bf2b5100f634a86850b5d0006197803d000219d43a68571037a070c3a1856f09ee14142688503196e31b45758373235e01ac41d85190897179c2144185830a14ba197c481065e15bc2b58571007a32cc00086750e9a06f40e187432b52112c27584ed099a13ec27c8aed1986121428c806b235e0d341b0868b187112162b8856d0ad632ec4e889cf0ad2179c29e86050a56075490944818ad600f42b8856f196613ec2b5803d0ae215bc65980010cea1d340de81c30e862bb42408cc309a2280441d8823187112062b5803d0ae215bc27c8cb288971344000432f8002171c2e68591007a1c1c9fb8518807b0cbc01e8001089613345fe444b800200f43718485065e12043ab87530eaa1d340de81c30e8615bc2b58c97137626f433a84c309f64e6410181790896116c21286a10b5d121619791b7007a1e4c3c8856f09ee129464d85f919310cbe242832f0a5a13dc2828a7a8a5b15ac2b68485065e15bc66684fb15f20dd45e2432f8a76121401e856d0ad6198c1978cdd0f1631e42968cd8865f12143328883100621dc3f4853b007a1d4c2b681bd038615ac63c832f29d5198e242866510fe219429d803d000219d43a787490ada06f40e187430ad6198c6708cd88cc71e2c66e866318f1199600086750e9a1d0c36946638ea621dc43c88830fd221bc4018721065f4d941d883cb076e305c5b48c5722fe5294157832f187d14ee242803d0e9e15b40de856f0f2613dc63b8ccf0a5a17e4434452d800219d43a681bd0e86192c3684485807a12142b6856f0ad633343c88cd0890b13dc01e80010ada15ac3718cda890300f400086750cce120424287910f1a13dc3aa874d0ada06f43a1856f19a631dc668852d274e15bc2b68c77069a29ec1ad8bdb187914b62b6856f0762) (q (ReplayFast.packedGroup 6 0x27e2119c40f082221549b186f91cd505ce0408f56823f371c4b940e98b52165c02786a301d2269446a811f028223240f894810ffe20043d8884d046625c40b988f309ee1eec4b54173881610442ab84dd09ee03bc0b9896a84674964299947512da2f94479411f809e03a44d2877b11aa39cc2cb8015232616a4351811f11d64cec3ff88010f62213408d891104662f944fa92f113d9046e012840b002a10440c5819d023652da119c40b0822397c26e84f701de278c0b9c1232461047e3bd811f02e65464a0f41738b52165c2d2859f081a104435586ad11be34cc466411f8cf21dec200840b08224cec0f894ab0ffe1fec24087450d4e1aa435687b10fce1fbc3139527292214c426e80ef24620be417b81bf023e082413a858f07221f8c15a417186d20dd40a040e99ce6269402785a90b2e1a8c282801523260094207841101d200dc5f282c707c205c416681730a62151c91d89bc82e7102c208815f09b905c64b8927f11e503a62d48597009e1a8c205841101d214c46b9810d09b903a691d89f512e227ac0b983670cf238d4a33941e809f013c28280e902e205ae206840f0922127c0b589d881d305c411980e908f63734248892488f7127c45040e997ca013c08980e913da14cc4d2849d13f61e740fd801d002a10341a68357131e54d403f93e50922275a074c04f0b2e167c30580e90816103423d81671ead11ee205840d224d08ce0b88233093a243c2488dc7120108ce737840b009e044c20884fb02e208cc26e925f09c6104401185a5081e00dc136828987c63f22119c5390ef207b42c0884910f6103c2088675099a308437b86f90a4e276c4f689290bfe4d6a0b8c04f09f6277c4fa85970b3e182c0b889f3031f128445b8dcd092627420b8c40b081a3d5c49685ff003a0054206840f02ce01fc64a89d108424484074c3711349013e0278171137a013c0b880e91b7224320b9c40d08221aac3568d9a82e303a40b8817308f613dc0c782330aa623fa119d52311fd063e1028289081610442a281170aae13747369523046619d44cc856b02ea270c4db89430bf21aac0c7456baa462702289c07d1ead11ee00e801500fa03a40b9934107d7102c2068f5685131ddc3ba89fa84670f5460941758ade15b44ed417382e605d444f930d115905d63c994c7255623fa0b9cdc7092a398ca9189b482e303a4205841111da27fc48981170aae137433a84f713ce05c44fe930d138d05c6355840d081e1df42fc86cf110220bca3589d9094205aea7088bc81d3013c07489f902e2271a074c04f01d2239c4fa89bd02ea22dc0b9894d1b9a2744056863502d505ce0ba88b70eea103420784111aaa26944e883cb02e615c43fd87fd10de0a8c4f98e67046627ac01b85470a4e267460c875d26c6074427a86ab13bd08ce29b862924c505d66cf89a507960dcc038943a82e70dcca26416b8eea079c6cf8e6d081a103c208817313d6151c60c852702d607443ae86f709ea475c4ef41738eea079c6cf8e6d081a10442b686f902de0714a0c885913121aac6cc41718aa6548a074c4f70816103c074855308e503a6012801d004600544e18875136e1eec4d2404f81d20fac027872302e2269429c877903da160442387b70816103c208947506e6270c4f680370a8e268492a84dc82e3062c2bd840b082214340b880ef09c613720b8c7790a7207b42c088470f6e31c44d240e9803a005401280231ab221d2027c723004a0074011840b002a104402788bf022e13742b08874809f1c8c2058411009e244408b84dd0ac2270a027c1f307d61de4391857b0ad6102c206840f0822013c3d787b1105621242c0853109ba045c69a8907006e306429380e511f607443ae890126c613d423d94691205013e1f58723081a10440278d330af6142a027c04f06ea0d8448d404f83e61de4205841102e213742988581109221ec02780e902e623da0b8c0ef022e051409088f6809f07cc3bc856b0596100420584110fd6013c0b8817502421ab46639461268e0514369820f01aa16d412785dd00a203bc01691bb09ba1e9c29887cf23fe1f0c2c0903304662114319936282eb102c20888f7022e13740b9c56112f905c632d86770da5013e3f581f30596102c2068411009e051409088f7022e409c21b902e809f07cc3bc856b0802102c20880ef005a13742988581108a214402780d301f61e9c8ff81710a2605d40b98233113601b43cb42338d5a331c65986d282e310042078411006e152c47d889911ee05c49ed9346809f20c4298802d081e104493b8513006e152c47d8d3511ee4d8c36a8cc70f7e4d1c14485d701aa013c127823301f61eac3e8451388161034208898528c210f4221914a87d723b44ff81f30efe0fac298858110a2200c28943eb91da23844ff81f30e46102c20884dd01de045c48983eb10921ec473a814491c3103420881230242264a1f5c77f03e615ac206840f082223844f794bf1832149c4d180e502d607443ae86f707d6276427a8499092e279c45e89fd02461aac15189b912a91c8e39184cd2a46271a391c723099a238a69ac40d08221aac3568d8a91c719d447187790af6103420784110a72241c45f89111832149c0f981d10eba13d448186ab134a52041b993a4937318d49c848e3934a103c20881f907924964610884710a21bdc37c886f1006) (ReplayFast.packedGroup 6 0x28e0a4822b014505264a68491128d028e05181491299028e051840b081e1e74a77853108d905260518025081a10444e8927b0fba1ec43f5934d13be140435b84f511ce04740f88148823f009400e80150a12020408f411b846622ec1378025023614244f9426f846622ec011898b00f6028c01288e90242269408d81f113e6052427e8dcd0f5e27844ea882b281508ce03d8015003a030c0bac07f023f028c012840b081a3d5c3798232814f01ec49880a7114212546e38924814f10349f28925004a00742058015014e02047ab86f304dd029e20693e5124a00942848491125901ee01285070046029c14d807b051e00742cf824105460fac0ba840d27ca047a1f5c0a30816103485f843721790e46aa5904285370094379840b081a496a0bac075118e08ac466411f804a13e449340a7823e0e444614023804a008c05386f3002a007404083ea823f01d403888a08047029c011807b926223a4051801d0b2e102c2cf8015081a0204304807502e63ce2011c0a7004600940ba841b24ba355403d840d082234cc08f829b00ea0e46039889c82eb01ec20684111a66028c2d485970b4a167c0ec8d53023e0e4446f889d11ba01cc0ba439180ea0a6e051840b081a08ce79c84331e75047e03d80a3081a230c45089270465008e20684111a66029c00a801d0102497c9f280a300461694151826b24ba047c205828f086e47cc493428f8146102c2068441223109be051840d081e3cec23c8f3c846701c479d417588423cea0b9cf3b086a3d0a0b5c4370886448208fd5251e89028e0128507023e028c012850311cd047e08f816b134a102c207923b092214c46e3846b136905ae0b5925f134a028c1a6802507620f1c1e083b302e60d5c461892111de1a4ca78417382d6497c05181730e0a05d445f88c9294a23320bac16b24be0d34012817512b223cc5b4840125fd05d6349940082e70094468895b12f223ec3498b6902163c3a0b5c16b134a103420783c92476127c24888b30a7214cca70890117ca273208fc173023e05d411989f882eb05cc2cb859f0c1205d4119c11b055905d64d2834d004a24b41b1835712e2262435c80ac82e7165c2cf860902e5047e15685970b3e182408d811f02e7009400e840b002a10342848172823f26943bd85970b3e18241f480a3004a1034208892d11ce27cc28085fd1cce18a44ef91672a163ae48ae886309c208ca08dc40d081e538408d40a78a0e0092051c0a7014626941b7849d1259028e4d280a306de24b2051c40d014604ec4d2836f12624f9424889a8815b1e24a8340a38046028c2d280ad04de007400a813b00fa102c206811f123a228448a807104be3c942198f22823f02b492f925d0046028c2d2826f003a005409d807d069a55dc03a8ea4815b04ec6aa89a506de26a424a88a0814f140c01240a3934a0d641b7891b134a0d941b78917014626941b7813b004a0d3415b8ddf07120e4445085970816167c00a840d0546145c6c940a3804a26941b780a30932140c49640a3814626941b2836f069a029c207840d015a24e44b38821023e10342088d3312d6048c207803702ea009471e81d9083608a414d87fb0fb218b4147411f8f0a047a14dc411081e00dc4b681f107d21034a9d829b0fbe07140b788f3090e371c3ab8973094625c4956896085370ec4145825d24420f244ba40ad804a008c206840f1a560adc0e881d91bbe02b414d848e815b009415b8d2b03a2047435c8ef70822103c01b840d1a6605d40f880230b4a27344ec80ad12020f5472040ad87d205bc9cf40a79aaa2492051c9a506ca0dbc1ac80a31aaa02b40538924815b26941ac836f123626941ac836f06ca028c1a680ad11420a8c2068025056e377c09d840b002a11ec28b8f5688f7165c2cf8608815b26941b78365122d028e1a6847b015a028c01280230b4a103420780a5014e24e44a38d2b056e138a056c47b01460d3401280230b4a10342078481114a229c69582b7015a138e0e8848f0ebe4b32240cdcd122a02b6056892485371d7c14d83ae88f71034207893b014a02b445494e11301106e35c834888030a4492e4391a4ba247415b888685f307c4a8a404faac24a82012c025009e36fc4e141458abe1372012c2f9081a00942078411083605140274025804a013c6df89b685f3009402784f705f24a3c6e388b1092a272217cc04f0a0a4d04946801d0816005420682050a250ad62b183d90569009601282f9009e14146df89bc85f30be4027849f1b7e22b217cc04f004a1414206840f29c205166df94ee8237124424e89d4804b013c08d8025003a008c00a8dbf10e9046e08d87b10ffe39d44d287811cf1046e0a2804f02361a7c091840b082239d44d2923101de13742aa855f137905162bd84df0a15046e08d804f1b7e258208dc11b028a009400e8023002a548c43a41458236013c012801d004600542af88748237048c1b686ab009e26943c081f11be6046c0a2931a856b1e2c97c414586da1ec443d814505e21b4a08dc1f10f020db4205841107f6382c3ff880101de21ec42686d30cea137429885630aaa496448640e99d4a3ca2027c04f01d225d44ff82b511da0db447085a90b2e1a8c2058411134a1e0408d81f10782244c1fd8e0b100203bc42684dd0a62155c92c89f885ef3f9c7fd82dd20010ad6074850502d6)))) (q (q (ReplayFast.packedGroup 6 0xe42085c16f08dd042662983848027004cab887250a12004c084828f04360544085874c82a307f4138815106fa0f7c9f083f102f648ca147c7250026042431a81670217004c064872503fa042413887b702160f7c14786fa8217085c108810b0dce0c923dbc153002518d610b92370f7e18d406481530f6d1efe138815106fa0f7c37d87610192349231ac1fd042216840648635049a10e42808da720ed18d601082110426085482190411bf6097c31a8153267118d631a89948e4b004c01082170422166410985a10c161c9492480c902a61d343db85ff135e2634115835720851ede01082110426085402a905f209a349412f822b12ed1d3610982150e9a094c1228fa304e642da3c1cf9920be09ec856474d8426085439f82732166092486f473f9f4209247e0472582ce004a0d5c1d51c19004e00981ab0b32168430540138a0e004a0d5c21104260854a9440138422084c10a95290356004a391c3b11a291c863be8b628dfb1c0ca8046fba7ba09c2369c3791a551b3e05e8b048d93039c534465f8b72197a35ac5730e991aa63c387828d4f151ca5340bb802a0a1c01080ba8cef00cc764467586e650aa331c781292506761b2819c8cb70dcca1d43ed87da1fb22edc1e71269169e3c093fe83573ac42eb849100ea236a0b7c4750a9e119a009d2c30bee07f408482710042085c10989f7135a05bc3ff87fb0fa61f6400989cf25ea49ec12f822b1336261c2d383d50eba25bc1a583630436516c035825a802717dc010801b0b32084c2d0801323ea01ac040860b16d2261c115835704b105be13883b10ef605ba084c0210212097c30282170bb606ac4cb94c50922266a0dcc5bd0c5504260108287054a09c410b85db298a06ac1ed865b037200841088213042a086c820822b021106e613883b10042266c4d689cf06c64bd43ed87d90fe21fec0b783f70e7e06e2084c1ab03fa1e2c10b801b0422084c2d08215021225ec4d38c53086226ac210905a8213085c2ed82710762008499587fb0fb24bd44cb89b30dfa15944e5817d021239c232dc271076200844b7895d26022592320c0b5234518d610b8213069a0d5c6ef89768c67157c97e45458d220e1a138c6330a8a0844138827704f23e6a319c21504223e2c2a28211042a562c830462d8c6614e43164633920a14cc485462d8a6e27a2302c021050e0a922d2c1fb2a1105be10b821307fa0fe499581f1069a24ac0b788e4882342d48228275219505be1ab9249130d011e34f95ae8043011c01082a3082205bc2d288b5092222ba2d2c04702de127c2088495139d128eace83dc85131e2c329402180421044023816f137626cc24b89be804300842d28411008e05bc25182891169128e208804702de128c24d89ce8b4b011c010841102de22e44e9849913e10a2624b88ae8043011c108821501661d3c3af8021004a18142d2828903fa153c0be8fc9035e045c9ee42898422085414445a5876216942a7934a8c0f4314897824920f91816010854d008e02cc3a7814b004a1d7c3b5875707ea1ce41ee81fd02fa033400d801319de02022d3c217042a4f3a010c0210b4e011c0b784670b2f11c4265846e8823011c208859701661d3c3ab92aa8b4b0ec42d2860511fa0eec4ca460587660f1c47c45d78422085407445a983ea54522cbc0470822165c15645a5842e08541d383a903a61d7c3a7459f8a82119a2cbc213042a18f43c982a103964aa22b8cda32ab23b122b7cfa11f1e091c766456b83b20a82289c2452ae911e637986068823011c0b789b308220a8c24989be8823011c455816f092a26ca0b7c0bf0c8e1d3a023c941008e05bc4a592dd0556011c0b7894b25ba228c2ac801b0b42125427b8945085e569a0b7c16f11e2104449f923b0a6a127424f84911292253c4519295128905be1538047261a252c24f8491114606ac4a24047808e252c2cb8949004a15ac1ef816f0a9e05f408b81af03fa127c451404792a6165c4a48025127a1bec2b583df02de153c0be893f0ef6104423c83fd0ffa21bc3fd83e90422085498681ff0ade46dc4a781af1146251431485130622011c2b8862f2aea1b244a8459782de254c10885990b4208542cb853312964c34281894f12a2181431485f920ad165e4a9893f082211e40b791990c52253c986923b129505be4a984790ad6104449f88f107c600944a485370b2e252c0b787931046253a0b7c93f08221dec4a4816f0a6e385495588a28b2f23c44a9856b07c600944a4893f082214dc91d456fa61a46dc4a7849b128911e649f81f103f211e4462456d8a6648ea2a2c2150a8915ae10a84110a8b08447e44411927e0ecc1e483c1127a254c20889368a271ddc314872089c70ba46b144e1842e0844240c113064911ee866908d048e3d5223cc505129500960c380248823085c10a83d7249d103e2288ab2881b1904150440b83fe49f2200c015280a484a1f5c6910ac656ba14dc4eb1e010a3e3b0933884df5664392946884670a4415341ed9e02063e67992d282eb18f443441498d6a17d208fc04300fd046e3bd92e707f1029e00a87090e1a56b2051c5e10cc501ee0f681eb03d22952012c217042a1c3c1d74023826e1b0ca1f4015804a140c00a849d031d007621e9118802b046c053807b003a008c00a89a502ea10349f282a3023e028c4c484911301) (ReplayFast.packedGroup 6 0x14c43b0875915f2139c4668531119e0e1c5da821b1b61139e4768577119a1dfc31785310aea15e45d78bab175a2a6c46f86ab024607cc4788b7f173e0f04402888d09ce0a8c5bb48f394ce14cc52f48ed8a6218bc46686c711e62af436388cf070e36c40fc85770efe15d42bc821b23e2300c6028c01155a1aac091849f09ce23b2479c8cd0a6215d447288f117ee0e1c10d88cf1b6123c63b0875928c9233e0e781d7231a06cc0d748cd919e2332476cbd9054628d2472cc630a6631aa46fcbb70a662eba46ec01700fd233e29881d7250d2336466850716b2233c468cb4106e22c3a467c8cd0c5e2d0447485310ec21d6446783b107821cdc34f88dc919f07e4727850716b21aac3b58759285217dc32948cd831622be24888cc8c5f15d4317818b119a22bc4678573194a141c65388db11a2015246dc5070c1922be317818b11d2239407785310ec21d642b988af194a319447893d5180d22be317818b11bd18be47280ef0ae615d447688f32436043431786a911de236c08b88ae91b74f6409185750af2236c0f98533079e382c631462f81de15cc2bc8c8d18ca4d146548ae30c5e0f240f895030bee00246ba48f391ca135429893e291e315cc57181f10aee325c09187850782382a477ce4515c123b62b98575119a233c5aa48e58a62073c0eb8575035e233446788e50a62075c0e781af0ae62d540cb8ca511d21d843ac87331aea23b4325805491db14c40eb81cf035e23a434f88dd0ae6463469e88eb84362ec2474c5730aea239e4708ca9193e14dc5aa48e191c22d6c2998b5291cb14c40eb81cf035e15cc2ba88e5243636849a288e10c522d6a472cd370a62238e05587610eb2368439982810d3e46346be48df8aea237a470c5350a72328a457c5730aea22bc60648df919e233246ec5730aea2c8a46dc4971925235e75682f31b9123564698da51afa0b746c248d39cae38c416d8ddc91a317ec5d848cf892e2d5c29a8ca0919b15cc2ba85791916323429a8b4e9197066472948c9897a39a2463c05100a604f2462c0d51c49230e2da85b91bb922fe32b86591cd222f69f48e2491770d241a58377058d104628e8cd0809f013c20846b1a3a22a1c1db8a88824b1ac409248b9a0de0bcc80548b79f0a0bcc7cd46978d261e248e646878d2e1a1c0a848b5817202f433a48b385d604fc53a48b18b821c6496c84148dd3171c3748d44915f530460348ad964e14dc60b48aba7960d2a454c2f32005229e13d90b0914b048c70548a38026248a450c54f02fa220244fc06725c121de05a8ff9091621dc244489d8d221e2437e489b8b5e06ba44cc1fd0ac2225641181ae910f1d4c3af80a70ca522060fe81ae8be308a42f885e901f921d684682df20cd21be05e802690d3157c39d45a58a9605f42d248638bda4694ad444b181ae12c2428c013123d0e961d28188909b1c0c39a48498eca1d5c37a45518bd61542422c36729f64d9200ac01519d520c600a8cba807b005401e453d802a14f20c2c0150309208e00a930490430054a0246b3802a1aca07fc01501fd1ff600a8e428fdb0054ad647e3802a4c8a3efc015291d1f7600a91bc8f6f00545f947b3802a4d72392c01526a105de00a81768df700549a94675802a4c6231ac01523c5175e00a9182857b005415e45af802a2ca22d5c0152495144e00a92028a0300548f34391802a463a094c015025104c600a8130804f00540134151802a16ba042cf8d1f3900962288640802700840428605002605441088213042a00941158391042608540b787dc804b0ddc1be834d040209c41d88021004a26344bd878107f21fec3ec92f512fe059c8fa40858042021411585aa810b054410b82132492181400982110b32168410a8513004a410404290550df6182c3048509130e12444bf93e50a02369a012c2710762008412f89770cea0f5401288f513061ecc4bd451382a2085c1099249002609c4010851304be09cc4bb867507aa00942eb45138b560854122851305023e9a2d5c211042608541c88213042a144c0b7c27505023e7a009c16f0436054410b82130026492431a836306a225ea0b7c151042e084c009924912ae05bc4ae4013842a085c1388021050e0a94153801307ba0f9cace81d70e0a0fc42cc85a10b56193c9da45ab802a09c40108287054a0a9c00983dd07ce1e2c0a885ab0b32194c44a8507070105463db81510b3216849d1467584e225dc1eb89908baf25ec47a88d713050e46820957f209d05462eb80210422084c10a83912086410412f872502a205bc1b788ca872300842eb822b0cea0e440a888cb06de18d21c8c021050e085c10985a1042a0e4233ac02104561edc14385d70bee09c41d88217042616843ef8ddf29661a94ab8808504be233c4ca8675133d0216108821520aa092c04247df8042084410a815112ee232c12f836f20a9144e10882150a261f7610982150fb5175e10982152ae2175c123952b0fb742e41398fa48fa354c47868ef48f7f052c14447b78422084c10a95712a511ece0f5853711ae09ec8cc474d83e21eca392c021050e085c10985a1042a377c1a194b303a21d741d7899f06ea233a37dc21104260854820824d20bd18d6108821516f10e461a194b303a20a3e3ae83ae82df00841088213042a08ac1ab839082a300841088213042a25ec469822b06ba)) (q (ReplayFast.packedGroup 6 0x15dc2ba85790de6021c9268af52b4a172442284dc809b08a43b787610eb217c435080fc800b15cc2bb8005009a1bac32e404d809a06c4680800509a236ec39c8dbb1a0215a629d84371b8112c62588d1a809b013402a836d0a7615a42df8e610882346a2dfc04d00aa0db4258856989a20012026c00509a215a4002847f0ae615dc375850b0276059c368804d088a345a026c5b908fe092406285770af210d4a3180d10886201c1658d1b1a121f3c2158667009a00646ed45698bee386c00244e78a662c52272c2dd05de3882043c15f010d12c6219843b1a2d0db60b380878ae615dc379850a800b0db4043800507da12c429d84d31b1d113e2278007065d12c629d8e6087db104c15943898b860b74aa4436d8362021c11782b3a8720382117c22f048f134c6d0422f8eb21d8429887330aee15d42bc84d30982369438c84e72b46334a116c4211989021e00281b1010e36a46eb822d1b8606446d6827b1a7908b66ee82350416375c117822c846b195c32c88cd1b9108be2f0853b1b8108b6203822d1bba16ec3e087c3104e21ac6b5888f1b924fa4469422d8c2a185c6e181911b59021e04381938b7e170c7604087800a021c2b985770de6142c29d81671d2610ec6984087800a06c42b9857705e6021c25380d70cae1bcc285813b1d32055e3d3881f09ce12c2043c2f300721d643b085310e66021c6fa8dff27d2378c06a8659111e21ac43891ff0f560acc07d827f0712062c1f18dea810f0bcc01c80ef000a06c429885730aee15d404384dd02ae1bcc285824715ea04ec0b384bd1a2e033c42b408785e61d643b085310e66001411a836d010e223c32c82811aca4fa46a440878e32091c179834d10d621c443687ab10ba0a0411680870b1a18ac3249448810f14ec9e08039041215dc2ba857901f63a640c9813b09ca021c6ad85e10f86184430a84671c524efc74a4087810e506c3cb80571a3508b6179803904ea21c43d5886b23fe1c64123820901aa19649f780fb1d3208bc116819309ca1e5c04383ec89cb15dc20284e513c90fb62ba85790f8633c4308861508ce383a11ac2f3007208743e487c710c2217411a871906db130475442358cfe1a042c686590d8e07bc31586490c1900160d880051bf507be2bb85751c5e4efc75441578a6213749f488d501a2087473e8e771c4a1f2438c86590f310346a3192b10fc1001602a88c30a62073c0eb836d000a34f4004819701de06bc068880502ae034e21c805481a303442228d0081a315dc2bc80d102ad001602a85310aee073c0eb8579049200146bd8009032e03bc0d784451a624df474980d196221084589400580aa09241a680050bb20bcc01c93c1043a4e1c3e4813b10c213042b98577272e3592002c0550492031429885730aee073c0eb85690012065c01a80ef05e606bc694821d000a035406987c50f961f243e787ab0f462184819823501ee19dc1f780a503de0fb40688b65279a1a021b6c055118614c4433824906da39f46ab8009032e03bc17984dd1a524fa4462436d90ce015446185310aee15d4a31880f0f9a1f841b68d7b001203bc9e988d286db0bcc004836c90cf14c46ee8dbb1a7a0024077886709ba23369f48dae914b0b7cac24835803e12f239bc5cf0cce4dc416241b183620c5c41a41b1914a06cc0ee8767119a0d2c0d8830f119d06c645281b3119a06c21d5c5f90bfa2c6a0d8c1d70a62073c0d981b11c2e0154904876103ae0eac4e287610eb214c439b85730af2316c0cc843f1cfa124438e8b60919f4de41c048cd8a6215dc2ba93bf05fa485c26e48af8b6e4d9a452c6f3106a313c18b92090a6215dc2ba84dd15ea12f4008919690af46ac01d8b08908b12f400f931c906b485c07085310aea15e41109321102d20161148e2d049e340239cc44300a918be41a8d7c89934efc71f447385420a921b6c0e10a6211cc6828d74863b07c445242b183f21aac422422782be1bcc1c340e1844e0ac42b980e1180e14c49eb4227856215cc0708c070a62073c0eb8a8511d103862b985750562327c29885770af203849df836d09920c741138805001e23a45aa8461119a18ba264c5750aee03849df85730e710db62ba857701c24efc16585730562327c298836c81c30b2c2b985750562327c29884c901c20db6273921709ba4bcc2e581b281c31d643b0853109921ccc47482cb039e075c6ae836d035e4bcc2ca80e08993130c29884c9100a15cc2ba87398562327c273c73909ce064442b8d9d1bad139e6b7828109cd1ce66ba8d3d1aca09d42878de489930b2c2b985750562327c2bc88e916aa1a6c264831d23262334007801108c23784317cd5f0a1e3592264c8e90ec21d6429887390596075c264862f03220ebc1ee44c9856215cc5aa88e9099223344578d3c919b14c40cb88e2915f4f0c69b462f8ae615d4158862f193d20160e781d7063a06ba317c8eb09cf370c2878dc886db15cc2ba82b1193e0db446a84c509ce143c74f82dd1c51139e75682dd1c550db66e1850f1b924fa426288d4856322bc466857509ce0ac447788e506de237a158c4e7119a18bc40282b118d22b3c1b68bf6900b14c43b0875915f118be29888f089cf14c40e781d709ce2abc2ba8579290a14cc31744e78af2139c2488c0089cf15e427388050a665212402c5750af218be2488c8a89cf) (q (ReplayFast.packedGroup 6 0x568407782af000a08b428c400b855e015c0028519001603446c381ef045b133446a41efab4202aa0c9ce4b189e3772005c0571c66362400584e51b6a313c70b400b80163622070cd311cfa10dc749405780ae03840abc2cb231903f600691e481c3015c70b82eb00aa0b2c04892171cfa2b0c2218d3080af001428c8091099e015a068c005099e1462048c005099a1462043c4d91af9015e02b8ddd05d635f202bc2e705d23692005c00509b21462002c0e12872002c09d8087000a1d642b985770ece0242005c0d109a200140f78193010e015406880fd049208b43d48e1f01de08642dc85750aee4efc71f80d7270e19743b381dd04520d2433382cb05860e4c70284090072055c68682091c6e518c9be8807101e38e43e7805727720984005422d83de001404380091a9907be04380d11c3600143b381dd010e034407e8229069201540c982490b7216b417393870f96033c3d58de11bce1764333866c81a3021c02a81930b7214c40f7822d04a608bc07782e70f52137406888bc845f08b40c980870156002411782e91af508be0438055032608b412981ef0ece00143ac86f50b7215cc2ba80d11cfa1b340a08113022e2a4457d8535160108b60028d4d010e01540c985b9000a07bc71b9463101e1eb4159800883df0014116937d03de0cbc71c41ef810e134c055822d26fa01540c985b904a60b9c32f87a9270e1f2406b886107121b34340871903dd08b60438767000a1d6437a819302ae01546868d3105d21b340a0830d022648d20c9c157010e00140ee87590ae615dc0e7876707da08d40d981931a2e05a4048c4d10121064e043832d01fa015400283ed046a385c210819709a238dc126876703ba08a41a48033045a1e9c3e7937d045e39840c98e2488430cb426883ed1aad0cb604382351c2e06cc1f68055000a14c49048e3709ba39f49f482eb1c4a196440e886b23fe0cb21c4c08700aa10e4749432f810e034a159c0050aee15d40cb803301ea0acc06b84c91c3d0cb69f7832d08fd08d61f6808700aa00146d88dbb09a2377411a8d3d0012065c40e82eb182a21c2159c00501aa03e416882df1c9508be002876703ba0d241858736845b03d407b80cf01aa035c1658de129c638aa0c9c32d1ba9055e04381570156015400284d30326110c71b4193810e055c0558573032615dc285811309a6385c26a8055045a08bc1748247888636ea117c08702ae02ac26984d5043a0152116c08700aa0504366821d888639f20c9c087000a1d643b384d50de9055e0e781dd00d600140778169010e14c42b981d70ece15d40ab8ce10325055e0e781dd00d600140b4830c810f021c15984d3000a08740ab822d1a59055e0ab82b309a60874117824707120cbc6c881911b0609ec69b4389810e34740c88d0704f633e2197c005027e38ec0c88e0504f63532117c21d010e0acc26984d1000a16fc11687191c9604fc6d2422d9b4204fc724421d856613443ac87610a621ccc0e781dd09a6001404381690ae6075c2ba8193835e2a320abc1cf03ba0acc2698005010e05a426084d10a7614c43b087590aee15e47418d951c7e348409f81570e662bcc2108af682af0acc26084d11d5a1c647544087856613040ab808727ce3722043c08702af03841598419082e0cbc26084d309a214ec00281931c723a4c6c78e831be20bac01c8157048a12120c9c0e10566106420b832f045e08740ab822d0325087601c8219000a1d9c0ee8349056613042688e3f11ae3ab46fa8ea90b86091438c821d04fe1f143e587c91ca61f3c3d588611baa19fc340838904ea19541b08e2b1c223a641c980cf059108be10c82b309a208ba197c05d249a141c040422d856613443ac87610a621ccc11682811af508b606b85730af2195c1798e9d111e21ac40f832f095e14d41164247856613443ac87610a621ccc269853b000a15dc2ba85790a1e32fc66984211c723a4c6c782eb0cae35ac42d888e810f0acc26887590ec214c4399815727ce0acc269853b0a62073c0eb8dc1035e18bc043419382ae0acc26984d11d8236849f38dd71d3a065c6ba415783261c640ab93e71bad064e0ab82b309a21dba0abc2b309a2064c15984d309a2038420b80050c2204ec28381571c96369417380d7270e09149268e0282af0acc0708417000a1c6412380d705e6055c9c38d4d048a49346a04247848e0aca0abc0350cae086415984c101ae0bcc0ab80f88c2315cc07082b30aee142c36385750a62075c26981cf035e18b410c820909a21064002876b03c207743b3808328364f1c28b80c306921f043e382cb064a0ca4164839305421e843f086110fda0a9a3d0c86b1a061e9c3d082b309a613446d286771af51f8615984d10a761f846bd8e1d04f63b023f0c4090cae1c643e18e8f0bc237fa3e3c2b309a613442b985750f320b1446a47c181c214c42ba85790b4655523ccc8ad0a7214cc592476fa7ce3772368d1ab100e47fc06a865927de17048d5885710160d849b940318da200ec0188cfc8da336340168d168cdb3a640678de7060e0b1232ec65d0cda361c1708d888cdb0b9c1768e328cbb36c46be82e31b69176674c80f701ae232a272c4e51cba0b5471845bf9a621c6469641b18bd21822043c5770af219b45b3404d989e06ca002c04d00aa0014114847e809b001402680e10a62) (ReplayFast.packedGroup 6 0x19a2116c0050cc1089600292e4843b0014940420d800a56c20a6c005029907be0028f5e83c700149dd41e1800a484a0eec0051afd073e002866a8367001499c4191800a16ba0abc0050a3504f600291da81f3001444440e1800a2242069c0050ddd03460028512818b001436b40ab800a4772048c0050ee1021e00281e280ab00143349402809b4694941402f800a227c216400b800a30f40599375013a085406681e30086476c0948080801300b40639552800b15e4017800b000a00249fe804d01a210cc6c740058016001470985188017013401d802f001615dc2ba8579086610fc99f805506da024471c8e930b8246ac368880f1016389c3d68861277e3a0c06b865701f219f4363851480af32445328499194d0136112802f26fa39840268e7701a607842b981cf0af2355c2378281253e56446dd404d9aae39dc0c88d80806316742ca8608805f001428c84cd000a146426580050a32133c017804d069a07743ac85730aee073c3b381690a16021c37a402f806201341a6800b000a14640ee87590ae615dc0e78767005e094404884cf099612fc0b4850b0d8e1bd429d80e10b864dbc45f865703dd00c60188d01000a14642658dbb048e015a026c031000a1464026820d00620134680844300af15a402a404d809a02ac02b80c501a2104c00580050a3215cc2bb8443086e142c02a84cd097e04ec29d80e11d06363c06b8856818b1bcc39c405780ae08946ab40578502015a055ccf9050234b202bc0050a32132c73b404d83ba073c68681b301de05a40028519099a02aa018c091009a00c402b8d0d0157001428c87590ae615dc3b3850b09961bd471b853b086e38e2018c091009a001428c87590ece02ac26584bf099e00c409e81570dea14ec070821d018a363210ec6c7001608747348a750b7639da10ec5c1116607be21b8e8282af001428c84cb027a015c05581e1039e03340ab80c71406075e5068371140d055e2208d56827b001428c84cf099602ac09f8e171b1a14ec062c4371b1d02ae048804d0eb21d9c05586f500ae0c32055c0050a32132c043c53b0961015e02680050a32133c91a404d809a02ac0488057061e485c0188e77010e01542d980ab1c2e01342bb85750af2015c18792171aae39f49db8b030b22164c2ca800d001e00442338e65011a185446485790aee10c4730840901ae195c0518def23ca0a446c04057800a146426584bf00ae39f2055c08700aa02ac2218cf88157021c02a813d101e1eb405584470322021c02a8403000a146426684bf027a201c06288c71016218440787ad0b6e385c01d81570016035c07d8665031606547048e8b061e551c38983e6818b03146988d211a5a341c32b8838827b110c90c8d2c8157021c70b8055000a146426684bf0156055c06b830f0b6e00ec20180c5001615dc2bc80fb01f2079c0c684431a6233a46968d1d0cae486430a84a5100e1f0c38b8715041625a409e896282af001428c84bf010e01542218d208157110c055413d88fa04f2055cd131a62348491f920d115d021e90486f3231a0c3c18b85cb009a001428c8575039e075c0d685730eb21d8439a85670ed6078492680cd08de064423940579c9a36346ab8e7710e639a2005c0570016021c05595a100a902ae2fb80870016015c3b581e10eb2073c32982ad28660332043c0050a32133c02b81ef010e1bcc0694087810e07bc02b80050a3215cc2bb850b0996059c6dd84371a01021e0f78057043a0bcc055836d044a055c21b8086843b001428c84cb012207bc20f8057043a0db4070421d810e015421a81ef843a07bc29d937d00aa055c1128443010d089600284cb0a31087600285191b8214ec9be80551a02110c106c4cb1b7507be0488d8f05e63a4a0abc0911a620bcc67e4087812239f41798d8c80170244043800b1bba397417680d11b49021e00580050a32021c6da82f3099e3622043c00b05de0bc40688d7c8017002c165815700aa4c3c165821d158634c2005c1571c2e0bc46a885750aee015c026800b277e055c70b82f11ca6195c20480550b6a031416580871c1208340f787c3100e485c72692191cb507be30b8e5a810f055c70b82f10596021c90b8e4c810f055c70b82f103223944046803300aa16d41659367010e2b0c689408782ae015446388070aea15dc02b804d00164efc0ab8e1705e2394c06b840905961e5c1058dfb06660a44112400b801638841788d8480af015c16580911c96021c71982ef05e236c46c3920f1c2d021e02b80911c96021c6d882f3036703446c3408782ae015c0488e4b000a14640438db105e6133c6c3408780ae15d42bb800b1c3e4efc71f80911c9606cc71b8e49010e0154062865708120b2c6a69219100e20e470283932326003c00893b08367015c0488e4b059606cc17992171b6106ce00281ef0a31021e04880571c96002c70f80050a3206cc04341ef89ae361a0d9ce490b26015406285750aee4efc71f86570812385c2e88e372356201c41c8e05072620440c9c01f04d9021e6d882f31b0e135c2e9400b80ae0b2c00582d905ae0b540438da51bba064c0d940879c36463400280870a31002e00582df03de024472e41ef80160b7c02b81ef0122392a0f7c00b01de0abc0028519045a50cc00581ef0b9e4eda0f7c2df1a6207bc02a82df043b0b2c90b821c83df)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1af404848db8eba0e5c1a348d787c6052c1ee48d5a0fe419416f8fea887b10f4ab284432a1d234e002842a919f0d241a582fb070d00de1f18567097e00da056c6b906f202b2466c78904191e8640b8221001a1e82465c359172910f67e68fcf087a3b42464c207070a0ce404348c781da009a462c70902a1230e57686bf02a10d561aa8c7e917f126462f422f845e137245ec8e123c122de3868150915f40ec81584431ddd22b639780908a37146c1b08c268b0b1614103489fa65e03ca44dc30d08591af636086bd02a104a6143802107ea098c1cc8129010d226613685a305911b9630f80908db31b64372809089e313c428548918732021a447c6df0de20242444c66f0e2121d643a8f4b08663d2243ac43b088244d2439cb6109222dc2436c3d315b5219e220911e90cb091c191485b9e6e443421b910e90a73b347dd84371f79211679b8441221913ce03384f290733c7c22090dc904f1a2c2854825899611c240ecb4907763122409c1fb0359204621f910c900b44f443247e195a603ea3e7c3d316591f26a2794071eb610d47b047c7a226111479b47c1829e056404347a7802e53423d0c59104811e6634987718f121cd23b7d5a504d91dae27c8f008ecf49b42488a508ec31d743a986f48eb31d6477e844521211d6621f84411e0d1cf69f883c707922c7209cc139010d1ce60fd919a8e6f445c179900e8d1b1a3419447138d660342377c87f07091b5e21c909e8da3054c0b180868d030bac846467d80b251f233dc1fd0cdb05ec0d7466b83a6076407645018a021cca334c53d0aed0d561aa8c2a8cc30f9ca2083248cbb0614295462d893a18b232acdf70f4d18be0c480868c5b124461d462b8b8600e49d9461186ee00522ecca37147115ce45b8fe287c3073c1624015a5a62da42f2860a8017132c1f080cb002a15cc09e875b0ec60fc49d484d108e21ccc9f3800b0c223f242ec8d431ae209d469c461187be2a141f145d987623e2c13b8e188ba3124c2488ce28b7f124c5ae45b98b72124c66745b99822127460745ad8a4a15da2c7c5ad0b1e3f5c13990ec8b1f09d41408fac8ae707542e4858f0ae61d742f2826108c1163e3278fee8ae707542b987530ca20984306457383aa005400b93a9012215cc23885778c3e119a2b9c1d50b1e02421f0c0430106058c1f0821da72608721f0c51515ea00542e4860b0bca15dc04195a507c2193c3288505002e4ea40d58573089e1c0caaa45738e2615ca2c7c52508e115de00a85c90a2a182c2f295a507c2193c328801727524764aaa457388e2149438845158a0e020a287c22b0ef60d5c7d483fe889f113c66284951501113e24f8a7287c3236c04141278a7a0152053c3f1014e024200ac4c1089e132c1f08127251615cc2d0859b023e010c04082012752371400a444f89960f84093928b089e372c25385730b42166c08f8043010208049d48015819211c400a8cdd0a29113e227840509960f8402193a9023e15cc2d084d1024e17542cd84a72516020410084710192005423380f3013614543f28dab0416374c30b8dd90cae143a28ac153010d00560c2852b08b21d8c00a444f89960f84021811f0ae616842688127251617a42ea93fd1b7a428484d90490416113c84b909f0982426420486570a1e185c23f905a889f4a2c824820b2142427c84d844f09824262287c5bb0e32214c3e1885d10d618ac33d86492889113e2dd8615080e143c32b88530b1e204c412844e87c3132c9d4811f0bb2010c04085730b4216fc26881270bca178c2e893a9023e17642b985b9008602042d085bf024e15dc26085150b360fc4151826907c21d8c0ea935f251614ac3cc873d1ca915de08f85730bb2010c04081530aed176602188db010116e626580432752047c04085730b4216e42dfc10d113116e6021808102ce1344093928b0ae617942f485e30b42167408f80430102224c283860d0b7e16e409485d107ce2e1c16183f10aed17460ee83dd0e7516e600f85b88b7f040c2dcc2c5059a16de1ee81dd07cd16be04d84708b5b3e5484f827b20b515e682e8f9704f642a2093c4d10086020446d80430102059c09345778bca168410080c903c2021c3db92070aeb060c0bf8026824f4ea408f80430ae616840408113113217942f4859d1126049c2658201232e1944064832506521b2404383f10ec61ccc1f1412783b6049c8cb81e1064a0ca41cb82c88ae7010c040850708c115a62e484db008612922a8ca23092a127c5dd44f389e645c229dc09b08c9146e1ac8373186d04be09780ec8a33072c94d451587e22fd41fa8bdd17fe0f7c1d9825f1c0e099c1348d4f1cb2003c2c98281232636ca289c3f30256021a272c1fd036513662f3942489932e1c43a8fec896311048f944a58f7a53a223fc0cb019202740798015010204f40c3921c88fb11f424e8493144e1ef45dd447d979a28a424887bd177911ce91c846e88c3172430540bb81760a82218c29118791086019819723751006065808687db0b7c9f740db807e036a098c131022a29ba1c4c0bf23a50db623184610c3e14aa197c0e70e490cb68c28b7b02820d6c5be4005800a227a186c0050aa10b5e002889a85ab001420040db800a036a159c005196d098600291a882ab00140aa4095800a0252123c00514f508d6002923c81ff001407f422f800a) (ReplayFast.packedGroup 6 0x9e47dc447f88ce147c23a443d887a11fc44992090dae42b2449c47f12b60324a099451042233b402085910b264b3c4ae8c3d28a609dc449880492d7026c0c2846688ff11fc7ab8969a41225a484e84451dfd25a621c843b1e0d11fe064847f241223fe4b48c3d11fd25a62c78439127d259e2c9893a88ff23b467680410b22164c967895d042211fc4b18965087e439413d8fcc92cb3f5413d90ea92c710e421990e704f63f3a449d4331126449c43e86d102a61edc66e495d80822b0c237895d061e0bf440294b11075257644991a091832304135443d843210f42c7843920ae09d414088ee887b25740648c3d11fe10f24aec94112b7256c8ae84451ec1256e21c843b1ed9250614089411dae10e47694941888a10ec7ea493b904a107248fc2190192247c47f90570872163a48fc21904ea0a0447788ff918209ac2c988f9904a2f82460c099128110f610c843d08de032c06488f928a209f413988051182514a47cc219087a09d413f8281100a2304477c58f08723ec2460c8f9283624ec285861904d60034893859b23ca22cea9c83868a4300b4459450f8c02558a236c37506de2d2a182c3e707c60bec47742d58e520f8a133d41b0722233a055c30508ee47a4a2d826708da180c30086510c9e0a8c2fb8521042248248c69197001a003c00880452592257437386db0de6098405582d50692091c19183b111fe3ac40fe81af0cd211bc28185312992520c91d81f122be30cc5f18ca900ea143a360c61f0e21148618291e928b6099c2368601054603a421d84410b1e1c1c2f684d30db61bcc20d92510f92560cab18eb10a42214446083591231148630186010ca2193c05582d511fe246c7e4430588da0c1430084f91b4d0c16133846d0c0633b49f2858f001609a6219870684cf11b4328864f0546099c9f3826884cf11b437982a30c9e19442368c3d192a099c134d1e9042a180c30086db04c202ac310826884cf1944327800b060a30f42378601042a180c36d80ab04d2099c310941b04c214243f28e471ba609148af43058c024fdc10a86030c021b6c29080ab04d2188413081df060a0a048e04521842a180c30086db02ba02aca0d826688db0a8c2368521241246349f385cb232e516c006800f259225744ad86c105fa4d3c30546c1a7ce516c2e583490d82182a48dc91b123e2cd41de8b4c92c309e47d5495da7ce516c10891f70fbe5684912887512ba10ec220914f05063f324aec95d08663c8c7ad827b1da125767b082831da5256e29093e7241211b44acc87d070a2564220911f1f7609ec86e49599e3e3d144abc27b1d991486236852101d2255c3a184410e0d255e236852112ab15740744953804611d22aec43b0b1d1486290846d0aba1c1c219858f10e7179c27d8da68abb002c3a185688a434f1ca0d95a515ea11b44a682a325a2032406586510c9e21cc9af85530c9e194423680cb01920a8c968894d15ea5694a0d93c710e64d7c9d487070a422774219858e8a4318643e4838707e61b0c09b8c530122233c04382b71f92148441d855d031121ce1f9850b104e1b0c09b868b18a60244467808706020bfc15b8fc912a61c4441d88a1252a21ca4a9c7030e76158c0c4494d90fa0e143e4446d854611b48cb800f2b4a09aa236c94d08da080406695a524d1248e603879d17ed028e20280a288db253423682a3124525465cf8bb11756477c5bb494faaf62b52491d5a504d209aca438017019a4eac10288271246142a4a6c46d0546032c064894d0a2656949f6494d85465694a0e4945928a3e3c141907292973b344a4cef905023d124a3c27d1f85251613f82811f71250e140911e88db0a8c61e8c952b4a09aca43800f002e48944a1945b019a0814100887d070a25142e4860b083a1794236494590ce214c140940e92870a8cad2826904d6060c1f8948712831b44a0d478384ae09443c1493f9f3209ec82f493d9b46556249dc081283604f41cc8266904f0e1c41349398d8604dc1a482fd18a524de27d8935885210ac2c89394926324c4141827721c124c688a827b21b524b611088170b26003c2314929952a2a641b38aa2924f10a4215859124210cb6196814106e2315a3e4d5750f9209ec9b047c99f1e09d47d3443da11e1f24140843c924b0c0c1878346924704dc36182b7069524862f286c48fbf08043ef9250923f0ecc1e48b3e923b1ac4549483b907631141de8c6a90e72ce448d849110e60f245a1491b878e0f4c1dd8c4c922f09a4133859b298524563c58734922708b40e7832692230f041e683cf1699243e33783208a37380428d9513159d146e28d8dfc921b1af41a3490b8d7a2f6a483c3e329960f9a482c0992819240e0388a2a84cb09941c986bd069508be27d86c5045a08ba0edc1cd03b605a247ac3e711ea0f8a480c09904d923fe30080a701a20f8a45bc77d0da917162e085c52a4e42c2384c3af0e1222da47ec5c7045a1a8a3efc10f0fbd23ee1c981b706da1892462c2b707c5049e0938090912302bc31a486790ce3d12055c3f1012202ac4624107820e009a25ac4b501d90256448809491f3054c3688399012923de1ce85211a3d23d617d83ae91e314e45a2446da2a250fc23648ef8e1e50c2476d3df28f64272475c8db041923a661783ae91cb0ebc1f148e388aa468a470c005085d22b639588ac91bf)) (q (ReplayFast.packedGroup 6 0x8d24bcc47726ad25dea17873492eb10e4887497192e20944125904492e710ec88749719df60914788496f92de25c484482511ea125c612982571df525be889907304aa3cda499c9331ea2092c864493384ae0934788410f821e41cc822824d2111043e4998253048a4322080c10f0202009a0bfc17f0e4925b6904952e92d3194c31b86390079259642892d28947128c1f349639092194a4b0d45b06912576289809b0e4915d61f8857492b73c4c1228efc92b347cc79c49518a161b0c8a8494d899a11d24a0c82312d91a1e3c786530c6e18e434388488fcb53644a045f18fca17c24a0d2d70b55046e33c86f9023524fe18688e08cf719ec1ef493d8ca6472498b493991fe0e1249bc15b1e1d19a68f280170cd124d610280cc926742ec12491128aeb02042ba86d0923f244459083c9165524661dd8b20922f0ecc1e38b3691cb0e8c460c0e70591224e1d983c7163d14ee1f98391004e021c073834a830b061429d4891a8b64942420cba906ba30c23efcf412252095483c47798ef2490a0f7c1fd23d2516c23b80cd03de22423edc47711011efe090874c8e7f2a7c5d18359171d0e761ce83e302fa481209cc13d02710afe3618137237e52840a890e3057e0f7a0b8c1710e7e0d8c1b58ad88e7f1cfc0a047a7808635b23b6d2ab0a151d6e85e9075049244723acc24d04a6411a39fc37506e22aaa32dc73f1f1d173e091874c887b048c32d412f857204ba196d1850659108e13888310e690eb63488dec85471e2c329875f29c909ae2668734843f1d6c3b686528157563422284412239013e21e80ab009e1e3c3298b890156013c3c786530c7218dc8e4821f10a20a8c21e891f075a1d6482b40678fb6413a027c067009e09ac8fb8937087909ae48c804f80ce09ac10f80ab20ae1d64055821f00ce09ac82b8851054610f42f680c900be2e24329875b0f16059c36880790f9221044b788231f92013c126873c84d7080421e82a3187a325413591e911c909ae1518c3d192a10f413583f1122d019e0558851054610f42f684230b9e0e141c382fd00ce0d2a2e7c423043e02ac42882a3087a17b42e7887d0692019ea2d806719fd173e904911f087e44ba211c21f015610f43d3842320ae173c3acc44501d1173e02f85ce8847108c1c287bf28b61d623dfc423070a0fcc13547a78156108c1c38385043e2144151843d0bda04dca9c82770eb302ac151843d0bda214447f8afd122d108e0558851054610f42f684230d160d2403385cf993a194c3c9850a8847087c055894d10fa44bc21184451125108e723826a843f02ac428843d0eb224cc3d3821f0f7e1e3c8e486530c6e18e41d6c4230dea1d7c23b91e928b64824216800d03de205c581814b075a1f7a211c2110b9e1a1c110421f840224cca2d8759087a11dc8f48005019a02bc211821f23ee48243d380ab085a4bbc2c886530f16088423b830f05fa4fe41d387df923654ba211c21124a21f7c21148518eaa4dfa3dfc759087a1efc49a893328b61d6405582a3087a17b48e488510eaa221e1a4834b05fa0e1a3dfc7bf110e24cca2d875901560a8c21e85ed23921d54428834912720e1a428c7a712661d6490489588f7f1e9c499847723d2516c3ac80ab054610f42f6800d03de088c40b920b12720e1443e88c10f7e2142443c7a712661d6490482a3087a17b42168591044224e44ac47a78eb2482405582a3187a11bc64a91c31a7e097449991e9042210f42f688e5126a08141008939127a1e3c44386530f4e226a49ec619070a2544a4180752b1924ce3ac8919887a33b402085911a5d230649886d68eb31d643b287570ebe1db431c863b123224cc7c5847728b610f4112802f040213e446049338eb218ec21e82a3123f534400b92ee92331d645c4843c91830a8c21e85ed119e2532412c3e307ce0adc1d747598156194c4608759104a3a9422288ee904b516c05586530f261e3c3ad8755054610f42f6825d187a325448b88e5040223fc43e83851de620944a848ff869233dc1a548e588ee0334017859b24d1224e43e838512951d66460945b0f261e3c3aa80ab054610f42f688930eb2097461e827f05023254237952f122e0e4c1a5823f127a2542460c78f0f161d6c3aa843d0156032402f826b1f16224c021808102ce1b443e4884112dd09ae21e805f0192032c1518c3d192a4fdc215859b04d5224e477843f0e0d09ae13580992336506a21ec0ab087a256c21e80ab1eae25044b4443d815610f432986370eda0a8c44988ff24120324460909f0b1e30f448f48c1a412230447248ff912602ac47f915d087e453a47fc893015610e489648e58872415a449c0ab087a194c3b6889324120a8c31b88e4912723fc05582a3087a194c31b876d0ebe1d949f28919059e2b0c0a58893109250cc17e895d12ca201421f828312c1246605582a3087a194c31b876d11c9224e4728219112523fe05582a3087a194c31b876d11fe482447248ff81560a8c21e86530c6e03243b688c112c523be49f827505023ec2472c0c911ca09d414088c111dd239647f88ec8047008c285485186062392420c851002624cca50835b123110f63c9878f0f161d6c3a9875527ca02ac151843c84ef3f24420827704fa4182133c51704cd25be03b817712db15d41f140fd8442205c2c880fc92bb52bc69f46d79f4e) (q (ReplayFast.packedGroup 6 0x10741c882a10b26268a0a4c60d13a620143ea88ec827309f47ef40e194464a4429f84cd064e0adc19a862e81b7142c1c383850106013c30680c9283655c44f8945d13c21db42a980430b161d5c238839110fe0a842fa923880ab052409c87890d2203841bc86b90106013c15380cb01924f1ca0d95710dfa015475f85630e45015627c87890d220de435c88cd115a015437f92b501b60a842c584dc829304e43c4869101c21ae4041804f054e506cab886f309f21cec39a84cb0abe1d7c61f94170c86052206dc03f01b6056c1e892ff058d04e607083790106140c02782a7019603249e3941b2ae201ac09c83b107ce139408e81d10266064431a8369069a279c8d289cb08c904e607083790106140c02782a701924f1ca0d9571069a1bac37986f109f204e402f87a7149648a478083391b4e190c4fe808113d608342cd8d7724ea4ccc1d085310992173c4ff83c313da306a09cc3790d72140c065804f08e6010c2c5802707220d2c09e898912f5038604180cb01924f1ca0d837f0d3203843c483eb074a0f5c37e818909f204e21d2d3c701060324065804f054e03841bf814b146e0fac3c48699283655c4193819102b60a8437e83a50f3111ce997827722ee11cc4cd40e186fe1a64041804f054e0324a0d80e1062219cc8c58a4b111d19ce1bf80e105f60c4404180c90dbe1a64281804f054e506cab8932f11ca13042c5888f0ebe19cc2eb841722ed2396041941b009e0a9c997850314c645da070c083019603249e384f902721bc41bf8699009e0a9ca0d80e111ca292c914888e91cb0dfc34c86f10106032c06493c709f204e4070804f054e506c47284d3111e262614a827691cb020c02782a7265e0dfc34c86f1019603249e384f902720384379850313121a6404185030192506c08b89f7052a223a070c15b01c223941934a639336272c23749898106013c153932f13f62012447c989111d297e5258cf30106013c15380c928364fdcad4859b11fe533252acfc7228915de23a846f0a3a15da391c75f052a0a6439a872307b9173e39e85ce86730dfc150833909ca09da525c29f2ad527de04180c9009e506c4fb810b22ed28de3c49261048e038404882a10d6e0e7c09c4a23899e4a424f5c9eb085d27fe3ce849d17f5173e0358a9516fa173c5c049fd8106017c3d38643085e104418640f1939e03c42df49fb93f631ba4bdc6f112f6223a4fdc5bf079617462e88cc9093a33123eac27d04fe3f7a12dc7d504b527e632991c929ad09de7c5827693ef166c917840c93eb0e6c1ef4149829203424f1c9e3055927ce02782a68e4752a419a8395010d132639184c893e3154c23a49ef967a2d2a4f6d587297127ae903830c93d335dc8d249e7a9b61d34525498993120a824f2c04f13c74b2c15249a183a226820d4c1a9034a021a4f0c7550d861db24efc72903c5276e39f8b91092e26d24c9c59124dd038e0718992903b2cec40e443d9956319c572843d1931276654b834f1531275e0be83689103414c83143698a9622021a9c36906a5052611c81488c37186c556836f17ed27560a085ff2af9274ea998bb30bf22ed21b1c49b08c90d461b4836306a22ada37ac7890de91b965688ad7092e2b5230dc36906c62b3a24dc61b0dc9126624c849a93a32ecc24e8bb0939f53b4577849115fd27363ee87bc9397186c30f888e939354dc5d94499a3da298c24c8c8e807b00f442446718ce234ca494c7a70ad1190e99f8da70c8619020b8c171125227241b994b4939333345d349c7919a0dfa4e2c3d3078e2ffa4dcc9b91879270e2ab94f491bf0fcc46f49c186de0d5c56248cb9196263a4d6c26d120a064469347e995ca0dbc63344738b36164c2d184728f371e6c55089ad17491e6e3f4879a937b166c2c986089377506c28b87fc93734cbc06e48c58652231419249898c424ad44c4826c89372984646849b194926de6bb8a3b26d1028e04586170145167e2cf8474936b2a745c68359174116fe5af85bf16d90fee1fd8b8a87570eac5b985ff163126ce3ee848c935f33fc28586c3282926b61b98bd293572d5c6338ca528ea32b22fdcb570bf62d624d4c1c9119d269e6578c6907962d624d2cb57195a0f2c63349a391fe09b24d0c1c90359029e3c780a6917704ac45d40ff83f603fa449c3c1112515a62b4800a8dd30c0437448e58cde23924cfc303072616542c990f704d917c611485f0917f293c45f8c64911b22345d8499d86ea295a338d1bf047219c2176c2ed05de40622cfc59f08dd11fe23f846e933711bc23389998a8e11d2364c3250d920ca246ec00f11b914ee1a486f3119d0fee8ea83fa87a3505429d43c387860f441e283cb164d26564ca8ad517f20da45d14995932a0d941b18a9e932b2ac41b78b82929f253c4ca490d921a084c1a1499786e62c324a7c94f06de0dd463f499597462f3c1b98a9e87a32fe41e88b4687872dc464083c3183d1ff6a5087fc90232044889499381ce021a1fdcacf06ae2ae2146c28d07f526463c786f4931b2d2c1af8b2c931726344c5498f90822b6a465c8cb154926365cb83cb076a2e724c5cb1d16162c324c4c3a1064d261e41089149187230c04843099042034a022c0450612205a4c2c63d0479260e19283d7059113961f384e507bd2606382891492ff3bcc90480aa92fb048cab3497b8746) (ReplayFast.packedGroup 6 0xf741f392df03ba492427d8920839b0b548c6864f01a2194402781cd054a0cb4969875d122a0cb4345858b0d62127c5168a1f145628941588a1a839b46340e581cd0d4223f42f39309091a223a16ac64f0396038415080d102b207ec0e68651009e193416a86cd0b96465c305800f0efd1b36070804f1a4e48748d2846f253d0b5635081e307360b52326c1cb01c20a840ac81cd0c9a1b342e59197002a182c00785e703c612342bb823e8d9b0ca418f85c70d4200540f183a127ea08fa326c1cd03960a942e591970c16003c2f381e3091a23da31ac6d70b3f123494f456f821a302c0b4421f843e1934544421f878e21b20c4c6cd0b6a14820b9c42f11c2005c0c4416b8f2611bc8e48851043e226c24d80170b3d007600e816b02e503462b7876d01a115be2b7850301a1075e0eb86348adf03442b7871f09ee2ed45cf8a9b25d22eb23ccc4331dd115be38f80d10f2606442b785cb232e182c00785e703c6186441c456f8e3e18642b7471f93e2034238ec78f13c9034642980d10f1e258c42980d10f1e013c30289688d0f1c7c899871d225519361e48a9287870e843cc426f809e1814343415790ce127c1e140d190a61b6c327878f009e18140c8809101c203446ef841b039e07440e481d90fda18840ab40d190a6180c02786050c02193c36d819101a2029c1378351231a0f7c152426f90a609bc36d8603009e1814327860103220344053878f0dce024443283e328fe0fea137c78f0c9e1b9c02786050db6029c0c8809110ca03841379197001e4ad432688f78aee4a7a137c6db0c06013c302864f0c02064406880a70f1e1b9c048886507c60384a3f87c9243a0a4c137486586a6465c296801110c90d4e487835290cf2844a7c8a1290a72474429485b809e472494f401da23a007479c4853815623dcad285cb009e181457a81510bce142c328864f0322465c461800f1073219c429827b10724ad4141885a913750bc7ab91c9113523de47b891d8a161a2c43e49138e0e110407448f781560a942b7864f009e56940c8850b0f9249a42a891a3091a4874276839b03c115be2b7957691cb158453742d985b20bc480148cb89724e121c4c38901c122ce29b8cda914f133c2668328911f162c44644e78a72139a440c98306511a26344869b02a1212e6ef8350876b3d1c1798ee283af075c1b7899c84cf099c1ba83b486a70c849c7832886a30d441a993768897527422546b1979e2e8c1b38b82876b1ac448e8adb076a2b32133cb3d04cd1f564c789c111951e6631087108f0753747e0477fa56a078a3bec0e10ef302cc49a4429ab5210a23b9c0e305891db607087478f264b2a39ecffd1efa09ec81047378c5e09da393c23701c11c8e6588a2a8b17162c15246d78bce23822b7c9590ade0a042208ef88d8b123405e92c888531a2c2148a7d0bde0d22339c6470c9b02fc1504635940628ac1b98a1e8a7f14fcac4825704963e8a1d2c3a50f9118be14880e08beb024418686c48b1755dc4b8858b05063b141258f888bb7038415680b30541173ea5992228b17091412882811d8d160e7ce88a720c50aa699782a88a8f151c78282451e2d151e128824b209514fe7e08ecd049e3e82239c9310dae3f0a152c945054a251c83e443d873e0622207c0e10166563a1fac5cb248904662a3840e820f046408341f38c5207cc3bf85390bb60f4c393877910961b343a3864c86a70d4c4ec43eb852a53421a8c35107d62aac1ab8aa887d70dbc1ae8be887a3431c83f43bf8fba19021d2c78301d10e461228ede86d3125c55d43398e6e41ca17bc5c908e90a9e07182c6854b3ee48398281222909be8d1929e84b71f74243405580aa2b0c17e8ced0082465c9048b0304320d34035881504de0e14041804f054e0a9467f94150d4a352c4e989c3100a269c4d2877d0daa220c12d873c854f015490489f1054b0154137838515860bf44d7426f80aa205402091970de209bc28180e12596056a137c6f100aa205407083f519da164c02091972412278c99780cb283633fc23f813c84cf27bc62583bf190d015602a819187ea03864f982a481b70bdc44082db05e6436202ac055070e0e1404180cb01924f1ca0d80db0d3e4a340a5850b0d8604dc04380e106220f6c1eb88b3115a06242c584b309b903861c2808301964a3428581370d860e1c0a5869f009e0a9c064893701c251bc1508a5f023b48748d240db80aa0e1c1c28083009e0a9c06580c92ae20d3406d851106220bec08e86c3026e13dc4598267010e1e5414c858b012223dc23a84dd09d6056e9979176823b0ec4041804f054e0324a0d806b0a1606444f8815b265e191c20f8da71e020a849a792b5023a0c343b989d3087a0ce46348c6104de2b3a19cd29707f22b9c56f87ff10f61c820c8d5710106010c26582670eaa4a420adc083009e01ac21e8493029332246488add25d2317a06dc055070e0e14041804f0c1a0a9c06580c92ae2036c361813709ee021c3ca80e10f4e292c9148a5f0122244c8d288190c3e517c0a840e189ee0e1409b86c3070e4f1ca0d8023271a2804a7a8189126e23fa06dc055070e0e14041804f054e032c06493c72836142c4e180e10eaa1d4c3ab858301b64cbc8d287a71b4e3c0423a859b05421194989826c81b7020c1c2804f054e0324a0d9571267e036c0a480430b16)))) (q (q (ReplayFast.packedGroup 6 0x28e3d48890804314141dc811309f6013c23b850700420c6c165821100f201dc11185910b26369c482818309f601e411185911b4e164c027821100ee021409d847508de12fc04d88e10e4a5534067860d050e16c4881832f205246448aa9195229a439c86780330cae028a197c43310ae40c2143c439087e3f348a7827b21c903b612290ce81d7013c283860d0f520cbc073c9d3097100863d483b908ee01e403b81d503a6074410080e1050e008407687b71282235c34f848101d6039c39788ad087a02ec19f886681d7044c27d8085090203ac26e432f810a11d423784cd013613841978480877311dc1ee80e101da0a1c01043ab9e020a8433990f285e347d48bb418587720bc2042c2010f5202140b4807900ee04342658505112a004e009892b093a1a5a0b4c10d02d2132c537408589c60324042819109c62f842cc85930b22013c03c807709f614143688da7030706148bb417f97260f9a042c4e3082e021403c822281e70ae433440db87e6144c071843c810b130426984e302a6141c27d84cb0a0a105c03c80770f52134410080c90322021c04284e1064a038c2d78026810b0214064815304020644043804f02fe01e403b813b1276026c07984a52a0a4cbcaa694d11d7e1f8c06d81830756401a079c0c902a608040c8808701360f9429380f287cb03240a982010322021c02780c301b60b8462e83e508fa0dac3e443e581361d5c98b86fd07c902160c880c9009e05fc03c8077040207b4321842f0b3a16843b98575243a021406dc9d50971021606d85730b06021413d88b891ef13ec99f44e384021ea4a2d816989a605a20c1c8f709c6060a48ac3c9078e2dd2487c191010d1c2e010828701c115ce13982750ae510f604c843c8a4f4d5490e826d0e16149a47ecc4111f7124c61c48f3840223be44580cc8f531ea4445c0b301c11ea6100816701991db61418f98897323bc82b417f8b9205fa075c0eb09710eae0cd85ff0eda23cc1d544b9842e4efc10084b911161c920c1d07921ea44a480990c10f5105fe95f856881db060c0bf40b983b203b405c48f38a6e14e45e248f1987a09da465c8f112bd022e874808b1fa120d64e2891e87e320d423243e187e20f823ceca330f3a28e241ec83d1511231e29c8a66848717c412148239046231a455c8f314c1224e55f956e834306847b482531e0919ae150866b0175025e04b89b2911f152c465461d8ef6566a14ec61d053916b604d85ac8f7f181402789be8d2f1814027892e872b0e5447d422f8eaa08ba118c2df046119a6100895c84cb084c3344215842a09922a6c54d0d2d108e3c48422879b557cab442cd86b21efa0cdc88f16de2dd42998b6a81bf0b8406f82cc83331b340cd81991ef50ee61e6889307722cd21e7c3eb012104561e083b9079e3132082c115020a009a447c8ab0a7214d466f46cda01e44440cb8fb88d0327a433943398c8e02fc44742f1912624645f8429d853a521a176c0c71e150b8617682e105e21a047f642f185ca0b8c7fa42ed86720bb483f82f11fd50bbe177913086bf1d5436641f783ee5222170c2e705c20ba4811435586aa26c2124c37106be2902014c04300523d9478182491e2923de6cb9038823f017408f418583a6061424440bda34a17b405e48e381721f748d148e183a612344b548df81721232469d01b05e644ea1f8c3f10581230e01380b911c522d691988d29073001441c41df83be10cc2208d18916744ec89f84371ea921be437843f08823dba455c8b319c9226e5eb8bcf0a722c6a05ec489090e02f4aa741ad83a6072c0d6488f874606ac043486f9eba11148ac486d893e127451448598c62216205cc0b910dd219e0718246834f22ac1c041a3834e068c043431d878a0c72432d18b24e2237a1d1c08707460a9a429cff121a520e627e842a8eff031c7c8476da6862f5238fc47723591b363ae87650ed2230a358d32f231619ca326c37700a918d68438fed032e3e422cfc10d24590e861b88a9081ff08dc09580ff245906861288257214d064e0d08c2e825318841d08193048d0346094850701a115be32780a6839b1e2c4bb412981a204a4086812901a207ec2b781cd2a6a08fa2c5c1fb185e06ba29fd19f08ad0f2e48b9517168105ae510849f176104a60b5856f025203444b2823e86b70f2c91d409f94c2027c5aa416b88ea27c40b5856f0252034442892d3009e0d6a0b5c12902d604a42b78f1b0a7e14c4068804f10a24b4caaf82832476263404f8a4106be295a2b7c12901550d9e3c589e486b71c8c24f956883b7076c0a08bf906b62fb21aac35505d60b4c8024355a0460b4487d434f93be1a8216ac005010e00bc05c802683b70d541a78367188507360fd856e825303442828128825b119405c848c8253193c068804f05aa04a42e589090c1614642f3859e8253013c068864f039a0b540ed812d0c0a4a7c45a91a30252244a0edc0d1039a0b54089864f009e04b60b48c2f0a32076c096863485ab03440e6856f05aa034432781cd0b1611d4237812918f209da094c0d126ea30f4311921d052604a4152832d24920e7c28942d581a2193c16a858b8b96465c484860b001e569428c85e7091a266a16ac47508de244c0e680d126ea30f4311921d0526229c094c90502521f0402541cd81a207ec0e5864f01c22bd415082d5039a) (ReplayFast.packedGroup 6 0x1d7c95b44e19d621ef43d3847483d71c0c2a1409788ca025c22f41e983ce07a40f58a06892f125c890843b1e85125e21c84451e751006009837e86eb25c46234365892e30a20ccc1990d9a3efc0ca9012828f0d7c359850a828715d430c80ad07f504d60098055010104ce478846e810304cc27c80810266013c8bb8013026a10a44a9413580d6013c62e8013139e31bc43e8c7d03e20ffc3ff87b12606050a040c1330086004c0408133026a004c3d384f922a1050e31688fc826b04cc00986c30d6e0e1409986bf27ee013c35b8c5d0eca004c4e780c302860dd423e4081826a02020a1c04f22ee105c67681330d861aec0a180130ed213440a3840109a61b220a3c6b709e1050e02781330d7e4fdc35b8c5d0d861a942b9806b0b72485c47d8013009e273c63781f118fa051c1798e2282671d04270804f0026273c637837318ba15cc1b285b9015a0d341b7861d0b7e245c091933f018601ac2e892890ffe1ec40a180ef02660174aa6847c826715cc0568013083604cc67f869911891876009804f139e31bc0f8804f122e004c4e791770e82048c2b9806b06de0d941b984e10b72317405685d10c3a0f243ff87b1028603bc45087af093a124491d853319791ebe027954317991d0602789170026273c0358c6f03e24b143d887ff23e201ac0278013139e245c63781f1258a1ec43ff82f900d6013c00989cf122e31bc0f892c50f621ffc3d7882b024633043a0940881e303c42dc4917996a335248ad01b087e407a076c0ed212124468d280e0921b482419248fba0f610e483b416983f605a2479c8fb11e640b247dd03f1f0e48241408ff491e7110421f8ef1207a23cc9f38ff491e740fc1408f868ad315cc2b448ed94ca282452792e914b923862a9850a8bb3176424a849f181d0eae0e581ae80c73c0433980630755237e96480d0868b41b4780834491a733b406848cb82660d0a343c9971635122615680e10c7a0a821dec687222e444438c9114828f013c4e78c6f09c2051a07dc03b1d7603ea08ac115077a2ffc1d98bf4877b0ef41e48bf0853b121c14e84888adf1b6c2b747598eb21d6a04ac1d103aa0252460c013070d22fe2e0867e83db07b481548b986062b0a451c8cb244d226608b8324912b22541b78375189522565658371158d1b96009804f0dc9224639886f4911b485c2e5928b0fc117f63c08371284d0b0e03a81f10f0a17f47d482c280af015c45f83711119219e00f800f04c602ea425c2fd06661e8241ac05d00fd1f8e00980548fc3183492680d08fbf15cc15647c18ae64b1a392d10b0e4a41c41408fb68f6f1ae437a47a986f21d22397c64f11bd01fe03f801301011c96392872f08823cd23b9c57318451cbe39793e722111cbe904843f220101f602f807c8e4b482488046fb8b96179c9d145699a7615a2200c0c908011b463aa81a685b30b6463d90188d1b1d546e74675870e51c41c24669921a09040684643809e493430dc08301a1182613595a901a117160388a208b6313b449f45af8b9206c22ccc7610e6506ae0e9817b0355163e0db9355248108060d982008a3b004c156448b8cb203543f042c386de0ffa106c791041a0fcc24592910f7a147478089eb11b20e5c6ef42c185820b0c00f93ae8ae715cc4ee804f09f218322c1d07512863eea2b9c5730026506c027860d0db61bb40c88583079e4f9ca2487c8879f4ad41e745738b06013c4de85730c1a1b9c009892927ce0644a2495710196506c9e38575135a09a22c1d3e7009e26f42b9860d0dce5124009941b054a0fec2ba827706420adc13645758c362e7c54d836516fd15ce02789bd0026506c27189291335159642581708a4b3ddc7c282751ee505b60b6928889c74cbc070426984d2163a270c013009e273c63783590c5a004c02789cf06b223eca88448f9706127c50d448185be4fca21ec16700a910de008801900fd02e60e980b887cb4ba45e043d38aca1cea1e1c49d16710ee62e4841c866b2d5c197c49d16a90c36603849d181103c6009804f01e10bc64699080850f245464383d3169509c6222915684d713dc4934087866a02c40434201854e0d2a0e7c1cf078602420f6c1951fa106ae48082a083430c3421740db891e026e04d80db0355060e8ad8f71086e45820bbc5a10b3218220add127048a23b208ec11d0d6104ee2e2909481e70a0c77d40eb8dce1832071c1a10fbd036e292846481330264071839f113102c604c839f275e0a9a010c35f09e9004e47981910192008428286d1002605da057c7550eba09ac97e4085903602148ac85bb22ad02162d985b522b501e6488883480ef01dc798843f1e5d01de222844121fd00863d4802104e201dc0ec80af016219d4064925080ef55b4010827100ee04ec3d484fb03da013c0ae8505010a01e4167832301e611bc0ad80e080f355b4010827102a601dc1f987b70402144c09d815d0f520c7c06d80ea80ef04ecab68079004209c403b85750f5205740c886d103061a34460831e83070b3c67683230b2a230209dc7a909f655b409d81ed00f2205c010815d0a0a021402780e1265e16e417084cd08ea45da09dd56d00f2205c28380210f52028e19682a48043028c01080c9022306443684103809e0bc2051c02102760644051811102061f0445186fa8277021467a80a2819f03a438384370b1d)) (q (ReplayFast.packedGroup 6 0x3fdc2208ee5033e10fc80f862d086640744ee85e70f8213fc350900f05c20ca4122848e83ab172495f419fa04207547be8281033d075680d8441122a15cc77241c5a92a40720cfd2091fd9065614c92c8831b1a64a8641838306063484682812291063613e82832161060e7ce8fe304fe3f2a07bc63b0896351a06ac5ff0bf901be0cb82f30f5a1e943e6867701ee01bc3154093804a11449d0408b87de2162044c3cb10e902160f49125107901de2f485ce80db15cc3ad843f0ae61e0a029c0032319012603980751411000e0498085009201b4001818d03060c540f64003831a060c042800324121bec8a74003a41202240298405031a060c001802d00ee03541078093061e0bf41658d671fa2022c04685dd22a506362208088830701b40c1871b0b7601dc0018089005a0b2c366848a81f7013c0098aa0810b0634165800300ee02240369209062e0214138819f032a035407d419f9fbe110c7e8418d80da060c18b9209010a01dc001808905961c6c32c802d0d7e122a0c1c08901260c5c0c681830dc645bc221915a8307063418b8093009210f437d8182831b48240368089062e11041418fd282430a7c320406d862e0c3c0369209227602240908443228d048618b830f00da482421e86fb116501b621e830f241221d4165830f000601dc044818d241217040cf806d083e0482036c659005a035490c86b710ae03ec403880b0e2e47fc43083ed09024dec201844300da51843329328833f4824044830f088244e20c6c0930112063422080490a810636904871082430224049830f088a1b8c89a86fb226d02260018077012610f4187831705960d3437181d508763d546888d0f0b823d240cf825d1d9e00ee01d84030cb2035435b921910ae03ec38b8715100e202c0f3818d23fe21841f6848126f6048497686ad0fe61fd43f887eb038a1d4419880890c2608c20cfc43d01261b8c187843b1e92075418b8f55000600ec16580770cb222c420185c11a1e344406a820f069a3c8430b91ab10ae03ec403880b03ce47fc3e1886107da120433f8121071a0e2c38b847904f6067a23cc6af0f721ed43f588550bbe0cc221dc1d501261b8c001807701aa10f418b82cb08763d742de8edb032a03ea21dc1d500ee0b2c32c85bb0e3610ec435867e8877075404986e300ee10f400191ff0902192c38d83bb1149075604986e300ee10f4001830f062e3dc47a98f5b03aa20dc370883e83ab065476c4077887a0c3c17e80770d763cb203bc07701260bf4371844108761bec87e407785fa10f490480768373137c6fc4093887a0c5c0dc809303aa48247ae41d5888a07540dc8093062e48248ac4093a412024c0ea87108127163438d80030e1a00b404985b5037211e417e82cb0506122c7da470d8b1a06e421e830f24123d24325c2831da116369048093037210f42228f5a812706e40ea80932412455a049c1b903aa10f404992091eb1024e001802d0b7606e423c81d5061e0bf4165809309161c6c9049136812700b42dd90ff21f21c6c04984c1220906e623c81d5087a000c17e870d2356203c3d688370372110479841b985fa000c38684792356203c3d68837087a06e42218f3283731cf4001870d2356202442e880b10c2075418b881b05961c6c33f858d0c9606e239ec1d508261c4621e830f2a5d1c360ea8317082610f4437447983aa10f41878315241211e421f84411dd91b3638d86590d7f19fc35f886a88f311e40ea8fcf08f2111421e8ed08d7f47fc1dd84808a830c3c7e2447983aa10f4001830f032a54ba0efc11d01c1075637d92090b9610f418782fd03aa512437995a515ea182c35f94fd0f2611d423781df0a82078c23c87108d7f172c17e86f3249a1afc084850a8d7f10f40ea86f32b4a077c0aa935909c6266a35dcecb05063cca2e0c5bb0b8244e223cc627074d075662881d30b9607542ce85a308fe123431d847883ab172c0ea847508de147c0e9821113664c5c2bb80d308fe166c30545e18fc60ab2001d20900060c542f0843d115d01262e580490839178618a87c10df61aec35f843b0bc11afe90490248d771bec3e0831508821e6235bc5bb0cfe49ac90c4627a43a30f451d889e8bc3482477345dd9aee28ec90e441580be01fa13cd2092035000e18a830f0006482480d8279203e4f9c2208ee484f30c54001830f2412406c7be9219062a000c18782cb062e23cc13c82fd200a083c32c862f1fee1774904901b080616ec403880b0f86218431388be80070c5414192091efe0a0c18b831511e60bf400186591ef1000e18a828305fa3de420a8443062a0a0c7c19197001e0c5414182790c5e3dd418b88f30e360b2c00185e10df63e0220ac283062a105435b93e71d851ade18a8f82882b09e43178317062a23cc38d828305963b0c7ba80410bba000c00b807e8007100c2dd867f10d621c4678880d0006105213cc315061e1cf413c82831eed1ace02794488ce345dc942951c81e73b140798f0887e70fcc36180f88cdf010c41a409583a602521d1c763074504a63a9812883d71e340f5407d808601f214bc061052d18b62b9808283ef07e42bd8a8f002607da1cac70d072908be283822e8c3b214caa24029809200a22dcc21310c90d3e396834e874719bc1d1444b8bce112a094c75f0251150e338868a89e307bc06481352312) (q (ReplayFast.packedGroup 6 0x1ff2161c8ff0692233c44383cb00aa55120dfc1f106022c3c0df8b510d56013c50a80d5168107c65ab81f1060206fc5a886ab0d8e2c3c2fd88b71106200c5a081f10b520be418f8a1483e3234418041bf837e0cbc5aa41bf86022d043c082fd165e1b0c09b86c709fe2a2c0f8837307fe1ffc3fd87b10fa61fbc161804f0f26285403892b9092a06fc5a7863b01221bdc58785ff04b208a462988ff055e2cdc1e5838e858713fc1808b570bf22d04545837305fa2cbc36181370d8e2c3c3068075058608a434588cf11fe01541e58f5085fb0cd4545801305fa285219ac3010d5a0d8419a8b570bf222dc441880305f22d0219ac301066a1e045a043358602013c50a84ad0bfe2c3a197c49f065e28540278b56863f004c5454301860215ec19a804f142a127c180430790420982180cb590a062d5217ec4ff093e2d52173c505070d0b2676c8ec504fe3b3a084c2fb0211090e048853d06c5080e2a58203096e081c28f890e82d34b0c0b4850a807300e412142c59f363e147f191731fb2090e31587cb0f561f1440f82f3090a46e429b91ba845f22ac9c28217942a231c53041db80f24cd408a41439462127c0ed40a385ce0bf200ac4d10d4200540a185e70bca078402788dd256a09a200ac6e715ea171c05186a309a21f0432184c30d424ef400a85e50c72013c21b84d5099a085c18f82c926aa19440e78276842f01042e386e709a2133435087c10c8614142f3804f086e18143978475253d028e26887c10b8e1b9c32193bd002a1a7c1a7928b014506de34786830bae2332060c01306021512054c6670e621cb439482170152030400992910d3606dc361840f0fba13449848278836f0eb428540c18e5a0d3c4f140a9815216e406040a98cce0c1c1628011271202a41c9801310861f2418380130e621ca41d68bee8183199c10b869b01821ecc21940c1845e030418393890726199c16280192846007c0db873106da1ca439682170d36126c207839505421a240f188510555030633383070e620b1400f801927121cb43948217039603042c387b3072a126434481e3051108be3338307058a006400f87310b1e4604268872d0e52085c34d86910fba103c225932f04b6090c232859b045e0aac263838301a1112e276844a8b73134439884748b6b17c48f245b189a203422d5c04f0c0a16aa219c5ab0555022e14a94bc80030004045403b800200ea215c00110a9103e396872901210c6e3a9878b27a108b61e4830e82a3171c1168150841b179c350415b89ee4cfa0a1c31b251503b62da85b10026103ca0d834d0b8203b402187fd0d721862076c5c10b6a16c42078013069a03b467f805b08361862076c34d0b62170434585b90b6a103c2b981fd0026093407686190aea050c2de8433087e106c0ad81d100b6509421585eb041a47f22e0c5b90b6a16c420785730026013c1a6805d2a9a18642ba81430b7a124c2e7836f18be1704a8f45cf80262b7457185c189fa08322dec013009e1fa22dcc5b50026013c2bd951f093a0dbc57245b58b62103c009834d0b7216f4345850b002652643aa85b48b7b103c00993330a2d16e62d88013081e0d3435c85b5a66626ea2d8c0130ab221f42d885b5093a224a2dac791293116c600983fa8b1b06cc15345598026013c6168013009e0dbc1ab8ac08a831dcc3f044bba85e473a069c0d32b4910ae002842a81ab07d406a4027804e12ec32e45018c4e09da24dc5f1048605442eb862482531344094448f89361cea094c50502510b76292827b05023f9a094c1290a820b72094c58d0ab2123c20b92dd0c0a1e3416e87330a02161c41085e909a6072c1c29209091204a4192458d882e0b7496e86050ab21e342a0873b0e662e4c28085870bd220844d44541a8420a2216ed2dd05590b6e46a82dd11e60b6c39242dd85ba22a2247d2850ab21e34247849b87ba1c14399448f8ab21cea0adc15b21a1094e247865a81db1d6c3ac80ec849b0934122825321ad123e247824504a63e8a126d0ad049a413a247cf99049a3e220c8c19128ed122e0c885b08903064441c4201832208021e7c191079d06860c881a0810f0644043409983220262058c1910161073e0c881ce8673064419c4479832222d20d1c19103450d3e0c8834e82e706440b942d583220b52094c1910251112e0c885f4854f0644153444383221b5a1b1c19106c506a60c881a88877064424d430983220c2221ac191115908be0c8822e882b064446441278322049a202c1910db1100e0c8873887df0644389402f832200ba002c19100090b5e0c882d682ab06440aa42478322091a11ac191046908b60c8822c844b064411243ed832248ca1c6c191233505360c8814c83c706440f141e18322078209ec191027903e60c880f881a7064406940c583220312048c19101210e2e14994d485330a64a164331a40216e2193c1910f161c0c0f14317a3f2485c00688de862b287c24a8ba0861f1d9c24f926c85fb0ba4479429d90da289c2508bcc84c306441304279a2ee013c94f42718942124c52d423182461e1ca4b420fa6aa48720f6c043082907a619380030645079e9978c3d0539071631d932f0d89067e7be9021033e0a047f6419f84f240840cf84411dca0714ada8fed05023df20e2c4411dca079c9f384411dca079c020819f203e10d40e241e79fda) (ReplayFast.packedGroup 6 0x17624f824880ab482402a841700710156021841d058e114c0f684a50eae18ec02a85052556020a02ac4d109a615a4021807f00ba043c02a829c858f010c33e807e858b04d4536405584ee032c009807f0a2e506c09e826d073e07a402a85650549043e21e810e85870e8c0f0413994aa0b0c09c90ac858709fc3b642ab8de6036213dc041106909c60da8eeb037d090e33994d2803f007c43382c684830f0c40e423583ee01ec5a3422f8d020a44358420f85ca0b8c47941d98eea46d2093c0192b3d03662e4924c80cb320c1178065234e07640e485e9042608d402792c9048218f4195813706820cf4a12862d041e172c8cb9209001e19440f08127038a15dc350860b00921b1c7a38f2b1e72036479f4235990618b40ec81c9019a0ab2117d1a700ca4b24165918d05221f22107c06525920a448d387c8809301242e28a9a83c7481c0f1420984c207fe0f1860a832f1bb436d8242829319ec0da40f58f021dec67340e785ba14947f982731ffd035e50295aa807300e4027807d04f213dc2828503014323b424a814880fb001c271407187c609da01cc03900df001c271827880a311dc29540398996001c27b85050a0600e4028929126221d5c3de951d06c20c8c2498add1922317c3dd8c8880a3001c15480348073141437184cb09a613440da9285081605ec1ef82ad03fe161c3aa87db00862f8402a859513761b2201ac27106c100a631d94e8801302441cb8234800f132c1a784d3098200a42688051001245a48b3800703da3d9a003c6e3214a095437190a50b863f6401a9035032e0bcc3158d290f96001c3d187f6801300a4371834f00120aac01c90ad088a3c2201cc4d30dc600a4268805100120aac260834f1e02430c18c8445007100261a784d300a2130401486e309a2137c0f6800900de3f7c76c8255058901be268802900a2134c26f81ed0dc613041a7800900de3bbc7b882f301ae195c32a842080df01bc222916e80df01bc222903a80df195c06b806f183900268b98f9b1fe63c24858819701ae195c25788290f5a1e9407a80712146002403e906080e3023403880a080a3130401486e309a23f74854916d22ca195c269834f206e45ac17980d700a2137c25788290f9a2ad432f8f6b087a44aa028c0d708121b8c854803504123c0415590d521a63dac028862b0f8a207c3328797237243bc046850d1aee458a03ec09d0a4e35da014c6e309a21304265834f041e00a403e80e683e3297424f8c9681cf4a6425d942f06a6039c0f890a7088a3c120f8c22f0e320bb47ce40e7a5320d4c073871905023f842228eda81cf0a0476a84451fb501f603e84fb055500a6107834f0dc600a427684ef09f207b402789d104f23ac4009804f03e2112407341f19de60b0c1c240298026013c1078279069e132c26984c10dc61344780850b05563ac4014842f002e27442b8804f03e23bcc30e86df0de209ec1e787d0805309e475884770026013c37185910b3616742d0841d077e003c23291ad0a561d841a689d10ae200a44d5807504d71274571420f89ee09ac10780b5126a0aae5f085911b4d083e27b834f06c6132c13584c105563c048d28063041e1a021b1d5b704d50d8627b85050a0632646338ae525d232aa1a9c04f0976299c24a849f192656dc654434f8b92179c1dc860b001a13e49c04039a2de00e481d43199ece3bbc7b880391ed500ce4e38386805b00cc0168ece84931c8c1248318865f1c241f143238642124c5838c8519ce4ba466b432195e631d466592e919710c7e26d848682df05bc03343199456295c1ab8a4885fb3dec80b82fd0632482480843199ef60c642208ee2863310fc80a93e7202e0bf61408fea857f0e4c16d42bb8a32134c06840a38576028c1da42bb9df24db476e41998c5e20920c6c199037d05a66918aa506e62ea2023c34d031a21f4023868b0c5a05a406841cf809e172430d40478bd20634328834d039e21f432780470c16171c2e482bb0d8641b40489205266e4e3408b841110c50aee961850a839f05c40c6c6510c9e180417e804f0c0a029c301818d231a013c30280910a7a073c02383df04ed073e0488047069a073c31088850ac906361a68047009e1944327860305fa181430080910a7a0c7c15d82bf0dce063419e83230a5a0c820c6c34d009e180402386510c9e180c17e8605012214f418f82bb057e029c04190e30fda187c431818d241211bc41d8874857f377c20d81cf03b2122215dc31f009e181430086030c9e194417e80910a7a011c1a680e10576377c20d81cf0ad50aee1a6804f063e1804301864f0ca20bf40488047057e0aec18c892511ca140c94f42bf8c5e0a5c070865108ae071421d82bf00c50aee37388990c020a5c027860505760cf43f681a90c3e494c297431f8c9e013c30282fd014e0d3418f80e1023a0ec402387d50c02180c32880910a7a140c197833591261cfa197c30f0ada29aa18fc6990c9e013c30280a70ca2024430183532412495c46942fd8c9e1d741304047869a011c34880cf009e0bf2180c68d0de90a9e0278605130d033e1a682ad03fa0c041ec83db063e15cc07089bd00620d448c680b3054e15948df85af110a3c04067431f87b6011c348834d0f6e0d42180d457008d0bf62b187890e66166430288210559011e2b1804702e10be600680170e4e))))) (q (q (q (ReplayFast.packedGroup 6 0x85e02780fb07ca2e92107d28910664aea0fcc6e70d42264c2f285e3081d07c634891cf104212ea0e3c3dd03760f9a0e0c5510436176208eca770705029608681fb267a0ddc1a685050026071c0f880a50f0207043ff887b023a169c2ff820e838347c41fc83b3149904763c08a47147e28748f881f909220ecc2ff87fb148a50a43f7811d0e8a1d2c51792e304be070414640a583e2071c1bb834d0a0a004c24f81f5011e1fec3ec8217184a2e3c93380d5023a1d2c5ef80a52545085e35680d5041f077c2a841f186ee141400981df061d071e1bb837d0a0a004c0e38c7f093e295a0e3c34d038e077c53841c781ea29fc6218c59092a07d41d98cc307ee04743fd8be7238a1f64115825f051506fe2bc827304ea0a047d741bb9726077205dc63d017506060c08f4683431c64a464181888a44c2094c371061d04962e5805324121f8208cc31106261372072c75d01c9045e10782d8813710ec04d4095838e025204cc1d3013102c60e980b0820b04a4a7e41038c86183206dc1d301b503fe126860681df0adc1a240e58eaa122a06fc2cb01bd033e10980fe8133071c04c40b1838e02c2049c17110fa024615b834280df0afc170400987c20cfc004405185a60bac7f4402791e61c9416882da804b2014133898a8037009c002853100a211445fe86a7004a024c07281810ebe12cc0d0800d0036238c20b846a80a3013c298857b026a174429c85bf022e1f6a013c7030a62001434f91cf0af601bc0a58025026a009c36380130e065164028406f8e0618145368bfd0d4e046494e87dc804f052c012854d18b900162bd80cf009e547c00281bf019e004c027849d15ca04140488531004e30d41ac9593019e013c24e85310122041400281bf004e30d40098ae50af61ec40774027893a1c0c027953f0af609e405a8125193212cc3618819026e14ac7b184f524ca01bc0e3845b084e009c34484dd007e040a092c013009e1274572857b04624ba41868cab02962332082c005019e013c24e94de81df4dac4e840058af609e406780050f7a14c4048817d0ebe223c05a812508ba013ca9f80ee800b15ec13c85310122033c05a812503fa05f4002845d009e550408289d6824b468c3af92b281df07f416b8eb0819f02442bd82790a624a6406787030c762acc8e7845b0c0a1a24193834e819f127c048857b042e4a6430282790afa14c45338a4f024a07c406781bb01de045c0868a35063a00020ddc0390c0a04940dd825902d906ee0be81ba84b309640be85e7098650bc295425980721814092817d037605b42f385ef13224a1c47641bb8c760eac246416d9b4e3c04068412582fa18ec36784b3273214a43ae875308ba05e408284250a7a217c0038410819f15ec0f8857f0afa15ec13c9299042e0244527834d07fe1ffc3d88a2112fa05b42d280cf01c20f541bb811c819f15fc2be857b0a624a640488a67149e0d341ff87ff105a1ec451a83df26aa129c25981f112fa0494158816d14860dec53240918af602440dd849f009e22aa048c0910026013c24e8ca10a6a06fc067857b0afa15fca8f83ff0ffe1ec43e98013009e033c000827913a201d44be8c9909f254cc070836104b1024624e87bf0af609e429892990c761e2c070932f234a1a041178d771e020fcc361834f08ca0cc404885c911ba482c48941bb8af6127490d40f583762f4c1358bcf0942124c5158bb5177e004c96e80f52932156c3ab84e0837709ac5e781bb16364c345da41bb974e0f1c5da81bb04d709ac5e9804f093e28aa135c64904d50d4e14a826d0e020242135c49d17a506ee5e7804f0aa6141427b8aa301062f0c091804f12064c3458d8a2b092a1d345df834d236e569c5e48f01037603440948bd681eb2f5c5d38b1b17a603d42498bbf176a46dc5e481bba51220043fc92bb088e154c23840f596362e9c5eb8bcf11360d6a000c16d15ca09ac1a98ae902da2b94250849314122b7410280b50a062b3c1b181bf0aae13dc9488adf0ea61d5c320848d083e3c0407a8d7700020ec41db9335159103d60be938507da1314537400195ce1aac1f4816d15ca0d4c574877715c21a0437c8aa7000218c4417842b09d21fec0dd80f486c705b41b18ae486a72b3c0b68ae506a64a140df8363a54e1ffc43d850309ee2b9c56f86190e410d4e0b6826b15c908a626b84c882db0d4c114850302d908a6571804f093e28220b6cacf0c3205b40278a0903ea2b9c04785f706c603820b6c04f141207d4573808f0ffe21ec3e98a9b0bee1e4c024849504b22b74114863b273606fc2fe85a70d4a1aac55c809123b22b7c629870315920abc0b68ae886c71ffc3e98a9b009e2824024849504b22b741b0c2290d010d4e0278a09093e2b8c24a95b715b90d3e3f28288868303a43e4813f01cd0b2613c87bd253103ce16480f3050209f47a9432ba56a003c04e893a81eb0ff495280f484e73f7413990ee864715cc28a431989062442176c07907ce002a172c7bd02690b8e964954f0ca50b765d88ae306de3192163c6b90ff908f694c8d47253d02063e3800b102101562f6823d0919002e21e80810a2a020497d808101060154040811f0996134439d800b14da2144969844f077a017602e83cc8103015404084f7267e140c00984cb0016010c9488755058e25d488942c7937621f2040c0550101) (ReplayFast.packedGroup 6 0x52602b95a90026013c055881500da2722090c057009e04842f0820508ee516c27b84788243048413c4141a43a06fa096c263079d0086ad287430041049e286921509ce14d458e411787ae00ca081c0b309c903ee0a483e680cf019c0b7958081d7074419e8325094500ee16f803a81cb1e3c11891c881b71e6c24e894e818b41441e840b78c46103204bc017001e01fa044c559003500d60018386802b13444a68015009e03aa00ac6e7002a07e418980b70c19005600a84cd09aa06d200ac6a10bc61b9cad285e5041a134401a80eb002a194405b86e9012e351c99780db136e0e9c04440978dce1a8401a899301d602dc001809701ba09da04bc0eb002a1354266820d04e208f42828048806b1a842d086e72b4a1674266820d0b8e130c062803504b626cc96d8096806b00d424c40c58d3e1b9c35085a12b4a167410685c7064e02dc04b81f0816f1a842f480e480c31ae49114009816e17a4004804f0c0a07bc94986370189002605b85e900c20a5c00481c9286a315409b928d0a15018602786051042193c1304009816e49342e493090206243c05b95a50c9e03ec0818009110a013c07081171e0256a403084fb040d045e92685c90b9609a2004c78b0e0a07740e189810c5e0ebc19f81270011040e05b924d0b92193c2e595a5020626040dd8399233e045a081c78b016e49342e4864f0b965694480810304b207148d286b11e021b0c04d4103ab5209a207dc0b70bd2013c07d95a5249a0a5c2e585c9056a2214032810303f6243c63b917b022f218c13441038b92172c0278083122501962f48c55008e019206ac5e7009e03841218488816f013c302864f060e013c05b81030b92034421b81cf0c9e035408b8605030a1e2c09686fd09f612f2096c0b70206172406887730c9e035408b84dd016e040c0e785c901a2054c3b9864f009e18140c280d5022e56942e5843711ba04b40e1888119f609b4134412d8aaa02dc08185c901a2073c0a987730c9e013c06a81170b964c2421b878b025a009c13c83e119f6138a096c04f0499040e06a878b03fe1cac081847524121c14238921d0ad204143ae864f016e013c3028185028213040964141ab061542096c60b0bce013c30289b302f20aec28541038c16179c3c581ff0e06569432780b7009e18140c280970072040c282823c822f1e2c2e380c50e5207fa06ac0b701aa039600a85b0818b013c30288210189035643482a70d1a1cec3c58735016e013c26580d1086e020c3b992d324c2045c0f48b7f17d628d40a08bf70d5a035205bc0b70072013c9638151016e03944c0812d10ea50f41e5412d82a203944c0878b109a04b40278173287a1614327804f0c0a0c240a880e5025a1e2c426898102e650f437d84d90bce013c96384cf009618141c3838503d20ae416a81d32af212220b9c16509f6179c2b18173270103960968555025a133c02792c70c9e181418484350bca4c1c0258151016e03940e182fb01c2152426795a5097e1a04335918704da241400b8155244a008c1c240e58c9e013c3028309086a179498384cf0e5614c496395a5069a0e0401986c3066e05940728ee112450396072919f297504b60a880b70c9e013c30283092b4a06143c5873317261cec3818217025a0c44113412d8c9e013c09685e709ba13ac1f894ba825b09e4096823c842f14142c38385039214ea0a8c0b70c9e013c30283092b4a06143c585c702a20c9c2f380970d3e193cad2804f0c0a05442f385c703e30c7c1738278816f193c027860506121e2c98485c903fe1c142af8471243a1c0c3a195a501c2122499780b708cd07be418929283870f5c4c041858b3a168c2ca83ef15e905ce00c817282eb1bc43ca416b830a1c1403c4129843605aa07dc6050ac607c2030d32f09ee3c0202ac23b00c20152028ca8907422a0a00dc2ad174a006c28181288037014458c8bcd00364c545ea401b979a014458c80132ae648ec29a8bc7113a1e6c0288b190a6a2f1c3c3817501f6004c00d8b8503860e1c6e882fd00d6131438f401b80a22c6429a801b178d05d60288b190a6205d45e683c7247505d62a98bb280a32ecc0288bd503fa15840ba83b1076e487c5cd405180261a5c9428563176607bc02882c482eb085c07a850302e9085e10b84f702eb2f3434b923b0a6627442788bc6825303d427b821680af009415684e31eae099c012808302c6015c10e8111071609a202bcf57004a020c09480570a124a7a02bc1291eae009404192c7224e054c11f81750ca61e4c02b41299eae214401292c7224e2374237847f0c6e10ec6bc87930aa204a49934267804a0ab413380251eae020c0b18041043a09ec963912711ba09bc42892d304d618ec31b847f047d09ae7ab8025258e449c041827b10a24b4c12486530f26127c1e6426795863d5a12fc661065100967ab804f0fc6009416285031eae1f8c12f40258f7a079c1348f57004a0b3c424425f8026097c89389f10c31009612f8013224e3d5c13d804104ce4c4467f89bb00b6232c3aa88b92522155c049802484cf099c893425fa24e097c133c01310f9097e009850b1eae1a2c14c82e484070a6c10184dc84b317b40e2424d980e127c51a4231809e181436e80a680530a7401485508457462c2ed4051853e1382013c2db004e0ba40284117822e0d5210dc04f13a1)) (q (ReplayFast.packedGroup 6 0x482492b918b04cd00de01580370006100201bc037242e4634012802b00260d440554037806e013c1d8814b07ae48242ed921d08de00f202dc02511dd00ae009802b0006014c5819209276e00d400686cb0b22017a015c0250f3e025401280cd03fa516c01b804f005646341ee87b700b60d0c1a483930eca176a02dd217231a01fc049402b804a516c18189250f5246fc1a1805b0eaa1d7401585b4806f0094064945b08ee02bc181888b019a07f41f1803711b606641a14037804a222c06681e5126a00dc009804f0762086405b853101c21f5419a86a90b0248ec42387d701961ac412e82850c520222065c013066a013c4ed86e50ab20d741b240b7806e004c904847507f502560e588ee80b71c9c1a14037819202542e58025009e0ec4070920911de1de495f81fd265e0f8c02d846f006e536c44b88bd11ce4d14895405b809e00942e592bf265e465c007800d01664824a2d805b016e266c23140c9800602be01280e128b6040a04ad20901270094055407f804a23bc0fe847728b6004c0b889250c321d543ae94ad033101b602780f080bf009447781fd00260dfc35c83e70f12123c21a829f085a015a02dc5cb231a084402785e924ae0fd40ca826121c61b4c29e86c0809b02bc1a3402f804a07f47588477005d00fe1808693261d00ae01280130ef2142a012c7e3005600942b980130192024c0268cd900be205403f803f00b6025437a806d01c20c9419483b1007a4eb427c806280db038403682a501f613941ef853109de248c0378062812b016c009804d102a009434c806d054a009402686990d22017c03f803f099a03ea036c0130ae9016e02680250ed60134049846f288e11d4009805f00fe00fc40a802519b215cc027805b04a603fc03680ed0506043c44884cd0cc2176a02dc013009a2054049857300b6024c237804f0036004c0268815004a3364049802b0ae61274104921d066a03bc4ca404d8ae600ac012804d00260324ab8802b004a1a5434289b30269024e26881ed004a00ac2b9804d90920b92015c503004b013401580950ae6056c012404d802600ac2b9802500be33fc0658097041202d40098449009a4874049887d02e213cc07740cb805615cc012805f002633fc02d409580260234015857300ae205402d408d8026013c06d405b8f0610fc2c1402b80560384046931100261624904804f00b60bb42ed84d109a6097a046c0cb0129016e00980cb008601fc09e805b019216240d9808d012b1d5c6f4408d809e176c0d5921d12cd00ae009804300fe016c0f682e50eca4542005cf910056016400584451df500ae01c8015211a134c0cf800b1df6422c01584690efe421c0da86350e761c6450c804f00262a4ca24813f20e500ae00a908d211616ec269819f0b92002c77d802b21061304203808d0c2a421404a860b01b21d0c2ea90451e32082c9e44095802a423436386f30a4241ca02cc139241254bc0e882ad02724824009952d1ea204e440a8266808307e40ae816304f6010402782cf19da2b0c03f821d0b2601644b2804f0912026448281e880bb017428381f880bb013c088809503fe017208fc04f00b9044608f811112ca07e20a6cb3309222cc208fc04f023e044413d80e105220822085c14d021609e20a6c5e918aa071405f8153035205f493a4111829a15a49f381110ad20c8c0f8414d83fe09e42b493e7022304440f38268822321cc0fc40f98a0e0cb204ac04f012a1f24020827b086e02ee05d80e0812b0254020821701f2013c46e92090446164c0f3899a812b013c46e83eb054a053404a81f905120f8c0708399052604420a6c0f9012a07e419195a527ce15a415287c9120a49a400a9309029a198210bc217009e12ac3e4421781f207e410b821b1b4e165c2c8859b090633b408889050549086e27d81f8842f23dc0fc40f983f2058c07c81ff071209e2106c0bf01c103e60ff8279012a07e4106804300820a943e48319042e0e34482839909da03e41f1421783f205b42cd8905022108360279494812b085c10681f904361f24152862f031e07fc13c8319022205f411780948437085c106804f0955085e0fc81fb021a013c10b821b158633b446e933d0899086e10b82a5045a164c31188f9043508b60fc89052895086e10b86232885085e0fc81fb009e1f242399209008211d40d2821c841b07fc02782790c76079c3e4804129d10826383843f097107fe28281f9809e020a091c123193507c6ad2804f11ba266a011c377004507be32786510b9208220e9c04f0c0a0d3a0e8d209009e0742028c05108da1a1a0e8c4ab00ad070e90e85c9065624ec130800f0edd05ee0708295002a0c4c0bd872905121474019417b8626038414a83df13ea0f9c0bd8405250e14420dfc4c108e902c605f86730162144a0ddcf0103890616086858a82e708b42274019803213e4217416fa37e242c2854055a65e01520a9c1fb0806110a0a8c2451e390486002923a807b013c01e9449007a0484102804f0fbe23ba090c04f0fbe09e405a91a30bc654f40908149929611042c14121809e547c009800106de04a201ec1210292015c02795412a3e09e405a91a30c7e17ac01e80130002013c8f583730156142c0358299059a1a2c61a849d18650526090814909ee21da0a4c0570852081400981490a3613f4240933f08ed) (q (ReplayFast.packedGroup 6 0x23d43af803f0bb500c601e802b006200cc01280050056000c046862f04260bec00f847700ae174c2f9832e806700140018025011a0c44009847728b60bec25a83850676084c8a8927100d256a4265806c80630014009802b0006023401e81090a1500ae00f80790062007c1f3400b805a016412a800a803f01f40198005003e4824029876b00ad007e015801b006e007c13b407d8056006c4608004806700dc015801b003e0014009804f01c20e1c2ed80b3081a1d7c3228422803f0094a2d80050026013c04580e104660dfc019875d0ea61bfc1a5801f06a5006e00d8004805700ac0708037243a469403e803d0abe09e203ec03d00b711c413c402b800a038401b83dd0166235c00982a100b60e1419d8435000a038405982a100260e1411b874f007a001417d83110056009423b945b002612d403695a901e101b600287bd0536046403e84191185016e00280e1016600dc46b82a107ba00ac1bc803fa31603c201bc02508ee00140098705006e038433a8ded0ee2045c1eb8647052a00ac01e84cf00da039a01bc705004a11dc00280c124560ebc398817a80630094017c02d088a016200dc00301110016002801b007e00f402785cb2ab64afc08140058036009401f804f000a00f4061802f0b5e0754878847d0996151a017c01b009e00f4009802f139e03ec087402f807a006c027803f0c1a00bc14f876b020500be00d803f009e183436d802f01da00da017c01b004a001401784cf0a8d00be00d8025005e00c412582511fc900c61c88edc805f0094062803f002a04ec00d804f0c1a1b1c00282eb0962256c8d5880b10c2340c01782451e0a12fc781402f9e2e12fc78a401b803600ac0278025007a004c01789cf021e01d44a5402f805e00fc02781770062172400d860d0db6001402d829f086900be01f804f02ee00c400d860d0dda044426c829f04c20e740c883e3073623ac115401b809e00f400d802f015a04442e840ad815a00bc027803d0792044463740ad805e00944b9802c805f006c01f804f004a0754056802f108902b6002805b804a3d04220911a805f00fc02792bf0b96179c01788a700f1006e01f804f0c1a009400a803d0ee21c1400d81d500b609040c581fd07a647d4338405b804a211200dc025007e0054027860d0ee21c14a4f803d0026030c16487bd08fa0f4c4e7805b00ea00b2002c03d0a6200141d8801b015a00fc00a873b009e27ea056c02512f1006e01f8015000a0ec4298873b015a001401f8025007a004c00d8eb10272087c48d829f0db61bb41b791d9114502b600283b10a6200fc01280ad1d620a9490485cb121211d40c640ad800a0ec4298803f002a0ef439d803d009e174202dc03d009e0902028c1271796139c5e24005804a00fc298801b007a004c02885c90b9611d400282dd0291014601f8025009e183437686db007a06c495f8fef059211d423892092b060dd461e812d0385006e298804f0036127401f803d12562ec408782f7006100fe01f8051007a016c58b8013153e013c00d89d1021e2e8c0708785254e4abc8d28801178a111c3fc820f17a202b40ce92d517062e6434f83d710d102b6027803f007a016c4e8810f004a03849578bc500a22c5c2988ba3234a111c1078bd100364a9c3ff887b08a6004c54f892b28b611d4904841709a613440a3834110d21bd4119921d042a03d43318b8e80b7013c01f849d0035014601281fd019a00fc01e80b5021d00fe01f804d83fa016a01fc03f004a04d40268051005618bc1d2405180b2095c016404d807e084c09a803d009a014435c80ad00f205ac37a81b701c102b601280ad1236516c369405180260cd48c580550216032a026c13502720ec4012801302e221f4028945b0776013415b8894807f04d401280131de600ac499803f02e221f402888d90776225209cc03d0026013c143894f0f36014410f81f302d100fe09a80251de600ac4998013007e01e410f891b06de0d7446c87cf108104d609c8025026a125c22483a4827300944bf4135805618bc2394111853e1ef2087c04f1ac1040e009804f02061ef44e74031809e00c495f89cc82170dbc1ab801306d21562081c04f018611f43de80fb86de31ba078c02512a903b60128960818b3bcc00a80c51e8e054478540c5a18e031206dc49518e501060208083804a020a020d3e702ce010428282c5004a12ac15440778c1a19441c08af50c5a0584629833901c100b603b802d01b63bec00a918d0a5a07a203bc0db12da3bea030c06100ed00b606d8efb008a03b4a97802d01b6485c77d402d833e00b40768f530596036c77d830b1eaa0164a9785b3033e132c2608f4f1e9a068476740ed802a03b40cf80db1df63d247aa91ab100e207c2e58223001a21d42f39383085e06e47a640ed81b6482477d40db843203ca064c04f0c0a0c1a05bc70f294902be2b08278812b04ac02e859e81271e2c31d84350a0a472400a95a5091e03840fd91a5017e4cbc10082b30e86042a046c089011a024c04a84d10651025604684d3012700940798441012a024c849409584fe09f47e84093804a03cc14184411f2502360448737004a0a944b8802511de0814046802528b6106c01b4089804a03cc359807f888a04e202fc44904ed00f6012877c806f013c00d80250026124c24e89b51ff20cd2015c02b006e) (ReplayFast.packedGroup 6 0xfa01cc089092a2ee2016c075007624e490e8106805703d401e815900560dbc01d83851272233c59e802c804b140c0008793285e1d1c329850509ee27c42a9859701060894260841725d600942d581c9002e0b8c377887f10fa125a012c001285e1e4c234893d28f24baa003caf3092a013a000c0250f2627940128505004a13dc000800701ee0282000c6f300010096003891104f10006003814d004a02f40008007004a02f42828278804b053401c400180920094000803b06de2eac24a807c800f001c021892d00a6003c00b8223232e164404b8003241201140684053800e010c49680032412535c231859311a6014c073924c80a7166c2c98223001a482400188d3008b022c8f2404380ce001c31d804300a635e401a80e1265e13ec0314043829a18ec03380072412034402a809b10a250bcadb8d790512038417c932f047210bc14d9425237e448c022809d013e010c0438619009200ea021c8e707c6159c1e58042813f4cbc11c942509f604ea04ed32f00aa08e4a12920901de088440b8593001e119409d92bd030e033c483409b81ce0492033c007241203744dc921d187a35dc2418187029a019c14880d080cf000c0728155070d001e0a6800700ce027406e921d086227e4adb81291de615c48618283004a55149d680ad07aa048404f4067800e053413b80e90972026cadb91c902520e9412780e100ce4cbc35891ef06360ddc024409b800e0384045c74704f1001e0038015011609dc327809b04f202bc22f947301a502be9cd81eb0609026e045800701c2193c328814d01d24cbc35880bf00c61b0c04d81550091022e00380dd1372487461e8d77090603943878187002a0d342fb8155020213641c38385121e0adc05b81e5011607a435a83b10d4a13b40248025000250a4091874c800f053408080af013a03744dc921d187a001c2f380d1009605b402a82bd237d02be057812d0252560c0e28007122504b605780e1265e19cc03484f7270102be07480af0ab9039e2f491970b96003c09640cb8196053c073414d887a017206dc08300b60172026c037021e050c09c8a3d009a51d40a64073805601cc24a8c6d06420764568402b81b600aa01ecaf1092a00f20acc07500e600f20abc139019a0dc40874153929e127c065415180b60612043c05b0b3d006e1f3801a80b30ccc0438106808700b402c91112286067c0c49140805300a4021858281ff13ec7804043808200ea014d209007600a42b4804320f60a047e040438ad207b421c88fb05023ef2014c03b0ad2010c041866f01fe1414014403b9d9a252401d92091e7100ee7a2803b1d9a252c141884f005900ee209894b00763d1c766879f050600b201dc94b05fa3ce46858153005a3b340a8825d00763cac181899f0441054e1418ecc82a3255c78f402582a200942828000804b0094634850302a10096012815318c2125462f8b9f02a217fc6b484a918ce1dd4adb800918d5054e27b8150807300e4068415198ca127c01240af815e09e2026d2670099039631d80e4824b01040924055a316015201dc5bb0075046e2698540815f07fc30440ad8f1e1b4203dc08d00b701ec02d83d506ee141405281df04f1016e052805b03f601ec28381a50702144c282820d04f101ee03d805b0a0a02bc3c786f3239101ee03d805b0a0a029413c837701c2152c11740a58ac2016a03dc05b0ac201ea049c1270272043c056811b028501ee08681ad1026141413c805b0a7e04344d081ad00f614140fd85a32b4a163442d84fb1e021b4203dc50504f218ec08681ad0919016e08681b500b6024c0e9807a81270f6c0a8405b814a00540a9810d0a0a07ec28383df15ea0e048e78b930256024c0d785ad00b5054e08681fb0cd90546052807b821a07ec960807a826319e40a1407b821a06d201bc07b03ee00dc098414f86ee02520a4d28b062d04060a48c4f09a61dcc08082270622133c23a804901e5052e03281a2829305243b984d301a2133c281876b08ea071413c41498ee6134c06885e90202182c2e584cf08ea012430c894a82031dcc269815f029e056406885e9029202f40e28259017e05b4034918b05661b0c8df81010585052626984cf0a0a11d413c403783ea00da010c70b004100160028172828f1c2c0b74143800a113a09fc70b1045035e00280d6827b00140e0413b800a080a014c005005104e60029326826b00143ce4131800a08d2096c70b032d028600280a0824f00142ec4119800a050a08bc00513c504460028314810b0014042410f800a0c3a085c70b028d0426385856e820f001424441018e160402081c005086d02e638580b881f700140ab40f18e160d7a076c70b020d027e002809e81cf001412440cd800a1542024c0050091032e00281d6818b1c2c4a040c3800a1052060c70b0d79029e38580a6816b1c2c098407b800a01ea059c70b0a7902b60028a6a811b0014156408b800a081a044c005144901f60028a2080f3001450d406d800a2942027c005141d01360028a46807f0014505403d800a283201bc005142d00ce0028a0680630014529402b800a295a012c005149d007e0028a7880272964002c04d00261acc002401b80f200b2009c01f000a004c375851100364cc200fc02528b600140158003011a0bec01887a9003e11dc01e804f01c20f8c0ba86df025a)))) (q (q (ReplayFast.packedGroup 6 0x38431e8001001a002c1c280a507c61e2c004865280231e2c00489e4801f044c002400b800a1934001800100160ae419982b705fe003c20b84190176487449d400f800211bc025921d0175002e00283770c9a000c00680070002142c2cb813718a6003c27581bd2b5249c4034845501da1cdc005831301860044155841905120312008c00100960514062400f800e003400283770a1604dc00080230049002e0009333027d0016008801b003e003c0058005001a001c00080270c7a142c00c8221102e46fc2ca920b26660a24a118198804f006c07e800a8023003c008402592a211d200fc00d001649342e5801b801618bc006800f070e05c43e4400f8002003c052800d0702002c19d800501c218f42db400f81c2001402e800f001618f431783dd07ce007c00d81c6803f1c1426a80a911d1006e00283e70abe0002007c0010ac2003a00bc06b0052104c23a80008017002c02e80170016001c06892091de600ac00580d109a2134c00d800b01a2001400f80f925a60254265817e803f002c06892090146005c17e818105e6111483d401b8016003400380830a160344345841324122fbc26884d30052035c3e4802700de0b0200bc00b001a001cad28af5111a005c04181cf0a16034400a810b02361a2c209874322a22fbc9fd8029004e035a00bc0170016001400083e701b6064ca254017801a002c4468005005a00342b484610e860aec31c85e503ba005a005c005001a001c1c0800b104e01ec00f83dd00361c140f0401f80f60f9a00dc78b0016000400683812b4a1d7494e80c080170014005836707cd004600683868017003402d8386800b00440028007001a007c005882710a204ac1a592d301c205940584011801600140088007019a006c04190c30ae20a0caa2401b800e003409c8127019a0dac00d8037021e023c3ff87e7000a214400f800b02560d2c157813d022e0f0417a878b0261006e08680248017001400f800d000e0004428801b001607340188475005e03ec0da810d22fa4c92017c66f005d00c6005801b0022001c000803108d202f41148126806300140e68011000e00cc00880050ba60004237801f001a001c2298147070e03fc02b400b8036001400f800d0546264c14b800b0c76123478091bf09f60472005c00d000a0a8c0088007000204e409380cd06d6050c08783c5001611d44cc85310125002e337800a80370014008801f001a001c199801b0cce00c409c8127019a0dac1524031801a000431d82890d4617344a6401b8022017c00d800709c6049a00dc0050022006c0e684e30061006e008805e800b0044002805f000a179c006801f0036020c6d393f719e6063c0958076803700d4000800d000a1d0c2f3929308ea14c4008800701a20d341c3822700f603ec00d84411f8a0bc40638134806b000400680050e8611bc327863303ba487406a40058002005443480048067049c018c00d000e04e40a186790305001600a800d000a03642b48011000e138c09c8127019a043c0a18679078a11ea002c00d15ea00249398007001a004401880e1265e04e40a1813d000a36da018c011000e0004093932f026500b69848000802300340928010804b528c0004011805a205c00882210b2a164c012942f10a2007c0068035034e22ec307816500b100b690b930f039a0094a178041109618bc1d481152a5d0096a17921700820344317930f039a076ca97401f803200341c0805d004a007c0068381000e00b402a8985019a0a244b78143078a043a016c025003e00341c0800701a2046401d8081088a41ec26882ee804b007c0068381000e049c02a80251de600ae5c1849f00f100960068381000e007c08c863b0512036c07d8080803f001c0068af50702005406f812700aa017413b80d10e86079a00cc00d0702010490487a101a1005e068800703861234ac180cc801b003438e400f81b60542006c64f0646180c30080190f1e000406480150db61bcc13080a70166003406884d3001e485c00b890c801f001c379832301a2180c269860101661b6c00a878f0002003c00bc8890876165a007c90d0049003636d80a704c21bcc06483230c06180400c878f001e00341489209002e1f240328087008d00361718265001a24ea00bd20900e1003e300860304c202cc36d80a70de60054064801f06460064000802b11120184148857708de04040078017232e19a4acf850100ca03aa015c6db0f1e000421d846e804b009c093401f8a1e00663c791c90de61e3c00091c90646180c300863b0192098408480b3003211bc0688453038a015444484d90e910066260878f0002472400a83230c06180431d80c90202098408480b30a0e165c20c84f908a6115490e81bb11120b1c339890d017205242468019048e2434013835101ae00ea003c503000d004e2348d46800f000400384c113e1001e28287930002001c8e495a5003e1d0c00988e12b4d007e4f88000802718ec06c8743006205e2003c505010600942818001261a04144f88553005a13dc06c846125d6001c19085e503921254015801325d2007a018c6c301e20e140e7402d80024c340428083004a17dc281810513e2154c2cb84f701b2118497585e50392072c0158775007200b40888073006601b4a45803080730d34793402d811e1ffc43d86d50d5600e40168aeb092a) (ReplayFast.packedGroup 4 0xc949d687c8801f0024005800108ea15849848003000a03840558057010601040ae84fb099a097c031400b801a001c08f40098012000c00581370d161b0c00180050c5e1f24492847280170024001800f002e003c00081bf001a001c001850b000a546c089812b0d3a04bc0098f010015004e0048003092d003e0048003099605340688f0100390026006800700121e2c8e481568013000c002800d000e002404a80cb093e253a004c00f0032003400480070002015c0098156801f002400784bf1a65003e004800f00061a2c002906d000210a42f691a507c6246c234952e801f13ec04140098012000423a8003010604ac002869d020619bc005c09110a222ea004c0070012002c028800e8033003400180071e0221449698152801f000c002800d000e003c15b906d0a164924a8d8bdb0c5e0a3a007c00108ea11c4904814080170024003800f01990026006800700160024007800d000e055a007c00117fa4722005c00301c6000490484748013066c1b888a280070034005838502ce0014001800901e6006400781e9002a01fa007c00d0016003c1c2401980120384002800304ee0a4c006800b070a02640aa4009800a00241eb83b101c20004006800b070a02941a680070032469435880bf0c4624140aa4019809a03342ff81388013)) (q (ReplayFast.packedGroup 2 0x1c000854f29fe11c422c85230a1602d4010400b80020024003800d000a000c00580e1001e11d409280150202157c462400fab4a17243a180d90a861844285400b8022038400480030016040400a85f7000a003400381250652097c1d886b100990026004800b0006003c00280012412165c26984d1054a) (q (ReplayFast.packedGroup 1 0x36c003847501a21f842f4829700ca172c0d4814b0651001e00080050012005400588790ca20034230800703c60f54a794007801207bc2e4800b001a) (ReplayFast.packedGroup 0 0x234000800d000a000c00480150016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32930 : (runProg 6 (evenMask 217) (s32930,get4 s32930 0) p32930).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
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
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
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
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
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
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h38 h40 h70 h84 h86 h88 h96 h104 h106 h108 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32930 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3618,Z7081,(R u1 Z4 1)⟩,⟨(R u79 Z789 79),Z4733,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1659,(R Z5551 u38 38),Z1659,Z1659⟩,⟨Z2678,Z6290,Z2678,Z2678⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3863,Z7238,(R (R Z191 u84 84) u100 100)⟩,⟨(R u22 Z1095 22),Z4900,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2015,(R Z5749 u96 96),Z2015,Z2015⟩,⟨(R Z2991 u42 42),Z6579,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z488,Z4160,Z7596,Z488⟩,⟨Z1318,Z5052,Z1318,Z1318⟩,⟨(R u108 Z2278 108),Z5964,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3152 127),Z6756,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4440,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5229 u84 84),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R Z2477 u44 44),Z6108,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3271 63),(R Z6892 u70 70),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3699,(R Z7126 u118 118),(R u65 Z29 65)⟩,⟨(R (R Z912 u84 84) u86 86),(R (R Z4775 u38 38) u84 84),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R u36 Z1770 36),Z5584,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2744 113),Z6408,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z269 u38 38),(R Z3984 u84 84),Z7264,(R Z269 u38 38)⟩,⟨Z1181,(R Z4934 u84 84),Z1181,Z1181⟩,⟨(R u40 (R u36 Z2049 36) 40),(R Z5808 u38 38),(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,⟨(R u106 Z3011 106),Z6659,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4212 u84 84) u96 96),Z7657,(R u15 Z518 15)⟩,⟨Z1336,(R Z5104 u96 96),Z1336,Z1336⟩,⟨Z2331,Z6008,Z2331,Z2331⟩,⟨Z3199,Z6782,Z3199,Z3199⟩⟩,⟨⟨Z703,Z4508,Z703,Z703⟩,⟨Z1491,(R (R Z5260 u84 84) u96 96),Z1491,Z1491⟩,⟨(R u113 Z2533 113),(R Z6164 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3372,(R Z6920 u70 70),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3747,Z7173,(R u65 Z64 65)⟩,⟨(R Z967 u84 84),(R Z4827 u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u40 (R u36 Z1831 36) 40),Z5647,(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨(R u127 Z2847 127),Z6479,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z349,(R Z4054 u84 84),Z7339,Z349⟩,⟨Z1282,Z4988,Z1282,Z1282⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5832,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u127 Z3062 127),(R Z6712 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z586,(R Z4334 u38 38),Z7719,Z586⟩,⟨Z1387,(R (R Z5139 u38 38) u96 96),Z1387,Z1387⟩,⟨Z2376,(R Z6040 u70 70),Z2376,Z2376⟩,⟨(R u63 Z3233 63),Z6825,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4612 u38 38),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u22 Z1511 22),(R Z5300 u84 84),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u49 Z2549 49),Z6200,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3465,(R Z6979 u70 70),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R Z7200 u118 118),(R u65 Z126 65)⟩,⟨(R u22 Z1026 22),(R Z4872 u38 38),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨Z1919,(R (R Z5719 u38 38) u96 96),Z1919,Z1919⟩,⟨(R u113 Z2940 113),Z6536,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4100,(R Z7432 u118 118),(R u65 Z441 65)⟩,⟨Z1299,(R Z5024 u38 38),Z1299,Z1299⟩,⟨Z2203,Z5869,Z2203,Z2203⟩,⟨Z3108,Z6735,Z3108,Z3108⟩⟩,⟨⟨Z608,(R Z4388 u38 38),(R Z7796 u118 118),Z608⟩,⟨Z1404,Z5171,Z1404,Z1404⟩,⟨(R u106 Z2392 106),(R Z6078 u70 70),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u127 Z3255 127),(R Z6854 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4684,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1549 u96 96),(R Z5462 u96 96),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u49 Z2610 49),Z6242,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3553,(R Z7035 u70 70),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3635,Z7104,(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4742 u38 38),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5556 u38 38),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6308,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨(R u1 Z195 1),Z3874,Z7245,(R u1 Z195 1)⟩,⟨Z1148,(R Z4910 u96 96),Z1148,Z1148⟩,⟨(R Z2025 u104 104),(R Z5790 u38 38),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u106 Z2997 106),Z6591,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z496,Z4173,Z7631,Z496⟩,⟨Z1322,Z5056,Z1322,Z1322⟩,⟨(R u108 Z2287 108),Z5980,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u127 Z3163 127),(R Z6762 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z669,Z4456,Z669,Z669⟩,⟨Z1447,(R (R Z5236 u84 84) u96 96),Z1447,Z1447⟩,⟨(R u49 Z2509 49),Z6128,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3291 127),(R Z6901 u70 70),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z35,Z3706,Z7134,Z35⟩,⟨Z917,(R Z4781 u84 84),Z917,Z917⟩,⟨(R Z1812 u100 100),(R Z5600 u96 96),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u22 Z2768 22),Z6420,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u15 Z315 15),Z4000,(R Z7288 u118 118),(R u15 Z315 15)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4966,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2095,(R Z5813 u38 38),Z2095,Z2095⟩,⟨(R u63 Z3023 63),(R Z6668 u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4236 u84 84),Z7682,(R u79 Z543 79)⟩,⟨Z1340,Z5113,Z1340,Z1340⟩,⟨Z2343,Z6020,Z2343,Z2343⟩,⟨Z3210,(R Z6791 u118 118),Z3210,Z3210⟩⟩,⟨⟨Z713,(R Z4524 u96 96),Z713,Z713⟩,⟨Z1495,(R (R Z5267 u84 84) u96 96),Z1495,Z1495⟩,⟨(R u113 Z2537 113),Z6172,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3417,(R Z6935 u70 70),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3760,Z7179,(R u65 Z71 65)⟩,⟨Z974,Z4836,Z974,Z974⟩,⟨(R Z1892 u38 38),(R Z5660 u96 96),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2859,(R Z6488 u118 118),Z2859,Z2859⟩⟩,⟨⟨(R u88 Z385 88),Z4068,Z7350,(R u88 Z385 88)⟩,⟨Z1287,(R Z4993 u38 38),Z1287,Z1287⟩,⟨(R u106 Z2172 106),Z5836,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3075,(R Z6716 u70 70),Z3075,Z3075⟩⟩,⟨⟨(R Z590 u44 44),Z4350,(R Z7732 u118 118),(R Z590 u44 44)⟩,⟨Z1392,(R Z5145 u96 96),Z1392,Z1392⟩,⟨(R u106 Z2380 106),(R Z6052 u70 70),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3239 63),Z6829,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4628,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u22 Z1515 22),(R Z5305 u84 84),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2570 113),Z6212,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3493,(R (R Z6990 u70 70) u118 118),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3832,Z7218,(R u65 Z130 65)⟩,⟨(R Z1071 u86 86),Z4877,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1955,(R (R Z5723 u38 38) u96 96),Z1955,Z1955⟩,⟨(R u113 Z2952 113),Z6548,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4112,(R Z7451 u118 118),(R u65 Z450 65)⟩,⟨Z1303,(R Z5028 u38 38),Z1303,Z1303⟩,⟨(R Z2214 u44 44),Z5874,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3112,Z6739,Z3112,Z3112⟩⟩,⟨⟨Z612,Z4397,(R Z7842 u118 118),Z612⟩,⟨Z1408,Z5183,Z1408,Z1408⟩,⟨Z2401,(R Z6088 u70 70),Z2401,Z2401⟩,⟨(R u127 Z3259 127),Z6878,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4694,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5510 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2624 113),Z6250,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3572,Z7040,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3661,Z7108,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4754,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5563,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2700,Z6328,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z207 1),Z3881,Z7254,(R u1 Z207 1)⟩,⟨(R u88 Z1156 88),Z4919,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u40 (R u36 Z2035 36) 40),(R Z5794 u38 38),(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,⟨(R u106 Z3003 106),Z6599,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u106 Z500 106),Z4184,Z7639,(R u106 Z500 106)⟩,⟨Z1326,(R Z5065 u84 84),Z1326,Z1326⟩,⟨Z2313,Z5987,Z2313,Z2313⟩,⟨Z3175,Z6768,Z3175,Z3175⟩⟩,⟨⟨Z682,Z4466,Z682,Z682⟩,⟨Z1471,(R Z5244 u84 84),Z1471,Z1471⟩,⟨(R u113 Z2525 113),Z6140,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3296 127),(R Z6906 u70 70),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3733,Z7142,(R u1 Z39 1)⟩,⟨Z937,Z4813,Z937,Z937⟩,⟨Z1817,(R Z5607 u96 96),Z1817,Z1817⟩,⟨(R u63 Z2815 63),Z6448,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4028,(R Z7292 u118 118),(R u79 Z331 79)⟩,⟨Z1259,Z4975,Z1259,Z1259⟩,⟨(R Z2108 u42 42),Z5823,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3037 63),Z6692,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4244 u84 84),Z7686,(R u79 Z551 79)⟩,⟨Z1366,Z5119,Z1366,Z1366⟩,⟨Z2348,Z6028,Z2348,Z2348⟩,⟨Z3222,Z6815,Z3222,Z3222⟩⟩,⟨⟨Z720,(R Z4548 u96 96),Z720,Z720⟩,⟨Z1500,(R (R Z5281 u38 38) u84 84),Z1500,Z1500⟩,⟨Z2541,Z6188,Z2541,Z2541⟩,⟨Z3434,(R Z6943 u70 70),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3764,Z7187,(R u1 Z91 1)⟩,⟨Z984,(R Z4851 u96 96),Z984,Z984⟩,⟨Z1899,Z5681,Z1899,Z1899⟩,⟨(R u88 Z2903 88),Z6504,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u1 Z408 1),Z4076,Z7367,(R u1 Z408 1)⟩,⟨Z1291,(R Z5004 u96 96),Z1291,Z1291⟩,⟨(R u108 (R u106 Z2176 106) 108),Z5855,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z3093,(R Z6721 u70 70),Z3093,Z3093⟩⟩,⟨⟨Z599,Z4362,Z7740,Z599⟩,⟨Z1396,(R Z5159 u38 38),Z1396,Z1396⟩,⟨Z2384,(R Z6060 u70 70),Z2384,Z2384⟩,⟨(R u63 Z3247 63),Z6836,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4636,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1519,(R Z5309 u84 84),Z1519,Z1519⟩,⟨(R u113 Z2577 113),Z6224,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3505,(R (R Z6999 u70 70) u118 118),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3848,Z7226,(R u36 Z159 36)⟩,⟨(R u22 Z1081 22),Z4881,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R Z5729 u96 96),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R u113 Z2958 113),Z6560,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z471,Z4130,(R Z7486 u118 118),Z471⟩,⟨Z1307,Z5034,Z1307,Z1307⟩,⟨(R u108 Z2225 108),Z5918,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u108 Z3116 108),Z6747,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u15 Z632 15),Z4408,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1412,Z5189,Z1412,Z1412⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6094 u70 70) u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3263 127),(R Z6883 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z764 15),Z4710,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5521 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2635 113),Z6260,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3591,Z7050,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3690,Z7117,(R u65 Z25 65)⟩,⟨Z864,Z4767,Z864,Z864⟩,⟨(R u106 Z1756 106),Z5579,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2719 49),(R Z6342 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3902,Z7259,(R u65 Z237 65)⟩,⟨(R u88 Z1162 88),(R (R Z4926 u84 84) u96 96),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u40 Z2039 40),(R Z5804 u38 38),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u106 Z3007 106),Z6620,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4202 u84 84),Z7643,(R u106 Z505 106)⟩,⟨Z1331,(R Z5070 u84 84),Z1331,Z1331⟩,⟨Z2326,Z5994,Z2326,Z2326⟩,⟨Z3194,Z6776,Z3194,Z3194⟩⟩,⟨⟨Z690,Z4496,Z690,Z690⟩,⟨Z1481,(R Z5254 u84 84),Z1481,Z1481⟩,⟨(R u113 Z2529 113),Z6156,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3324,(R Z6914 u70 70),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3741,Z7169,(R u1 Z43 1)⟩,⟨Z961,Z4822,Z961,Z961⟩,⟨(R u40 (R u36 Z1824 36) 40),Z5628,(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,⟨(R u127 Z2837 127),Z6460,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4038,(R Z7305 u118 118),(R u79 Z341 79)⟩,⟨Z1264,(R Z4982 u38 38),Z1264,Z1264⟩,⟨(R u106 Z2116 106),Z5827,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3051 127),(R Z6703 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z562,Z4316,(R Z7695 u118 118),Z562⟩,⟨Z1375,Z5134,Z1375,Z1375⟩,⟨Z2364,(R Z6034 u70 70),Z2364,Z2364⟩,⟨(R Z3227 u118 118),Z6819,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4604 u38 38),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u22 Z1505 22),(R Z5286 u84 84),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u49 Z2545 49),Z6195,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3454,(R Z6971 u70 70),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3773,Z7192,(R u65 Z115 65)⟩,⟨(R Z995 u24 24),(R Z4858 u96 96),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1906,Z5703,Z1906,Z1906⟩,⟨(R u49 Z2921 49),(R Z6526 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4088 u38 38),Z7422,(R u1 Z426 1)⟩,⟨Z1295,(R Z5010 u96 96),Z1295,Z1295⟩,⟨(R u106 Z2181 106),Z5863,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3101,(R (R Z6729 u70 70) u118 118),Z3101,Z3101⟩⟩,⟨⟨(R u108 Z604 108),Z4372,Z7767,(R u108 Z604 108)⟩,⟨Z1400,(R Z5163 u38 38),Z1400,Z1400⟩,⟨Z2388,(R Z6067 u70 70),Z2388,Z2388⟩,⟨(R u127 Z3251 127),Z6845,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4648,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1536,(R Z5422 u38 38),Z1536,Z1536⟩,⟨(R u49 Z2596 49),Z6230,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3536,(R (R Z7025 u70 70) u118 118),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z178,Z3859,Z7234,Z178⟩,⟨(R u22 Z1085 22),Z4893,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R u40 Z1978 40),(R Z5743 u96 96),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2978,Z6566,Z2978,Z2978⟩⟩,⟨⟨(R Z483 u42 42),Z4142,Z7585,(R Z483 u42 42)⟩,⟨Z1314,Z5047,Z1314,Z1314⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z5956 u70 70),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u63 Z3127 63),Z6752,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4424,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1424,(R Z5218 u84 84),Z1424,Z1424⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6099 u70 70),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3267 63),(R Z6888 u70 70),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4720,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1628 u24 24),(R Z5538 u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u36 Z2664 36),Z6282,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3613,Z7065,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3619,Z7095,(R u1 Z5 1)⟩,⟨(R u79 Z791 79),(R Z4734 u84 84),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5553 u38 38),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2684,Z6292,Z2684,Z2684⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3864,Z7240,(R (R Z192 u84 84) u100 100)⟩,⟨(R u22 Z1096 22),(R Z4904 u84 84),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2016,(R Z5750 u96 96),Z2016,Z2016⟩,⟨Z2992,Z6580,Z2992,Z2992⟩⟩,⟨⟨(R u106 Z489 106),Z4168,Z7604,(R u106 Z489 106)⟩,⟨Z1319,Z5053,Z1319,Z1319⟩,⟨(R u108 (R u106 Z2280 106) 108),Z5966,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u127 Z3153 127),Z6758,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4450,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1443 u96 96),(R Z5231 u84 84),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u108 Z2492 108),Z6112,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u63 Z3272 63),(R Z6898 u70 70),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3701,Z7127,(R u65 Z30 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z4776 u84 84),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1783,Z5586,Z1783,Z1783⟩,⟨(R u113 Z2745 113),Z6410,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z300,Z3990,(R Z7270 u118 118),Z300⟩,⟨(R u88 Z1218 88),(R Z4935 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u40 Z2050 40),(R Z5810 u38 38),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z3013,Z6663,Z3013,Z3013⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4218 u38 38) u84 84),(R Z7658 u118 118),(R u15 Z519 15)⟩,⟨Z1337,(R Z5106 u38 38),Z1337,Z1337⟩,⟨Z2338,Z6015,Z2338,Z2338⟩,⟨Z3200,Z6783,Z3200,Z3200⟩⟩,⟨⟨Z704,Z4512,Z704,Z704⟩,⟨Z1492,(R (R Z5264 u84 84) u96 96),Z1492,Z1492⟩,⟨(R u113 Z2534 113),Z6167,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3378,(R Z6929 u70 70),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,Z7176,(R u65 Z65 65)⟩,⟨Z969,(R Z4829 u38 38),Z969,Z969⟩,⟨(R u36 Z1834 36),Z5648,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u127 Z2849 127),Z6480,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z353,(R Z4056 u84 84),Z7340,Z353⟩,⟨Z1283,Z4989,Z1283,Z1283⟩,⟨(R u108 (R u106 Z2165 106) 108),Z5833,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u127 Z3063 127),(R Z6713 u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4336 u38 38),Z7729,(R Z587 u44 44)⟩,⟨Z1388,(R Z5140 u96 96),Z1388,Z1388⟩,⟨Z2377,(R Z6042 u70 70),Z2377,Z2377⟩,⟨(R u63 Z3235 63),Z6826,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4616 u38 38),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1512,(R Z5301 u84 84),Z1512,Z1512⟩,⟨(R u49 Z2550 49),Z6204,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3467,(R (R Z6980 u70 70) u118 118),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3826,Z7201,(R u65 Z127 65)⟩,⟨Z1063,(R Z4873 u38 38),Z1063,Z1063⟩,⟨Z1920,(R (R Z5720 u38 38) u96 96),Z1920,Z1920⟩,⟨(R u113 Z2943 113),Z6539,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4104,(R Z7442 u118 118),(R u65 Z446 65)⟩,⟨Z1300,(R Z5025 u38 38),Z1300,Z1300⟩,⟨Z2204,Z5870,Z2204,Z2204⟩,⟨(R u108 Z3109 108),Z6736,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u108 Z609 108),Z4389,(R Z7813 u118 118),(R u108 Z609 108)⟩,⟨Z1405,Z5178,Z1405,Z1405⟩,⟨(R u106 Z2393 106),(R Z6079 u70 70),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3256 127),(R Z6861 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4688,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5477 u38 38),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2621 113),Z6244,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3559,(R (R Z7036 u70 70) u118 118),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3637,(R Z7105 u118 118),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4745,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5557 u38 38),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6312,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨(R u1 Z200 1),Z3875,(R Z7246 u118 118),(R u1 Z200 1)⟩,⟨(R Z1150 u24 24),(R Z4912 u38 38),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2027 u104 104),(R Z5791 u38 38),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2998,Z6592,Z2998,Z2998⟩⟩,⟨⟨Z497,Z4174,(R Z7632 u118 118),Z497⟩,⟨Z1323,(R Z5061 u84 84),Z1323,Z1323⟩,⟨(R u108 (R Z2293 u100 100) 108),Z5981,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u127 Z3164 127),Z6763,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z671,Z4460,Z671,Z671⟩,⟨Z1464,(R (R Z5238 u38 38) u84 84),Z1464,Z1464⟩,⟨(R u49 Z2515 49),Z6131,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3292 127),(R Z6902 u70 70),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3716,(R Z7135 u118 118),(R u1 Z36 1)⟩,⟨Z922,(R Z4782 u84 84),Z922,Z922⟩,⟨(R Z1813 u100 100),(R Z5604 u96 96),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2774 u38 38),Z6428,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4014 u38 38),Z7289,(R u15 Z318 15)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z4968 u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R Z2104 u42 42),(R Z5814 u38 38),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3024 63),Z6671,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4238 u84 84),(R Z7683 u118 118),(R u79 Z544 79)⟩,⟨Z1341,Z5114,Z1341,Z1341⟩,⟨Z2344,(R Z6023 u118 118),Z2344,Z2344⟩,⟨Z3213,Z6806,Z3213,Z3213⟩⟩,⟨⟨Z716,(R Z4530 u96 96),Z716,Z716⟩,⟨Z1496,(R (R Z5277 u38 38) u84 84),Z1496,Z1496⟩,⟨(R u113 Z2538 113),Z6174,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3418,(R Z6936 u70 70),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3761,Z7184,(R Z87 u70 70)⟩,⟨Z978,Z4843,Z978,Z978⟩,⟨(R Z1893 u38 38),(R Z5661 u96 96),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u40 Z2871 40),Z6492,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u88 Z396 88),Z4070,(R Z7351 u118 118),(R u88 Z396 88)⟩,⟨Z1288,Z5000,Z1288,Z1288⟩,⟨(R u108 (R u106 Z2173 106) 108),Z5837,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨Z3082,(R Z6718 u70 70),Z3082,Z3082⟩⟩,⟨⟨(R Z591 u44 44),Z4354,Z7735,(R Z591 u44 44)⟩,⟨Z1393,(R Z5146 u96 96),Z1393,Z1393⟩,⟨(R u106 Z2381 106),(R Z6054 u70 70),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3241 63),Z6830,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4630,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1516,(R Z5306 u84 84),Z1516,Z1516⟩,⟨(R u113 Z2571 113),Z6218,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3495,(R Z6991 u70 70),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z141,Z3842,Z7223,Z141⟩,⟨(R Z1072 u86 86),Z4878,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R Z5724 u38 38) u96 96),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u113 Z2953 113),Z6555,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4116,Z7458,(R u65 Z452 65)⟩,⟨Z1304,Z5030,Z1304,Z1304⟩,⟨(R u108 Z2217 108),Z5883,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3113 108),Z6744,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z618,Z4400,(R Z7849 u118 118),Z618⟩,⟨Z1409,Z5185,Z1409,Z1409⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6090 u70 70),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3260 127),(R Z6879 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4696,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5512 u38 38),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2632 113),Z6252,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3575,Z7041,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3665,Z7114,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4757 u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1712,Z5564,Z1712,Z1712⟩,⟨(R u49 Z2701 49),Z6336,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3882,(R Z7255 u118 118),(R u1 Z213 1)⟩,⟨(R u88 Z1158 88),Z4920,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u40 (R u36 Z2036 36) 40),(R Z5795 u38 38),(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,⟨Z3004,Z6600,Z3004,Z3004⟩⟩,⟨⟨(R u106 Z501 106),Z4188,Z7640,(R u106 Z501 106)⟩,⟨Z1327,(R Z5067 u84 84),Z1327,Z1327⟩,⟨Z2314,Z5988,Z2314,Z2314⟩,⟨Z3177,Z6769,Z3177,Z3177⟩⟩,⟨⟨Z684,Z4468,Z684,Z684⟩,⟨Z1478,(R Z5245 u84 84),Z1478,Z1478⟩,⟨(R u113 Z2526 113),Z6147,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3298 127),(R Z6907 u70 70),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3735,Z7144,(R u1 Z40 1)⟩,⟨Z940,(R Z4815 u96 96),Z940,Z940⟩,⟨(R u40 (R u36 Z1819 36) 40),(R Z5621 u38 38),(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨(R u63 Z2821 63),Z6452,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4032,Z7295,(R u79 Z334 79)⟩,⟨Z1260,Z4977,Z1260,Z1260⟩,⟨(R u106 Z2110 106),Z5824,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3045 127),(R Z6695 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4246 u84 84),(R Z7687 u118 118),(R u79 Z555 79)⟩,⟨Z1369,Z5123,Z1369,Z1369⟩,⟨Z2351,(R Z6030 u70 70),Z2351,Z2351⟩,⟨(R Z3224 u118 118),(R Z6816 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R Z721 u70 70),(R Z4590 u38 38),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u22 Z1502 22),(R (R Z5282 u38 38) u84 84),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u49 Z2542 49),Z6190,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3437,(R (R Z6944 u70 70) u118 118),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3765,Z7189,(R u1 Z92 1)⟩,⟨Z985,(R Z4853 u96 96),Z985,Z985⟩,⟨Z1900,Z5693,Z1900,Z1900⟩,⟨(R (R Z2906 u104 104) u118 118),Z6512,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4078 u96 96),Z7392,(R u1 Z411 1)⟩,⟨Z1292,(R Z5007 u96 96),Z1292,Z1292⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5856,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R Z3094 u44 44),(R Z6722 u70 70),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u108 Z600 108),Z4366,(R Z7746 u118 118),(R u108 Z600 108)⟩,⟨Z1397,(R Z5160 u38 38),Z1397,Z1397⟩,⟨(R u106 Z2385 106),(R Z6062 u70 70),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u127 Z3248 127),(R Z6837 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4638,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u22 Z1520 22),(R Z5310 u84 84),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R Z2593 u118 118),(R Z6226 u118 118),(R Z2593 u118 118),(R Z2593 u118 118)⟩,⟨Z3510,(R Z7000 u70 70),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3849,Z7227,(R u36 Z160 36)⟩,⟨(R u22 Z1082 22),Z4882,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R (R Z1975 u70 70) u118 118),(R Z5730 u96 96),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨Z2961,(R Z6562 u118 118),Z2961,Z2961⟩⟩,⟨⟨Z476,Z4136,Z7567,Z476⟩,⟨Z1308,Z5035,Z1308,Z1308⟩,⟨Z2235,Z5931,Z2235,Z2235⟩,⟨(R u108 Z3117 108),Z6748,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u15 Z633 15),Z4412,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1413,Z5190,Z1413,Z1413⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6095 u70 70) u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3264,(R Z6884 u70 70),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z765 15),Z4712,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5530,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2636 113),Z6264,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3593,(R Z7051 u118 118),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3691,Z7118,(R u65 Z26 65)⟩,⟨(R u22 Z875 22),(R Z4770 u84 84),(R u22 Z875 22),(R u22 Z875 22)⟩,⟨(R u106 Z1758 106),Z5581,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2738 113),(R Z6344 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3922,Z7261,(R u65 Z238 65)⟩,⟨Z1168,(R (R Z4928 u38 38) u84 84),Z1168,Z1168⟩,⟨(R u40 Z2040 40),(R Z5805 u38 38),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u106 Z3008 106),(R Z6623 u118 118),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z506,(R Z4204 u84 84),Z7648,Z506⟩,⟨Z1332,(R Z5071 u84 84),Z1332,Z1332⟩,⟨Z2328,Z5996,Z2328,Z2328⟩,⟨Z3195,(R Z6777 u118 118),Z3195,Z3195⟩⟩,⟨⟨Z691,Z4498,Z691,Z691⟩,⟨Z1482,(R Z5255 u84 84),Z1482,Z1482⟩,⟨(R u113 Z2530 113),Z6159,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3325,(R (R Z6915 u70 70) u118 118),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3743,(R Z7170 u118 118),(R u1 Z44 1)⟩,⟨(R Z964 u84 84),Z4824,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u40 (R u36 Z1825 36) 40),Z5629,(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨(R u127 Z2840 127),Z6464,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4040,Z7332,(R u79 Z343 79)⟩,⟨Z1265,Z4983,Z1265,Z1265⟩,⟨Z2122,Z5828,Z2122,Z2122⟩,⟨(R u127 Z3056 127),(R Z6704 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z565,Z4320,Z7696,Z565⟩,⟨Z1376,Z5135,Z1376,Z1376⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6035 u70 70),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R Z3228 u118 118),Z6820,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4606 u38 38),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u22 Z1508 22),(R Z5288 u84 84),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2546 49),Z6196,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3456,(R Z6972 u70 70),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3810,Z7193,(R u65 Z116 65)⟩,⟨(R Z996 u24 24),(R Z4868 u38 38),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z1911,Z5704,Z1911,Z1911⟩,⟨(R u49 Z2926 49),(R Z6528 u118 118),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4090,Z7423,(R u65 Z434 65)⟩,⟨Z1296,(R Z5011 u96 96),Z1296,Z1296⟩,⟨(R u106 Z2182 106),Z5864,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u108 Z3105 108),(R Z6730 u70 70),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z605,Z4376,(R Z7768 u118 118),Z605⟩,⟨Z1401,(R Z5164 u38 38),Z1401,Z1401⟩,⟨Z2389,(R Z6068 u70 70),Z2389,Z2389⟩,⟨(R u127 Z3252 127),(R Z6846 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4676,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1545,Z5429,Z1545,Z1545⟩,⟨(R u49 Z2597 49),Z6231,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3538,(R Z7031 u70 70),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3860,Z7235,(R Z188 u84 84)⟩,⟨(R u22 Z1086 22),Z4894,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u40 Z1983 40),(R Z5746 u96 96),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R Z2986 u42 42),Z6567,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R Z484 u42 42),Z4144,Z7587,(R Z484 u42 42)⟩,⟨Z1315,Z5049,Z1315,Z1315⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5959,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u63 Z3128 63),Z6753,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4426 u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1430,(R Z5222 u84 84),Z1430,Z1430⟩,⟨Z2454,(R Z6100 u70 70),Z2454,Z2454⟩,⟨(R u63 Z3268 63),(R Z6889 u70 70),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z785 79),Z4724,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1629,(R Z5539 u96 96),Z1629,Z1629⟩,⟨Z2665,Z6284,Z2665,Z2665⟩,⟨Z3614,Z7069,Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3620,Z7096,(R u1 Z9 1)⟩,⟨(R u79 Z793 79),Z4737,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5554 u38 38),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2694 u100 100),Z6304,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3866,Z7242,(R (R Z193 u84 84) u100 100)⟩,⟨(R (R u22 Z1098 22) u24 24),Z4907,(R (R u22 Z1098 22) u24 24),(R (R u22 Z1098 22) u24 24)⟩,⟨Z2019,(R Z5751 u96 96),Z2019,Z2019⟩,⟨(R u106 Z2994 106),Z6587,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u106 Z492 106),Z4170,Z7620,(R u106 Z492 106)⟩,⟨Z1320,Z5054,Z1320,Z1320⟩,⟨(R u108 (R u106 Z2281 106) 108),Z5968,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u127 Z3154 127),Z6760,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4452,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5232 u84 84),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u108 Z2493 108),Z6120,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u63 Z3273 63),(R (R Z6899 u70 70) u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3703,Z7128,(R u65 Z32 65)⟩,⟨(R Z914 u84 84),(R Z4778 u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1808,Z5594,Z1808,Z1808⟩,⟨(R Z2750 u118 118),Z6412,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u15 Z308 15),Z3992,(R Z7281 u118 118),(R u15 Z308 15)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z4936 u84 84),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R u40 (R Z2054 u38 38) 40),(R Z5811 u38 38),(R u40 (R Z2054 u38 38) 40),(R u40 (R Z2054 u38 38) 40)⟩,⟨Z3018,Z6664,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z531 15),(R Z4224 u84 84),(R Z7665 u118 118),(R u15 Z531 15)⟩,⟨Z1338,Z5110,Z1338,Z1338⟩,⟨Z2341,Z6016,Z2341,Z2341⟩,⟨Z3201,Z6784,Z3201,Z3201⟩⟩,⟨⟨Z707,(R (R Z4520 u38 38) u96 96),Z707,Z707⟩,⟨Z1493,(R (R Z5265 u84 84) u96 96),Z1493,Z1493⟩,⟨(R u113 Z2535 113),Z6168,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3380,(R (R Z6930 u70 70) u118 118),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3758,Z7177,(R u65 Z69 65)⟩,⟨Z972,Z4830,Z972,Z972⟩,⟨(R u40 (R u36 Z1837 36) 40),(R (R Z5654 u38 38) u96 96),(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,⟨(R u127 Z2850 127),Z6484,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z354,Z4062,(R Z7341 u118 118),Z354⟩,⟨Z1285,Z4990,Z1285,Z1285⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5834,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3068,(R Z6714 u70 70),Z3068,Z3068⟩⟩,⟨⟨(R Z588 u44 44),Z4338,(R Z7730 u118 118),(R Z588 u44 44)⟩,⟨Z1389,(R Z5143 u96 96),Z1389,Z1389⟩,⟨Z2378,(R Z6044 u70 70),Z2378,Z2378⟩,⟨(R u63 Z3237 63),(R Z6827 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4617 u38 38),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1513,(R Z5303 u84 84),Z1513,Z1513⟩,⟨(R u49 Z2551 49),Z6210,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3488,(R Z6982 u70 70),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3829,Z7215,(R u65 Z128 65)⟩,⟨Z1064,(R Z4874 u38 38),Z1064,Z1064⟩,⟨Z1922,(R (R Z5721 u38 38) u96 96),Z1922,Z1922⟩,⟨(R u113 Z2946 113),Z6540,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4106,Z7444,(R u65 Z447 65)⟩,⟨Z1301,(R Z5026 u38 38),Z1301,Z1301⟩,⟨(R Z2211 u44 44),Z5871,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3110,Z6737,Z3110,Z3110⟩⟩,⟨⟨(R u108 Z610 108),Z4390,(R Z7838 u118 118),(R u108 Z610 108)⟩,⟨Z1406,Z5179,Z1406,Z1406⟩,⟨Z2394,(R Z6080 u70 70),Z2394,Z2394⟩,⟨(R u127 Z3257 127),Z6871,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z758,Z4691,Z758,Z758⟩,⟨(R Z1551 u86 86),Z5495,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u113 Z2622 113),Z6246,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3560,Z7037,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3639,Z7106,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4749,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5558 u38 38),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6316,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨(R u1 Z201 1),Z3878,Z7247,(R u1 Z201 1)⟩,⟨(R Z1153 u24 24),Z4916,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2028 u104 104),(R Z5792 u38 38),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u106 Z3001 106),(R Z6595 u118 118),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u106 Z498 106),Z4176,Z7633,(R u106 Z498 106)⟩,⟨Z1324,(R (R Z5062 u84 84) u96 96),Z1324,Z1324⟩,⟨Z2295,Z5984,Z2295,Z2295⟩,⟨(R u127 Z3165 127),Z6764,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z676,Z4462,Z676,Z676⟩,⟨Z1465,(R Z5239 u84 84),Z1465,Z1465⟩,⟨(R u49 Z2518 49),Z6132,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3293 127),(R Z6904 u70 70),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3719,Z7136,(R u1 Z37 1)⟩,⟨Z925,(R Z4783 u84 84),Z925,Z925⟩,⟨(R Z1814 u100 100),(R Z5605 u96 96),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2806,Z6440,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z320 15),(R Z4016 u38 38),(R Z7290 u118 118),(R u15 Z320 15)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z4970 u38 38),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2105 u42 42),(R Z5815 u38 38),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3025 63),Z6672,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4240 u84 84),Z7684,(R u79 Z545 79)⟩,⟨Z1343,(R Z5116 u96 96),Z1343,Z1343⟩,⟨Z2345,(R Z6024 u118 118),Z2345,Z2345⟩,⟨Z3216,Z6807,Z3216,Z3216⟩⟩,⟨⟨(R Z718 u70 70),(R Z4538 u96 96),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1497,(R (R Z5279 u38 38) u84 84),Z1497,Z1497⟩,⟨(R u113 Z2539 113),Z6176,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3420,(R Z6937 u70 70),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z88,Z3762,Z7185,Z88⟩,⟨Z979,Z4845,Z979,Z979⟩,⟨(R Z1894 u38 38),(R Z5662 u96 96),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2881 u24 24),Z6496,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4072,Z7352,(R (R Z401 u70 70) u104 104)⟩,⟨Z1289,Z5001,Z1289,Z1289⟩,⟨(R u108 (R u106 Z2174 106) 108),Z5853,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨Z3086,(R Z6719 u70 70),Z3086,Z3086⟩⟩,⟨⟨Z593,Z4356,Z7738,Z593⟩,⟨Z1394,(R Z5147 u96 96),Z1394,Z1394⟩,⟨Z2382,(R Z6056 u70 70),Z2382,Z2382⟩,⟨(R u63 Z3242 63),Z6833,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4632,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u22 Z1517 22),(R Z5307 u84 84),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2575 113),Z6219,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3496,(R Z6992 u70 70),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3845,Z7224,(R u36 Z150 36)⟩,⟨(R Z1074 u86 86),Z4879,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z5726 u96 96),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u113 Z2955 113),Z6556,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z455,Z4120,(R Z7459 u118 118),Z455⟩,⟨Z1305,Z5032,Z1305,Z1305⟩,⟨(R u108 Z2223 108),Z5890,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3114 108),Z6745,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z621 15),Z4404,(R Z7851 u118 118),(R u15 Z621 15)⟩,⟨Z1410,Z5187,Z1410,Z1410⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6091 u70 70),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3261 127),(R Z6881 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4704,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5517,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2633 113),Z6254,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3578,Z7042,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3666,Z7115,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4759 u38 38),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5575,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2706 49),Z6339,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3883,Z7256,(R u65 Z232 65)⟩,⟨(R u88 Z1159 88),(R Z4923 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u40 (R u36 Z2037 36) 40),(R Z5802 u38 38),(R u40 (R u36 Z2037 36) 40),(R u40 (R u36 Z2037 36) 40)⟩,⟨(R u106 Z3005 106),Z6608,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4196 u84 84),(R Z7641 u118 118),(R u106 Z503 106)⟩,⟨Z1328,(R Z5068 u84 84),Z1328,Z1328⟩,⟨Z2318,Z5991,Z2318,Z2318⟩,⟨Z3182,Z6773,Z3182,Z3182⟩⟩,⟨⟨Z688,(R Z4470 u96 96),Z688,Z688⟩,⟨Z1479,(R Z5246 u84 84),Z1479,Z1479⟩,⟨(R u113 Z2527 113),Z6148,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R Z3316 u96 96),(R Z6908 u70 70),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3737,(R Z7161 u118 118),(R u1 Z41 1)⟩,⟨Z941,(R Z4817 u38 38),Z941,Z941⟩,⟨(R u36 Z1821 36),(R Z5622 u38 38),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u63 Z2826 63),Z6455,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4034,Z7296,(R u79 Z335 79)⟩,⟨Z1261,Z4978,Z1261,Z1261⟩,⟨(R u106 Z2113 106),Z5825,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3049 127),(R Z6696 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4248 u84 84),Z7688,(R u79 Z556 79)⟩,⟨Z1370,(R Z5127 u96 96),Z1370,Z1370⟩,⟨Z2352,(R Z6031 u70 70),Z2352,Z2352⟩,⟨(R Z3225 u118 118),Z6817,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R Z722 u70 70),(R Z4592 u38 38),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1503,(R (R Z5283 u38 38) u84 84),Z1503,Z1503⟩,⟨(R u49 Z2543 49),Z6192,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3451,(R Z6961 u70 70),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3769,Z7190,(R u1 Z100 1)⟩,⟨Z986,(R Z4855 u96 96),Z986,Z986⟩,⟨Z1901,Z5694,Z1901,Z1901⟩,⟨Z2912,Z6518,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z414 1),(R Z4080 u96 96),(R Z7393 u118 118),(R u1 Z414 1)⟩,⟨Z1293,(R Z5008 u96 96),Z1293,Z1293⟩,⟨(R u108 (R u106 Z2178 106) 108),Z5857,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R Z3096 u44 44),(R Z6727 u70 70),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u108 Z601 108),Z4368,Z7756,(R u108 Z601 108)⟩,⟨Z1398,(R Z5161 u38 38),Z1398,Z1398⟩,⟨(R u106 Z2386 106),(R Z6063 u70 70),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3249 127),Z6838,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4640,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1532,(R Z5311 u84 84),Z1532,Z1532⟩,⟨Z2594,(R Z6227 u118 118),Z2594,Z2594⟩,⟨Z3515,(R Z7006 u70 70),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3854,Z7228,(R u36 Z161 36)⟩,⟨(R u22 Z1083 22),Z4889,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),(R Z5731 u96 96),(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨Z2965,(R Z6563 u118 118),Z2965,Z2965⟩⟩,⟨⟨(R Z481 u42 42),Z4138,Z7574,(R Z481 u42 42)⟩,⟨Z1310,Z5042,Z1310,Z1310⟩,⟨Z2241,Z5942,Z2241,Z2241⟩,⟨Z3119,Z6749,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z634 15),Z4420,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1414,Z5192,Z1414,Z1414⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6096 u70 70) u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3265 63),(R Z6885 u70 70),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4716,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5531,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2645,Z6272,Z2645,Z2645⟩,⟨Z3595,Z7052,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3692,Z7119,(R u65 Z27 65)⟩,⟨Z888,(R Z4771 u84 84),Z888,Z888⟩,⟨(R Z1761 u100 100),Z5582,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2739 113),Z6348,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3976,Z7262,(R u65 Z239 65)⟩,⟨Z1171,(R Z4929 u84 84),Z1171,Z1171⟩,⟨(R u40 (R u36 Z2047 36) 40),(R Z5806 u38 38),(R u40 (R u36 Z2047 36) 40),(R u40 (R u36 Z2047 36) 40)⟩,⟨Z3009,(R Z6624 u118 118),Z3009,Z3009⟩⟩,⟨⟨Z512,(R Z4208 u84 84),Z7649,Z512⟩,⟨Z1334,(R Z5072 u84 84),Z1334,Z1334⟩,⟨Z2329,Z6000,Z2329,Z2329⟩,⟨Z3196,Z6778,Z3196,Z3196⟩⟩,⟨⟨Z694,Z4500,Z694,Z694⟩,⟨Z1483,(R Z5257 u84 84),Z1483,Z1483⟩,⟨(R u113 Z2531 113),Z6160,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3326,(R Z6916 u70 70),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3745,Z7171,(R u1 Z45 1)⟩,⟨(R Z965 u84 84),Z4825,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u36 Z1828 36),Z5638,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u127 Z2841 127),Z6471,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4048,Z7333,(R u79 Z344 79)⟩,⟨Z1273,Z4986,Z1273,Z1273⟩,⟨Z2135,Z5829,Z2135,Z2135⟩,⟨(R u127 Z3057 127),Z6707,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z567,Z4322,Z7702,Z567⟩,⟨Z1381,Z5136,Z1381,Z1381⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6036 u70 70),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R Z3229 u118 118),Z6821,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4608 u38 38),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u22 Z1509 22),(R Z5289 u84 84),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2547 49),Z6198,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3460,(R Z6973 u70 70),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3813,Z7198,(R u65 Z117 65)⟩,⟨Z1023,(R Z4870 u38 38),Z1023,Z1023⟩,⟨Z1912,Z5707,Z1912,Z1912⟩,⟨(R u49 Z2930 49),Z6532,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z437 65),Z4092,Z7424,(R u65 Z437 65)⟩,⟨Z1297,(R Z5021 u38 38),Z1297,Z1297⟩,⟨(R u106 Z2187 106),Z5865,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3106,Z6731,Z3106,Z3106⟩⟩,⟨⟨(R u108 Z606 108),(R Z4378 u96 96),(R Z7794 u118 118),(R u108 Z606 108)⟩,⟨Z1402,Z5168,Z1402,Z1402⟩,⟨Z2390,(R Z6070 u70 70),Z2390,Z2390⟩,⟨(R u127 Z3253 127),Z6847,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4678,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1547 u86 86) u96 96),Z5430,(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u49 Z2598 49),Z6232,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3539,(R (R Z7032 u70 70) u118 118),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3861,(R Z7236 u118 118),(R Z189 u100 100)⟩,⟨(R u22 Z1093 22),Z4898,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z1989,(R Z5747 u96 96),Z1989,Z1989⟩,⟨(R Z2989 u42 42),Z6568,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4146 u96 96),Z7588,(R Z485 u42 42)⟩,⟨Z1316,Z5050,Z1316,Z1316⟩,⟨(R u108 Z2274 108),Z5960,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3140 63),Z6754,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4436 u38 38),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1436,(R (R Z5224 u84 84) u96 96),Z1436,Z1436⟩,⟨(R u40 Z2468 40),Z6104,(R u40 Z2468 40),(R u40 Z2468 40)⟩,⟨(R u63 Z3269 63),(R Z6890 u70 70),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z786 79),Z4728,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1630 u24 24),(R Z5540 u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u36 Z2666 36),(R Z6286 u118 118),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3615,Z7071,Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3632,Z7098,(R u1 Z12 1)⟩,⟨(R Z810 u96 96),(R Z4740 u96 96),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5555 u38 38),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2695 u84 84),Z6306,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨Z194,Z3868,Z7244,Z194⟩,⟨Z1129,Z4909,Z1129,Z1129⟩,⟨(R Z2024 u104 104),(R Z5752 u96 96),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2995,Z6588,Z2995,Z2995⟩⟩,⟨⟨(R u106 Z495 106),Z4172,Z7629,(R u106 Z495 106)⟩,⟨Z1321,Z5055,Z1321,Z1321⟩,⟨(R u108 (R u106 Z2284 106) 108),Z5972,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u127 Z3162 127),Z6761,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4454,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1446 u84 84) u96 96),(R Z5233 u84 84),(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨(R Z2504 u104 104),Z6124,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3274 63),(R Z6900 u70 70),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3704,Z7131,(R u65 Z34 65)⟩,⟨(R Z915 u86 86),(R Z4780 u84 84),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1809,(R (R Z5599 u38 38) u96 96),Z1809,Z1809⟩,⟨(R u22 Z2762 22),Z6416,(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R u15 Z309 15),Z3996,Z7287,(R u15 Z309 15)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z4957 u38 38),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2083,(R Z5812 u38 38),Z2083,Z2083⟩,⟨(R u63 Z3019 63),(R Z6667 u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4232 u84 84),(R Z7676 u118 118),(R u79 Z539 79)⟩,⟨Z1339,Z5111,Z1339,Z1339⟩,⟨Z2342,Z6019,Z2342,Z2342⟩,⟨Z3203,Z6790,Z3203,Z3203⟩⟩,⟨⟨Z710,(R Z4522 u96 96),Z710,Z710⟩,⟨Z1494,(R (R Z5266 u84 84) u96 96),Z1494,Z1494⟩,⟨(R u113 Z2536 113),Z6170,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3412,(R Z6934 u70 70),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3759,Z7178,(R u65 Z70 65)⟩,⟨Z973,Z4834,Z973,Z973⟩,⟨Z1871,(R Z5659 u96 96),Z1871,Z1871⟩,⟨(R u127 Z2852 127),(R Z6486 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u40 Z366 40),Z4064,Z7342,(R u40 Z366 40)⟩,⟨Z1286,(R Z4991 u96 96),Z1286,Z1286⟩,⟨(R u106 Z2168 106),Z5835,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3071,(R Z6715 u70 70),Z3071,Z3071⟩⟩,⟨⟨(R Z589 u44 44),Z4340,Z7731,(R Z589 u44 44)⟩,⟨Z1390,(R Z5144 u96 96),Z1390,Z1390⟩,⟨(R u106 Z2379 106),(R Z6050 u70 70),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u63 Z3238 63),Z6828,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4620 u38 38),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u22 Z1514 22),(R Z5304 u84 84),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2569 113),Z6211,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3491,(R Z6989 u70 70),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3830,Z7216,(R u65 Z129 65)⟩,⟨(R Z1070 u86 86),(R Z4875 u38 38),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1923,(R (R Z5722 u38 38) u96 96),Z1923,Z1923⟩,⟨(R u113 Z2947 113),Z6547,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4108,Z7450,(R u65 Z449 65)⟩,⟨Z1302,(R Z5027 u38 38),Z1302,Z1302⟩,⟨(R Z2212 u44 44),Z5872,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3111 108),Z6738,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u108 Z611 108),Z4392,(R Z7840 u118 118),(R u108 Z611 108)⟩,⟨Z1407,Z5182,Z1407,Z1407⟩,⟨Z2398,(R Z6086 u70 70),Z2398,Z2398⟩,⟨(R u127 Z3258 127),(R Z6872 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4692,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1552 u86 86) u96 96),Z5504,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u113 Z2623 113),Z6248,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3566,Z7038,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,Z7107,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4750,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5562,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6320,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨(R u1 Z206 1),Z3880,Z7248,(R u1 Z206 1)⟩,⟨(R Z1154 u24 24),Z4917,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2029,(R Z5793 u38 38),Z2029,Z2029⟩,⟨Z3002,(R Z6596 u118 118),Z3002,Z3002⟩⟩,⟨⟨Z499,Z4180,Z7634,Z499⟩,⟨Z1325,(R (R Z5064 u38 38) u84 84),Z1325,Z1325⟩,⟨Z2300,Z5985,Z2300,Z2300⟩,⟨(R u127 Z3166 127),Z6767,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z678,Z4464,Z678,Z678⟩,⟨Z1470,(R Z5243 u84 84),Z1470,Z1470⟩,⟨(R u49 Z2524 49),Z6136,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3295 127),(R Z6905 u70 70),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3722,Z7139,(R u1 Z38 1)⟩,⟨Z926,Z4800,Z926,Z926⟩,⟨(R Z1815 u100 100),(R Z5606 u96 96),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u63 Z2814 63),(R Z6444 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4018,Z7291,(R u79 Z328 79)⟩,⟨Z1235,Z4974,Z1235,Z1235⟩,⟨(R Z2107 u42 42),(R Z5816 u38 38),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3036 63),Z6691,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4242 u84 84),(R Z7685 u118 118),(R u79 Z550 79)⟩,⟨Z1364,(R Z5118 u38 38),Z1364,Z1364⟩,⟨Z2347,Z6027,Z2347,Z2347⟩,⟨Z3219,Z6808,Z3219,Z3219⟩⟩,⟨⟨(R Z719 u70 70),(R Z4546 u96 96),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1499,(R (R Z5280 u38 38) u84 84),Z1499,Z1499⟩,⟨(R u113 Z2540 113),Z6184,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3432,(R Z6942 u70 70),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3763,(R Z7186 u118 118),(R u1 Z89 1)⟩,⟨Z980,(R (R Z4850 u38 38) u96 96),Z980,Z980⟩,⟨(R Z1896 u38 38),(R Z5679 u38 38),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u88 Z2892 88),Z6500,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z406,Z4074,Z7359,Z406⟩,⟨Z1290,(R (R Z5003 u38 38) u96 96),Z1290,Z1290⟩,⟨(R u108 (R u106 Z2175 106) 108),Z5854,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R Z3092 u44 44),(R Z6720 u70 70),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u108 Z595 108),Z4358,(R Z7739 u118 118),(R u108 Z595 108)⟩,⟨Z1395,(R Z5157 u38 38),Z1395,Z1395⟩,⟨Z2383,(R Z6058 u70 70),Z2383,Z2383⟩,⟨(R u63 Z3244 63),Z6835,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4634,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u22 Z1518 22),(R Z5308 u84 84),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2576 113),Z6220,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3498,(R Z6998 u70 70),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z158,Z3847,(R Z7225 u118 118),Z158⟩,⟨Z1075,Z4880,Z1075,Z1075⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R Z5728 u96 96),(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R u113 Z2956 113),Z6559,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z459,(R Z4124 u84 84),(R Z7484 u118 118),Z459⟩,⟨Z1306,Z5033,Z1306,Z1306⟩,⟨(R u108 Z2224 108),Z5915,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3115,(R Z6746 u118 118),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z622 15),Z4406,(R Z7852 u118 118),(R u15 Z622 15)⟩,⟨Z1411,Z5188,Z1411,Z1411⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6092 u70 70),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3262 127),Z6882,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4708,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5519,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2634 113),Z6256,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3589,Z7044,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3668,(R Z7116 u118 118),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4764,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u106 Z1755 106),Z5577,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2707 49),Z6340,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3885,Z7257,(R u65 Z233 65)⟩,⟨(R u88 Z1161 88),(R Z4924 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u40 Z2038 40),(R Z5803 u38 38),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z3006,Z6619,Z3006,Z3006⟩⟩,⟨⟨(R u106 Z504 106),(R Z4200 u84 84),Z7642,(R u106 Z504 106)⟩,⟨Z1329,(R Z5069 u84 84),Z1329,Z1329⟩,⟨Z2319,Z5992,Z2319,Z2319⟩,⟨Z3188,Z6775,Z3188,Z3188⟩⟩,⟨⟨Z689,Z4482,Z689,Z689⟩,⟨Z1480,(R (R Z5247 u84 84) u96 96),Z1480,Z1480⟩,⟨(R u113 Z2528 113),Z6155,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3317,(R Z6913 u70 70),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3739,(R Z7168 u118 118),(R u1 Z42 1)⟩,⟨Z960,Z4818,Z960,Z960⟩,⟨(R u36 Z1822 36),(R Z5623 u38 38),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u127 Z2834 127),Z6456,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4036,Z7304,(R u79 Z340 79)⟩,⟨Z1262,(R Z4980 u96 96),Z1262,Z1262⟩,⟨(R u106 Z2115 106),Z5826,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3050 127),Z6699,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4314,Z7694,(R u79 Z557 79)⟩,⟨Z1371,(R Z5129 u38 38),Z1371,Z1371⟩,⟨Z2358,(R Z6032 u70 70),Z2358,Z2358⟩,⟨Z3226,Z6818,Z3226,Z3226⟩⟩,⟨⟨(R Z723 u70 70),(R Z4600 u38 38),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1504,(R (R Z5284 u38 38) u84 84),Z1504,Z1504⟩,⟨(R u49 Z2544 49),Z6194,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3452,(R Z6970 u70 70),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3771,Z7191,(R u1 Z104 1)⟩,⟨Z990,(R Z4857 u96 96),Z990,Z990⟩,⟨Z1905,Z5698,Z1905,Z1905⟩,⟨(R u49 Z2920 49),Z6524,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4086 u38 38),(R Z7395 u118 118),(R u1 Z415 1)⟩,⟨Z1294,(R Z5009 u96 96),Z1294,Z1294⟩,⟨(R u106 Z2180 106),Z5861,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3099,(R Z6728 u70 70),Z3099,Z3099⟩⟩,⟨⟨Z602,Z4370,(R Z7766 u118 118),Z602⟩,⟨Z1399,(R Z5162 u38 38),Z1399,Z1399⟩,⟨(R u106 Z2387 106),(R Z6064 u70 70),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3250 127),Z6839,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4644,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1533,(R Z5312 u84 84),Z1533,Z1533⟩,⟨(R u49 Z2595 49),(R Z6228 u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3528,(R (R Z7007 u70 70) u118 118),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z172,Z3858,Z7229,Z172⟩,⟨(R u22 Z1084 22),Z4892,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z1977,(R Z5738 u96 96),Z1977,Z1977⟩,⟨Z2966,(R Z6564 u118 118),Z2966,Z2966⟩⟩,⟨⟨(R Z482 u42 42),Z4140,Z7577,(R Z482 u42 42)⟩,⟨Z1311,Z5046,Z1311,Z1311⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z5955 u70 70),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3124,Z6751,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z645 79),Z4422,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1423,(R (R Z5213 u38 38) u84 84),Z1423,Z1423⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6098 u70 70),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3266 63),(R Z6886 u70 70),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4718,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1627 u24 24),(R (R Z5533 u38 38) u96 96),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2647,Z6280,Z2647,Z2647⟩,⟨Z3596,Z7057,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3697,Z7125,(R u65 Z28 65)⟩,⟨(R (R Z911 u84 84) u86 86),(R (R Z4773 u84 84) u96 96),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1765,Z5583,Z1765,Z1765⟩,⟨(R u113 Z2743 113),Z6404,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u22 Z261 22),Z3980,(R Z7263 u118 118),(R u22 Z261 22)⟩,⟨Z1174,(R Z4933 u84 84),Z1174,Z1174⟩,⟨(R u40 (R u36 Z2048 36) 40),(R Z5807 u38 38),(R u40 (R u36 Z2048 36) 40),(R u40 (R u36 Z2048 36) 40)⟩,⟨(R u106 Z3010 106),Z6628,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4210 u84 84) u96 96),(R Z7650 u118 118),(R u15 Z513 15)⟩,⟨Z1335,Z5103,Z1335,Z1335⟩,⟨Z2330,Z6007,Z2330,Z2330⟩,⟨Z3197,Z6781,Z3197,Z3197⟩⟩,⟨⟨Z695,Z4506,Z695,Z695⟩,⟨Z1490,(R (R (R Z5259 u38 38) u84 84) u96 96),Z1490,Z1490⟩,⟨(R u113 Z2532 113),(R Z6163 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3327,(R Z6917 u70 70),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3746,(R Z7172 u118 118),(R u65 Z63 65)⟩,⟨(R Z966 u84 84),Z4826,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 (R u36 Z1830 36) 40),Z5643,(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,⟨(R u127 Z2846 127),Z6472,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4052,Z7334,(R u79 Z346 79)⟩,⟨Z1274,Z4987,Z1274,Z1274⟩,⟨(R u108 (R u106 Z2163 106) 108),Z5831,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u127 Z3061 127),Z6708,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z579,(R Z4326 u96 96),Z7704,Z579⟩,⟨Z1382,Z5137,Z1382,Z1382⟩,⟨(R u106 Z2375 106),(R Z6038 u70 70),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3232 63),Z6823,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4610 u38 38),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1510,(R Z5290 u84 84),Z1510,Z1510⟩,⟨(R u49 Z2548 49),Z6199,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3463,(R Z6978 u70 70),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3814,Z7199,(R u65 Z118 65)⟩,⟨(R u22 Z1025 22),(R Z4871 u38 38),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1918,(R (R Z5717 u38 38) u96 96),Z1918,Z1918⟩,⟨(R u49 Z2932 49),Z6535,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4098,Z7431,(R u65 Z440 65)⟩,⟨Z1298,(R Z5023 u38 38),Z1298,Z1298⟩,⟨Z2189,Z5868,Z2189,Z2189⟩,⟨(R u108 Z3107 108),Z6732,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4380 u96 96),Z7795,(R u108 Z607 108)⟩,⟨Z1403,Z5169,Z1403,Z1403⟩,⟨(R u106 Z2391 106),(R Z6072 u70 70),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u127 Z3254 127),Z6853,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4680,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5439,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u49 Z2607 49),Z6234,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3542,(R (R Z7034 u70 70) u118 118),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3862,Z7237,(R (R Z190 u84 84) u100 100)⟩,⟨(R u22 Z1094 22),Z4899,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z1990,(R Z5748 u96 96),Z1990,Z1990⟩,⟨(R Z2990 u42 42),Z6572,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z486,(R Z4156 u38 38),Z7594,Z486⟩,⟨Z1317,Z5051,Z1317,Z1317⟩,⟨(R u108 Z2275 108),Z5963,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3151 127),Z6755,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4438,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1441 u84 84) u96 96),(R (R Z5226 u38 38) u84 84),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R u40 Z2469 40),Z6106,(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨(R u63 Z3270 63),(R Z6891 u70 70),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z788 79),Z4732,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1631 u24 24),(R Z5541 u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u36 Z2667 36),(R Z6288 u118 118),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3616,(R Z7080 u118 118),Z3616,Z3616⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32930 ok32930)
