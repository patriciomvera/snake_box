import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s26691 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 92368640737296) (lf 57349) (lf 57349)) (node (lf 22542605918217) (lf 860278797419986952) (lf 22542605918217) (lf 22542605918217)) (node (lf 6510223439) (lf 8117233999950018412552) (lf 6510223439) (lf 6510223439)) (node (lf 16577880243) (lf 8117450199120411656248) (lf 16577880243) (lf 16577880243))) (node (node (lf 2885787659) (lf 1490998) (lf 2885787659) (lf 2885787659)) (node (lf 62125695688745) (lf 1004393986301149204) (lf 62125695688745) (lf 62125695688745)) (node (lf 1108007568553951430) (lf 76973062094860) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 14020102025498287898684)) (node (node (lf 10403094675) (lf 119857237147676) (lf 10403094675) (lf 10403094675)) (node (lf 136902151184553) (lf 1004410480183771174) (lf 136902151184553) (lf 136902151184553)) (node (lf 1827035) (lf 7674728321559367811092) (lf 1827035) (lf 1827035)) (lf 3326229)) (node (node (lf 121508719730829) (lf 136351925076026) (lf 121508719730829) (lf 121508719730829)) (node (lf 125358554259588) (lf 945863680263340100) (lf 125358554259588) (lf 125358554259588)) (node (lf 136904835899561) (lf 1044926379994775590) (lf 136904835899561) (lf 136904835899561)) (lf 3211609))) (node (node (node (lf 4630585349) (lf 113259361976336) (lf 4630585349) (lf 4630585349)) (node (lf 57727649128457) (lf 945860934235734024) (lf 57727649128457) (lf 57727649128457)) (node (lf 1080987069898670224) (lf 936823494652854280) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2072805) (lf 7748515319844572790844) (lf 2072805) (lf 2072805))) (node (node (lf 1946296333) (lf 136352327729216) (lf 1946296333) (lf 1946296333)) (node (lf 12550856883) (lf 909808494965243924) (lf 12550856883) (lf 12550856883)) (node (lf 104576584825608357357895706) (lf 7674755338759085572108) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2105535)) (node (node (lf 10537312403) (lf 95668786282536) (lf 10537312403) (lf 10537312403)) (node (lf 1548349) (lf 105015306240048) (lf 1548349) (lf 1548349)) (node (lf 942183) (lf 828753594659684388) (lf 942183) (lf 942183)) (lf 3162411)) (node (node (lf 1826977) (lf 9298167925027583557696) (lf 1826977) (lf 1826977)) (node (lf 6107553867) (lf 990900776048754758) (lf 6107553867) (lf 6107553867)) (node (lf 15772246187) (lf 8560172049193664806954) (lf 15772246187) (lf 15772246187)) (lf 3195235))) (node (node (node (lf 1543577607) (lf 100066027552796) (lf 1543577607) (lf 1543577607)) (node (lf 1342130966965370923) (lf 122604942032908) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 1089990970954121427) (lf 8560172030501967134728) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 2039929) (lf 891820485607211076) (lf 2039929) (lf 2039929))) (node (node (lf 11745239183) (lf 131955757547606) (lf 11745239183) (lf 11745239183)) (node (lf 1515669) (lf 14965669924) (lf 1515669) (lf 1515669)) (node (lf 6241869853) (lf 936830091722522644) (lf 6241869853) (lf 6241869853)) (lf 8658034785)) (node (node (lf 3959660571) (lf 138549740404776) (lf 3959660571) (lf 3959660571)) (node (lf 12953559197) (lf 882810542271004722) (lf 12953559197) (lf 12953559197)) (node (lf 6778560549) (lf 127550328537124) (lf 6778560549) (lf 6778560549)) (lf 3506491)) (node (node (lf 12953329821) (lf 123159664394326) (lf 12953329821) (lf 12953329821)) (node (lf 7315628107) (lf 1004418179583852624) (lf 7315628107) (lf 7315628107)) (node (lf 16040911023) (lf 891820483057057840) (lf 16040911023) (lf 16040911023)) (lf 3449251))) (node (node (node (lf 1122313) (lf 116559507521576) (lf 1122313) (lf 1122313)) (node (lf 1540236) (lf 909804096918732812) (lf 1540236) (lf 1540236)) (node (lf 121510330785941) (lf 76969035464716) (lf 121510330785941) (lf 121510330785941)) (node (lf 8255135803) (lf 909835983628353606) (lf 8255135803) (lf 8255135803))) (node (node (lf 114908697059465) (lf 6862972507520915324956) (lf 114908697059465) (lf 114908697059465)) (node (lf 9076653868811560468630) (lf 115455096930340) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103322218709) (lf 7231952420594004721684) (lf 139103322218709) (lf 139103322218709)) (lf 3162371)) (node (node (lf 33537050976269) (lf 8855392014166615818286) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738222010417) (lf 1004418177973239864) (lf 35738222010417) (lf 35738222010417)) (node (lf 16040911015) (lf 1044942872669356068) (lf 16040911015) (lf 16040911015)) (lf 3211591)) (node (node (lf 10847144907794660253702) (lf 9298122900026426048596) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 61028331806791) (lf 120953527591004) (lf 61028331806791) (lf 61028331806791)) (node (lf 1153054011731804368) (lf 1044949469739221040) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 95667175669776)))) (node (node (node (node (lf 155659) (lf 7822203192758487072784) (lf 155659) (lf 155659)) (node (lf 57727649128487) (lf 122604673695752) (lf 57727649128487) (lf 57727649128487)) (node (lf 53331750412305) (lf 74770012209160) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980582643) (lf 891813888537444408) (lf 16980582643) (lf 16980582643))) (node (node (lf 9597722763) (lf 138550679928886) (lf 9597722763) (lf 9597722763)) (node (lf 35737416572945) (lf 860285395295158292) (lf 35737416572945) (lf 35737416572945)) (node (lf 9076798001593970114710) (lf 7453313345080875483148) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1153060609606779068)) (node (node (lf 14161207443) (lf 9298113862040845713436) (lf 14161207443) (lf 14161207443)) (node (lf 32439015923739) (lf 945860936248999974) (lf 32439015923739) (lf 32439015923739)) (node (lf 106390194929471084095471648) (lf 882786898073387028) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3359007)) (node (node (lf 8117414157133615939724) (lf 9298239979323086733370) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1468229558850871302) (lf 1004423676336767044) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 1080992019110461608) (lf 8560118003799113007142) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3391835))) (node (node (node (lf 2483200005) (lf 123154966773776) (lf 2483200005) (lf 2483200005)) (node (lf 128105521160359) (lf 990866691188293640) (lf 128105521160359) (lf 128105521160359)) (node (lf 63227757764691) (lf 7231925392399170682888) (lf 63227757764691) (lf 63227757764691)) (node (lf 8121147479) (lf 7674737350748855124028) (lf 8121147479) (lf 8121147479))) (node (node (lf 86321394720901) (lf 1753174) (lf 86321394720901) (lf 86321394720901)) (node (lf 16308986035) (lf 945837291984273428) (lf 16308986035) (lf 16308986035)) (node (lf 138003542139083) (lf 8117504218126684389388) (lf 138003542139083) (lf 138003542139083)) (lf 2023663)) (node (node (lf 117108525670533) (lf 9297996775047603634216) (lf 117108525670533) (lf 117108525670533)) (node (lf 68723839311901) (lf 107758515421232) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925349) (lf 1044926379994693668) (lf 1925349) (lf 1925349)) (lf 3178801)) (node (node (lf 1826971) (lf 116562057658446) (lf 1826971) (lf 1826971)) (node (lf 129206509461643) (lf 108864469827654) (lf 129206509461643) (lf 129206509461643)) (node (lf 13429788193594314408036) (lf 891813885987192880) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3211625))) (node (node (node (lf 4764917767) (lf 113260167282716) (lf 4764917767) (lf 4764917767)) (node (lf 11745452171) (lf 105012756086796) (lf 11745452171) (lf 11745452171)) (node (lf 1089990970954113170) (lf 909801898767892488) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16712130793) (lf 909834884116725828) (lf 16712130793) (lf 16712130793))) (node (node (lf 11745222791) (lf 131956428636256) (lf 11745222791) (lf 11745222791)) (node (lf 31339772796967) (lf 101161445556260) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510321693) (lf 81371108507668) (lf 6510321693) (lf 6510321693)) (lf 8657838145)) (node (node (lf 10537361555) (lf 7822257252446690033710) (lf 10537361555) (lf 10537361555)) (node (lf 2072765) (lf 909832140035276850) (lf 2072765) (lf 2072765)) (node (lf 1892455) (lf 882806686598234148) (lf 1892455) (lf 1892455)) (lf 3375425)) (node (node (lf 15101075617) (lf 131956025983066) (lf 15101075617) (lf 15101075617)) (node (lf 7315529797) (lf 1044949469739343952) (lf 7315529797) (lf 7315529797)) (node (lf 62129856946281) (lf 1044942872669356080) (lf 62129856946281) (lf 62129856946281)) (lf 3375485))) (node (node (node (lf 1188972292462395396) (lf 138549740404776) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 61026049810471) (lf 1004418175020449804) (lf 61026049810471) (lf 61026049810471)) (node (lf 14832804037) (lf 936825693676011532) (lf 14832804037) (lf 14832804037)) (node (lf 16980598971) (lf 8117504252211544850506) (lf 16980598971) (lf 16980598971))) (node (node (lf 114909770817673) (lf 7822239228152575868956) (lf 114909770817673) (lf 114909770817673)) (node (lf 66524279136297) (lf 127556167467044) (lf 66524279136297) (lf 66524279136297)) (node (lf 1135030266232520916) (lf 8117396136133673811988) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3293443)) (node (node (lf 85837127537679366701088780) (lf 9150666020136072118318) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 96718788228421268019740704) (lf 122607895412792) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 9076870068535266164902) (lf 990902974870536228) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3342663)) (node (node (lf 100616656707719) (lf 9150666047623862812768) (lf 100616656707719) (lf 100616656707719)) (node (lf 131405666967755) (lf 630578717843881992) (lf 131405666967755) (lf 131405666967755)) (node (lf 1153054011731804368) (lf 120953527566384) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 1179664)))) (node (node (node (node (lf 1204357) (lf 9150368766067990708240) (lf 1204357) (lf 1204357)) (node (lf 31339370061861) (lf 860290892048072712) (lf 31339370061861) (lf 31339370061861)) (node (lf 62128917192721) (lf 936823494652755976) (lf 62128917192721) (lf 62128917192721)) (node (lf 2072819) (lf 8117504242315940200504) (lf 2072819) (lf 2072819))) (node (node (lf 11476787339) (lf 136351925076026) (lf 11476787339) (lf 11476787339)) (node (lf 11215908654132681310224) (lf 860290892853379092) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 8120967253) (lf 8560117989505461846028) (lf 8120967253) (lf 8120967253)) (lf 1007727)) (node (node (lf 7748434236364146507923) (lf 8265123215508996046876) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138001394393259) (lf 1004423674323501094) (lf 138001394393259) (lf 138001394393259)) (node (lf 1153045214564942032) (lf 909808495837659156) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3195173)) (node (node (lf 221199) (lf 123158187999296) (lf 221199) (lf 221199)) (node (lf 118211393151111) (lf 107759388057668) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925227) (lf 882796793678037030) (lf 1925227) (lf 1925227)) (lf 3375457))) (node (node (node (lf 10000343173) (lf 8855391997673941401616) (lf 10000343173) (lf 10000343173)) (node (lf 127555698237606) (lf 105012488142856) (lf 127555698237606) (lf 127555698237606)) (node (lf 12470512453668838203410) (lf 8560117987306438590472) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 16712130775) (lf 8560226102284798001212) (lf 16712130775) (lf 16712130775))) (node (node (lf 702640716170477700) (lf 2031736) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12685090995) (lf 1044916484390510612) (lf 12685090995) (lf 12685090995)) (node (lf 8191345281055680184474) (lf 945832894810177548) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 1958079)) (node (node (lf 1237015) (lf 9298023796645367906344) (lf 1237015) (lf 1237015)) (node (lf 12953559227) (lf 111063492804656) (lf 12953559227) (lf 12953559227)) (node (lf 1990891) (lf 101158828245028) (lf 1990891) (lf 1990891)) (lf 3227955)) (node (node (lf 8191210140627507527822) (lf 138552290541646) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 128657491845258) (lf 1004418179181199434) (lf 128657491845258) (lf 128657491845258)) (node (lf 7449731119) (lf 1044936275599491120) (lf 7449731119) (lf 7449731119)) (lf 3285391))) (node (node (node (lf 11208302727) (lf 131951865233436) (lf 11208302727) (lf 11208302727)) (node (lf 15771984011) (lf 860288693293219852) (lf 15771984011) (lf 15771984011)) (node (lf 5704933397) (lf 1044909887589253128) (lf 5704933397) (lf 5704933397)) (node (lf 17249018041) (lf 936856481880997956) (lf 17249018041) (lf 17249018041))) (node (node (lf 1187857) (lf 138554572243056) (lf 1187857) (lf 1187857)) (node (lf 135802102669491) (lf 122608700391460) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718556701) (lf 846758097833033748) (lf 68725718556701) (lf 68725718556701)) (lf 17249050817)) (node (node (lf 12550627475) (lf 7896071250339426730030) (lf 12550627475) (lf 12550627475)) (node (lf 516155) (lf 105015306715186) (lf 516155) (lf 516155)) (node (lf 7047274535) (lf 101162317971492) (lf 7047274535) (lf 7047274535)) (lf 3522881)) (node (node (lf 1315106069458231300) (lf 138553498501216) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 7315529741) (lf 990907373118521426) (lf 7315529741) (lf 7315529741)) (node (lf 62129454063665) (lf 1044943972181000240) (lf 62129454063665) (lf 62129454063665)) (lf 3539325))) (node (node (node (lf 92918464454789) (lf 1425454) (lf 92918464454789) (lf 92918464454789)) (node (lf 131403384971431) (lf 1044912086343737356) (lf 131403384971431) (lf 131403384971431)) (node (lf 990909030104334484) (lf 8560054939110678544396) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16846250171) (lf 8560280153176907939914) (lf 16846250171) (lf 16846250171))) (node (node (lf 936836693155233932) (lf 105563585773596) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 12953526455) (lf 14966161444) (lf 12953526455) (lf 12953526455)) (node (lf 1135028616763703452) (lf 7453331363877431509012) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3293449)) (node (node (lf 103914386186381) (lf 116560447045686) (lf 103914386186381) (lf 103914386186381)) (node (lf 1153027620231151776) (lf 891820484734795844) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 108807751488355205487820840) (lf 1044949469739221028) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3408207)) (node (node (lf 819750800968704134) (lf 107764958093380) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 113813078204559) (lf 8559919828922833928200) (lf 113813078204559) (lf 113813078204559)) (node (lf 7986896947) (lf 8560172053591711318066) (lf 7986896947) (lf 7986896947)) (lf 119856431841296)))) (node (node (node (node (lf 80273610948740) (lf 7896071233846752313360) (lf 80273610948740) (lf 80273610948740)) (node (lf 57728185999397) (lf 1004411577682149384) (lf 57728185999397) (lf 57728185999397)) (node (lf 132506252353681) (lf 6789149491433807593480) (lf 132506252353681) (lf 132506252353681)) (node (lf 16711983317) (lf 990893080339775544) (lf 16711983317) (lf 16711983317))) (node (node (lf 13624500363) (lf 116561118134336) (lf 13624500363) (lf 13624500363)) (node (lf 1466419) (lf 891817739512496148) (lf 1466419) (lf 1466419)) (node (lf 189124053745748) (lf 8117450174931155845132) (lf 189124053745748) (lf 189124053745748)) (lf 2105595)) (node (node (lf 1243039678521843730) (lf 9298239962830412316700) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 9224227824150620029098) (lf 105014769352746) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1153045214564843680) (lf 945837292856688660) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3326245)) (node (node (lf 1319067) (lf 8855392024062220468288) (lf 1319067) (lf 1319067)) (node (lf 126457663250566) (lf 1004417079401119814) (lf 126457663250566) (lf 126457663250566)) (node (lf 16040943819) (lf 7231952432688632627242) (lf 16040943819) (lf 16040943819)) (lf 3490145))) (node (node (node (lf 13221666949) (lf 9150593946049359642640) (lf 13221666949) (lf 13221666949)) (node (lf 127555698237576) (lf 666609717040283660) (lf 127555698237576) (lf 127555698237576)) (node (lf 118211795902611) (lf 846751503984590856) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577781975) (lf 1044938474891575356) (lf 16577781975) (lf 16577781975))) (node (node (lf 5301723143) (lf 136353267253326) (lf 5301723143) (lf 5301723143)) (node (lf 1548467) (lf 105014500835364) (lf 1548467) (lf 1548467)) (node (lf 1810525) (lf 81367081975828) (lf 1810525) (lf 1810525)) (lf 8658067569)) (node (node (lf 14429642887) (lf 119858042454056) (lf 14429642887) (lf 14429642887)) (node (lf 16980091067) (lf 122609640030256) (lf 16980091067) (lf 16980091067)) (node (lf 7047258181) (lf 111055640854564) (lf 7047258181) (lf 7047258181)) (lf 3506487)) (node (node (lf 4362346513) (lf 131955623329876) (lf 4362346513) (lf 4362346513)) (node (lf 5436432397) (lf 111063493083210) (lf 5436432397) (lf 5436432397)) (node (lf 16175194287) (lf 936852081955274800) (lf 16175194287) (lf 16175194287)) (lf 3506545))) (node (node (node (lf 11208417415) (lf 100066832859176) (lf 11208417415) (lf 11208417415)) (node (lf 12617859212) (lf 891817738975625228) (lf 12617859212) (lf 12617859212)) (node (lf 6241820693) (lf 7453151215494289850380) (lf 6241820693) (lf 6241820693)) (node (lf 8389615707) (lf 8560280149878373056580) (lf 8389615707) (lf 8389615707))) (node (node (lf 82209907429036952849072140) (lf 7084306414808068325404) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 7010591510958326464662) (lf 111063492804644) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103322218715) (lf 990873288056373268) (lf 139103322218715) (lf 139103322218715)) (lf 17248952545)) (node (node (lf 14698373275) (lf 117659421818926) (lf 14698373275) (lf 14698373275)) (node (lf 1564859) (lf 936849883938816056) (lf 1564859) (lf 1564859)) (node (lf 16577798375) (lf 909834881834975268) (lf 16577798375) (lf 16577798375)) (lf 3260741)) (node (node (lf 30239724216359) (lf 8265105228598277226574) (lf 30239724216359) (lf 30239724216359)) (node (lf 7315628045) (lf 115461539594322) (lf 7315628045) (lf 7315628045)) (node (lf 111225898279995991730552880) (lf 1044946171204288560) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3473791))) (node (node (node (lf 92368171745412) (lf 136351119769646) (lf 92368171745412) (lf 92368171745412)) (node (lf 1071961176664227982) (lf 76973062479884) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804116164807) (lf 909804095509233676) (lf 135804116164807) (lf 135804116164807)) (node (lf 68726792364093) (lf 1044949470007853136) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3422724115) (lf 9298023790048298139676) (lf 3422724115) (lf 3422724115)) (node (lf 136901614297257) (lf 1004400584578973734) (lf 136901614297257) (lf 136901614297257)) (node (lf 778331) (lf 8560136008302017871892) (lf 778331) (lf 778331)) (lf 3490065)) (node (node (lf 121506840682637) (lf 8265006138411358617658) (lf 121506840682637) (lf 121506840682637)) (node (lf 15302557893) (lf 1004413780731969604) (lf 15302557893) (lf 15302557893)) (node (lf 132506789404841) (lf 127550597431332) (lf 132506789404841) (lf 132506789404841)) (lf 3195219)) (node (node (lf 1035927981531652230) (lf 666607518017028104) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8781650092566125297806) (lf 6789068426640514777096) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2056435) (lf 7305793459875714990136) (lf 2056435) (lf 2056435)) (lf 138548129792016))))) (node (node (node (node (node (lf 155653) (lf 8855193839290336739344) (lf 155653) (lf 155653)) (node (lf 57727112241189) (lf 1004393985495842824) (lf 57727112241189) (lf 57727112241189)) (node (lf 7583965263) (lf 8559955857719852957704) (lf 7583965263) (lf 7583965263)) (node (lf 16846315731) (lf 8560172056890246201400) (lf 16846315731) (lf 16846315731))) (node (node (lf 5033271307) (lf 123157516910646) (lf 5033271307) (lf 5033271307)) (node (lf 35737416622097) (lf 860280997248581652) (lf 35737416622097) (lf 35737416622097)) (node (lf 999917328870719638) (lf 7748434228663000907788) (lf 999917328870719638) (lf 999917328870719638)) (lf 16980599005)) (node (node (lf 12013707411) (lf 123155772080156) (lf 12013707411) (lf 12013707411)) (node (lf 1116998273120780456) (lf 1004411579695415334) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1827031) (lf 7748515297854340235284) (lf 1827031) (lf 1827031)) (lf 3391773)) (node (node (lf 6936696433977169445004) (lf 138550948364346) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1630279) (lf 1004418178778546244) (lf 1630279) (lf 1630279)) (node (lf 136905372803241) (lf 91266713255974) (lf 136905372803241) (lf 136905372803241)) (lf 3277145))) (node (node (node (lf 1409392645) (lf 116557896908816) (lf 1409392645) (lf 1409392645)) (node (lf 57728185999369) (lf 945830694914506760) (lf 57728185999369) (lf 57728185999369)) (node (lf 1080987069898670224) (lf 990866690986606600) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2072789) (lf 8117450201319434911804) (lf 2072789) (lf 2072789))) (node (node (lf 86321394720907) (lf 138551351017536) (lf 86321394720907) (lf 86321394720907)) (node (lf 12282388627) (lf 1004413777510744084) (lf 12282388627) (lf 12282388627)) (node (lf 121510733439179) (lf 8117477196528920117260) (lf 121510733439179) (lf 121510733439179)) (lf 2056439)) (node (node (lf 117108525670547) (lf 8855220874082240544808) (lf 117108525670547) (lf 117108525670547)) (node (lf 35738222026781) (lf 105015708942384) (lf 35738222026781) (lf 35738222026781)) (node (lf 942187) (lf 882796790993436708) (lf 942187) (lf 942187)) (lf 3244331)) (node (node (lf 1269911) (lf 9150666030031676768320) (lf 1269911) (lf 1269911)) (node (lf 12175328519692063694858) (lf 1004423676470984774) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1126030764498567338) (lf 936846584397054000) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3309923))) (node (node (node (lf 2617319431) (lf 102265050841116) (lf 2617319431) (lf 2617319431)) (node (lf 1342130966160039946) (lf 747674510333100044) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 981902380739747986) (lf 882780301003620360) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 8658034793) (lf 7674755369545411149892) (lf 8658034793) (lf 8658034793))) (node (node (lf 13892722831) (lf 136353804124246) (lf 13892722831) (lf 13892722831)) (node (lf 1548437) (lf 105015306240036) (lf 1548437) (lf 1548437)) (node (lf 68725718605853) (lf 945837291111481364) (lf 68725718605853) (lf 68725718605853)) (lf 8658034753)) (node (node (lf 6107144219) (lf 8855392010868080934952) (lf 6107144219) (lf 6107144219)) (node (lf 16980123837) (lf 882803389875388466) (lf 16980123837) (lf 16980123837)) (node (lf 1908965) (lf 7248150564) (lf 1908965) (lf 1908965)) (lf 3522875)) (node (node (lf 15100813469) (lf 131955757547606) (lf 15100813469) (lf 15100813469)) (node (lf 6241738765) (lf 990906280049344592) (lf 6241738765) (lf 6241738765)) (node (lf 16040714415) (lf 909834881834975280) (lf 16040714415) (lf 16040714415)) (lf 3539321))) (node (node (node (lf 9740061023700435124228) (lf 123156577386536) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1433647) (lf 936825694683004940) (lf 1433647) (lf 1433647)) (node (lf 14295916741) (lf 828739301008506892) (lf 14295916741) (lf 14295916741)) (node (lf 16980599027) (lf 7748569368537659473990) (lf 16980599027) (lf 16980599027))) (node (node (lf 88520417976457) (lf 95667980976156) (lf 88520417976457) (lf 88520417976457)) (node (lf 1515577) (lf 122609640030244) (lf 1515577) (lf 1515577)) (node (lf 123709890928797) (lf 7453313349478921994260) (lf 123709890928797) (lf 123709890928797)) (lf 3187075)) (node (node (lf 51129237020685) (lf 8855401021365870575662) (lf 51129237020685) (lf 51129237020685)) (node (lf 96718788228421268288241712) (lf 990893079467360312) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16577781959) (lf 107759387836452) (lf 16577781959) (lf 16577781959)) (lf 3227975)) (node (node (lf 100617059377319) (lf 8265123247394833252438) (lf 100617059377319) (lf 100617059377319)) (node (lf 100949364644900102929465358) (lf 127556167499880) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140753663541480) (lf 114356457701424) (lf 140753663541480) (lf 140753663541480)) (lf 100065222246416)))) (node (node (node (node (lf 1161938600137375748) (lf 7895990169053459496976) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 31338833174537) (lf 860285394489851912) (lf 31338833174537) (lf 31338833174537)) (node (lf 7584096337) (lf 828737101985251336) (lf 7584096337) (lf 7584096337)) (node (lf 16712098005) (lf 7674755362948341383224) (lf 16712098005) (lf 16712098005))) (node (node (lf 10403029131) (lf 105565599039546) (lf 10403029131) (lf 10403029131)) (node (lf 62126769446953) (lf 801722103908155412) (lf 62126769446953) (lf 62126769446953)) (node (lf 6510272597) (lf 7674674273965792755724) (lf 6510272597) (lf 6510272597)) (lf 1056891)) (node (node (lf 12013756563) (lf 8043744272225569259548) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550665754) (lf 945847187588923430) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 141302345474257) (lf 8117459186528457113620) (lf 141302345474257) (lf 141302345474257)) (lf 3473695)) (node (node (lf 8117414155484147122316) (lf 113262583201856) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1468229559387742214) (lf 1044942878508122180) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 1117020816129425576) (lf 828753598149492774) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3490139))) (node (node (node (lf 4630683653) (lf 131951059927056) (lf 4630683653) (lf 4630683653)) (node (lf 128104447402121) (lf 1004423672310235144) (lf 128104447402121) (lf 128104447402121)) (node (lf 12470512453668972429395) (lf 7231952413996934955016) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 8121147447) (lf 7674755365147364638780) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731940485) (lf 1785946) (lf 9731940485) (lf 9731940485)) (node (lf 133602945163411) (lf 990873288258060308) (lf 133602945163411) (lf 133602945163411)) (node (lf 121510733373595) (lf 8560226075896518934540) (lf 121510733373595) (lf 121510733373595)) (lf 2023647)) (node (node (lf 14295474325) (lf 105564391079976) (lf 14295474325) (lf 14295474325)) (node (lf 1423205656265465914) (lf 122608700391472) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1990885) (lf 91266713174052) (lf 1990885) (lf 1990885)) (lf 3211569)) (node (node (lf 1237135) (lf 117661569302606) (lf 1237135) (lf 1237135)) (node (lf 128657491869899) (lf 122608834936902) (lf 128657491869899) (lf 128657491869899)) (node (lf 1957999) (lf 909828284765110320) (lf 1957999) (lf 1957999)) (lf 3309929))) (node (node (node (lf 4765048839) (lf 117658213859356) (lf 4765048839) (lf 4765048839)) (node (lf 15772016811) (lf 860285394758287372) (lf 15772016811) (lf 15772016811)) (node (lf 1744981) (lf 8117504215927661133832) (lf 1744981) (lf 1744981)) (node (lf 16712130745) (lf 7748569367438147846212) (lf 16712130745) (lf 16712130745))) (node (node (lf 13892706439) (lf 136354475212896) (lf 13892706439) (lf 13892706439)) (node (lf 30239992635415) (lf 105015977410596) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725987057693) (lf 6936723450620822208532) (lf 68725987057693) (lf 68725987057693)) (lf 17249050873)) (node (node (lf 10537361547) (lf 9150422825756193669166) (lf 10537361547) (lf 10537361547)) (node (lf 16980091037) (lf 945860937054306354) (lf 16980091037) (lf 16980091037)) (node (lf 7449944167) (lf 909828284765110308) (lf 7449944167) (lf 7449944167)) (lf 3408193)) (node (node (lf 1008911880453062800) (lf 138553095848026) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 5436383245) (lf 1044957723055947856) (lf 5436383245) (lf 5436383245)) (node (lf 62129722695761) (lf 107759387836464) (lf 62129722695761) (lf 62129722695761)) (lf 3391869))) (node (node (node (lf 1188972292932182022) (lf 100067235512366) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 91277957943850287122169870) (lf 990896930777956364) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510330671253) (lf 1044912086343516172) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846315739) (lf 8560226109981379395658) (lf 16846315739) (lf 16846315739))) (node (node (lf 720655664502898824) (lf 8264979100320919928860) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 66524816023593) (lf 127550328922148) (lf 66524816023593) (lf 66524816023593)) (node (lf 1008927827197329564) (lf 828743702544842772) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3178761)) (node (node (lf 85837127663781805736280084) (lf 9298276001523035996206) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 869299194305118368) (lf 882810542942093372) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1908841) (lf 1044946171204288548) (lf 1908841) (lf 1908841)) (lf 3162443)) (node (node (lf 127005875314855) (lf 9298276029010826690656) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912858300559) (lf 6789032397843495747592) (lf 114912858300559) (lf 114912858300559)) (node (lf 140753663492304) (lf 127550597431344) (lf 140753663492304) (lf 140753663492304)) (lf 113259361976336)))) (node (node (node (node (lf 1138823) (lf 102264245534736) (lf 1138823) (lf 1138823)) (node (lf 26940786647049) (lf 882810539452432392) (lf 26940786647049) (lf 26940786647049)) (node (lf 132506252353743) (lf 1044909887320260616) (lf 132506252353743) (lf 132506252353743)) (node (lf 1990869) (lf 8560226100085774745656) (lf 1990869) (lf 1990869))) (node (node (lf 13624270987) (lf 138550948364346) (lf 13624270987) (lf 13624270987)) (node (lf 11216124835161333678120) (lf 882810540257738772) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1549304248956272724) (lf 828739304498331660) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 1007711)) (node (node (lf 1220629) (lf 9298140883638609985564) (lf 1220629) (lf 1220629)) (node (lf 138001260109995) (lf 105014501408806) (lf 138001260109995) (lf 138001260109995)) (node (lf 1013431976714698912) (lf 8560226080294565445652) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3227941)) (node (node (lf 778267) (lf 131954281152576) (lf 778267) (lf 778267)) (node (lf 127007486173319) (lf 122608700719172) (lf 127007486173319) (lf 127007486173319)) (node (lf 7315742795) (lf 8560199068592405823526) (lf 7315742795) (lf 7315742795)) (lf 3408225))) (node (node (node (lf 13221568645) (lf 8855401004873196158992) (lf 13221568645) (lf 13221568645)) (node (lf 127554691580040) (lf 74774039224328) (lf 127554691580040) (lf 127554691580040)) (node (lf 12470512453668972421138) (lf 828737105475076104) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 16712130743) (lf 936852083834486844) (lf 16712130743) (lf 16712130743))) (node (node (lf 3154255887) (lf 2064508) (lf 3154255887) (lf 3154255887)) (node (lf 12416606357) (lf 105013293449236) (lf 12416606357) (lf 12416606357)) (node (lf 9224371956933029675162) (lf 8560280119092047478796) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9445859000902036996286)) (node (node (lf 12282159251) (lf 113260972589096) (lf 12282159251) (lf 12282159251)) (node (lf 1548475) (lf 114354578513968) (lf 1548475) (lf 1548475)) (node (lf 133056612319460) (lf 103358119936036) (lf 133056612319460) (lf 133056612319460)) (lf 3309875)) (node (node (lf 2214830097) (lf 117661971955796) (lf 2214830097) (lf 2214830097)) (node (lf 1053962173398212746) (lf 990902975072010314) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16175194347) (lf 101162317971504) (lf 16175194347) (lf 16175194347)) (lf 3375473))) (node (node (node (lf 13355786375) (lf 136349911810076) (lf 13355786375) (lf 13355786375)) (node (lf 129204361715851) (lf 860290892316508172) (lf 129204361715851) (lf 129204361715851)) (node (lf 51132995625029) (lf 6789068428839538032652) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712016057) (lf 8117513256112264724548) (lf 16712016057) (lf 16712016057))) (node (node (lf 26939175837705) (lf 138555109113976) (lf 26939175837705) (lf 26939175837705)) (node (lf 101717107859607) (lf 108864469516324) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389369885) (lf 882786895388868628) (lf 8389369885) (lf 8389369885)) (lf 17249018097)) (node (node (lf 14698111123) (lf 8265006131814288850990) (lf 14698111123) (lf 14698111123)) (node (lf 516151) (lf 882810542673657912) (lf 516151) (lf 516151)) (node (lf 7986798663) (lf 909830483788398628) (lf 7986798663) (lf 7986798663)) (lf 3547567)) (node (node (lf 1315106069458231300) (lf 136355548954736) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 7315628101) (lf 1004423677276291154) (lf 7315628101) (lf 7315628101)) (node (lf 111225898279995991999184976) (lf 108858899480624) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3359103))) (node (node (node (lf 756683911430455428) (lf 113261375242286) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 855780147877691534) (lf 1044940126306500620) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1761367) (lf 828739301008605196) (lf 1761367) (lf 1761367)) (node (lf 16846119099) (lf 990902975944425546) (lf 16846119099) (lf 16846119099))) (node (node (lf 936836693155233928) (lf 8265006121918684200988) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 12416639145) (lf 105014500917286) (lf 12416639145) (lf 12416639145)) (node (lf 1135030266232471708) (lf 7674692292762348781588) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3326217)) (node (node (lf 121506572230797) (lf 123157516910646) (lf 121506572230797) (lf 121506572230797)) (node (lf 1153027620231119008) (lf 1004411581708681284) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13282160193960349040680) (lf 114356457701412) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3457359)) (node (node (lf 1035927981531660455) (lf 860264503768612872) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 131405532684431) (lf 630578721870413832) (lf 131405532684431) (lf 131405532684431)) (node (lf 8255332403) (lf 7748542335944778924082) (lf 8255332403) (lf 8255332403)) (lf 123154966773776)))) (node (node (node (node (lf 1089541) (lf 8265006115321614434320) (lf 1089541) (lf 1089541)) (node (lf 57727112224777) (lf 909832137216704520) (lf 57727112224777) (lf 57727112224777)) (node (lf 131956429430990) (lf 8560036922513145774088) (lf 131956429430990) (lf 131956429430990)) (node (lf 2040037) (lf 1044936275868319800) (lf 2040037) (lf 2040037))) (node (node (lf 7453250302387237781643) (lf 119859653066816) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1378133375436873746) (lf 891794096455729172) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 189124053827670) (lf 8560172032700990390284) (lf 189124053827670) (lf 189124053827670)) (lf 2105591)) (node (node (lf 1243039678052057092) (lf 9298275991627431346204) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 9224227824150620029082) (lf 882810541734133802) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843877) (lf 990873289130475540) (lf 843877) (lf 843877)) (lf 3162407)) (node (node (lf 1319063) (lf 8855401031261475225664) (lf 1319063) (lf 1319063)) (node (lf 126458200121478) (lf 945864786217418822) (lf 126458200121478) (lf 126458200121478)) (node (lf 16040943787) (lf 7453313361573549899818) (lf 16040943787) (lf 16040943787)) (lf 3514795))) (node (node (node (lf 882786900221427845) (lf 9150666003643397701648) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1400875) (lf 1004384090159480844) (lf 1400875) (lf 1400875)) (node (lf 120410819158163) (lf 7453367386077380771848) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577781943) (lf 7674737355146901635140) (lf 16577781943) (lf 16577781943))) (node (node (lf 5301985295) (lf 131955623329876) (lf 5301985295) (lf 5301985295)) (node (lf 1466517) (lf 122606686879780) (lf 1466517) (lf 1466517)) (node (lf 6510321755) (lf 828743699055018004) (lf 6510321755) (lf 6510321755)) (lf 8658067553)) (node (node (lf 14429905047) (lf 123156577386536) (lf 14429905047) (lf 14429905047)) (node (lf 1581245) (lf 120959097602096) (lf 1581245) (lf 1581245)) (node (lf 7047258149) (lf 114354578391076) (lf 7047258149) (lf 7047258149)) (lf 3277113)) (node (node (lf 6509830161) (lf 136353669906516) (lf 6509830161) (lf 6509830161)) (node (lf 6241738821) (lf 111057922941002) (lf 6241738821) (lf 6241738821)) (node (lf 16040943823) (lf 990895278289027120) (lf 16040943823) (lf 16040943823)) (lf 3539313))) (node (node (node (lf 13355901063) (lf 102265856147496) (lf 13355901063) (lf 13355901063)) (node (lf 1540266) (lf 891789698409218060) (lf 1540266) (lf 1540266)) (node (lf 5704818709) (lf 8559955859918876213260) (lf 5704818709) (lf 5704818709)) (node (lf 8389615675) (lf 990899677409542212) (lf 8389615675) (lf 8389615675))) (node (node (lf 82209907429036952849072136) (lf 92369446043676) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 9076653869361651925158) (lf 114362027737124) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709890977949) (lf 1044916484390125588) (lf 123709890977949) (lf 123709890977949)) (lf 17248952513)) (node (node (lf 8043618171440365453450) (lf 119858445107246) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564855) (lf 1004417078461595704) (lf 1564855) (lf 1564855)) (node (lf 15638257863) (lf 936856480001851428) (lf 15638257863) (lf 15638257863)) (lf 3293509)) (node (node (lf 30239724199943) (lf 9150593980134220103758) (lf 30239724199943) (lf 30239724199943)) (node (lf 12249052440094292082700) (lf 115455969452114) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 111225898279994892218925104) (lf 111057922768944) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3506559))) (node (node (node (lf 92368641532038) (lf 138550143057966) (lf 92368641532038) (lf 92368641532038)) (node (lf 8781505959233624260750) (lf 105013292859412) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 118211661586583) (lf 936825693676109836) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020102025499227422780) (lf 8560280157574954451026) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 5570207763) (lf 113260167282716) (lf 5570207763) (lf 5570207763)) (node (lf 12953526441) (lf 1004403883113906214) (lf 12953526441) (lf 12953526441)) (node (lf 778327) (lf 846758101054357524) (lf 778327) (lf 778327)) (lf 3178773)) (node (node (lf 103914386137229) (lf 8855301948771138011194) (lf 103914386137229) (lf 103914386137229)) (node (lf 14228693124) (lf 936856487451033668) (lf 14228693124) (lf 14228693124)) (node (lf 136904835915945) (lf 828753594659766310) (lf 136904835915945) (lf 136904835915945)) (lf 3277139)) (node (node (lf 1384489) (lf 105012487553032) (lf 1384489) (lf 1384489)) (node (lf 8781650092566125265038) (lf 6936642379230459625480) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1990867) (lf 7453367412465659838520) (lf 1990867) (lf 1990867)) (lf 85771570872336))))) (node (node (node (node (node (lf 90119) (lf 7084333429808762830864) (lf 90119) (lf 90119)) (node (lf 31339370061863) (lf 860280996443275272) (lf 31339370061863) (lf 31339370061863)) (node (lf 5436465169) (lf 666607518889443336) (lf 5436465169) (lf 5436465169)) (node (lf 16846315699) (lf 882806689282687032) (lf 16846315699) (lf 16846315699))) (node (node (lf 2885902347) (lf 131953610063926) (lf 2885902347) (lf 2885902347)) (node (lf 62126769446959) (lf 105013292957716) (lf 62126769446959) (lf 62126769446959)) (node (lf 1108007568553951382) (lf 8560090967907697573900) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 17249050845)) (node (node (lf 14161191059) (lf 131951865233436) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 909832139229970470) (lf 1531963) (lf 1531963)) (node (lf 1827023) (lf 8117450179329202356244) (lf 1827023) (lf 1827023)) (lf 3490077)) (node (node (lf 8117288054694580748428) (lf 9150593969139103825978) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1468229559387799623) (lf 990899682979577924) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 1117024664621465828) (lf 7231952430489609371686) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3293529))) (node (node (node (lf 2483134469) (lf 117657408552976) (lf 2483134469) (lf 2483134469)) (node (lf 89464347826477860678582280) (lf 1004418174752014344) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 131956429430928) (lf 1044909887320358920) (lf 131956429430928) (lf 131956429430928)) (node (lf 1876181) (lf 8560172059089269456956) (lf 1876181) (lf 1876181))) (node (node (lf 9731940491) (lf 1687630) (lf 9731940491) (lf 9731940491)) (node (lf 16308953267) (lf 936853735786283028) (lf 16308953267) (lf 16308953267)) (node (lf 138003542139091) (lf 8560199054298754662412) (lf 138003542139091) (lf 138003542139091)) (lf 2056431)) (node (node (lf 14295408787) (lf 7084387486198430908456) (lf 14295408787) (lf 14295408787)) (node (lf 68723839311931) (lf 105015977410608) (lf 68723839311931) (lf 68723839311931)) (node (lf 1594336947366314084) (lf 909818389160312868) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3359023)) (node (node (lf 1269903) (lf 9298239982621621616704) (lf 1269903) (lf 1269903)) (node (lf 129207314800843) (lf 1044943978019749958) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584194667) (lf 97863783039024) (lf 7584194667) (lf 7584194667)) (lf 3342691))) (node (node (node (lf 4764803079) (lf 105563585773596) (lf 4764803079) (lf 4764803079)) (node (lf 1342130966965346314) (lf 1004393985764278284) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 1089988771796639890) (lf 7674755336560062316552) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 8121032761) (lf 8117477227315245695044) (lf 8121032761) (lf 8121032761))) (node (node (lf 11745222795) (lf 123159932829786) (lf 11745222795) (lf 11745222795)) (node (lf 103366442500244) (lf 122607492284452) (lf 103366442500244) (lf 103366442500244)) (node (lf 6510321749) (lf 990873288056274964) (lf 6510321749) (lf 6510321749)) (lf 8657969249)) (node (node (lf 3959644179) (lf 9298113868637915480104) (lf 3959644179) (lf 3959644179)) (node (lf 139101174472861) (lf 891817741525762098) (lf 139101174472861) (lf 139101174472861)) (node (lf 15638241477) (lf 97863783039012) (lf 15638241477) (lf 15638241477)) (lf 3277117)) (node (node (lf 12953329809) (lf 136353804124246) (lf 12953329809) (lf 12953329809)) (node (lf 7315480589) (lf 990906273606893648) (lf 7315480589) (lf 7315480589)) (node (lf 8855513644349823500462) (lf 936856480001851440) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3187075))) (node (node (node (lf 1188959098322862084) (lf 131952670539816) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 26941189349415) (lf 945860934504169484) (lf 26941189349415) (lf 26941189349415)) (node (lf 117112149942421) (lf 882782497342259212) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980599019) (lf 8117504250012521594950) (lf 16980599019) (lf 16980599019))) (node (node (lf 114908697043081) (lf 9150368772665060474908) (lf 114908697043081) (lf 114908697043081)) (node (lf 35737953558569) (lf 120959097602084) (lf 35737953558569) (lf 35737953558569)) (node (lf 139103322218653) (lf 7674674278363839266836) (lf 139103322218653) (lf 139103322218653)) (lf 3219847)) (node (node (lf 51131384569877) (lf 8855446057362144362542) (lf 51131384569877) (lf 51131384569877)) (node (lf 96718788228421268288241696) (lf 1044940129259290680) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577781927) (lf 990900775847247908) (lf 16577781927) (lf 16577781927)) (lf 3260743)) (node (node (lf 96218610196615) (lf 9298239994716249522262) (lf 96218610196615) (lf 96218610196615)) (node (lf 100949364644900102929432590) (lf 127550597431391) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507124957392) (lf 1044950569250865200) (lf 132507124957392) (lf 132507124957392)) (lf 102264245534736)))) (node (node (node (node (lf 1106053) (lf 8264925050528321617936) (lf 1106053) (lf 1106053)) (node (lf 57728185999399) (lf 1004400582565707784) (lf 57728185999399) (lf 57728185999399)) (node (lf 6510223377) (lf 882780298319003656) (lf 6510223377) (lf 6510223377)) (node (lf 2040051) (lf 8560199078488010473528) (lf 2040051) (lf 2040051))) (node (node (lf 11476770955) (lf 1523770) (lf 11476770955) (lf 11476770955)) (node (lf 62125695639569) (lf 860288693830090772) (lf 62125695639569) (lf 62125695639569)) (node (lf 8120885333) (lf 7748461250260765179916) (lf 8120885333) (lf 8120885333)) (lf 1056879)) (node (node (lf 14161240211) (lf 8265105201110486532124) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550600218) (lf 1004418176765280294) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709890896033) (lf 8117477200926966628372) (lf 123709890896033) (lf 123709890896033)) (lf 3490079)) (node (node (lf 8117414157133615890572) (lf 116561118134336) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12027736550504854511622) (lf 1044942872669577284) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1117024664621465768) (lf 7674728331454972461094) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3277149))) (node (node (node (lf 4630814725) (lf 136349106503696) (lf 4630814725) (lf 4630814725)) (node (lf 128105521160329) (lf 1044940126038065160) (lf 128105521160329) (lf 128105521160329)) (node (lf 12470404365078758055954) (lf 7453313342881852227592) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 16712130803) (lf 8117477222917199183932) (lf 16712130803) (lf 16712130803))) (node (node (lf 10537279629) (lf 1835104) (lf 10537279629) (lf 10537279629)) (node (lf 133603213598867) (lf 1004423673115541524) (lf 133603213598867) (lf 133603213598867)) (node (lf 138003407855819) (lf 936825695555420172) (lf 138003407855819) (lf 138003407855819)) (lf 2023615)) (node (node (lf 14295408773) (lf 7822284270745919422504) (lf 14295408773) (lf 14295408773)) (node (lf 1423205656064114716) (lf 108864469516336) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1925351) (lf 936842186350477348) (lf 1925351) (lf 1925351)) (lf 3244337)) (node (node (lf 1564823) (lf 119860592590926) (lf 1564823) (lf 1564823)) (node (lf 119860593516682) (lf 936859779543466058) (lf 119860593516682) (lf 119860593516682)) (node (lf 7584211023) (lf 936849882931986480) (lf 7584211023) (lf 7584211023)) (lf 3342697))) (node (node (node (lf 9597689991) (lf 119857237147676) (lf 9597689991) (lf 9597689991)) (node (lf 12550758539) (lf 801717705861644300) (lf 12550758539) (lf 12550758539)) (node (lf 6241820755) (lf 8560226073697495678984) (lf 6241820755) (lf 6241820755)) (node (lf 136905775456441) (lf 8117504248913009967172) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 13892968591) (lf 138553498501216) (lf 13892968591) (lf 13892968591)) (node (lf 93696104730989123407757334) (lf 107764957872164) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389369941) (lf 6936741465019331723284) (lf 8389369941) (lf 8389369941)) (lf 17249050865)) (node (node (lf 12550643867) (lf 105564793733166) (lf 12550643867) (lf 12550643867)) (node (lf 1564735) (lf 1004418177570586674) (lf 1564735) (lf 1564735)) (node (lf 7986815079) (lf 936849882931986468) (lf 7986815079) (lf 7986815079)) (lf 3473729)) (node (node (lf 160531382312964) (lf 131956428636256) (lf 160531382312964) (lf 160531382312964)) (node (lf 7315628113) (lf 114362027966544) (lf 7315628113) (lf 7315628113)) (node (lf 62129722695729) (lf 936857579513495600) (lf 62129722695729) (lf 62129722695729)) (lf 3416479))) (node (node (node (lf 1188972292932182020) (lf 102266258800686) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 91277957943850287122137102) (lf 990868890211549196) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14832803989) (lf 76973061996556) (lf 14832803989) (lf 14832803989)) (node (lf 16846315707) (lf 936859780415881290) (lf 16846315707) (lf 16846315707))) (node (node (lf 7674566190327676371080) (lf 8855274910680699322396) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1405189058262908968) (lf 12818677796) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 9298167940976811344028) (lf 7231970434992514236436) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3211529)) (node (node (lf 85837127663781805736280076) (lf 7822257256844736544822) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1153027620231151800) (lf 882808887433527356) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 66528037642281) (lf 111057922768932) (lf 66528037642281) (lf 66528037642281)) (lf 3244363)) (node (node (lf 100617059360903) (lf 105012756471820) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405666967751) (lf 7231754255613330292744) (lf 131405666967751) (lf 131405666967751)) (node (lf 1990771) (lf 7674728338052042227762) (lf 1990771) (lf 1990771)) (lf 116557896908816)))) (node (node (node (node (lf 1204359) (lf 105562780467216) (lf 1204359) (lf 1204359)) (node (lf 57727649128485) (lf 882780300131205128) (lf 57727649128485) (lf 57727649128485)) (node (lf 123709085573265) (lf 74774038741000) (lf 123709085573265) (lf 123709085573265)) (node (lf 16980582629) (lf 936849884811231288) (lf 16980582629) (lf 16980582629))) (node (node (lf 11476885643) (lf 1572928) (lf 11476885643) (lf 11476885643)) (node (lf 11216124826914795094032) (lf 882786897200971796) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 189122443133012) (lf 7453367388276404027404) (lf 189122443133012) (lf 189122443133012)) (lf 974959)) (node (node (lf 1243008891726479364) (lf 9150593952646429409308) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 138001260044443) (lf 91266713640998) (lf 138001260044443) (lf 138001260044443)) (node (lf 1153045214564941984) (lf 936830093601931284) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3260709)) (node (node (lf 188431) (lf 136352327729216) (lf 188431) (lf 188431)) (node (lf 126458200178887) (lf 909835989198389318) (lf 126458200178887) (lf 126458200178887)) (node (lf 7315742763) (lf 909818391442309158) (lf 7315742763) (lf 7315742763)) (lf 3440993))) (node (node (node (lf 10000375941) (lf 9298122862643030704144) (lf 10000375941) (lf 10000375941)) (node (lf 1044936279962468488) (lf 122604674187272) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 120410953392339) (lf 7231970428395444469768) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880279) (lf 8117513251714218213436) (lf 16577880279) (lf 16577880279))) (node (node (lf 5301739535) (lf 123159127523406) (lf 5301739535) (lf 5301739535)) (node (lf 1515699) (lf 81371108990996) (lf 1515699) (lf 1515699)) (node (lf 9224371956933029609626) (lf 990868891083964428) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2105473)) (node (node (lf 14429642899) (lf 116559507521576) (lf 14429642899) (lf 14429642899)) (node (lf 12685107357) (lf 114362027737136) (lf 12685107357) (lf 12685107357)) (node (lf 1876069) (lf 107756703318052) (lf 1876069) (lf 1876069)) (lf 3326259)) (node (node (lf 4362346525) (lf 119860995244116) (lf 4362346525) (lf 4362346525)) (node (lf 5436432453) (lf 1004423676739420234) (lf 5436432453) (lf 5436432453)) (node (lf 16175194343) (lf 882808885621522480) (lf 16175194343) (lf 16175194343)) (lf 3457393))) (node (node (node (lf 11208351879) (lf 138548935098396) (lf 11208351879) (lf 11208351879)) (node (lf 1053944579064422538) (lf 882810539720867852) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 46734814781461) (lf 6936642381429482881036) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303956185273) (lf 8560235113882099269700) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 44531361882121) (lf 6420223628153316507676) (lf 44531361882121) (lf 44531361882121)) (node (lf 135802102669479) (lf 108858027065380) (lf 135802102669479) (lf 135802102669479)) (node (lf 105181121531399715726983196) (lf 891794094777827348) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 17249018081)) (node (node (lf 12550627467) (lf 8855301942174068244526) (lf 12550627467) (lf 12550627467)) (node (lf 516143) (lf 882806688410271800) (lf 516143) (lf 516143)) (node (lf 6912794663) (lf 936852081955274788) (lf 6912794663) (lf 6912794663)) (lf 3178821)) (node (node (lf 160535408844804) (lf 138555109113976) (lf 160535408844804) (lf 160535408844804)) (node (lf 6241689613) (lf 1044950575089516626) (lf 6241689613) (lf 6241689613)) (node (lf 111225344864161882050265136) (lf 936859778536783920) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 3383707))) (node (node (node (lf 79174032212100) (lf 123156980039726) (lf 79174032212100) (lf 79174032212100)) (node (lf 1071961176664260774) (lf 1044912086343999500) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5839151175) (lf 882782497342357516) (lf 5839151175) (lf 5839151175)) (node (lf 9298289549712696230074) (lf 1044946171472969802) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 936836693155217544) (lf 8855301932278463594524) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 16711622839) (lf 122606686961702) (lf 16711622839) (lf 16711622839)) (node (lf 1826911) (lf 7748479269057321205780) (lf 1826911) (lf 1826911)) (lf 3375377)) (node (node (lf 88521223348365) (lf 9298113876334496874550) (lf 88521223348365) (lf 88521223348365)) (node (lf 1613893) (lf 909834889686761540) (lf 1613893) (lf 1613893)) (node (lf 13282196222757368004648) (lf 1044956066809085988) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3490127)) (node (node (lf 1035923583082487942) (lf 630578720997998600) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8781650092566125297862) (lf 666607514057605128) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7718199347) (lf 7231970454783723536440) (lf 7718199347) (lf 7718199347)) (lf 131951059927056)))) (node (node (node (node (lf 1409359877) (lf 8855301925681393827856) (lf 1409359877) (lf 1409359877)) (node (lf 31339370061833) (lf 909801897895477256) (lf 31339370061833) (lf 31339370061833)) (node (lf 123159329751184) (lf 828737101985349640) (lf 123159329751184) (lf 123159329751184)) (node (lf 2040021) (lf 7453367414664683094076) (lf 2040021) (lf 2040021))) (node (node (lf 1155085) (lf 123158187999296) (lf 1155085) (lf 1155085)) (node (lf 1378164161762451474) (lf 1004411578487455764) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 1794139) (lf 882782500026875916) (lf 1794139) (lf 1794139)) (lf 2105583)) (node (node (lf 10182981046450943836164) (lf 6862972514117985091624) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9224227824150619963546) (lf 882798991828877354) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942181) (lf 1044916484659019796) (lf 942181) (lf 942181)) (lf 3457321)) (node (node (lf 1319055) (lf 8855446067257749012544) (lf 1319055) (lf 1319055)) (node (lf 1035945575865442438) (lf 945864779774967878) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16846250187) (lf 7674674290458467172394) (lf 16846250187) (lf 16846250187)) (lf 3539297))) (node (node (node (lf 1105927) (lf 92369446043676) (lf 1105927) (lf 1105927)) (node (lf 32438747488267) (lf 105012755988492) (lf 32438747488267) (lf 32438747488267)) (node (lf 120410953375891) (lf 7674728314962298044424) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577650871) (lf 8117459212916736180292) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731956875) (lf 136353669906516) (lf 9731956875) (lf 9731956875)) (node (lf 12685090965) (lf 105014769303588) (lf 12685090965) (lf 12685090965)) (node (lf 68725718605909) (lf 846758097832935444) (lf 68725718605909) (lf 68725718605909)) (lf 8658067521)) (node (node (lf 963870385950048390) (lf 131952670539816) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953559197) (lf 127556167467056) (lf 12953559197) (lf 12953559197)) (node (lf 7315693637) (lf 115454224236580) (lf 7315693637) (lf 7315693637)) (lf 3359035)) (node (node (lf 6510092321) (lf 138552693194836) (lf 6510092321) (lf 6510092321)) (node (lf 7315480645) (lf 122609103372362) (lf 7315480645) (lf 7315480645)) (node (lf 16040943791) (lf 1044938474622779440) (lf 16040943791) (lf 16040943791)) (lf 3252619))) (node (node (node (lf 13356032135) (lf 105564391079976) (lf 13356032135) (lf 13356032135)) (node (lf 1392780) (lf 1004411577950584844) (lf 1392780) (lf 1392780)) (node (lf 121510330785989) (lf 666609717912698892) (lf 121510330785989) (lf 121510330785989)) (node (lf 8255332443) (lf 1044942872938086468) (lf 8255332443) (lf 8255332443))) (node (node (lf 79724190736521) (lf 7822176177757792567324) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653869361651925142) (lf 114355585286180) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733455517) (lf 81371108605972) (lf 121510733455517) (lf 121510733455517)) (lf 17248821441)) (node (node (lf 1286173) (lf 123156980039726) (lf 1286173) (lf 1286173)) (node (lf 1564847) (lf 945860937456959544) (lf 1564847) (lf 1564847)) (node (lf 15638257831) (lf 945863679390810148) (lf 15638257831) (lf 15638257831)) (lf 3342661)) (node (node (lf 56628540203047) (lf 9150666037728258162766) (lf 56628540203047) (lf 56628540203047)) (node (lf 1695823) (lf 1044956072647655516) (lf 1695823) (lf 1695823)) (node (lf 132507192074449) (lf 945870276460675120) (lf 132507192074449) (lf 132507192074449)) (lf 85771570872336))) (node (node (node (lf 92368641532036) (lf 102266795671606) (lf 92368641532036) (lf 92368641532036)) (node (lf 35737416622121) (lf 81370236092436) (lf 35737416622121) (lf 35737416622121)) (node (lf 135804116164759) (lf 990868890009862156) (lf 135804116164759) (lf 135804116164759)) (node (lf 114852675792889672121417788) (lf 1044950569519480914) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5570453523) (lf 116558702215196) (lf 5570453523) (lf 5570453523)) (node (lf 16711688377) (lf 882810541465698342) (lf 16711688377) (lf 16711688377)) (node (lf 778319) (lf 7305793440084505690132) (lf 778319) (lf 778319)) (lf 3277077)) (node (node (lf 121506572181645) (lf 9150449853951027707962) (lf 121506572181645) (lf 121506572181645)) (node (lf 15302434948) (lf 936856481008582724) (lf 15302434948) (lf 15302434948)) (node (lf 136905372803301) (lf 882796790993518630) (lf 136905372803301) (lf 136905372803301)) (lf 3342675)) (node (node (lf 26940786663461) (lf 74773166325768) (lf 26940786663461) (lf 26940786663461)) (node (lf 8781650092016033906830) (lf 7231790284410349322248) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990835) (lf 7674728341350577111096) (lf 1990835) (lf 1990835)) (lf 6420223621556246741008))))) (node (node (node (node (node (lf 155655) (lf 95667175669776) (lf 155655) (lf 155655)) (node (lf 26940786663433) (lf 105012487651336) (lf 26940786663433) (lf 26940786663433)) (node (lf 62128917192783) (lf 747672307484622856) (lf 62128917192783) (lf 62128917192783)) (node (lf 16309182643) (lf 7674737348549831868472) (lf 16309182643) (lf 16309182643))) (node (node (lf 5033517067) (lf 136351656640566) (lf 5033517067) (lf 5033517067)) (node (lf 62125695688721) (lf 81370236190740) (lf 62125695688721) (lf 62125695688721)) (node (lf 1108007568553853078) (lf 7231952416195958210572) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16980353213)) (node (node (lf 12013723795) (lf 138548935098396) (lf 12013723795) (lf 12013723795)) (node (lf 33539064487979) (lf 1004413778718703654) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843297) (lf 8560172037099036901396) (lf 1843297) (lf 1843297)) (lf 3522845)) (node (node (lf 8117414157133615939732) (lf 9298167921729048674362) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1468220762757849094) (lf 990899676537126980) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 9150666052579048063144) (lf 7674674288259443916838) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3342681))) (node (node (node (lf 4630618117) (lf 119856431841296) (lf 4630618117) (lf 4630618117)) (node (lf 101716168335497) (lf 990896930509520904) (lf 101716168335497) (lf 101716168335497)) (node (lf 1728595) (lf 74774038839304) (lf 1728595) (lf 1728595)) (node (lf 1135043461781422292) (lf 882808888305942588) (lf 1135043461781422292) (lf 1135043461781422292))) (node (node (lf 10537246859) (lf 1736788) (lf 10537246859) (lf 10537246859)) (node (lf 12550824083) (lf 936830092729516052) (lf 12550824083) (lf 12550824083)) (node (lf 121510733439131) (lf 909804097791148044) (lf 121510733439131) (lf 121510733439131)) (lf 2056383)) (node (node (lf 10537312389) (lf 102265856147496) (lf 10537312389) (lf 10537312389)) (node (lf 68723570860061) (lf 107764957872176) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892581) (lf 936839987327189028) (lf 1892581) (lf 1892581)) (lf 3506479)) (node (node (lf 1564827) (lf 9298276011418640646208) (lf 1564827) (lf 1564827)) (node (lf 120410416439435) (lf 1044943972181205062) (lf 120410416439435) (lf 120410416439435)) (node (lf 8389533805) (lf 882806686598234160) (lf 8389533805) (lf 8389533805)) (lf 3178857))) (node (node (node (lf 2617434119) (lf 1277980) (lf 2617434119) (lf 2617434119)) (node (lf 12550791339) (lf 860280996711710732) (lf 12550791339) (lf 12550791339)) (node (lf 1089990970819895442) (lf 8560199052099731406856) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 13872528070710259417144) (lf 8560199085085080240196) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 13892706443) (lf 136354072559706) (lf 13892706443) (lf 13892706443)) (node (lf 1499191) (lf 105015708942372) (lf 1499191) (lf 1499191)) (node (lf 8389402717) (lf 1044916484390027284) (lf 8389402717) (lf 8389402717)) (lf 8657969217)) (node (node (lf 6107389979) (lf 7822239238048180518958) (lf 6107389979) (lf 6107389979)) (node (lf 1548445) (lf 1004411580500721714) (lf 1548445) (lf 1548445)) (node (lf 1876165) (lf 846777889042399268) (lf 1876165) (lf 1876165)) (lf 3350935)) (node (node (lf 15100813457) (lf 123159932829786) (lf 15100813457) (lf 15100813457)) (node (lf 6241787973) (lf 1044949475577888848) (lf 6241787973) (lf 6241787973)) (node (lf 1974385) (lf 990899676335603760) (lf 1974385) (lf 1974385)) (lf 3219847))) (node (node (node (lf 9740061023700435124228) (lf 136350717116456) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 25841409253391) (lf 945832893937762316) (lf 25841409253391) (lf 25841409253391)) (node (lf 14295916693) (lf 909804095509135372) (lf 14295916693) (lf 14295916693)) (node (lf 16980599003) (lf 936857581392625734) (lf 16980599003) (lf 16980599003))) (node (node (lf 114909770817677) (lf 9297942725255005323292) (lf 114909770817677) (lf 114909770817677)) (node (lf 66524816023607) (lf 120952655151140) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103053717661) (lf 7748461254658811691028) (lf 139103053717661) (lf 139103053717661)) (lf 3285391)) (node (node (lf 51131384569869) (lf 9150593962542034059310) (lf 51131384569869) (lf 51131384569869)) (node (lf 96718788228421268288176160) (lf 105015709368376) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15503777959) (lf 936859778536783908) (lf 15503777959) (lf 15503777959)) (lf 3293511)) (node (node (lf 127005338443943) (lf 9150593986731289870426) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912858300615) (lf 630578717038575624) (lf 114912858300615) (lf 114912858300615)) (node (lf 140753663541456) (lf 115455969345584) (lf 140753663541456) (lf 140753663541456)) (lf 105562780467216)))) (node (node (node (node (lf 1138821) (lf 8855220860888101011472) (lf 1138821) (lf 1138821)) (node (lf 57727112241161) (lf 860288693024784392) (lf 57727112241161) (lf 57727112241161)) (node (lf 7583965201) (lf 909801896485879816) (lf 7583965201) (lf 7583965201)) (node (lf 16980533461) (lf 909828287046959160) (lf 16980533461) (lf 16980533461))) (node (node (lf 13624254603) (lf 131953878499386) (lf 13624254603) (lf 13624254603)) (node (lf 62126769446929) (lf 828743701672427540) (lf 62126769446929) (lf 62126769446929)) (node (lf 8120967255) (lf 8117396131735627300876) (lf 8120967255) (lf 8120967255)) (lf 1056863)) (node (node (lf 14161436819) (lf 8855401011470265925660) (lf 14161436819) (lf 14161436819)) (node (lf 103916399648939) (lf 990883183862710310) (lf 103916399648939) (lf 103916399648939)) (node (lf 141302345474209) (lf 8560199058696801173524) (lf 141302345474209) (lf 141302345474209)) (lf 3178789)) (node (node (lf 778273) (lf 119859653066816) (lf 778273) (lf 778273)) (node (lf 127008023109831) (lf 107764958199876) (lf 127008023109831) (lf 127008023109831)) (node (lf 1117024664621449384) (lf 8560172046994641551398) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3318163))) (node (node (node (lf 9463472261) (lf 7896161305839299887120) (lf 9463472261) (lf 9463472261)) (node (lf 101166412513416) (lf 1044909887320743944) (lf 101166412513416) (lf 101166412513416)) (node (lf 12470512451469814947858) (lf 7674674271766769500168) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 16712130791) (lf 909830486070214716) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537246853) (lf 1966192) (lf 10537246853) (lf 10537246853)) (node (lf 1089973376620322962) (lf 1044940126843371540) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 9224371956933029675210) (lf 8560235083095773691916) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1958111)) (node (node (lf 954848892909928580) (lf 8855301938875533361192) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1423205656265465884) (lf 122608834625584) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1990887) (lf 97859890708516) (lf 1990887) (lf 1990887)) (lf 3162419)) (node (node (lf 1564815) (lf 123159127523406) (lf 1564815) (lf 1564815)) (node (lf 128656686538890) (lf 945866978798223434) (lf 128656686538890) (lf 128656686538890)) (node (lf 7584210991) (lf 990893079265738800) (lf 7584210991) (lf 7584210991)) (lf 3244397))) (node (node (node (lf 10134560903) (lf 123155772080156) (lf 10134560903) (lf 10134560903)) (node (lf 15772115115) (lf 1004400582834143244) (lf 15772115115) (lf 15772115115)) (node (lf 5704933445) (lf 936823496532164616) (lf 5704933445) (lf 5704933445)) (node (lf 17249018089) (lf 8560226106682844512324) (lf 17249018089) (lf 17249018089))) (node (node (lf 7600842263877932630150) (lf 136355548954736) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 101717107957927) (lf 107758515421220) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241820701) (lf 828743699055116308) (lf 6241820701) (lf 6241820701)) (lf 17249050849)) (node (node (lf 14698127515) (lf 7822284274044454305838) (lf 14698127515) (lf 14698127515)) (node (lf 532543) (lf 1044940128856637490) (lf 532543) (lf 532543)) (node (lf 7047274567) (lf 1044936275599491108) (lf 7047274567) (lf 7047274567)) (lf 3506497)) (node (node (lf 160535408869413) (lf 136354475212896) (lf 160535408869413) (lf 160535408869413)) (node (lf 6241787917) (lf 114356457824336) (lf 6241787917) (lf 6241787917)) (node (lf 62129722499121) (lf 990900775847247920) (lf 62129722499121) (lf 62129722499121)) (lf 3506557))) (node (node (node (lf 92918464454791) (lf 105564793733166) (lf 92918464454791) (lf 92918464454791)) (node (lf 96218744414351) (lf 1004423672578670604) (lf 96218744414351) (lf 96218744414351)) (node (lf 14295802005) (lf 8560036924712169029644) (lf 14295802005) (lf 14295802005)) (node (lf 16846250203) (lf 945866979670638666) (lf 16846250203) (lf 16846250203))) (node (node (lf 936828446616682632) (lf 9150422815860589019164) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1405189058732695592) (lf 7248535588) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 1135030266232520860) (lf 7305757411287486660628) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3260681)) (node (node (lf 86322065875085) (lf 7822284278442500816950) (lf 86322065875085) (lf 86322065875085)) (node (lf 9445602264933595545760) (lf 891820491177246788) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13282196226605860044900) (lf 990906273405468708) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3490125)) (node (node (lf 127005875364007) (lf 122606687084582) (lf 127005875364007) (lf 127005875364007)) (node (lf 131405532717255) (lf 7453115184498247565320) (lf 131405532717255) (lf 131405532717255)) (node (lf 7986896979) (lf 7748515314347014651954) (lf 7986896979) (lf 7986896979)) (lf 117657408552976)))) (node (node (node (node (lf 1204363) (lf 7822284257551779889168) (lf 1204363) (lf 1204363)) (node (lf 31338833158153) (lf 891817738707189768) (lf 31338833158153) (lf 31338833158153)) (node (lf 132505178595473) (lf 747672308155727880) (lf 132505178595473) (lf 132505178595473)) (node (lf 2072825) (lf 8117513249515194957880) (lf 2072825) (lf 2072825))) (node (node (lf 13624369291) (lf 113262583201856) (lf 13624369291) (lf 13624369291)) (node (lf 11216124835161333628944) (lf 1004410478975811604) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 1549304248956272724) (lf 7674728317161321299980) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 115457138689183988937637950)) (node (node (lf 10182981046450943836164) (lf 9298167905236374257692) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 7010609527555859234970) (lf 122606687453222) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9445746397716005126304) (lf 8117513229723985657876) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3309861)) (node (node (lf 86441664369572614215221262) (lf 138551351017536) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 117661570228358) (lf 909835982755938374) (lf 117661570228358) (lf 117661570228358)) (node (lf 7181262891) (lf 8560226090190170095654) (lf 7181262891) (lf 7181262891)) (lf 3473761))) (node (node (node (lf 13221601413) (lf 8855446040869469945872) (lf 13221601413) (lf 13221601413)) (node (lf 1044936279962468488) (lf 860268902083624972) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 133605092925651) (lf 7674692286165279014920) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577880247) (lf 990895279363031100) (lf 16577880247) (lf 16577880247))) (node (node (lf 5301723147) (lf 131955220676686) (lf 5301723147) (lf 5301723147)) (node (lf 12685041813) (lf 122605479493652) (lf 12685041813) (lf 12685041813)) (node (lf 9224371956382669815962) (lf 1044912086612508684) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 8658067577)) (node (node (lf 12282159239) (lf 117659019165736) (lf 12282159239) (lf 12282159239)) (node (lf 16980091067) (lf 115461539381296) (lf 16980091067) (lf 16980091067)) (node (lf 7315726437) (lf 108856349163556) (lf 7315726437) (lf 7315726437)) (lf 3359031)) (node (node (lf 6509830173) (lf 123159530176596) (lf 6509830173) (lf 6509830173)) (node (lf 7315529803) (lf 1044946177043005514) (lf 7315529803) (lf 7315529803)) (node (lf 16175194319) (lf 909830483788398640) (lf 16175194319) (lf 16175194319)) (lf 3482023))) (node (node (node (lf 13355835527) (lf 95668786282536) (lf 13355835527) (lf 13355835527)) (node (lf 12684976269) (lf 882782499154460684) (lf 12684976269) (lf 12684976269)) (node (lf 6241820741) (lf 7231790286609372577804) (lf 6241820741) (lf 6241820741)) (node (lf 1153058410315186360) (lf 945863681135755332) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 44533509398537) (lf 6862945485923151052828) (lf 44533509398537) (lf 44533509398537)) (node (lf 135801968418983) (lf 122608834625572) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709890978005) (lf 936830091722620948) (lf 123709890978005) (lf 123709890978005)) (lf 17249018049)) (node (node (lf 14698111115) (lf 9150449847353957941294) (lf 14698111115) (lf 14698111115)) (node (lf 1581247) (lf 1004411580903374904) (lf 1581247) (lf 1581247)) (node (lf 16040927463) (lf 103361341259812) (lf 16040927463) (lf 16040927463)) (lf 3195205)) (node (node (lf 1368103) (lf 8265096221399022469198) (lf 1368103) (lf 1368103)) (node (lf 7315431437) (lf 1044950569250971730) (lf 7315431437) (lf 7315431437)) (node (lf 111225898279995991998988336) (lf 990902974870536240) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3408255))) (node (node (node (lf 756683911430455428) (lf 131953073193006) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1071961176664260750) (lf 105012756578316) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5839052823) (lf 891789696731316236) (lf 5839052823) (lf 5839052823)) (node (lf 2072701) (lf 990906274479308880) (lf 2072701) (lf 2072701))) (node (node (lf 1204243) (lf 9150449837458353291292) (lf 1204243) (lf 1204243)) (node (lf 106115288719529) (lf 860285396503117862) (lf 106115288719529) (lf 106115288719529)) (node (lf 794719) (lf 8117414150532183326740) (lf 794719) (lf 794719)) (lf 3457297)) (node (node (lf 103914654638221) (lf 105565599039546) (lf 103914654638221) (lf 103914654638221)) (node (lf 1459221260487139332) (lf 909834883244310596) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 136905372803303) (lf 120953527566372) (lf 136905372803303) (lf 136905372803303)) (lf 3162451)) (node (node (lf 1035927981128999046) (lf 860268901815189512) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8191291231262545068174) (lf 666607514862911496) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2023667) (lf 7748479288848530505784) (lf 2023667) (lf 2023667)) (lf 136349106503696)))) (node (node (node (node (lf 2483101701) (lf 9150449830861283524624) (lf 2483101701) (lf 2483101701)) (node (lf 57728186064937) (lf 936823495659749384) (lf 57728186064937) (lf 57728186064937)) (node (lf 131955422773392) (lf 882780298319101960) (lf 131955422773392) (lf 131955422773392)) (node (lf 16980418773) (lf 7674728343549600366652) (lf 16980418773) (lf 16980418773))) (node (node (lf 15944059559947) (lf 131954281152576) (lf 15944059559947) (lf 15944059559947)) (node (lf 1378164162030886930) (lf 909832138022010900) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 51133398278219) (lf 8560181039900245147660) (lf 51133398278219) (lf 51133398278219)) (lf 2105567)) (node (node (lf 1243039678521843716) (lf 7084333443002902364200) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 9224227823600260169882) (lf 909832139498405930) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876647) (lf 91262686642212) (lf 876647) (lf 876647)) (lf 3506473)) (node (node (lf 1564833) (lf 9150593972437638709312) (lf 1564833) (lf 1564833)) (node (lf 1663051) (lf 1004418178912763974) (lf 1663051) (lf 1663051)) (node (lf 16846250155) (lf 7674728333653995716650) (lf 16846250155) (lf 16846250155)) (lf 3162467))) (node (node (node (lf 1006706695) (lf 95667980976156) (lf 1006706695) (lf 1006706695)) (node (lf 1342104577880973322) (lf 76972189581324) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 133605092909203) (lf 8117450172732132589576) (lf 133605092909203) (lf 133605092909203)) (node (lf 9150697582724241866934) (lf 8560181070686570725444) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9731956871) (lf 123159664394326) (lf 9731956871) (lf 9731956871)) (node (lf 1548473) (lf 12818186276) (lf 1548473) (lf 1548473)) (node (lf 8389369947) (lf 882786895388770324) (lf 8389369947) (lf 8389369947)) (lf 8658034801)) (node (node (lf 1269787) (lf 136350717116456) (lf 1269787) (lf 1269787)) (node (lf 16980123837) (lf 12818677808) (lf 16980123837) (lf 16980123837)) (node (lf 7315693605) (lf 120952453464100) (lf 7315693605) (lf 7315693605)) (lf 3391803)) (node (node (lf 10805813393) (lf 119861129461846) (lf 10805813393) (lf 10805813393)) (node (lf 5033730061) (lf 945870277333106768) (lf 5033730061) (lf 5033730061)) (node (lf 16040911055) (lf 103361341259824) (lf 16040911055) (lf 16040911055)) (lf 3424633))) (node (node (node (lf 7305658333200028598407) (lf 1376296) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12617859212) (lf 909832137485139980) (lf 12617859212) (lf 12617859212)) (node (lf 14832804051) (lf 747674506507878412) (lf 14832804051) (lf 14832804051)) (node (lf 8255332411) (lf 7674755370644922777670) (lf 8255332411) (lf 8255332411))) (node (node (lf 114908697059469) (lf 9297915703657241051164) (lf 114908697059469) (lf 114908697059469)) (node (lf 9076653869361651826838) (lf 115461539381284) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103053766813) (lf 6936804515414115024916) (lf 139103053766813) (lf 139103053766813)) (lf 9482761497348356702400)) (node (node (lf 33537319477269) (lf 131953073193006) (lf 33537319477269) (lf 33537319477269)) (node (lf 1581121) (lf 945857083193573432) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 990899676335603748) (lf 16040911047) (lf 16040911047)) (lf 3162439)) (node (node (lf 10846928735012546469894) (lf 8265105231896812109908) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 44535523139655) (lf 1044956066809110620) (lf 44535523139655) (lf 44535523139655)) (node (lf 141303419314385) (lf 990906273405468720) (lf 141303419314385) (lf 141303419314385)) (lf 92368640737296))) (node (node (node (lf 1138699) (lf 105565330604086) (lf 1138699) (lf 1138699)) (node (lf 26941189333009) (lf 860278798225293332) (lf 26941189333009) (lf 26941189333009)) (node (lf 135804116066455) (lf 1044912086343614476) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020088513050138345532) (lf 1044956067077619804) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10134659219) (lf 117658213859356) (lf 10134659219) (lf 10134659219)) (node (lf 16711622825) (lf 882796792805621798) (lf 16711622825) (lf 16711622825)) (node (lf 1843423) (lf 7453367392674450538516) (lf 1843423) (lf 1843423)) (lf 3293461)) (node (node (lf 121508719730837) (lf 123157785346106) (lf 121508719730837) (lf 121508719730837)) (node (lf 125358554259588) (lf 945863686705791044) (lf 125358554259588) (lf 125358554259588)) (node (lf 132506789388457) (lf 936839987327270950) (lf 132506789388457) (lf 132506789388457)) (lf 3178841)) (node (node (lf 31338833174565) (lf 122604673597448) (lf 31338833174565) (lf 31338833174565)) (node (lf 1712209) (lf 7674512142180183867400) (lf 1712209) (lf 1712209)) (node (lf 16577880275) (lf 7748515317645549535288) (lf 16577880275) (lf 16577880275)) (lf 7084306408210998558736))))))
set_option maxRecDepth 524288 in
private def p26691 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bca39ac7470e69002e3c7800a8f0b1e3c3c247b58f6e1ed23b9c7b70ee51c763db871c8f631f343e547898f9a1e2239fc7cd0e7d1e863ea87a08dd31f54374473d8faa1cf239bc7d50e6d1e363d8878c8f071ec43c147458f621d1239dc7b10e751db63de876c8e5b1ef439647818f8e1e02395c7c70e551e7e3e2879e8dc31f1437047778f8a1dda34bc7d90d2d1e963eb86968f471f6c34b47a18fa61a5a292c7a10a491e7e3cf85248e1b1e94292470b8f4614920cbc70d032d1c2638581968dd31c240cb400b8dd2002a370c6e10015345e01c846b07010c2e1a8830a861b0d4418643e589fa0f921b9c45b1a2d01f6280807c86df0d5c1b741c983920dca7a5c3591e953c660dd8f189e5f165c7974f158c0e3c52774c1c31dd13ad61ae8eb484eb0d7413a427b86ba09ea1fec50507f912be28084ae87ef14141fb43f58a0a0fd21fdc50507f50b6e1ad82da85bf0d6c16f42e186b60b8218fc359063d0c661ac8318862f0d6418b44898a061222243c503090d1216281848485b30d6c16c42dd86b60b72240c5030901120e281848286db0d5c1b6436b86ae0daa28ac4ff0a2912de28084b68967140425944b18a0212c225ac5010969144e27f85128a2313fc288451789fe145a78fc1c11e3d3b062818ec09d930d6c7644f79806e3a927bbc0391d4d3dd6079805503e909de0f881f70ac209da7b9c273019203040394f7180560dda7b7c05503613db62dc85e29ed703e4795439d80ba159c1ce4f698cd2198c1574f678192031400c4f6589c214527a4cf4910bd3d8e1ae80c11d693d8605e81b08e0f1d4c383437f80660dfa7afc55d0b153d76248848d117d1f062da85b30a651efe3e087be9eb73d6c42e82e710b13d6e17482eb10fd3d66056818a9e5700ac08d8f2b06ed3d5e303810f0889221e2d0853286370d6418d4867910e219c17288a09eab04142234f5380a207da7a8c5010a0611022b2c5650ac21aca7a7c2470631255e14389569e9b04142224e3588aa38d27a5c66906353bae3668eea86df1b441b74f4991020b9444a4f478a9e01142ba80690f571eac378c78f0de13d162ae81f29e8702cc136431d86b20c727a0c3590cd20c7279fc1bf015a03c213cc35d04f13cf61ab81c106d53cee29c85749e7309d479ac5c10b7a14ca24cc47509310dce36e83729947328c79a8c99077a32d279acca31e6a0eec64e4f378a720dda79ac3c11947329c65183d319293cce35186990cad3cc61e183bf1cb53cbe04382448eb71e3c3ad4f2d9d7a046a37fc78f0dfd3cae3ae87018e8e1c02794c52d0a5e19d274dc5671d353c9e1ab86dd03920dba792c6d10d113c8e36e81c906e13c8606080f09e3f0d1478ec6d106e13c6e35e83649e3313dc36284110a113c5e0e283709d0b02b40538e8500aa006232ac1c71e11146636e85188c9b193432a86b28e5f092412583b081eb1f1439740ef81ea0674077480585020a2c402451989fe072428c4f15821e1122789c6ed0ead0aae00c8e9d05560b72788c08f07593c3e0a7814b07593c362818e9f003205240d847258faa1c92076c19f035e03b20b4c4f70a1205a43c987038f9a1c0a785c6650cc614ca784c0c101e53c1e2cc85c49e0b023c1d74ef99bc60ef46ea4ca19942394477c8e42994332841df83bd1959328673683d719413c0e2ce83ab0cd614ca622cc3d189e0ef46224f0186ae0dca77fc5430ca6161a77ec19101b13bee33384df0d113be61e283bd192d3bde2d782810bb10fe628280cd07f13bd604783b09de73bcc72883d519593bce1e983d9192d32a66548e7707ae39320ecc4f7037a07642848ef18e9e1e663cd87989ddf071407941d9837a0da20cac35303b216bc136819505993bb601a8ead00313bae2d986b29dd313fc27185149dcf14041ac86730d653b9601c837c831b07241b9418b831606640c641d38a76074a771c55500960e2a770c0950a5a095476fc15100313b761008edb83a23b660338ed78e221bb63e386ec9dab039403b4ed38b72179a768c0e501613b3e37187549d9b08540e84ecb804a07523d7c7bd0f5d3b2631e813b05b93b1e2e3841e9d8b004c0078ec381ca01d2760c63d0276121275fc11d1d7b1c5437ec7b10df93aee324864f0d653ae601b837c9d6f16dc2f34eb58b7209e203ec667096501ee03e800d00f53ace27f851885a7157411482d30bd701640fb45e58bca1a742f54eb18b4202641d74eaf8a6617142fc86b29d5b040407f81b087f3170c1fc4eab86ba09da754c5050b860ff2742c16f02ea029c0d880ff016200640b781751d091dae28283f88ecf1e3c3b3475f8f8a1daa371c6e30ebd1c863e287208ef70f046e346e78dce1dea3d4c54f07111b9637287a88ec31b943b04ea78a8e11bc1c04ea58a8a0df2139c35d04e51c6e3e2871a9d471cc4391c7bd0e453a863cb86f78f6e1bda74fc1350272006274ec137026600621b8c35706e1036e059828301b53a6e02e81f68f931cf43ea87c886cf0d3c1b34e9980de01c400c4e978922122c4614e95889a115c6ff4c4b87a6312a749c14b029e0ec2748ce911c1e0f5c6fd4e91878a0efc7024e8f9d1e173c2e58dbc9d1f36fc2e88e389d1b3a24745c9cd081a20aa744c40b080626ba743c0551d0b01640d84811850a0a3c4084e83806e0e0268bc44f08ae345a740c1bd06c9) (q (ReplayFast.packedGroup 6 0x347473a849f02ca244239fcf1d1ce626141a980ad1f92095c79188630e7e25fc427832711991cfe6ab8c39042636fa2c7c73f0f490d4e0e29053018239cc8278271130a027478e8353036e163c43488650d76132c2d387d11f4a216a34bc7190e19163e34b858f0d8a0d4c0db815d122a0bc417181c51f8e3c7481f85a711a622242b6862b081614243ca87bf0c8d163e1a981b720a608ec739809d1e3a23442658fc90b1e223a34bc353036e07147e39053018239cc8278271013a3c7434b88cf11a21b0426587d11f4a223a34bc353036e05740e280c11ce6413c4c2891505e23a6c7e3850720a6027478e83570d8a0cec1b886990d3e3f2481f86970ada21542ae8efe90ab39fc277905f10930304072805120663ec4758810902a612da34bc8d30fa222421a9c91505e207147e39053018239cc82789851e3a41744f38353015a21521a9c6b51d3602b4429884106a618ac42885a710a615b427b8fc91086102c32d86970b5a212481980e50b1a417a34bc5d30f6a1a5a82fcdeb18a2084c6bc505d9ce62614056883c922b071448a505b842e350282cc54106ed3bae77586809f8f0bf436b8f008b1f0504193858e8fa30c9c3e8458f8b1e3f1a82bd057043e08446bc50579a8608646f55055a0aa415c6a782131b61415e110821b1a61415660e8c31042a302a829c33b1fe5414674e801905460b72827c279209b1a744f3504b854e0c6a824ce9f090d3bb60468eeca08f14a42c24985838a0bec48ac33b06d5176e4c289eb122a0c9c2ed5039a07222c2822c8a9091e22c2739c33b04c1391665187d51c8a0f5c7394109821a04240d84913898e132425d8912a08700cc03c5041886a120281fc4c7207b132442a503b87fa106a81cc491114d242626384c9098a24224f4c1c513cf0cec1b849db801e004c03c45db93b627a44f589e70bb6245278ec33f1e3940de1ac814d036140d634c85e6a067170c06683faa0631cfc3a54f8f837a3e3a817c401081a20824eec40b080227722c7d01502d916362c685270b1d3bf60d986f90e0a3bf2750cea101b140b606481ed04f11c2638480d8a05710d4242443b887611c280dc5c3203540a60d582e0a04f06dc2058fcca04b131c2698914a04700c403a502182660b623b9c7730f2d407e09d84869de71aec779501d9ece09e280dc0cd04f140660a68186a02f054c0d850158e0a1d023e8c1410cb61f440b6501384923aaa807c1e304ea09cc354900ea02309e4807c1ab05bd3f261988fc8a01b091c7b2c0cd1ec9402e35386889f87070c7e15009834a03ca803c03306f540162b1839a9f1706f47c5500382b20c6a77ccef91b8940060e386cf1d653ffe1b38ffd82da1c143a74ffb816a036237ac6f506ed3fe636c8eb29fef1b347694fc99f96091c1b88199033a3f227fac6a51f493fce36d8f1689cb1b3c2724fc582823f120a5c149029600627e2c3271f893c760e28f1c8e131bdc38447718f121dc2091c1490246061a7f8c69b0d461a227f7c6cf0cd21a227f6c3bf1b953fae31a86b29fd30e841f1c5b107c5180630086b29fcf07047f2c6db06e13f8e2ba8fe18dca1c427efc69d04f13f7602980749fb7167c12a4fd98cce13643444fd78e1e07527eac3290d7a0d9a7e9c1b31fa33f347d6c3271f593f3e059828301b13f3626586bb0a113f2e12386990d3a0c740d28fa49f933e94352831c9f8f05047e2c65b06193f0e36c85169f831af47dfc3670cfa3ef63d8874a9f7700dc1bd4f9d8a063e7237ac7190eb9198639286f4894319841d084a09f73092c2d14fb780e202ac0774fb59d3a0b7a7d9c3ff0a213ec605580a500313ebe25b84b5086a13ca7d6c65b09961aec3c987b10cf53ea614180b31f513eae01a80b09f530d9c7c980d89f4f03047d2c2471d55176e2d386b909a6050c32c83a10cfa176c25047d18cfa1c1e38387d09f47095412e4fa181823cfa7cfc05103e93bce77985089dfb3bf40b64f9d8c7a1aca7cdc55d03e93e660e18eb29f2f053c25a47cf8ace0e6a346c1430986196425045db8e8e1f3a2eac5db0d1a17527cac6c706cd3e4e37c874e9f23030475544e589ca3dfa7c7c6c906cd3e360608f7a9f171b241b38ef19de214227c4c7b50bb13e1e6e383cb18f93e161e48c748f771d443dd4f83838e14527c0c1c71d653dfe0e185149efb3b3403b47b98a121e663cc87b89ef716e47554f658b863aaa7a7c5b104d93d0e2ae8f529e73156c2c54f37813a0972798c54506f13c6e37387589de719f4775c7b10f253b761078d4083930d5c0e44ed583823c02766c04d009e06c2742ce9d05b93a060cb87a2995316dc1fd4073802601ca433c5b904e91d0e3a1879c900b00d474242ab86b60aaa3edc35d1e7105a60db8168832b0a040ca434f803e3b720ecc34f03b11f667798ca88faf13fc7b247d5878a3cc23e9c0211e6d1f363328eea8f970d547a147c786ba3d3a3e2cf5b10cd1ef614688048f6f0d3c78d479b8db6179a0c6c6d903191e3e0178ed48f1714ec7664369869e0da2135c35504d5036e0dc80da8a1313dc28442cd86a60b32136c35504d91d4e1a78e8086cb0d3c1b24363869e0d8a250c4f909410f8e27e83e28ea31d4c3a847438ea61d0a0cbc79b032d1c163cd87048edf1e6c3b747758f361dd23a3c79b0f151be63cd86f88e331d1c38c46f38e8e) (ReplayFast.packedGroup 6 0x7ec83a908713e610a45698b9b0b4a2a624f9caed17b22acc2d2c02d03a6115437a442986b20d6c1ae81f90a5e0abc08180170a9214b40f881fb20ea10a456f8a7b08aa00ac1bb87570dca15cc2e68abe885300b40e9870f0e2e1c4484e86e30eb61b941de83770ae6286c2d283af13e61e7c1ee8429070928c6843835b06ba2d045a28ac316a200b451881f103f6074c0fd854f0e221b942b985cd164128c601680511416086c84e81d0945b095412d470ba12a096a353cb8b15d22d3c016907505762f54557845520f9149614c852517161a9c3858a2c9443023412a470ba10e2e940228ae9005a2f8c1ad835d167a084c0e8870f0e2e1b8c378806701a2034c1e983bd14e62f745db808f212a1c2c0fc800d0162285e0c0825a8e1714b42a48f0507ba0e22353cbe306b60d740d681a700a207e429683c907a60f5c1de8bc717ba29cc5db802f011e039477a80190162128c0be81108a4b1a9c3858b2d0a4a284c5c78fa503f6281659385cd0bdb42340e74525a10e00b42928a3117523e9411381fb16ce074c38886e50c8a4172292c02d165a0ef450d90950a4a16545028fa5163217340fd908d03a914961de8a1b0a4a17b42fa8a16943700b45968a1b1f4a07ec5984a1786b60d744f981fb03e207cc7d280130a5a28841d884a307a6289a4f9c02d06b60d7450b8a2103a21c5c3ad837707a60f5c2258a27214227ca50bc02d165a0d6c1ae805103f214b40e887110dca15cc2e68b3707a60f5c59d8af3149114961de802d165a149438687610e32285c0fd81d2942f421c1ad835d03e207cc7d2803d002614b450b8a1b075e0f743d44b2da10e0d6c1ae85490a9e07e40288a168e171a9c843835b06ba2b344fd8ad315da3e94028854f03f62afc0fc85cd0a5e15cc3d3870b077a2b62385d095157a1654851879e8d4f421c1ac835b06ba1a9c0fd821b03e207cc5668ad315da00f4009852d0a5e152412a8abd0b2a0ef456c83af07ba1ea43b090a30a491a9e84386a716de2b4c5d4802d210e074438b87110de21b9438585cd16591c2e1ad835d0ae615240fc803d00d11a9e84d8acd15da0ef456c854f212a2af42ca86a70e1617b4851c5f515be0d6c1ae83d307ae2b9451e845f2143128c04784470762005484fc52d03f11a9e01080450d4d42760109096a137011484cc01f0fa1425e0228b48a12b0d641ae90938b42026412a4b3183a21c4459886e5212317342b940818a8e0202847c70f039d42367f08572972b14ec10c8b94a11714b41d7508983f200341be40ed8436074a040c53501da0de4040837ca05f0e2c290842e9fc71b9c3b24ec78a762e567f181d29697007c0e94b499dae01a258fc4fd0176065a552c0690dde1bf408d4a598fc60b9c3f346a78de201a2040c44b210e0d641ad835d001a003c008801b007200cc01b81f103f207ec296852f0a9215741578a5901022e9454c8ad3168a020e29d80f920c502060408aaf154a27dc53d853b008a074438787170e221b8c37886e50712019c2b983dd01a23b1a040c35906b60abc225808113f6282c07c81cd0e2e1bfc08e816308d2289a040c35906b60abc1ae82550d4e0ec404083c301062d24022835906b60abc58f86e30dc20e2c07d80f908e611245a54b4988d22b9252cc35906ba09545398a5913e628f48448045075e074c1ee870f0dc61ea258fc70f1c71020654f8b95163e286c56c8b490102011407c902f1c7142265398a3714b2292c52f89f3147a291c07c8045010e074c817c00b0e2d03b61ff81af0d62421c1fd86a1033e0df4019803701da3acc81789af080a20a2353c6a7034e118c23484b2a10f0d6c1ae90858ace01740fc50838a8a3b92840c07514ff004c05845358a6a29fa68bc5451a2d41fe1f38eb088d700e4235837aa0fb1bd40ea4afd8a9e0e1257bc03906f52bce2518ef49573014c1cd45358a6a112c22d8afd1403151c1bc453595ee2ae40148f2d157200a40ea85350a822bf48268a0115722bcc71c507b8a8e4132761c0531d852c262a38b08a0f300a408d50778bf6189a584c4691d052bde07d80f916122bdc83ac35906b641ce0878607055d41be2a2904c960b15147414a7f94fe0b0c5824b138f5e16a2582cb1306b20d74130825b011a09542d08b05077a41ba838c41701e541be7bb8afca0db00a4835c11b1d7a074a834c54f20cf01141c550658052418e08d8ebd03a1418635086ad0cad41762a78f3aa09f17d407e842ea09b00cc1be4af384262bca809c54506fd3fe62fd8f549f4b0d6c1ae8f9380a207c27a0c4131ff132a620b8ca886a30d4432d87a09dff14bc1cc843f0911181636985830bc5180630286008cfb196c33e4e7f80323d9c8094e398052073261cc0a1036605b24f3c5471d71244675582790496079c29948cd8d36121a42ac1c708323fe21f1c0bb07c5212634d86a90bc51f460348ed703a11efe05e80bf00311e9627187958daa3dfa39fcf9306d10c2e0a0865b06151cbe19c8f408bb718ec1704353838a03041a9904d1d55127e265816c86a739cc78e905306a6127c12b8f231192169c466449f893e0d4c8298e7304ae3c8c464449f86a607147e39053018239cc82789851e3a0d5c05682571f923c8c1b8836b0d321a7c1788e9b10c61cfc07280511ea621248198fb11dda157439785db021215b473e8e3910aa))) (q (q (ReplayFast.packedGroup 6 0x116c00582bf14a1002e0408359069a0d6c1ae8357059207fc4b6894712de0744184826504ce08f41a383490e2e002c4748975008e06d47ea86e90e91077e50287c3140a0b2c22d8541005a020415f81d5151a2acc542870f059207fc2ca82650e421c6c0ef8242886306d47ff432d836a1b1c7ff42cb84ae116c54141dd81fa0772134c541048300b40ea41dd8bea10c20afc11d02be07745b5423f963e1e8a0eeca91005a1504503808103a207f4592415f823a115411f8a55149628dc016854103aa1c3c38b87150e261bfc3d78a7701ea1c844f6815f077a1bba0edc08106b20d740ee81db0e1a1b842c8807f04a908fe08e8455047e2a4c0148b4113e202041628241171e14fc0ea870f0e2e1c5438987110e4203d437f87af0dca057c58d8a270a5214c4593862703fa19043298b8b0aa215c20afc74501f20c1c523815e84832a4c33b86210c2e2e3c01489f10a7e075438787150e261c8407a87450f5e057c58d8a270b2214b459385a90b9a171c2c28b8a82bf03e4040834d060e16541208245053e0cac196829b0b5209a413380850be217cc363815f05963a0211fc02d0a82075438b875b047e27dc544423f805a15040ea870f01ea1c84502845b153e0c1c4a48241047e148c004829e929325240404a4786b20d5c08a8329111528162a08a049293099454247c388b62a22391c7510f85047622a8acd147a2ba45a28ac7023a0b0453d411d95962b0c391815d005603e422d811d0df61bf407a8759148e2af4183829f11c314741bb4733805e3b0a391c45b0e451cc636183688e472b2c040835906ba291c55e83070e4617d456f8abf04ca2524470845f02ca2b92391cacb01f2291c55e8307005602041ac835b06ba0a7c39987310e6a1bfc3918ad3023a3cbc56f816515b22b94251845f1dea25b44a48aed0b22077429e870c95a71df42178431093a2b4a56dc53d06ed2b4e57683c9077a2b6c56c8f1107ce11d45694b4588aa2b3457482bf158d2cee29485310c4d2ba65618a3d15d202041648abf06b60d741ab887f10d60a0c3f14ae99586020416482e303ae0d6c57480e5157e08bc102885895d32b6c1e48aec88ab115456682b505722b2c5238abd158e02041ae8357157e09941b0886e948f425456c83bd15d9149638d81e088ab41d404084550a822dfc15a82bb16a62a4c0ff80290a4a38e438b86ff13e7114408d445585762ba422a89f316760ad45234b3b88b628c259bc02f21012cc600880170161291e5238080965b08040e849f393e62cb258cc37715333c6c21749f3857202040ff802d1522074438a873b06b20d6c2fe82af00220054542836113e6190417749f385c602040eb835b06ae1f1403a822e83bf00140ef445595d20aec22a89f3010207fc068802d0572074454887130e5a2a1454c8a9f9506425454f83bd156527ce22a8ae908b61494040802d03fe418a292c0f713e5115657482bb16322cb40169075056a2d7422a8524965b0ad45464b19810207f415a8b2295d30aec52a8a9315d203440148081056a0ae45a98b6b03fe074438b87130de21cb458c8a1301ca2c9c5bd8361171e173c14b4b198086018a574c02920ea2dfc07d808106b20d6c59381fd03a21c5c37f8ae9163602345138531055e0044058815d08a20472574c23b155f0ae412d4a9984ca0d841484a4783fa07fc5914a2786b20d745104a0b8102075c11746f58dea074a503c7170eb627de22d83768fa317442b946ef948e425452f45718b9a15c229ac54f0ae51336143828f10dd10a676b8e38865f17ec22240818a6a0d6c1ae808108523d1411587d113ee282c197802d004227ea197c35b06ba15740fc8013001a3d141158a07157e0b0c5658361144e0cbc06880b102fa1332197c35b06ba3d14115855d03f200341618acb13f6004c01e81fb00ce1bbc3a2832f06b60d742ae81f9002a003405684cd08da04ba266cae507a62bb2197c357016205740be812b065e2b942668816944f2afc1b089fb035e067c1ab80eb155e2052503c54106b60d742ae81f9007a3d140fd822b03a21c5c3788a2700d2281a513c54106b60d747a281fb03a21c5c378835b06ba15740fc803d1e8a07ec03487150e8a1c5c3ad82c306b60d747a2822b0aba07e400a800d14220d845088377089604bc0ae832f099a289c0be826094170d6c1ae8f4503f608ac8438b6f159a284c00f9097039927de1ad835d0aba07e401e8f4503f608ac4fb8acd1426007c03486ed8dda1c440e649f786b60d747a2822b0aba07e400a803d03f6421c5748541005a282c4fb8a99212e0742505c02d0a82074438b86ff0de2116c08d80f913e601a450549f386b20d6c4f94ae986b60d747a2822b03f6421c56989fb14f600842d286ef0dfa2ba422d811a95d303e407d8ac320ea2b7a557cabf01a628f2539c02106ee3c4c0334a31805a14923e8c35b06ba3d141148b5306b60d747a282290456283c563802d0a8215740fc803d03f61f4250dc6f300d110a60408429143614ec29c8acc94372e2c2a08ae8885302042148534940b00b483e47ad8f5a1c640e7494f851e0a1c4a746a78052085c3e845258dea0742214c35906b614943538a31085200544f9c5fd055d10a6518835b06ba07c40fc81fb0a9210a45668a05171d1696022806888530d641ad835d03f214bc157810303e2) (ReplayFast.packedGroup 6 0x2ce2024c0ed0a06012458083a10886229c454847508c62c321d0c5030a0214140bf83b3148a11945598b0d160e02de23a89ab074226fa024c0ed0dfa14e44618049076602dc51d8b0c816f11d422783770eaa1b8c3bb85230f3e17d415d8af88093230c29c80ed13de1bf427f850309ea141422183770eaa1d743ac86e30eee1c043c188c71622280c45c8b0d08ea10bc21689ab13820e2c2f7865d016e012408b84990c86050c0db81970dd21e8c3c883e10a11280e281850101f603e45868f1515f1231e27f85030a02231c4a1c9bf09762702463c0ed0a72110c281850108ea2c3478a8f6b15f1230e0168aba8ecf00041bb472f8a8e11a41c045ed848e1cba221c4510886112c53b845b1705110e274844288a71d9c38b4443889629dc22c845117a50e7600e85a481db03b4281850514d503b61ce85ed1406007c46183b30886231c23784530fa61d7438c80ec873b140c2828b2f073a2bd2463c56b0d5e1a7c46185ed1406086c22185e30a061414463839d175617344dc48c78ad61abc34f85e304662c5c2e689429187230c2f68a030436231c00f906a88a7140c2828ade888705fc52e83b309fe140c28085050896110c50c8a97073a2adc5b9845315462e8a55bcf7707652a5e1d9844b088628640bf8a5d09fe140454b8b0108a62a8c5884a9788963eea463c0fb01f22a5c50c8607118d2ab675e90789187112c22888c28bdb23142f68b990ad62a4a2f6c8c515ae231459785d10dfa14ec10a85ec953f00a40ea4a978a06140407b80fb08922862532c02f011a3b424b6c0fb13e5231e2818505118d230e53b8a188dfb2a7c2a785510a36140c28086fd143228ec53b84630bf625b4572844901ee3caa37eca9f1186153c2a8851b0a42152416082b5152e25b401480fb02361bec37e80f50e2a074410d8a03118a2c0c5a38a6515392a8e0be84ea953f153c2a8844b14ee2a7c50c844f15c92a7e225854f0aa229dc50c8451089a05fc55e8b0914b9230e2a78551118605fc52e8aa314322a7c226844f157a2c245724a9f8aa2153c54f88c3152e08641d9817f14ba00d428d86f51d4e2b9237ac02d0de92a8e4618a3b0765230e2a8854f0a06140428288c301f603e450c8f15118f2d1c1ce8af89187153c2a88a9f0d5615ac34f86570c8a13fc46585031186122c28088c70a363cac57284bb09d22af250cc5030a0a2c341ce8b9e9407140c2828a19073a280a54fc5030a0a2d5c1ce8afa94bb140c2828a5c953b089c7a94a978a06141454e4a09842a086c5044a818de61da251dc46708850ece1d98ab68fa314ec10a87d0876705fc51d8a810a52151c54b83b3077a2a8a1d9c5010a0a023c1d94a8182fe28ec5408eb9152d2a062808505077a3c44551416982fe1abc34f84ff0a06140428289c511fe26ac4df89c10d82050c0b483ff0bc22a7a45cc45f14ed0d3e021834e82ff05fc45c8f368f1700943c5417f95022ab404e817f04c12ba62a88043041e07820bfc17f09fe140423684ec953b15442a78a6b95760e7456b44e989fe140423484e914d52a4e357869f09fe14145494a81955a2a8c04e81a103522a040c18a9d077e2a5a54ec4ff0a0211a42744a8189fe14041df8a9708d213aa4b6c5030a0a15442a78a81073a2a72291c5230a3e25b2572c5030a0a15442a78adf96020e745b94ad9842a2caa569c21b0b492b2e01882271587014403c4abd8a0614142a8854f16220e745d14aad955a3ddc55e4aad955a0f0c5514abd957a0f5c5bc83c317112af65de83bf17252ace28085051e212a7e27f85031382101c4e14a6b961213fc0d081a90a023ddc53544e98d0e13a21c4c04b0aaa0e22549c5e308352a262318a76918b140c2828a5288cb119422148b98a02141404c85a1076513b634384ec916f13fc28088b70742231245bc4ff0a0a22e245ac4ff0a0a22d45e58a89083522d6357869f09fe0ffc2f088b50802100c46448b589fe141445a80b9881622da05bc0b701721b8245cc8b5091e22e2548c5030a023c52462c8c5091e231a426c84f09762132546c2dd05be0a940f585328f331e642844781892a1e043ab4a898d5e1a7c2f14a85950a0da23ccc7990bb12a167c4874c9507112c227844314d129ee08284488887140c280844294ef17ec7a84a6b830613aa221c10508852996163829c94bb29741ce8a4494a7014c1cb4a5186520c9c4454a4b8a360dda523c6bd0cb23efa3e7c05d0f9d0cde19b8f4a946f1b4c32b4a07844242424f6c04b03c125d62ad839892df1ddc37d496d885e001c1c549498b420ec24a3cfe103a123a61a5826090d7098c3e1c25d04c20ccc12a470d89d213cc0a784b68ddf086c5a545f38a9e17c602283888ae3153c2ba434d8b4e26e2184c5290a4e0f9c1cc8013075d0b2e1268155062d057e0af8a4a847b07f40e8415f82be0b0c529415f805a15040ea870f0e4203d40af8a05047a0c1c7978a5f08ae113c5358a650bf6099e2518f5483bf00b482c415f88ce11b45328a6b0bea03f41dd829f060e1bba005c11d02be002c2258a0482bf002c08e8455152600a40af81d50a7e2e3a0afcb41152603e4014844b1e59002e0af800b14aa11545a08257163602041ad835d057e2d4c59382c904ca21aa005c15f023a11540ef8a3708aa292c005823d8dde011e1de8a76801703e44f68541005a)) (q (ReplayFast.packedGroup 6 0x1404764813b0c862e6c2444be38a5e14c42e24bdd8552400a5ecc2dd05b604dc0fa4bd5835603ca5e9c1ab01e12f2e21b848482d713440b54bc783f208ba5e0c14d066a0a8418d4bbd8aae161217bc2f714dd0e862df83a0976b0aa418d4bb19a32113c6844bab866a0c6a5d4c035025d2e9615282da974710dc5cfc485090204e41cc4b9b8c0e14ca5ccc2fb067e0db25c9c2a505b92d360178078916f10dc2404771916e087482a4707819e06c2250c487169a12020a3c1470ee212820b5c67b0e0e05aa11fc629047d2e2e20088a4971308540fe8c1a88cb03ec2324b83952628341194b7396e635c40fe8d9696f33e7c7ba4b73842a08246934b6f8442081c1098d2896d316dc20e4b67883a17925b0c2e304712d7600a80ce96b70a847644b5782760b825a9c213198d2d4619e8fe6969f06642594a8982a22a2418d4b4d826a111a5a5c2f304612d1e6b0821318812d165a28221042a30425a2cd71042631323a9c6c91de21d4a59cc13903f12cbe17d8a6e9657153c7634b1f960614d258dc4151f012c6608581b0962f3a446498c87077a3222589cc51188e0f145f84b118aaa0e32586c15902a2111a583c01f0dde011476c4947928e14d2581c7a70e3627b2580c13b05bd2bd657a89ec95f70bec0e44af9805a074257ac71b211d1496292870e95e3005403a4aed96261c4a4f6c55513d92b960cd8eb28e571cac38881d08f6f06d419487b6953303ac54c80ee8f131e243a54ae39c2a03946194adf87fe3aca2c7cfc50cb6163a56cc399019209ca56bc1511d312b4e10f82051a512b465688c3104123062568c221040e3622565c21d040a301a562cd6318da0efc6b64ac1809e122251dca3b1ac60f2c63648bb9176233a535ca6b1ada358c1dd8d76957b01740fa4abb980e08246094a83818a2a0a45dc8c9092222ea559c5cd1ca12a8e5598aa2956f170c20d4ab38ba2173c68e4aa39a2a17346894a99838e106a54bc69d0d52195a548ca970b9e2a4254bcd790ba235ca549c3ed00ba0e62548c5cd1ae128d60078a3494e701145394a89820e06c2541c08d04e52a060d580ea94ef1eac0334a6f838a3c02535ca6b1abe0f046ac4a6b877a0f4c6b44a6980a625d252ec14d0635293e06082728ba71e5c3da85d2948b09c42e24a41948235641e28c6494830f5c1de8c6694770f241e88c64946b004c03a4a2b833206940754a25837e060a50cc3e91e092836029839894130a1c2b949119e6a2442503c6a52069057e22a815e8deb14e437a4a038a6e281a041c0290105127e0db849e93ff06e47d449ef9eba10420d0c1bb0341278e01281d093bb00a40e849c58a723dc2250c0bb1fd1051e0a384a0938706e47e74501826e1402185c3270615250e0da8fd4921706dc7e647d78d9e1f5a0c6c35703190656174862b03291d4e3648752918f119c7fc48c3818632a245cc199034a03c245bd0550422087c609484d89460ec2425c63d203d1f4e2ab85590d651dce04680891d550f96284877307c91e8e36285a71dd6409a3cfc0170022039c0bc80b08eaf053c25946fd8386144a374c05b072d1aae0d1819b0309197600a81351dfd190e2af83988adf1ac435485030272121c282c057036114060f482de89d30874111905a898306fc05f81b083c315440f0415f82be295224cc505018606c2221c1b503721f72217c42f07a60ef4716442f9c460f0470e44119d2e232a1d9c5a10132137c1d843a18b7614ca0ecc6a50ed5068614380b308223a8478c417f8d9207620b4c5fd0c4d03b604b84ab076102de280901680930b9c465402380922a240b4802309d22f4a011c16901da02dc02486fd08ea151c28181a1035213a47bb83b3030a212c5378023014205fc8268a2a82ff01141c58a8100c905a607680b7009213fc28181a10352140425c816908ea3ddc0c2817f099213044f1417f89fe140c280890b097624320b4c4b9016e012454481a1035229a40bf8113030a058c27f8501109902de0248547209a01240768a8916123ddc1d9842f144a007405b816915662ec445b864115c60e8429d8f46885f2a2458480b708ea05a627f85030a02250a05bcab30a0614042828bd3016e2ed2024c65d08860ecc51d817f093214e40768049149e29a45208a830bea03f423a802d1631012632e8443076628ec24c83b301da01243218acb02d22b14571856f08ea17d407e844f15310f863bb842e82d315ac1d98539005a1aac3aa875d0eae1ddc37986e507c205a45698a25141a1a7e23a904e82d319041d984570d3e12340be81688d5713fc280837708962a8c34f456f93fe2b8c22787d287c314e437e905d0ade0f842e68a0915811a7e227845717a5197622182bb0765190e355856b0d3e195c2b58a930d5e1a7c27f85030a0a15ac2f086430c8a27144e789dd08ea2f02321c6af0d3e15ac2f0850316c22da45ad84750b96270a221c4990a72110c01583770eba1c643218a910cba03ec57181d304320ad45b0465d888614e479546438932110c29c8f2b01ee190c07d80f91699190e28185010bdf17ec224452380a201d224cc4990a0614042f78b830bf6112456880f70a4517be24c80fb15a2148e014853b08862b64831449981da0ecc51d8b8308ea2e4c357869f0a0615ac59585e30b9a2302232c0291d7e07421f0caf1043628d21d0cae3042a) (ReplayFast.packedGroup 6 0x133420485b304ba09540098a35045e25a466347ed92f2098419984098b66177456b825d146a09520a3c69d133e051c4b382a9099a20b40a3894f0b6e1b047b889a70fda0a0c44b8845111610247e947ed907e21b443984cb1f5a102428443e597ba14ca0a3c2a70fe6255c41684cd0b6e0a9c2d586a91ee21f743f087f90fd6132c05d848f09221fbc3f68401028e0f941c190409073424c12e482d854e20e441688e512d6255c4a5840d1215252e4be82831f5a252a4becfad12f9255e154894f86660982418c2a91fc119f633e8fc485530aa44a7883112ad269e43d82831145051e3fc87e10fd61fc43f284bf028d20c60e180a7015e20c24abc2a7099a16dc1548b669073255c41c4999805e02c24b0c01512a5253e15382a914fe254c75f4831934e0bcc1a386b10d5e096c78a814d1ada006476682331aee23da40bc94f13320a0c4b04809902e20c4142880895270ccc18e4a59829a2eaa266c69d133e13324d3c6a91eaa08e41188051198d23de35886af15263dbc0fc48e591ee0a0c472496b92d60a0c4d3482d854e20b24d1c6110c421f02154c69d0552267e19d8c6492cb2e2c12d47f58d4a1aa419982a119120c6a154c9650fea13342bf85dd055225a43e042a9899a16cc2bf87f50aae0a9c154499d850621c24b4c69d0d522b945c942a98d4a0aa453f8b37178d258e0258b1092a700bc03a495194b21fda1f2c6bb07c920de1a18f2490331ac4357869d0d520d2412d86110742166c75743918722017a154c34704b6288415485328feb25443fa85dd0a322064438881f8506225240cc2a70fd11fd617d84cd899a0a9c3fa480b906e2064405480d903e203241bc837050e0a0c4cd495185f6259240fc81f051e254a41bc951051e258a406c80d106d206640c8285106525962ab82a710ee15fc3f485b70d523a045cf896512cf2274141887492cb319c81c495792ce0a0c4cf483b91420a0c43c44cd899a2cba40fc99d050625923facf610fe9204640f881113460a0c4b448119022255a40fc81f107521de43b84cd1ec31f9c14287e092a70a1c4a94877913e1fd4141887690371fa4457828710e1203640682851035207e408881e9d4f096c1b8808d03323caa5c5c08d01612b5e56b826094ff003453f4b2f92be0a0c4c94ad786663afc12e80131e290a9e1538a89815a3f8232ec34704b110de1a3812103050a9e5448855054d0c3e5c588ac854f10dc54482a70b6e16cc2da830f0cba25e62bf85e48cbb0bcc6238e80861f03a403886a90ea20d94179830f1d4e3d82153ca89054e0b8c21b806f198e1a7453782310afe177403888b10ea20c841a483330f3a21040a0865d113a0b9c441465d8b6e1b047b88b8b207e14243c9870302da027432e4841908a0b9c420479d91160b9c43e475184c2029407180dd12f10a9e34e8b2f054d0d96072825c854f10dc54488b10b6e1a944568847112a1b047b88b8b099214243ce875106ca0c84191888d15ae0a9a7ffc34904c13fe615f82608cbb197474042a786360a9c18e42cb86660a841654fe984760962153c24d054e3a627f3c6b10d5e041c58c4a898d3a2cbc5444fe1868e0982648cc911c353d8635886af1e2a3f347b04c9199220f5c7014fd589ae3e0a56bc15515ad3f3e0e380c3082a03c2187c24d061e3a127e6c0951e293a9e09d8e8095133a9c457497992f23a624d0c6c306c925e635886a50d5e096c5448f1491e723cc4bc832713413efe082812e9193233c464848f118138c671985cd1c613ea61df8d0898a3169c7794c4d989a17442e68c4e989b31342e78c509f13030c1fb40bf817e017a795c6a504ae0c6c78a4a038a9e280a76dc0451ad3007c76d4d1d910a0b9c44f4a9380b2331a21bc69d15263e045ea80ef086e1aa45978e81090e121468e903908723cac6b483911f613cae75f805d046535b6352825b20963c52549c4370d621abc34e86a91e5602b405580a501be039c7c484151f0635a46b68ebf046614b42cd801500b22a4c824825b03620ccc0ad8fa589ae3c627c4cf2b014a02ac21b841b07da3dd674086a920913dc60de81b710893d5628090509e5710dc3548a811e5610541f68f51890e3a02795cd971ad93c6645388a9091a22c278ac59b04a925ee4bd8f138c4218441d04eff90963a02778c54317793bae0df80ad01d53b667c1841a9da3157c1ca4a8183362a02763c0bf026e017a761c013001a07a474e805e9d7f08cc11c82f3198d25ee1a48d6d0b36096a47ac9a511ea0c9c4bd4ea7912a0a144384b83850a252a21bc85517063a042f2857f0b6e16cc2da86a9173e14cc21b8e23a07222b25c1c5b710aa17742da8b830d52388c0558e97814a3a468248e81a08a22b2716c50105552f560cd8bd49c4703bc2ee85b304ba0984119823905e60ccc663801304a935b62e28d691ad934764c88d1d1399365e2cd825c92b3123c4ac4d778aae35b62b082329ad31ac435286af0d3a1f4c5de85290b89331e35886a50d5e1a746634d5f8b320eba68ec28512b93466045808903613456006800f019d344e02b8398998f15940fc4ca983324022644c1a305b931b62cc8f048cbb16d42db80ef141a1aa43e0865d090e1efc0cd80f097a7005c09747c983362f4a33ec7c90cf9319e21b87c098cb0bec1b64ab78b722ada52ec33505530aa452e4c478d52)))) (q (q (q (ReplayFast.packedGroup 6 0x99a7cacf1b06ed126607184989edf023c00c4f61811a00627aec4fb09ee11447a7c4951e0e1ddc3bf4afd89fa13ec57e4f258f061252783c4f909f603ec2164efb820a0062122c6d90a2105160228386810b1c840428245028a1b82368c5f5053909b6368836c847b150411e40bb817609b23a9c1bd0ea53b761ad86330d65252604c89489daf105c0608eb51d7f017475f4ed18afa15dc2994e879d0e07e275fc56707313af631c84869d1314b4294858a987305047e290151871391668d8d0907763442062ceb1018a0eba2ffc6030bfe1aca6fdc6350d66180c24440c5818a3aaa149c78b042a1c4c39682929a2725d42ad8d1300ba3ad2395c72b052537be2ae81f69b1317e42fb86b29b0308a47af4d798da63b4a6bbc0bb1e9d35b636c84191da518b6317862d0a65328e17f8238984b071c36e8f0098371384288492f882616dc36c85e892471b5c537481781863cfa036c05b073501ae036800100d51ff63fe892310060a0c4974809902e2022106cc1b184a08641068d1e923f158c35947ff994616323fec7ff051e0a143fe47ff923e0a1c3ff4d678f9e09e42e18ed08e7f1b5428a472780323d9c02882788bdf07f41088d8887c717bc238426d8b620f8c393826c81b31cfc06c4d2980520744653cebd022911062fd8440994708bc2ae8584994314bc2c24c958a5e344a03bc077009a014c1fd4c1b9b62306c6984a2580a601da21bc19d034a02b45128437024e1efa1d5c59d0755322e35286990bc53226510825a98cf3a3c6dc47758afa15dc78547278eea1c9a45ac5790afe3c2a011c0231169047e36a8eb28233047c0018118988f084c58047998d8a06dc3cc4c4581f603e46f74c31864a235a498c33b1e45249649388db064624aa48cc8d912620c9c49248f3864a24622c7c58f11e5269636286bb134927de00e89f6934f166c4d349518a822542472c17d11c92f2e31a8bca97331b445cc4b018a7e278a52ec66d14b92af631e8b009433159c55e48838b3228621f2c34907ca2dcc34e8f8111052e4e0178b8980f2014c0278f509583014c560441197122e4c2084c259b0207fc6a043ed87da190a60dc2031af5305e17588bc982736cc6d383d718e5301e2af853296df32845b783c907a20edc64a4be397c6301c1e483d1190d301e64583d71bf92f8e70a8e050796324a5eec3b71bf52f1e07285e49757004400a807897273d745c44b8b8aae15142c44b89936e26ec24789b296e703941304b6f96de0ee41e58e4896df32741da8ca6965f24f4205893a962313947114a7396e629ca56bceff06052536029864290e721cc4a6895f04fa264a4a6c2810516253249bc051126d2aee0d184b291ab247446a8323123d2a361e783d51b8929ce69d8de1040635fa522c5dd01dd232e17588ca87cb0f947ff490591f6100c4824969818203aa3dcc56103e5175e36287b90bad1d464b487508e871d0c3d045d38d8a174c28449a78ac229124cecc1d1b62083c6bd4987856a0b824bed05f12f7309c10d8d4292d73e543a1c7bb0e8525a65b78b891575259e10b8c1680cb007c0328ed703a923ae4b388eb1826301c1068c0a91d723ac10c81ff183523ae4758c3092cf259c111820b042e34a24b3c9671a42083c6a74967843608046c44957988a0ed41e48c4892a314f429c8d78929714ec29f85411cb924de2b081f4922f35cc1de8d6691d7080c60c48e5806a11847df475191ca30943a88c0891cb239476e8d1e91cb086c1008d80912f309410c8c0890ff34dc5398d348ea3086c1018c1687cb1d441f288198aae188430b858a87cb0f942b7c5e50832220a1f2c3e50ade3c4c20d456f8d520f94073856f0d4a1a741a486230d12136430884a10d5f185c78c43e587ca21fc052862106922f5465486b10d4a1abc34e88191ada159405f8fb090ff1ac42af887f038e220a2b7c6a50d3a157c1f6862306920f943448be30add220e31186171c4521fe5ea8ca901e612646894873924224ac142893c908324f420189328fdb0c8c3f6483b927e24ec247893690630c0c1588b568ff316ec77a8f888adf0e5432187e30ff2129c2b7482d87de3c1a3fcc6430fc6005422347f18a7e07423a8c9a307ca1d423f2c3b70792370a3a8c7e506921d423f2c61712f518ae31587e48fdb050421847eb9082214a3f2cf7111391f8e354855f173e3b423f0c6231c451f7674489cc8093012444147d5836a211a3d0c6c706d11d0e36385d68d6f0bcc546462b9ee206d4427458f8b1e0c9419488ea8b1f261c1918916899b091c19c825a863f1a940a88fe7063d1026123833304b50f9631086111e690d5648587431f890aa681584ee854f0d2c77d423f8d621abc2cd82551f9a02440d84147994639143ea83d907aa3922098c83105523ffc098869d133e051c4228283107d051e15484cd028e253c098869d133e20ec11f82f3054e0aa426687ed08121f0211fc9a70d6e16dc2d5825d0476267444b886f10fe222c27e83550c56163a098c69d133e0a9c3ee87f90fce0ca422187f7099a0aa41f285b70fd613f435b87e106aa16d42d985ab0d521fb417987f50a662e4c62387e502621fbc0a0865b047d0f9615387e7099a16dc3f584fd0fee1adc3f08355055216ac3f189510c5626843a487a106a219643f287f10b6a16cc35287ed06660f92204c2a70552) (ReplayFast.packedGroup 6 0x29560e28fc6947b1b6c5374a1383fe080460e496792ce35ea4f8c6330cad0f3e1e783cd1939279629d81ce8713114c1c449e18af6160429949df8d460c6a0afc15f1479243e1e4890e93a7150429d8e0293930f2c1eb8d72937b0bac44f49bb8a5a411a4d0c84b14322af24cdc35d0db216e4359498f8b061b4c17c8656931b0d6c0998b1912e318cc16e495b85460b6246ac5451e711b463e085e283b7076c12d86d10586002a368c1db1e6d11561f38a6883b7076c52a835d06b2424c5ba83c5171d076e5c7835d06b2424c5ba8b270102027422a8acd00162d040fe853f039e1c3c38c80f50da20f041db8b8516f605f45328a13003e23945bf85f503b51b465938081159a07f412b8b6b013a2e3c29f81cf0e261cb40058035144e14a4296808d06ba0d648498b7503ae0d5c1e083b7170a2dec0be88d514ca02c4117823301a20a542e382ff0b09076e07e81db0da1243e1ba87d907960f1c65a490d9762116c2288e56917f06e43f943df87be11d44d5483592621072292c52503a120ce36d85e2905f28640668ebe9017053c0e184db030d1c8e31884808c33186430585328dbb0d742e086b28bc30ae4764415787de151c289851103321b540ab85fb08c6189a1f9c469140101b603684fd11490fbe36784d90a21055e25986990a2101f626c807c82a7055c0a941d9805e3dba036c3ff00da150c2f2806d0a86151c1f7904509ee27340ec909d211e41720ecd07d00db07642f083ff07de4114036869d09ee41ac1f98533074a1dac06190a087e70ffc0ec85e1208a41ac036869d0d321b7421a905907e51b7636986cd0c4d178680183efa08a076434c83ff07de135c28981990966118c84343ef87de41140ec86dd0d9e1b6436a806d09f6189c2a3854320fa421c26d85e113c2428c4f245e1a10e128c3498193031e1a3c27d9063211e169c1e4890f13362e04194845102d50fbe82281d90d9e1b6436a806d0d360ffc83a862714020fbc4dd89d30e4627521f7c06d03b21b3c36a83ff208a1a6c83a86270db2280436e880b210e150c349818f0d1e12e426d907d0bc226f44c688fd06520fba405c06d03b21b3c36a83ff208a1a6c83a86270dba1b642a18a0120fa421c2518ec10bc225c4173898c8eaf07141b5450f838e144a1f7c67b1f7a2682036d0450bf6076434c869b09f613dc03684b30eae068c30983ef090a277c48684cf17a211442278aab1eee2e1a1f7c1d907fe1a642fd806d09660664289406d8c2613ec27b83ef00da22fa27acfbd06cd0fce1fa904b0ed501b61f781d90d0a12e42fd869d03261a3c27d83ff0db21b7426d806d20660fd41fd80c3101613d41f9899b121e20cc19480a108610fce27d840f0b4e0fcc41744f5906a103c4f2406d83b2143c1f785fb0a5e1a8434e869909ea0ffc825876b095601b40d843f3a11e2f6c7bb845115690fbe0ec8685097217ec295852f0d3a1a6434d8693031e0ffc1f7904b0ed628041f986d50db21b7426d85850bc226e447e89bd131a42741948be50ba23f022f0ca01211e427445743f394021a1427b8e230da626dc4e685e113a10fbe81383fa83b30ffc4ad898f07e617ec2fb83ef206a076424243ef87e617ec4c784f507fe27c41f78c1a87e727244ad83f309ee417631289b693930ffc4c789c909ea0e84835905d202e14cc1d2876b035e42443594fb3a02e14cc1d284b49e5b38e401480f91e59263e801895ba14a03447d984b909f20ffc75985191f32067484084d7131e256a840c3ff214a0fcc84050a59f6613e41ff90a509ae3e0441350a587e60ffc7c08822a14742748474adf8bf217ec3ab4723a0fa17862d3908e8b970564339831a87e70fcc27d88a8895b156c55c43f387e613e427b89c70bc2067456f43f38bc206bc27a83f31b120ffc256909107ea172c82e46478e46191a850c829081e2732848c6a308f2412a256c1af035613d41ff86b3095a0e3c1f8907d202d12b624484ad07e90fce2f081ab0d520fcc2435087a10e2e1c1e48be0a10f0f1c1e68b909f5b150c31345e18bc2272627c83ff206a3e0475b89c88bc3112c1ff8fad0ed6172c1bc85e1211d27c66c485fb13e117867d683ff0ed6172c1e485e093e317dc0d684848bc30fec2258379071e13d44f890868b970ffc2a385430bc2423c8488b8d0b9622ba848c5470792423e5c8844f08ae2f6c2518be09f5b13dc1ff85b7211e42442a3854320fa128c28889cd213a3eb45c8509d8792172c5c6509187fe423c2fd83a0a0fb151c83e8bbb076a2e42847c6a9183612141f781d8a10f405c359876b0c6a4162840c40f1d6e26e283ec3b707922dda83ac4d72056066c289506b8a5e0e3c82e434d869a26f2831c4fb1365054e0a98018a0bb0e841fa83fb074a06ac82dcebd0a6507660d181ab03b212da82cc3a50a65412e0d283f1096d306e241848103561aa41fd498f8d9e306a4adc9c909fa13e40c9868f135a263c4e58901104e16dc19480a10ed610c44a482831eca256a822c4f9115527264e4840f104d40d627c84f7138d409e0d58488a03f069425b50178cd619bc299501581860fea01cc039070140267f18386a00713ec27b89c09fcf025c1d84bd3801e2f4a3c3c5590c6a14ca2cbc7190f0d021e27e84f9010e165c1d14fd38d9e14427e6c015025d1bf626d86fc9f5b0f1c5f0426788c2)) (q (ReplayFast.packedGroup 6 0x287a5e4c06d17912f160368bc496b301b45ac4add80da2b72531c06d14c52f3e0368bce975b01b45d64bbf80da2efa4abc37512ad1fe63fc901491ef18dc71647a3898e1e8a155c637055515862b088f6a177198468f8d310416302285cc0c30ed542de14183689fb31b3c7ec50b58db23ba27acc40d1d433a842844dff89963e2a4b3c2eb0ada259a13dc1ab04f5339e0e387d68d171a2c227845119c11a2e673845b1bfd1a061a58f588cff1a04345867ea1673a3c52750b18b86357a857c541069d42b62ae822b1ea542ae17d833ca0e3030c83850a982fa429e0478faaa14b27442698902a147150429c8d40a143080c04147fd8cda19c4768427d84fa1ff2542cc791b860f5c6ed49678d8e2a123fac6d31ed91f2e3fa8fa68cc3284c4b340db81b619843e5509d8c660b7a848cde90ef6375a71bc3e50bcd10be2178e2f1c4e0eec71b508f87ca3faa846c5b70bc5422e81385e2a10f1aa41fe503186660a84162501983c62d2a76ac6db1da90cd619a90189ca70dcc68284511ca53fde145817e9a0711346814fe99b4e36ac1de8db29edf0ed46d5429f8bea0a7a797c41b084a3aa606183fc9c43098412e833104a9176636382850bb119ee228845b1c41196632c86bd0cf53a8e10b8a3095f340c418541a983521aca183c54115f10a7e07e8307053e3a8c797443389f613e421946978a7e164c34b81d49cd30f947c846d78dae0db2218c2a105b60b6435184309adb1a1c238498f8c66263a2f7cecf06ed127e19d8b18841b17bc106436f864e127a0b6c09d02d90d1604e8fe8838307041a2836e96cf39dc7268b5b877a39a217ec6d705f919f6193867c933f1b6c4cf434386860982569c24704b12b163198a369483068c0cd8186929b033475448c5854225c2418c5270a5e15dc3684149829204840c345d78816169c2eb482f86760bc458c47bd9d36406a259ca4115890aa63de88311ede0aa441887bd16ce20bc4a68ebf0ed601ec4a68b5b118a179c36c86991ef6092c4ed8053169a22e41d884b3086a388a154c8310f7a2d9c4178e9b15a62d6c09d807b1dae35b479f8ff705513dbe76b807a96cf1ef4418901b1ec629a47b686d916cd3d0e81887b696b71f3c80d8a52918b01ec3698ed71da51ef603d87bd106229a47b2901b1e86156c55c858d05ea3b241518d9304c20cec1908fff1fc22d6c11d8f6f210e22bc1458991132e23c44628976a10f24f449d892711b62504462c67d0b9f173c1aa47bd8f7a217a321d01b0c8609e23dec7bd1d36014c5a68261057e2312154c2a909e523163e78ec9057209823dec83106ba2314029901b0c8609e40d2819d01823df401780330f7a255420f9086906320c403d42818502201a843c3cb14e542062ff8446a0c71b647bf4b7b927a0a1c49048319432014c8318079169a00cc41881c516f6030c07883e710be1ef44aa83bf10392dee418805300f22d341cc852d04c20cc45bd507d85420b8283ac4170bc92b4e2b1863d157120c642f8053169a418c5698a190bde20c452989339f9e3a02418c3030c7a20c41304407880e24ca831cad300a63a245a6906300f12ee61eb83bf177141ae26581b71de5353e36a865698df167c188825495a741d483580e91f8e21ca2f7c5ef15a6353a62fc05320851ef662f81fd0f79317e637821518bd41d6029906b07da105c3698a690bc541ae8358a5510e541ae36985e7129b16dc4a65063929e2dea08fc1c7023d2a8e15782c485fb0cec17e47079a321c1a4c4c347031519f635d84cb0cf923d622d8aa291e70af413048ed91ea23cc4768329131123ce19188f29ab30f241db8d58a0b3406c6af905884a7094c2de8f90a0bb0ef470550599d6209d27ccc6d51f31402622d8a3092a317ec223494b818e402230ac94b12a2358c29b8d608c13182430a8532956741642e88ab2a0b3393c2e78e5c9ec31a6c2424f37838e03c2747d01b1d6138c67478e309b27014c0178f6083c309942ca81e1000a090a692c3c9076e391a691c4a309dd25564aa8d23041235824aac21503fa363a40ec81d042a07f46c9481d9ad60824692480f8a623cda3dec20918d509f63de880f04fe09f440e480f901e0a244aa504b85463b220b4c16905890cf619e8f3ca08f085437a5045818602f41d74d4f8bde34841048d4e8bdf08542f75035814e2f4a813c5b9026122f6130808d04b5226645e8898a0130ea43b54a318a8228c27f5c0c104f13ef606185b7082e1daa7d1c4131d6d3dbe36a8b1a9e731b347b64b578c7a2d5a79bc24b0fb53c96021820b00d12e1622f8b849df7153c84644a98b3a12a41d84cb587ce3afa64ecf250ec9024e04983eb0759306e758825c97cb14bc2958584875712a41d54bb583ee3d1402a8eaa976300c4028822b00f10c2618483e706fa0034007908b07312e3e0228475201210b25c2c5fb16ff128c223479988161e620b6c141064e05b25bdc00f005e3e8a583c21b160d2dd60c38b0903052dae7bb81da9683128c463402380463622593c5031fd51c16297852b0b15127e7e2814106aa1d041ff870501e2027424f47dd882e3ac2261c1ab090510060188efa81731f7420080b88863068c18d41438d7a050c26184308ef70ef43bd48bd86762c9c45e86d705fb0bf41b64b27867619047918e2296331b6c1b64acd8cda2ed2136c34304d9) (ReplayFast.packedGroup 6 0x82c0ff89faa35317f43e051a78102283c1008ac6806300c45d5812ea34b075c0f9856581021592866c61914012d5e8668b56a347225417588b080f33abc03c51a1928224ec26588da82bf057c005519f86b63a7400c81b102160b828cec13d03613f9e0a98fe6a3371dc409751219d5e448282ac6c30fd913a62749054a0b7105c8c24dfb9bf6416a8ccc6390ad1459e09a9166926f16e449b5197860608328cacd3b1b8a335c80491939a7635fc0ff8daca3230edc652518f9d3a0c0a465c5270a5e189a3a3ce9f0e8d226e04784ab07591d1e74e917e8e3f3624768471d91962272112c85f044a1c7c38e87470e9a0d9c45188450d1a226a8c6c2f51589462e36988310bc616cc86851898c3a28028c3cebf109546167408eff1d7e2d5a8c1cebf1dfd46063e2892b1282434c49d517f8ab218fa566cacd110d45f6458888105ce22528bdc849146d429648990a49c6f1b3471b51799d7a07e28bbc02b197145d60958e22a2e708ac5e351719166225442381431155458e071916288f311e4238516f8c760b72169c1ab05a609e28b6c1ab1ef540a68148eb4a2d7168c2995169a2be08ba8b3c4390905176e7af85daa2cb1224208516381ba1dc474c5161811e0ff28afc55d1d0d4576138822ea2b710040058108a2b318f47aa51578ab63af28aac6ad035a121a8a9c5a30f0d454635185a30c75453e55e8e80a29b1b342f1514b8c5e07e209ec0130279452676487cea28f067c0d780eaa28b1d4442f514388fe0fc40d8514189fe0e6a89fd13b1a32056a89ec5651d0d44ee07380df036144e629d8d2883ef01540fb4fa980263ea289bc5b906ba1b4c31686b2a24f044400c4fa9801a449a593cb270c7214ca688c5ff088b04242224c5d9f52344262ccc5718ba0ef462c491f923e0e6231dc63b0c6e14ca365c1530969192e365864b0dba182289ac59d0d6544ce32586510d6504f600b813ca26322d4344447f80b611fa067c091019d44be35086b10bc53f7e21c81109b3706747ef4605952e18126cccd9b1b320ed46ce512d9d622dba4d1c6cd1346178a895c1d7010206c474e8e86a25307dc0a58e9d0361449e00a8726a24b06940c3c19d030d448e0bc81730361448609e81b0855b0ab42994947805a150410a8946a23f089c7cf511d8a4e07e288dc1c501e144661799084a22f15940fc41038206006288acaad1c71444e0cf81af01e144464918a3d0b19443e12785a2895f405c25746fb8d361aa42f343e181f625b423a83e10df5347668e88ce930f194c2c583030ab2261a886ce9f0905442e6a68dad03fa361a884c2050422349a838c015002615dc8385107a02e12d218ac31504a91ff61ac87fd0d6540161ab86db0fa53b7e158826082ab055476f447f88fe4012466c5130a22066c466510588c6280277ccef90fca376c881c3b51b953ade20b8eb6a20304cc0884423818e02f42114077a02a01da203c93d100224ec80a8406a1ff1e1c824501f874a19bc80f83fca1fb11e425284a70d6613fc1f650fb80b201540d84f0f834a3c3c74985bb07f543e610d8a309ed715047b550f782de06c27aac2f31ea943d6354856321720e6286ac627194217dc2fc85dd0bbe1aca650cca10c4d43062348f308a0b14fc0e744ff89fe1412840c4ff21a941a627f9068923f13fc48f503789fe4302383c4ff0e0d3df627f90808dbb13fc36e498d89fe26326fdc4ff1bf5346627f8d188bff13fc2ff4d8989fe3622743c4ff1d0d3bb627f8f7c9dbb13fc76e44c189fe13023e9c4ff0fa5180627f86009d9b13fc81b4ebb89fe3bb2084c4ff02113abe27f8ecc8f9b13fc3e6456589fe1592402c4ff1009193627f864c9d5b13fc75d489789fe3aba3b8c4ff1d591ace27f86b2836313fc0d844e985c613a43b88896a1e713fc2828398a1e30cdc31350ef8c3a3a02876c05104563e6a86cc3290ea5140e297852b0b1113fe27f88a70c3a436227fc4ff0a06122e456848b115143ae2278a04a1b313fc2818e80a09f113c51847ef803e010c1008068891f1fcc3f7848f0fed3f8e23a90d91fc6413a874c55d0b11436623a8ee2920f436448350e78de242da817c045205d43961ac84ff0d9e19a448f50e3898e05fa870c0b50b620a0c13550df8432085c58950dd8d9a179a86dc5bf0b764342528ca5121b3210c19288448bc30afc2f050d79e6a407286ac02f1ef9434e2638752a1a3186c3068532a19f1b344d185e6a19b2864425502f88ea03ec24a877f0dc61ddc81750cb87b2372a3a1c5a70e85432621a84828a0b016c2824efd81423bf2863c3b10b3a1a22862c0cb0031430e31085329e9702bc0538e9e961b2c347a540018002001c08d4b49805a085c5a48306a0e315f43fe901702b51066160808b02023a646548419033241c42c1822f1d7e04040b78ba903463a04233848288c311847a650c18a661f342c250bf89ae14540cd902a8baf131c2eb50bd8696062a834c55d0a86193c75d8d890b3e14ca50dc02120d2011450d8768a16f0074034491f8abe247a795c27104b938b65ab83028353069c0d44aa7837242da2ecc5af0bb1050e194814280470204011490f87fe243a509c1fd142508f6016823c918b023479548bf85ea23120dec1bd117d266e27f899a92b704cc4ad49a58d9226924a5c5bb129501b60368aa696fb01b45be4a1f80da))) (q (q (ReplayFast.packedGroup 6 0xf347024635859e02fc31a80a501563a74424889c859f18d409e80bf059e3d8c45b8e8905420ac464448b7817e0b3c31a813d178e451244ed18305bd18d605f9183017e3b7c8a7456f94d23bfa260cd4d146237f2230c2151c2504f605f82f3027908de25b8461220d04f605f813d0156029411b80e522e61bec7da4237827a02fc05580a511ee08dc2bf87c10af214cc74e835b1eaa08bc34d86a305ae1bec0f48eb701ce037c89d8fb10ee2054c1628f1104ae168a11bc0ab014a3a741ad85e5046e212489d81e905ba042c7d8413d817e263c09e80bf23760974130833321263ef42609183169513068dd90ed0af215fc4ad8e9904a218ec5d28532827b04f420cc583231504f60778417017e08e4062d1b91dfd02fe062813d0ade130405280ab017e184411c90cf069215e42bf80e701be08bc12d85331222093c0fc912b002a1064551456f827a2fcc260cfff027910fe70a8dfd07a6384218dcdb30792369a09ec0bf018a227426080a5015615bc74f813d0afe15e418d822f03ae020421f869b0df618d475b80df12223afc0fc8015116e432486a48b7814a02ac74f913b01ce1e1c35480ad012e44fc12789fa887f02ac0528913209201748428fb1018210fc488489d818a04f42608f790156029404e806f01ca038c06e86fb0ade3a648ad89128adf0c6c74044c1913a03bc20b813d04ba3ac406280bf045e3afc2ef8a81228e28ac522857f06363a047118f51219237ec3518c33222e0034260837d0add227609e80c504ba15fc2bc831b113a28347408e2322ce3a6412885330f0e22da44ec07100de15fc2bc8fbd1186105c443809907361bec74c843f12251f862ff8484827b031405f813d178e08e209ec0c5017e08e42f28849018a0c6c038813d1f1a092476b8e90827b02fc0629075225e322c2f2806f00e203a40708fe10462098412e87e103f20ccc758852d1dc209540d8813d1f5e15be277814685cf0b9c44440498092227218dc0bf018a160c30240c5817e28f418d80c50f890c6e18d80c50ade3d8c3eec5431ebd15be18d8f450ade02fc624456f8fba03942b740c58c2e03123eecfff018915be71b80c4863715bc062c0c50fba3d8c2ae831b12ab150c2c547dd8fba02fc51e831b0f890ab6156831c8fbb1f7442f49219c3238041e48e108fbb03147a287dd017e3484072906f221225541e48d8b1aa207f46d948c5821606c218dc7dd015a031436985770afa23141ae85b91ec630cc2f38def0bd60c6c89b48c5986226740628f450fba15f405680bf147a3484490825b118a0ffc59f824f06462b42462c6d30bce32a43e085fd118924863ee80ad017e28f4190892107fe2b468d0893b0ea624aa490c7dd04ae1b4c75b80c51e8a3de405280bf0bce357c4908d991df209946c38d8b079236124cec7dd0da603942f385b3167e03123eec0c515a203bc8a385df133a1f742a2837d04c209747af858b001e3d8c63787d28fbb02fc51e899d0f8a3d0c3ee8f8c9e87031456880bf1e8a3126690885e933b02fc51e8f49133930ce1258f8c933b46244ce4b3f8aee43420ffc08103fe081455f4a49967e0f5c5244ad195a230c605f8a3d1e912b46062906f13392b368c98080933b02fc12e87dd97c61f7458b4955a216369a062c0c5178e2552062c0c504c1255605f892989d2217a48cc8db12820ca449540c5866603142f283ff125202b448c80bf147a13a4191918092532f1c062c919017e28f43e280c491b330ac1eb8c32818b03145408849123202fc42f88d91d363d42062c0bf147a24643e29075017e24a47c989371ea63e3412580c50a4e413458b48d995a22672191c32311b124a605f820d10bd246605f917a8647246419483231251236646f8c3111b12076539881d076a25524bcc1511f6120c65e58532817f02fc42a88ac8963274448189911e8612c23f0c7e10a5a14a484447e18f86003c009911d06f912c64818fc512fd0c6e838913a817f414c05f831b0a0e1f8218dc58310610ab612782ad063502fe8298ff918920afc05f4479959a424a05fc25b238e02ac05280ad1fe6141c1718e811c463a7c5e5897907fe105c75891c90af215fc1148f790bbe1774299859f049e12c48e681a7083206a425c8479017d472642491c9046525e62838e231d022f2c7f985e5195225e42bc88870a663ef4127830f0961244e74f84848963141c7408e23239a12e448984350961473644a91cb8ea6260e4838329021b0c8c4c140bf8156029474f913b017e120c0868fb0a2d71f048b551c99d7e3a428e3c22d178d312617f905297e7039471b48318d9a20c42f185b30c112fbe6248bef077a2fca624c3d7077e31228e2c09504a9470e238810907c5414e8e0905306054706329918aa37f04247be48f9898e132447c44379dd60d1c21b51bd98de097245ac8b50d6546ee0f18f62a3733afc2ad8abd0729461e8c38abca36f43b455e84aca36b0a943e051b381d203840d84b27964e1aca8d8c7750c9946be3698830a35b075c0408051195243ea690c6611a62302c1038d20a3571b343444c198bf60442509c5b90f7119863308a130426084460c5193964607f4563510b9a9207f46c24097812e0eb2884d10b2212464a054d0fb03e9028e05180a90031469e0da8368a2a71a9434441278242049c00c49fb8d46454a105c081234e) (ReplayFast.packedGroup 6 0x3b448a898e81db08346d340c5804601ec07280c5023e008c5a6802f00f601dc02982bd0566037407280bf1586276c0768a9907ee3c1477c43f787ee2d5c12d40ed80462d34017807b01c63abc02980dd01ca2b0c07640c580ee008c5a6802f00f60af4071805313b603141b88f23183101de01189e700ee008c03d80e5023e140a40ec07b004602fc072802f158621cc5278c492166095c40e893d124a38c2281c0770a06008c03d80e31f8e01ec05f88388a0701dc011807b01c62d347578023169a014c03d80e501ba02fc0178ac301da140c2a18653133a02e48ca40ed817e217c49b8a7307920f1c05c83f7202a16ec0768de880ef01dc011807b01ca146403b807b122a01ec0118b4d00a6013c77f8f510d362f1a03bc07718ae008c5a6807b017e0394071889a98af01ec01180bf169a014c01789db10e63dd47d4489b90e63acc34e8fa880ef008c4f3807b0046038c5a68eaf00a603940178ac3131e315c75985130d3a01dc44d80c51b4e3dbc6d640c580462d3402989db005e01ec07280e31586013c62b8eb30d36412428980ad060641f47d280c498af02fc2c68eff232e217a624c023005e091c7b94c3982ee05c40d84c3186b6041c8104bab8ee22eaa5f9c6a922a12eae08382c4918b095c1624107820e23125c4c35b0f8a2c8a106c20d16ff28c469849f18daa27c2568cc5918ba0f141eb8cfe957321342988b7e954713bc1f143b18b320ec2542ca8518ea432c6e34a85950a0f4c1ea8c80950b37a41eb8c7c937b26f45424a539a6628c46da49c99ab6272463443318662424a2ccc59922692516061911a9267357c5684923843e08446b848b994a62ae42df90b89073217c44a828b115d11862308d4c80f3167c2cd9132804701e48c4802280f301ec0118c5f0ade01e482189db17564134294804f200e20e41d883af219224ca41cd04d0a52013c80380e1006620e47f082610f860ccc1ae8fa923661a747ea815a9073106c8438e9080f320e403d88b92226008c01981c700f120e603d80230066317c8378bab15863bfc42f8945232d0dbe41c892306de3202491c3d1076e31e241ccc7b1baa0f146f143b9866620e21b7c3b91bb5008e7fc8bf300f615bc011892310e6008c03d836f1fd612c62de85c121a10dbe0118ff917e601ec7958fa71fc23ffc2588f53215a18bc6a782a900f63e445c4823b124601ec7a4836e896301ec7958f911546008e7fc8bf300f615bc48a887304c201ec7fc891500463fac85986a9162e1f1415c82da80472fcc154825d1712092c130833304763ffc7f0807b1ff224542b789db00461f1458b83af1f9e0dba011cf2b03ae09745c482610b1a178477f8fcf1d62051c28580231e321894490436f86de40fc2584bf393b60b3c4de8a851ff2304c03d80e917e63f1c12e85a10f8630c482c4c338d223f02618caa31e91306634d8e9097e73fe403d8915131e304a5e3c303116e3c5a5d2c19d07f92e6e8aa8b2691130b944444b89a06644b25abd05913f52cb62298ee2937b26f47f68c80947b09a451e81cc95a33c0c35949bd877a26f23dec7bd20652b366af84a90d6526f61e28c749243092c49048cf8c664142460c48d1181219643289bd119d2a8e12581ef21a12a6629685290b1129167588f9086df03841b784b0947b00940148c5686df0ffc07491cb132e23c41b7897693f725242e59092928b1efc88d492d8dbe3b9a46ec85b064a21a2126c92d128a0ca446e410f821e41cc1268018926f24dc6e4499d87420fea13ccf3504f1263e8d1885e92b740b473f49558996234249bcd7d040634d2490c1ef0a6523de72388c3940a35aa45bc33b0605060e0cd818290c7007c59647fd8da61ff2407c529101d1c76269871c83ff07fc56648558b76407a295c4a308ba14a41d880170a56111a2b2c1d70ac90a0e05f8a9881b70a0c06d47998db23e8a38fc4c90f311c761938c388adf02fc03d443f854a0b12156c2ad07924172156ce0f076a38520a8c15105590f2e21f8920827b41cc1278b9a80e7003c039410b8bfa3062062cb4d1756056c75740bf90aa031405f918d0215031605f80c5026e04cc7d880bf02161b4c09e85dd1dba0d6c12e859f0e3d031608580bf018a0b8617a8970827b042c05f8633018a04f42bb8d7905ea2f62085c0c5017e416c2b78ca9017e031409e85e50df61ad405f810b0156029474e80c505c215742a183ca8d6b2d5c74043cb817e031408580ab014a3a1461985b9205a39fc1e585328c6b0f4c6ef45db8e3a218a2b7c10b0156039409e86fb1711105e29687c2879717ec1609100821702fc062905b02161792112c5db0b15042e08580ef082e02fc06291848217042c05f84170add042e06287c9017e1bec09e82e10aba3e7c7d0856b230a03143e480bf0df60b7409e82e1126e1e6c13083210bce1ad486e82e303ae01844618fbd0f9e0aa41cf862b1d82388c21a8224818b0f2c31a80c5017e0d6c31980ad01be02940558e9d01ce06c40858fb1231a1b4c2ee90710d6518d605f80c5231a0f2c05f80c50c661b4c1ad85dd0d661804768859f04b90f2e06286d3017e17942f3857d23690316062813d118641d42ad8954859f0b3c6408f8518f50b3e1678dc507ae378a167c3d10796372a062c0bf059e031431a431b863636b244ecc2f0426353221fc43f078e)) (q (ReplayFast.packedGroup 6 0x6a64a481f0812b02540d4859f062939ee73d8caf07b239f24ead16904710b9e4ea82e7132d3d0e02e801889132b942444de58d42402a6eccd2d1a4e099469d4dd1a0ae36cc70d82151aa1025e25580969a07340c1e28e4695033ec454043df9bca37441ef8dd881d73ec40754f299b9628c46a14d0d835604446cc4c3b849e096a606c3c71b952d1e6068b4698030f4c6004bed87a60ef46864b93988630ec1e28bec9247248c6e249d9a14634d429d8dc88873005c21c8912907320e460f42759ef607dc13a444388862112491c45b19ad180e57286031735243e27b84fb09fa276244ec90f17262272230cf2912461182794cde11a7608646d64f0f8aca07e2781c4571461054600b815104a9330e2278cc29def052c8934ee790f204424f5c8cb20ee31e212ccf0504b1024612a91c50122467248dd025123613244f54bf5842a08845fa40cf84de033a770cbfb19f2086c65e4ed9800e01a276bc451205d078610481e083b329fc0ec48cf85ea233a6c2c5bf1b093b461798022846f405c11b4ec181ce44fa4c3c543130d0f8622883e09d6f150c86a4e8f811e431a31dc6ad228509ee152863b05be3cd413d418982960622690c35b1f392af60f18abc8c6f14bc31b8bd8900b075c040880495cb1a6c690487592263a7c43a41f19d3625340f848cd95ca11744664ae58902120c34d8ae49c5707947154e7f83ca39fa745cebf07f22d12742ce7f03f1366e2888d9b0a25394e116802295e300445784ac195823c62301c603090135066e48a311a8135f60a98c789193092471b48758d3635f2247cbd31f7e244a143c875091e0a1c4644d6785fe008a0eccb3103b12b66029895280c7007c0314959872e42123edc22921d10e5e7b287da8193359c06480cd072d1f6e3ed8ebf0a4e2b6243cc45f20ed21d643a895910f120461698f50901b037c81d418787f63c3c0c348099d1e424a248c80d102212444044e379ece09ca715c2711cfd3866745840f081620a2709c7db143109667588258981b088410a8c0c9c23443478c4c75838e25a24c9d01b1fd6107a40acc75132620ac14588149bf734d46e4821b183d375605380af00312f760eb808117b9325688c8a1898eb2004495828f12792d163e78ec12109264e146828913251f6e7b28ebf0fb632541394a8d951a3e1c6ef4a8d951a31d41e38c7a91a7075c04042f984660be474347b9968a34ec6f0821b184107c650c81f10f7201541fe485391a6132c4294d99818e43126c5ced9083d36161c791989afb348424242019ab636341008c3c9af32284469832910a5353e34d8d4e9ad715b477b4d5f801a3f326a7c6a30d522c9a634c02718d1348635186a90d5a2c9a681c3bf07ae39d264cc2eb10a5323e0eb808102f205cc87d8c8e992716747824c8f82f205cc3834c7d817e222e44585e498f3405c25b4c5f87920edc70e488ba11a10723fbc3a50c751f7e366913087371fdc3ef40cb8ed60dc4065839a90fb222c172887c88fb0c4c23e439182720e4262ece1f1c560ef47194c59811245825abc09916ad305e0be8faa8723032c1c84b698bca2da44194beb91b22faa494cc1712520f541eb8e189253324c1e98c8e8fe706cc3f947dd845e1f744944c579a3202c260bce051c020f646434b7f87a636ba565c7d7159522665bf8da689433c642ad855922ae12842408b9b0336129428a47e19ebe30223c3d1570a661e1c3f0486190c2305c44c47f78fce0bac3fb4c498b72256a5dacbb5016130664b282608fbb1f748d78c0903ae306404085dd14e6192440e825b057225c48b68bd8983315f48d786d31af21bec2f38f4523522f62604c66110bd1f7642f87dd0cc12f760908804978f0adc45e4bb5811e09442d14b938422087460844079096101a576c5b92039122e24588a694a3151401c490785ae0b12451caed03a10ab61568e0517ba37f2086ca51120e04344514b4d87e63e0a0adc01502b52cd66d784db1e212b2e26b8f289113228c44488688ceb0eec6ed447d8b3e19d2222c47d08891ba675f86e888ff11fc1fe4ac38d0e13ca55fc55b07f929ce28190d0947702fc20e49db8ab645024e4c6b30fa617124d0c3fb126f032c7cd490f9a76308410b8dac8cc342ec69086611595226e3e985328dd32af41ca86e90ac60b7a206c801081a24ea41cca31181120762ae8bb48fb340fc7c542e991020ba4458415b8026056c87d42db8c760b6a34bcbd91e8917ae457856d1161140e2cd859f1d59101e2f5848687ef1dc45d443cf8a8643a21b9c9a103e228640f981391d790dc61d083f4841b17d434b418386e6394c22c8d0281db1f6448783cf1cb60f4464c40c582a6025a03bca3b139100c60d18182804701ec018835d06ae02fc439803106b60d5c0118f491645008e0188abf00462d34029807b01ca2cd404086b106b60d5c05f80d1060601dc837811f167a080c2034077813a0b040054031804603145a6807b00ee038c757816f08de00c2062c07b018a24540768023169a01ec03b80e31d5e05bc30e8030818b008c03d80e3041a02fc0628fc71071083603b802300f60af407180ed06e23c8c34d8b93004503b603d80bf0b1a01dc0118b4d018a038c757816f1039031603b802300f6038c5a68eaf02de00c430e80c500ee008c03d80e3169a3abc0b78031089600bc05f8ac30b1a) (ReplayFast.packedGroup 6 0x14ec10d8efb0ddd176e10d909a898b128c4a4439b8be6171c1ee841e864f196c193906a838319947dc41a19e9600c2087c10f09ce289a087c2a70c2e276c85e80af0696029c7f881a11eaa139416291250c4218444888a410c46096c11c823100a24214087916483430a9c4d189db0d02139421289db217a029c057834b1fe2185c0e0841d0342005482887c5079506864ed90bd015e02741a586230d0239bc153861703821074272874307960e6c3e288650bb621844ad84c50342215a513c6171621276e272861722e927261ff80b9102e386220ec8e90a8e188c20e49bb9e6a3c52496c26f04b506f60de8368854f185c7ff82a70a8616142ac80a7015e156c2728e9091372d5c12d4187830e3c123bac6850d06362444d441d815e0e02153c0bf09ca0a9c20e90ce854f0d2c1308775054e139c79885b709ca0274005892d1d5a388a4cecd4b077a3542496c775054e139c798809d001605e40b980a70b6e0d2c3348665095224b40d883fd1e96276a496c0cd14590a9e2db86cd054e0d2c34490bd0a863c2c747855b224a0ff23bac6cd017e0d2c4ce8de50d1244c43ba8261015e05d40b78eed125926760be88e8925b150c7af82c10fb902a605f817902e602a484087dc92271dd464548a38a7e228a44bce4517da34141e08cfe8f930e4420f47bb8462008a07fc0ff22751d0e0fd802309d111fe0d5847e896b121c241869b0d4612d47be4445888a06c238fc0230a4608c2365c6cb08b6330a365cd5d08a232fa31dd01b1a25144e28985150db2107a316c41b216a107a20dca3b08351766115901a8b5b16b4201874289db01bc01144a1804603ba247c02301e511562cc89c887f70d5c1ad87c485bf2be44a14047804601c416f858106fa011a0afc2850bb21eec7c7404788aa057c07283fb03b642545dc804714bd11561b2815e87f7008c16f83118af629ca0afc31102be0c6e896825c82bf0b7c324831b0046057c038861d07f6123c24543fb81c6037404e802300de002c1fd81091f610fee011809d0016037416f85810c3a185c32786490636038c188857b02be01bc038822d017e0fec08390d1058a16646be84ed017242945b343fb804601bc7d8431b81ba3cfa188c02305be1604037807101860c6c04e80e30c920c4400b915b122612b4306899c8637008c16f911306350fa6443825c8637192432790db217236242cc89e08623008c16f857b1d32252c86842df8636008c11580bf02be0b7c20d901b01d203840728be500de01c41168b7304ba0fec22a83e90132252484a8019016e1d1c18844559d5204c419843fb80460b7c072831b20de08b422a8b16866336cc63983c51b550c6e011822b017e057c16f841b2036039483789bb045a097418d8331236e24548be4331a0363aa409889bc863702643e14311866224b216fd06f02be008c115822d03f602fc16f831114d202e46d68e151b0e37f46a68e070a7a012c2aa802d0a4a09946ce8eb105590c4616f906f017e26ec011822b00de01c4116901b01860c44256831b026242e47f38be30796038c0528af30c76244a188c3fb02620c6a16fc15f004608ac038822d0ad60c4480d80c3102e12847c483fb0d5216ac34e813114de18b47da82df011e1f22316c0bf0092347438f87ea89430c4406180230456406c05f89bb00de08b425691b722fa0d5c71081c51e023ec434e8135217202dc77a4311a0de02fc4dd815f004601bc1168a690a8616142ac8311225a03740718fb104ae289c5d54311804601c474b825c82bf150c618841501ca09745b9815f017e2f944dd81c70b0a2ef431686990622362c56584a08c5b02fc0af85850ab230c40708023177a105475889bb14d241bc072806f00e207ec31686cb0d422e6a365c0e50d66142c0a3462d817e071c31686b30d9e142c3658e7d194118b60ed8f19089628c4259415f986241bc011857b0b023a5436a8415017e362c75880e101ca18b40ed8bb902bd18b6011807100de071c30e8eb10daa02fc7a98e9904a2092431688969ea704246be8fff1fc213c274ac365186330c474a825c986302940118e99038e30c42894e4d9ca2390c1e08e4c96b70f4c5ad4c31a00202fc618811f1943150c6504c3181ba071c8378023045a08ac61881c9017e047c26b89bb1dea45f41564e959d2a1a847c04e9580463d4c06e81c71d2a095c1168baa9ea7047c05f858d1d2a005c4dd81c71e421f0a74ac0710f7e3a640468f369cfb0b0c8e14e5f983626f270bc3c9077a397a700ce951c02113c70b4e6f8d3a454a72dc0bf10012e160848b84969f135c21a90bf0a2a1a8c5a74e578b063c62560cac100e9350617d807a98ff366402983fc9273014c811492789023a0238ec92711b6200438e8940903f21c440f87e8926b3eac60b8f7e8f5731845f4821b18fd12f64a08935097a24e22b8c0670f5615c216ac6b305aa445a658c1c701861054079487f9962395c1df8e6e905b02fc205c8af081622b22afc55f105920e66a0883910fe28c45838dc09c63173414a492da126252419c892c8c0302fc05c430b8616223a23ec60108fa1aca3fbc7f717e529de53b85749c43446c05e8e209bf7252412d4d578a5226726a9cd53076e355a633ce3118cd2fbe1618260922f245c6ad4b9397de2e4a088c44102210c565a38dfa83e3371c72c85cd1cb5))))) (q (q (q (ReplayFast.packedGroup 6 0x1fc65583cd08d632ca03fc07f1eee316a03fc3150612327c08b900717e2011403f87690de61eac85b407f8a7e0c541848c9f022e401c5f880450d4e0ffc1ba839f010a14842aa855300fe0e1c239847508ee32bc7ab8c8501f202ec07a829d059a1ce43b783db08b21eac83240bb80523f5a03fc309193e15548038bf1008a00a41ff839f07ba426410980bb1fae3ac4638851f0e42090c03f83af0a520de2042c045005214fc5388a750be20e2c1ee847308ea11dc7588caf18e23d5c84c8595190a084c07c81d500ca1c3c38b80b5010a1bfc38481b30229045e01483150612327c22584690a8e118c6598e7b209a03ec23a8bf11dae12ec264842d12de045a18ac6b1077a0f1418a8c9b07e62de218ac6b1077a2edc507802f062a1ac42c983bd11ee14fc5bc8bb7076e393c507800d0022006c01a8d07005e31040ea84a50e2e1bfc4f986b1077a23dc5bc8bb7141e00d401783b71c9e004400d800d1786341c620853f03aa1c5c37f8593094a2dac08a815d118613cc33b88a30b8e1092461cd071882075438b86ff16d604540ae88c3065e2544378850d03b6169487e8e3e894b1c5c378870f0ebe076c00480fb01f239546f8845f12a20ad424e84a51c060e8c10b83dd0836142c2d2891f1c7d2f0e0558a0e96d7112c83c49f393e63952507c6b1077a2edc1db8e4f16f2283c07281db0ce9283e35883bd176e0edc72781db16f22f0c5078d0708da03fc0974a0f978623dc29f86b1077a2edc620801f03aa1c4c3d787170de21c3c1db8e4f16f22f3429f8c41003e075438987af0e2e1bfc387875f0dc61c8483c80fb1caa117c50780d1062a2daa5e6c75f0dc61c8435883bd176e31041db8e4f03b62de447b853f0896114472a8a0f01a2039c06f83150212018c01e8fb0941f230c0ed859301622cc403f808b011a0cbc4a88a0f1b4211cc252850d0486315c131813b08f644f471f8ee31b1d2f0e47b853f0d620ef45db8c41003e07545bc817d1a0e3724620801f0e2e057437882131db234a2507c59309e613ac33b849d0b520e8c2e38a0e976f2c245bc4b8981fe2ea25bcc6b107820f1465983bd13ce396247bc6b1078235d435883bd1ac21ac41e28b0918d51ac63588ca51a060f641f98e709187142c34284f28d631ac473589e71c8e0f4c7388e471186391c687845b11ed2dae0008d6891872edc01a817d01fe04bc22588c281ff040407f8b308d630ffc35883b71a4a0f345848e708d631ac41e891908d631ac46554b6580e6458a5adcbe516f12b1e29c85349583008479247f387922d6a21cc01108711e4e0398eba88ff0d7c3c941b78d5211fa067c1b70fe5015602a80ce953b0dd477c4a9382ea01cc87b42f985f208e2065c3a10195260e1af8982945b05643398a92942322543c9c81f017e1e4a4cac2f3230d23a605688e88f2721c414288ae8e071b5432b89f1229505b648583550f2608ec381816d04b9257e2bf8359067244c461d877490570bcc81847e78b6e106a3d5cbf10f56084c635476b836606d43f346c9818209e22dfc0c11221158e24284830ac60e6220bc01f00522ffa063c0c70b7e0fd42ad85670466105a360c6c90d821b0c4c846c9939e1b244ca4417818e16fc1fa855b0ace45121c9c3931ae214e46ad43938a76150472740c78b7e0fd41c9876b018e42e41fc8953082d09fe415895f04fe24f23cfcaf3094614c404984470f3e0422507c3dd08412836072867494170f9c50649db80663f724e4c1fb004524d611186451e8d234e0228a2c9077085c84c470b808e01ea1c4c38904791ac61e28e6a8d5b1b6484546a18d42134c26389028d4340f44e8467592a62cdc026804f2245145e0eb808114fe015402c9122869f003c0478d7c83ef06ac16e81f684ef3dec13b8a9d03f10c8e5de8abf0b090b668429178841704dc16c41c187a619d20d7c5bd038106b601187dc823b0b0459140738a2e0474160807316ca2b1c0408a0f16460d3c5b5411d835a01cc160906107f501ce0d6835b06ae01cc329830280e701cc02380d1035a020404e820b015a3ddc0ed811d005a0c1c38b86f1215e283c1fd82c301020d641ab8f250c2e0c8c5084073835a0d6c15d808106ba0d5c03986530a2e082c0d7827d16462c841648858835f02040eb87dc80e706b43508035058206bc4ed915503fe01cc49a883a8a2f06b401141af835a0b0404081d706ba0d5c3ee827d171106b60d7846708da067c3508515035a1ab424290ee835f0b0404081d7035e05f411783c7806a04bc4698af0835f1ac40d78035078e282c072807500a6357c161810f0a2e107c38583fc8a2f02040eb86ad0462150c2c18516878f1ac435085e7078d145e83b8ac0878f3ddc505819f0d42145c0ed83c7178638644e488d3808e234a1e3c3c707a62f32618d09f04a91eb629d87ad0fa1234e07180dd07ee234c3dd4bed92a601443dd4be58182123a5dcc45b08ae33625d5c0c920652e6e7fa87c696cf184431089109623160c7404af99a9e1202574cd371a3e34f47f18d2e860b0c148494acb800e34a254ec5790471297e3a1855d0cc128ee1138022945b084c6b44a2784324022512c6530b19059622c8165023128267688a9c93b7011c512434f8aa208f438886e50e1e1c6c2a081fd15d228241a7495b84c6325242bc2571d551a0611580228be7) (q (ReplayFast.packedGroup 6 0x2e005879e92bf002c50644a58016129207fc00b01fd24ce005919a84ef002c13b4675801619d2054c00b0151111600584448eeb002c3ba44b5801612d248fc00b15f11156005845491ef002c5c243f780160fda16ac00b05a911f6005847c91bb002c4ea40918016024217cc00b05f11e1e00587869193002c891415b8016056a461c00b14e50ec600583b0820f002c0834079801601e245ac00b1871216600589328b33002c2cc480380162b323f9c00b237d1f9e00591b08fa7002c8d947d180162c9a3e6c00b22411ece0058ec08f57002c8af47a9801644ea3b8c00b123d1dbe005913c8ed7002c8994751801643f239cc00b21f51cde00591288e0f002c75b46c9801643ca27fc00b09fd1ace00590688ce7002c81b464d80161c1a2ffc00b1ef9126600584988bf3002c68c45f7801617fa2c3c00b1b11140e0058e86816f002c05b44bd80161f4a084c00b021110c60058eae8627002c326431180163c32155c00b1d59093600587708397002c35941b1801606c20a8c00b1a2104be81584351575049e005816f024e05d427f41218472002c09083110016150c04688cb16763eb42fc85f7194202fc3ee849f04ae05a401a8bdd025e05444cd826f03960fda090c5431d06002c12b808d0b0e048415585030c9e288425e90d10aba297c3e98431062619cc16288c71e921b2412684f11c011b266fa8d47209e37da25ec00b015a023412b858702420aac2818a210c9e434459f855d14be1f4c13e8431062619cc16284bd1e9205f46d742ab811a2cec7d682ab14ba28822c3cf3d0dae0aaa090c2570a861b240578737119605a42c3812117ba2bb239bc71d18111cbe2ab90d08e3b002c38e46c98496091c12b808d0556002c36486610e3b09c483446c98a8608ec30690d10aba1b2438e42ab8a86232c0b48fad0b0e00d46af82ab1bde1f722edc7051f59069e65c8cd519b62fdc0d385da8e13002c5c446c78186123a358c9531fc1165600785948d470ccc18e45f38d2e17cc7f54697817e170c4d3915d008e08c2336c61121850c76060831c896312c47c845f383ce43422f8cbdd1fc1165600b88c88aab39fc80e45258996436221cc33b14210e6e1998c3a871702747f04389866630ec1c0c6130a650abe05f86cd06ba18441a489a31ffe1a8c8d588bd12be0a9c5988c1713320b1411782d7055d0d7600586cd116a178a140cb53180509fe0fd827f051a0a02132c1fb00461d4211ec7f31cda0eec73b42058a622cfc38241fd8b6e40cc4d041e183fa33e40f0844319d907f665e81e119da10e467d856b040a2fec77081fd19e6099462a8b01078a1c3c67886e3061208f41cd8cee84cb07844f38cec83fb33ec0fe83cd19ed07f667d81fd19e609941e88c5483fb33ec0fe8cfb047a33c413283c518a909960f08b0919d908f61028bfb197a0784676830906b908160f0907b19d907f62e68cd083c333ec2f98cbd19a207f467c81e10be22fec67d85cd128e33bc2b38a0b0b2907f60f085f10d022fea0f0cccb19f633440fe8cf90aa208146778cbd047a0ef4387871119e21c8438d86e503c21f44666907f19e50826390871b03c1081667d85cd0412012c1fd8ac704ca1e9c66686e30f520ef41ee838a83fb334466585f117f6081411682a919de32f42aa804b19f614f401681fd071214941ee8265077a0e021c5ceb119e108166688ccb0be22fec66f8205197a08f4387871b0d2e19b467d853d19a232f4016823d0e1e1b8c38b875b19de012c2aa8a1107160ddc79186d708e627ba336c5f117f6332c6688cdf040a32f411e870f0e361a5c2a1855b0be22fec67d825b04c222f46c981510b4216520a8c53304aa19b40a846979996098c80d89ed14d233ba2f8c5f1197918de3ee827c8be33344109800b19f6413c51883d707a60ef41e48cf50896315467b8cf10f3e33ca21cccd1087233b467d85f117f62dcc2f9c3c919e517c612d843919da32f467d853d01a20f241098cf31db633bc83f8595877a33c2221c5451d72098221cc9e704c10fee5818ac686bb17cc677435b842628c21acd0b11f210c761238eab04e607943528ad312f20c7218bc247062e06945cd435783ca38da0ffc6531de1076e45e899904c1069e29f853b1bd5067e3f38424823b1dac221408188723ec2005c35d06ae284408e80811646002c1ac819f034e0d5c15f8b2516ea04341308b091bc9047608e808185c602041ac835b06ae0fec0ff81db10b2217430b82c911ba2c8415c8b2483b7076c59e83fb05c6002c04081d7045e187480943fb83b62cf400582e30102075c1fd906f045d076e2b582e320c202042b582e303ae08c41fd400b8016165452481da8b2b0d741ab8a108017027400540738086008429c855114ed002e039800a8ae31a0c34285648aa7157434b452b8f8216e431b8a12894b1f4c32b44778d8e469a23ad0271065035664080d51bc5035e06980d7195911ae72d8802882f19047af43db82c231ea112c7051ebe089450881ab04f10e7e0228570870333c47588ccc859b105c660801d1821097e3d981958e4a1cdc0ca411785ea427208ac34904bd02ee1ad863d0f990216785868880ff31ac18a807f19560f346598085195e14ac22e8381001e004455c4085810a316c03f8cab079a32cc397803308a200a405d87ab0fe102ee07d8aac810b) (ReplayFast.packedGroup 6 0x25c225845100fa044c08d8092812f000c01380970ef21d844b1816716fa2bfc5418a15005e039429141678a8e3ae401341138ef21d840018f7715fa24345c64097800613f427c84fb1e0e046c216842b000e14841c687650f06009c27d84f70926025c0898a9515163de455886450325044e23782bb1685025e03e809385763ddc5a1407d804e3eec54a400389fa13e427d844f00fa10b42158003030901f627e84fb0ef21b9c3b08759070a0e1c28d8766804f024c04b84af00fa044c01384fd09f213ec2278167085a10ac0c2c0070a3a17bc1c341678226025c2578093089e01f401384fd09f61de437387610eb2292c1c24093812e12bc0b383bf030a063c28680930866044c554845b069a0f0c5eb409782ce0efc0c2818f0a1a142c1f3809707560c22257c167077e06140c7850d012610cc03e8113004e2a6c2578b9d08b61c045d340938946024c47b44af822610cc54d845b0787150c0c78167030a142c03e84f9078626d477484ae8787063c0c283bf09f6135c26c84a3078626ca26dc45b08ae2aaa219c433077f01f408983bf07ae2eea219c433030912ae22b8b62886710cc03e83d7022510ce5a0811315de43ac5ed43d5812e0eac286850b061313fc3b84185822601f41eb83d517c1059e03e811307ae2f3a0abc5430bbe0aac25e858a8227055c089807d09fa13e427d84f702ce26fc4e089ab082a209405088ff09b6053c0e1818482cf059c03e89c50612044c0b38a9502ae01f427e84330a1612bc2558b1b114912ae27c868f0142240425588fc8d1f13e441384ab104512be27e84f909ae24044d684150142209a219c3090226059c54a84f909f613dc4e38433089610d47a78b80886713dc0b38113152a01f4481816115862db2184c11302ce2a5403e84f909ee0c2421989c709ba26dc255c4511702128c4f1443389f2136c455430982ce27d20c7c4f71159059e0ab811309fa13e427d84f70a8e059c0c784b9061210cc4e389af13822b7c0a78fb3074206141c78ba48867059c35581c3030a053c2a384f909f626fc1bc91051ec23ba2184c16709721aac27c84fb061210cc0e18185029e26fc882848288670c240b384b90d56151c27c84fb09ee0de44e390c91381063e08983f3031d0f0e48f87231675063e5559105031d059e0b3807c83270ad4547416b88b22a0a0b3c547209a0fcc1bc9105089605ac0c989f915562aa40b381e107860ae454543c389fa13e407e8b8f15360c241e18aa08327058c0c7cf5d17a105ae1f9854709fa13e427d84f711f6240c47f890113ae0e3c18484ae82af044c03e84f909ee2df4036816b07e62f140b1890302ae24020b5c3f31311044e255807d022628e423684330d2613f427c8193031e1a3c27b89ad135e26a426d850b09b223ec4d880a102d6208419083291e2e262a219c4331eee0f9c4f1c9e3172128e67bb89f580fa27165c383d91721165e27d84f705822d5456786450dde165c24d4433886624a67bb8b7089573ddc5be44339eee10cc48687690e3212ac5c8490d92c6051457f8681142912ae7bb84ab142a394c5aa8acf0a7e24a459444ab9eee2ca46238ace88673ddc5c68afd0ed21c645c68b290f162b3a0eecafd028a28ba03ec07d147207747bb8a5683bb28fc03e8a390866299c4e284f90a8200b41bb87550eee077415d8a4c886710cc2558a6c886701f451c8467138a10cc4868a5a938b115c536844f0956299a219c07d1472271422b844f14da10cc53349c5938a1b8c3aa8a92938b01f451c8963028a2bf452189f5176229d2255c07d147210ce2fd82670955046e2fa80fd086501f608d8a5700fa29b41e98a7880fb046c52b802b00fa112c22f8a671e0e1b9c3ac8adb14f11c0629c8f951e0d046e03e844b08c6151c53380fb1e0e1df4380904d13ea007408d490d94c613f44d483bb07ce298203ec07d14da116445344ab94c20ef453c407d80fa0fcc52b407d88b60fcc52b807d14f10d3648689c480fb0ef45308a6309fa13e427b89a9136a26dc25184ab0a1a3d0403e834c9527077c51f4a8389f613dc64e814494ef013c0268a9294e7023c046808694e32ad41de8aa09493008401589f8928f13f427d84f7092a1dfc3c186e30eb2251a4ebd0410d362d3a487c4fd09ee243c21a89d692c713f427d896293c70f141eb8b76810f2c740438b76928f1d9c1c349298422278a486cecf15f9051627e84fb0289114e10981d08097153c27e84fb0406012c0e88453071920662e689468e0b3a243828fad0a8620643ba4885921a228c365464d8bf219342ff8b5d0fe5193626d84a714fe1932172c0bf113e02fc172888491b3304c58b892911b2321c6318a31209e116c6468b4118a5236646c8a5d01a629242a083d71db6382252ecd4907ae3542524ce051bf214fc469498d931a3b0c7d84a17862a39e2506c029194e075206cc1b901b1282e50b825c93e71b642f149e1916a096a2edce570ca6176a266c9e11e650fde81385e687cb39a484783e5099a0d2406080231dd6071c63a86cf1fb20fdc2c3815b1f62041c16286210c2e27be490830293ab03040f18feb15061aa44ea427381823fac34b827293ab01bc038919e8be70bfc258824b0be5268606081e305e640647f58273008e45722b4cff10ad202124bcc6ef003e425a4b7cfa900e91e7e1198c950471))) (q (q (ReplayFast.packedGroup 6 0x3fc6e283cd1b8d03fe1e4863481fb0a9c4d188e909ca109420e8ef8812f09bc39b408792263b7203ec9d9107101b607880c30c01019e48489d1120613444db4063829e3e5c25b84dd065d012e2a1802b8b0e14ca013d14912b1000e013802b0006116c27c84fb1eba22ac45388a9086a2b82013c02b0006116c03e40038006009c02589e716e1012e0b3804b142a2df439980268097059c5948167159e012c5c6802b00c6194c5aa82170c8200745be802709f613dc71c870f0e2e1c543af86ff0f0a1cec4b6849705de2e04225845906c22e1c5b6800b04ae021a031c55b0a8600745be80970b16171c2ef85dd172207ec2c3853f0a6627742c8870f0e2e228c3bb86ff0cee189c22581191e0e134c5c0845f170d012e0b38acf04361bbc0b3802b003a2df427e84f90e1e1c5c3af86f10fde01a457f8005196a2ddc1d18593172100ae013802b0096279c54a404b8056009c02580a7004e0234047803517a6019c23782bb05862e045bb8b1d16860a7c5b6404b80c63ddc013803500ce2e0415d82c11686012c5aa406788ce3efa025cb7d0096009c01a80fd0bea046c3be8735053a0b2407f8f4315fd018e0258127004d012e00189288057009c015804b006a119c031806700da009c23385fb1e9a00d403388e51f7e1454093869b209101b601384670bf63d34001808f0bf211ec4728ba107762e5a033c1c31f7d018e0138467006a019c03181751f7d019e0138105118e00d400180891b320064487805708ae23945d04063804e119c2fd8f4d00c600d4033808b02de02c2033c02708ce17ec7a68035036240d474f4063820a00d47df816f02ea028c3df81390361012e015806d084e2ad41de83d30226019a015c003004e00ac54d804b15b200ac52480631551012e0158aa9089e000c54d806d004e13ec27b80bf01ca2924543804b0926190404b8ab1208e29f204bc5430ab61612049ca77204500f60238938805700f4016802700c62efc03e844b08ae00aa03ec4fb09ee1e040ef406389f613dc2278062807b2b7427d84f715c2113c01e89fd0042018e24a804b89f213ec3bf87830eee1d64470842a807b000c01380e512722b52015cbd102fa1c22001c4fb000600ac025803d00c6288c5eb8a1b04362b82031c02b007a012c03e8bc9143e018c29c8021126a01b41608b5880fb024c01e804b005601f429c8ab1012e28ba03ec093028a05ac01e804b149200ac0ee86e30eaa0ddc22d807c828b00f40258a49005607743718755028a14e426d8376828b00f4015814482d700f40258a490056077437187550896117c1bb8539028b2ac4517816b17bd024e01e85fb004e00d42338f4d1f7e0b040b781451d3e1ea40494145a06a009a049c105006a024c00c87dd0f9100f60158003004e13f427d802f00c605145eb8bc9156204140b88387007a3b1400c41718056009c0a2806315d62ac40018bd700961b8c3aa81df11ca115c5ef414580962bf437187a70a9e018c001817115522b840a2818482e3012c57e86e30f4e1d943c1854f00c605c40bb818f151e191479d821f150d063e01384fb09ee2b24472864515ce115c2494177858229f20b8c04b15fa1da438c85390481051632282191e75018e025802b08b60d34575804b08b615044a3404b8056059c001802717022e3457e87690e32012c4728a95159e185454f404b82ce00ac5c68b87009628540b585971529012e0b38b7d00562e3457e87630eda009c5398003170203944cc804b152a29dc200404b82ce000c5c0802b171a2bf43b28783004e1d8c3b68a7300c62bfc567853b0052012a031cb7d004e039427d84f701262a5422c8494805700ac0b38b91028a28cc3408b1500c6258a0a2c16700562e440a280638ed21c64031409788b62a0a031c26915dd00ae0b38003004e018c0158b81177e0f4c4af8bd08057018c0b385fb00562df41de8bad012e117c1e98bc4812f009c02381d9054e023c01783831f5a19247cc9049200500ae0318047004e00ac59b8047012e2bc41974097808e28d4013802f0a860e0c82490ff054e18c459d4067804e2a840058aaa8057018c34080470006112c22f80670a7a0f4c0898b0f005617bc4b1406788be112c013802f02ce13e427b8aff170e258c3b287630f1a1db4539899902ba18b426a83c10cf22ddc5b683eb116a05dc0b881091e963a743e6406382ce019c031844b012e2a0c50a40978a7a0f4c2258003012e29241bb87550dc60514511845f1451044e04b8aa908be2aaa04bc46d08ce2f42033c16700062df45df8a1f0a7a0ef42fd8145175a1b8c3aa89f707a601b41338bc480c7000c03183bd07a614f404b814500ce1da437186f30eaa044c58589f715822aa40c2c2c116bd044e001809700420514371875506ee1da4379806713ee01f45558b0f05822b042554097804e288c514800b1439019e2a18021028a01143b486f3012e034405f806703f643a204bc1450dc61d540018027012e2ebc5e889f721522aa204bc1450dc61d5401389f700fa2ecc555808f012501f6013800b11ca29c2031c54302ce000c01384fb09ee2e0450a8045028a1da43b287630de61e0c3b68a7300fa018c0498a95216e07ec20b849a812704144028faa80c7150c06880bf21d207ec0318ace80fb059c50a816715fe05143b48719159e14fc43140038006) (ReplayFast.packedGroup 6 0x5f450580af014e167c12581cb0cea1d1c11788dd1192323c0a78d0c8177177c2bf8583204e15e405f85f70a6602ec0b9818102f205f4505859f0496072c33a810f11b902ee2c190270bbe01d415780bf0af215fc2fb85331d72022e05d85a3202e13bc3cc8675011608ba05dc0bf14fe023412b859f0496299460b81cb045e043c0fc40758bbe15fc75c8583204e02fc4af808f045e145c066879907d601d4251884d098a17dc50582771662348c05d844880eb08bc04784a9039602fc854857f1d7215e403a816704b501d63cc80bf0a2e060412b82770fee13bc6b684ea80130484130825d0232160c813857f0af207ec05f8fff1fc20ccc27984ef093a05740b583f708360f740048089025a04943ee880918fe01d2004c44b0b0e14cc443859109662b4451e8f2d222a1c3c00480fb0ebe0e8c22f82b91be505ae2bc857f023213cc2ef8b6f0c26221a0aecfff024204647f0846909e5048608c90c10232048422582610f32097475881fb09660ae4161845f15a23cb488a80fb188a21fc1eb8c8282433ffc2c186d90e0e0fda08cc1191e6215fc7bc85790c2614cc739818f04b904662bf857903f60484114816b05820afc17d82b50fbe226c44b8a6b032e10bc71c844b0e2e1bfc08c815d071204320cbc583204e02fc72b8e230db21e647bf851514fe2cc40cc819b12ea12d2090c0bf024202243ee816b0127024c59b41938a62180a09ec5831c45048609e81210f32033412241218b06267c09e812114223d94807841b22fa0f2a090c16b045615fc2bc82570fbe2c6409086130a66063e1258a10827b05ac2bf85830af202fc3ee818f011a266412b80fd20c62bc40b482c51b2611c477f813c831f05ac3ee80bf031b096c1a38b3682d7160c0b5825c82cb160c34e85dd0b6e05920c2c3d3079235ba0bbc5c70cee1b3402585910b5105d604784ef075a0fc446440d7815e00ea06ac0d701a905c61c4880882df013445a416587ee179c6368ef8820308f472640cd81163afc04485830afe360411581fb017e033408081651aa104062c1857f1b0208ac04481fb1d7e022c066816f181604046a4416f8afe160c6c080bf02cb106c0e4881f03c645f2080c53d004204044fb875d0de616941e98d6482030f4c66240cd819a007c080853f03a21c5c37f86f102ca20ec2d2816f20120f4c685416f9c7a33f422c800082cb007c29f81d10e2e1bc40b28ce1073a37e20b2c01f0a7e074438b875b13ee0f4c6744101803e04046848e410dda0e72080ca312012115c68d40cd819a30148048c42819b14fc06690091801033661f8bfd08b22774796871718521bfc15c81651869022e2c1857f1b02106c0e480bf0116078c40f408b8b0615fc6c0808b0836072405f85171d7e177c8138089045615e40fd81f90ee603348be81011aa233ac8048e04820304046a48c2b1bf2041629f909a82030ef44ce8a3108b6338a066c0bf0a2e3afc2c1857f1b0208ac2bc8f051e223ac442c8531094609dc261917e8117160c2bf8d81045607ec045841b1d7e07248be88d88117160c2bf8d81017e078c20d81c9103d02260668a510112160c2bf8d81045607ec04588d91d7e1e64711408b8b0615fc6c080cd0202022c8be4101831a388a045c08904c203342c1857f1b02022c72b40cd811215fc12e812d024a098473983331c5628448498ee51379022e15b8ec8811302fc0b78a7f02de02fc7d5816f0b0615fc6c0822b0af20224046827701160d3c5e980cd0f9e02342bf808f17e602247bd816f013a160c6c085790c2619cc77f81c9142245c2045c57f011e022c06685831b0215e408085310c0e45bc472819b020a1a742ee85111d0104163e78583017e31642898e80820308dc53d40cd82de160c2bf8d81045603340ce8101020a023413b8bc71d91041605f8faa820305bc05f8a7e819b05bc01a85830afe36041158579019a068c0d28101011624cc7a18019219243fc1cd815a819b00d439c80cd011202342fc813b04ed033639c8e9f020600640d88ec9020a140c066856282df00d42c1857f1b0205ec0ba816f0e7205c440280a71e96096c082904b10ea092c16c417182fa418c588416b8af2150c54280ed028e409c2ef81678b0e221a0a7c2d105ae08ba0a2c16319ad04e62a184bd0b11049e2b281f4823702cc06c411386f600441974051846208e40288f0e8007000c1a841118006065a087c907045d042e08591771a69042e016802919a503f608781130d061a1427384df01fa0a9c1a588e91e3e098445e80af02fa05cc08d81270216149c296852f0da209f432586dd21ae463c15a86390221042e0938113069609840b9817d015e096c45e8f1f0272463c46481450496042c7b341459e3e049c47480fd054e268c13e413980f21822093c2a7023608cc08988e9069622f413080af02e605e4093410b8216430a093c43112c2006208dc113069609840bc8173015e096c45e86830d0a03f415388e90ae2145c08d826f16ce025a08dc1f5223e0b5417c813082270a9c1a58e6f229a03f44748f1f09ca184430b86210c460b04892811304f21242089c34b0582449412d82a71cde453407e88e91e3e21dc31086170c22044a07ec34b1e3e043c07e825b07662524737866715be1dac31082c1056a44944fd8b5702272d9c4f740ff81fe378c6068de881ff)) (q (ReplayFast.packedGroup 6 0x2fc0318849012e14043584097812e0b8c76a917c812f00ac171917a80c700ac8c582e31daa263a015c00905c600ac1a381230252008c09287dd017e03f406b843f20620b142a18627054622f412d8fe118923d0c00c8fdb2126145c425806307c500ae09781290012008c17181250fba157407e802b027204b40f6812b0492035c04b412b8da63b740958a06825b18cc004812d0aa504e6015857d05c6002401187dd0f820a94295412f8afa002401182e30fba03f40cd802b12e246a4096c6330afa1b4c2ae8edd202e281c23e812b80ae1972015c57d0da60b8c00480230fba15740f98a13103a092c01541298012008c17185f10fb904961a3844282470b8c19e87c482431a0c34281ca823707a410540a3837e048c051818b0252062208cc0090bc904166588904819f372c3bd8dc2815f3cac09840178022005c2dd841a802f02fc3978ef0802302fc778861d082a071c05f869d0a2a07fc3528139019e037c00880ab002a005c34b8356802f011c05f8ef103fe1a9434e81390aae10540e38515015e033c06f898d015a027425c8a6f0b8a166c46e825b027e0c8450888af112a0cb44234011817e011c34e8ef10aae150c06780ad0d5204140088017100604246be861709e1033e2ab8047017e033a082c0bf1f62033e4b48d970b8902be34e8399072a1f8c00a845f0ea22542054c59907521b5420d40a794fe013c0b7405780ae002430282ff00af470402b86d3235e462c2be85dd014e2cfc10281ad015216642ce83eb110e18cc75591a481530ff44a68936814f47048c5841b0bba15f430b91af0c3a1b4c4618157202e041405380af1efe02a40d680cf04e9041620d85dd017e29fc278878f0a261f740ce8eab1f35033e0f688ce819b18cc8d2405b97721164669405780ae0fb402d80090f1e194c066405b8da6015c1f685e280af016c05f8a7f00ae2324369805300ba3dfc3ee86d3017e194c44540cd8afa0024045c7dd0d66384a044ce811dfe2ce47a8407586e623aa02ac95d023620a2004c00900ea3fe2004c08900aa15fc2c185791d02002435487c10b6e2e8a004c58300aa3a040448075001215fc2bc808b20de3a94117800d04ba03342ef85870a66092c2cf8d2103f1033612e8e810df6281c1b7894908d204ba045c075001215fc2bc82cf137a177c2c383e88113015409e407580aa160c711857f1d72059402a80090af202fc03a8675166e254c07f804f009a014c2ef841b0b0e022c1fe40758afe3ae403a80fd0b06015474081650af202fc05380af1e962f2c29980890bce106c1c483470256456406682c504520e440a58fdf0031033609582b520e60334238408b910e0fac4f040898b060154740857f1d72002434d85df1d2240ac07f81751df101d64cf858300aa22542bc857f1d7202fc1c48847019e112c0b2809d001207ec3608f2901121d3c03a838103f6203c6c081e322fa2262044c0bf037a0d9c17182af021901d642386f901121fb403a8980811313241e688291386257203ad055111901562bf80891d721b6402a8ee900ea13842258165001215e40fd810504b6022c015410581120154004807509c2135c04e86d91dd20cec8b8408b84ae093c791810d14a5015605f80890db215fc75c81650bce1e6403a850d001215e40fd8e5700aa29fc4ba89531096064c299808b0ac6068c0d5891111ba0414087c2bf04b504162c88eb9017e2cc45d4810b0b8e3ac463c84f10cee2214453408b817e14cc598800b0bfe405c25381cb22d62ed4222824b1a2901560b9818102fa282c0d080af014e1b244648787221a0154407864c811300243cc8e5f218201d636c80090afe07ec05f82451efe104c03a8a8520de3a94772800d12ea02240458d3f184604146e7408b87b231845f4810518ed02266408de919ba058c42340759d7229fc59b897500ea372c6a18f031bd101d63bd807507a634fc6eb8a31214e2ee203acd35183e04146e0400981120484004808b01120464114857f0b0615e4711825d02e208a403a863b01770bec50840758452160c813857f0af23a04711807514220b4c407883080eb1b6c3cd834300ea106c27781b72191022e7f080898112002408c808b16a202bc2c19027017600542aa8a10817702bc053801916a205cc07e857f0b0602ec15a8ee68177160c81382d31421022e2bf8eb9001208a408c8583204e15e40fd80bf14fe022c45e80b100360bec15a80bb039a1c5c38986f10f5e043c29f817710f22844169880f2036158c29986130bb5043e12d800904522d5c17d822d021e310c3f78d90821f002411481190b06409c2bf81fb142228c44078eb508961dd40d289eb09e102ee0448009045208b40fd80bb1ac635146648c151a56116c07c8043154902ee00482fb04b608a42c190270af22d5c6ac89170bbe012c4078a1081170024114825710ce10e2044c009023202fc0448c17057a22f2044c8f3001101d61ae81cb202e13ba004c1190b06409c2bf807521ba21e42c1807507ee1b6481390dd0df6002404481190afe15e404580bb09e606040b440bb8c2614cc4438a0b09de0e945cf8e8081170fdc36c90270f364374503870d0c2614cc0c7916a80eb160c81385df0b0e0abc03a4089817e022404987dc80eb046400480bb00ea177c2bf8eb90b06409c2bc80bf0a66022c066c17302f2) (ReplayFast.packedGroup 6 0x2e612b89fa8017038c03780dd008e023c0fd802f00322d9407b810913ce002a040c297052a098c23f400b8016274c4ee87170dfe1a2c83c403d966e008c017806f01ca02e445c90f5007a02041bd403d807a0394023802f036102e60728047007a008c01780b90363285c5078e75076a397205cc0e51f12011c05f802f06f6285c05c850f1f021464466845d0d3a0f7c5088a0f1fd6089c70d403d966e279c01181b3036e00f4881802313ce06cc0db803d01ca07ec1da82ad044e36442a887ac807b03940fd803d037a13046fe844b078e06c20dec0e5044e00fc5088a4f0222095c71941b78366039473681b30046279c0db82271c1d06de011806f01ba15ac0fd8231007e376c2e88a1104c6190c7248d9507f639820d9c0e501ba279c01181b3036e0ab41e487e5044e00fc5088a4f0222095c70e41b780de382c721803d044e00fc40c8a110c86385a0d9c0e301ca008c03780dd13ce0edc15683bd1f62089c084824d020e36347258d011bda1544014820c8363116c00541ad8142204a0bac1750fb906760ce825c834321f442d419f806a2fba0ceceb1028d065e2d08b6e832b09f411c822f0aba07e20c9c2471421063e004807a805b093c18c4025831e00b40128c96831f31a46ad417d8da624bc445415da02a18020a2c55d00721c74508411181820c8418e8b67021903ee0ae909c81f3182c1d082aa81eb00fc0e4408380121ab2035c6bd09ea1962034c03f0ead019634e8ea6808300fc212819f08361b6c7f28b51033a29fc17d82f10bc60ad412d80391bde2d5c55f403f838a00fc02082fb00870ffc05f848f01862102020c03f07fe07140fd848f01861464187403f8082010c35c803f05fa0cec79189cf05f60bc41a9893b12e6257412f8d6a808700fc78e833b1e462742020c03f017e24c44e6403f85fa141c78e81c5017e0cec17d82f106a60984056803f116222bc459884710be2204438890b032a1e4201fc3ff0d8e0c3a01cc543029d00160218de1007a00e466b8d3b0a76001401f844b08c6377407d82b508c2419201fc03d0a8e0dfc0218de1184200e466b87b9000a34ec29d803d0a8e0ae47418db918f601a40b08aca800b34ec04f80431bc200f42a3803919ae2ccc6d180f900ca35fc0a2817d18421ee404186ef227211444bc870f0e2e37746e6872101ea1bc474185fb0ace286474d90b700d631ec2998263058e0014020803f036605842c8824305360a7432f811082fb368c0be8145813e112c01180839a76010c6f0803919ae1ee404140658086378410180650072335c0218de10052080c0e987170de205f43f78c20813f027c0fd80431bc200f42a3803919ae34ec014853b031e30840a28db903a61c5c37890b715963a0c1ed418f813e05f6803803c828b010c15f8238813f010c01c8cd7007a118c6ee80fb089607ec6f0906d1a7501960218de10a7600e466b803d08c637742348ddf0896151c2328eb90289010e01c8cd7007a41bc610801d008634ec44e8e390e2e1bfc4b691051bb9010e01e803919ae194c8378d3b18420b3402188d51b9a011415a8da31bc603e429f81d5141a019438787170dc21bfc04f907918f611645848dde808700e466b803d20de308469d81fb045235fc0218068807b00f401c89231b8a34ec4e48a30807b00e466b8c211246371469d8f6b1b460ad47518dac80733ddc01e8dc51a7600e451881fb00461ee201ec03d1b8a115c2278ddf0326377201ec44b15ed00e601c8ddd007a113c22681971b8900f669d82c11b5a00e46ee82bb1b46063c6e2817d1b9a3a8c01e8c20831f063c0cbcd171bbd063e01c8ddd1a76420c6e2818f03be1d543bb86530a860ad46d1869f031637320c7cd3b210637146d6818f1d4630820c7c047210612e40c740398a86119c6f181971bbe0f4c01c8dc4832f3ddc6e2819396822a720c7c0931519062e2ad814e831315c4465418191d6217a0bec69f1e36077a0bcce9901ba041a0bbc00902eb04f47cd41738a8615740a741719e020dac34e885682df36dc6da83bd1b7d05160a28c7a82d714b4294814e82d312f40a7412582d217740b5854506fa003c7bc8125027a46f422141698a8a0de430e816902d715141be800f1ef205ac0a78d810a5a155c0b789930f8505be221854502d6053c2ef84bd001202fc2ac8d8106fa003c7bc82b104ba31bc80d9029106a0c0a0b5c54506fa003c7bc826104ba05ac18985dd05fe2e2a0b5c6a518de04bc3ed899282d3151482687fe80d300a4214806882cf421438e895882cb049c132415d9d8e055e0998a80829f162c004858482971e744484037806e25920a0c7cf045d04fe0178260827b00243858543001204bc3f0413980121c2a088c14102221d04186412f825e194c3fa412f8fea15dc004812f0c66230c7bd8867155e07da097c7f50aee00242dc88c304e904b61948dfe806700cc38f4007a0ca1c5c00390e6825708e442f400b825a002c1f98ce0801733ac0958bf90016333c1ad8cba82570f5c629812b19ca257c096c12d18a633a41ec8cea825b33a44f38ce107a633aa095c12d18a604ac6708ceb079a2c24674412d87a233aa095c3c919d504a62ca90588017112c5008ce107ae0ef41e983c918a6338c6748ce500161a2a092c00902ad048e19290d2812f2fd4140406380c600ac5b082e30056)))) (q (q (q (ReplayFast.packedGroup 6 0x2be47a8ab28123134c0d8407181ca3fe45448047004608c41b280e101d20244465907b00de01c407280f7015e388c20a819d09e23c640a989950fa604d474240f79c46039420a8eb1137903a60728ffe81c3185c83d861d0046011c03780e501c205745448261066608c412e9093028e1c0c279409181ca09845448047057e1eec072907b0586185401186130c4a112c037807103f603a422f8149082a3afc048853304ba3ac4128801901ee12cc8328ad08123011c15f87bb0046189429681e7123e02420a4c0e908be011c15f87bb0c26187431281490a5a159c48f8e808293011c3dd802300de14cc0a485bf03f1052602387bb004640645a284ef10aa106a074d07b01ca03a420a819c81d30b0c83d80e5028e106c011806f00e203a41d3843b003103a6072894904b90246296802301ca03a4023826106660afc12e87bb03d6024209bc6d7050d04ce01b82608217297463140c5849e22ca051d0b10abd01ae31488a880bf45c44558895116605840b1806a80830864155403181662a9c06c82370e91006e33d81e0800f0ad43298543029e155c6c0816b057e00c4020805f000e002436c89870606066c28a81b30e0a098426b809d044a45c2003c2bf0ca605ac2a1814f0aae017c12d88bd1b0200c400d80410146264c12a82b50b9609847bc8a11144a07ec329801b05820ad42a1814f0aae156c7298d8102d600c408581dd036621e4278844b000d028e1308f7904b23be450881ff0812366c032c1b30219017e020801b0ca6150c0a785570ab6156420d830f000a204450840418ca6150c0a78557057e0bec2c6879b12620104130401b856a194c2a18d81057e006c80d879904c2017c020806480bf0ad415f88bd0ca6150c6c0901b02d6006c12d82550b96053c3cc821f119600241308f79058200c44c38303026604ec551401b8036194c2a18d81056a053c2ab855b057e096c5ab8f2f07e9006e51282fb03f6194c2a18d8120360b0415a814f0ab614bc729816b057e00c46588261117a096c12a85cb1ef22cc40588b5700360c8c0d281ab21e2455c225844910ee001e5748a311b96334c0038c1e8063194c2a182bf0582360402f800916a20c0c4c3813702663754018405f8ca603f46508543029e155c2ad85591ca636040b582c1057e3f847bc805f0386202c27181491482455c1f1405f81fa031414e8a41224a061c02f80a308490a7643c8926853726e446088b085031fe4788427d9896313a045c5430ab6053c2c485dd0115065e0cb825c84f33ac40a0c421028105d605f8a7f02e909de3198f44810f17743668009010e04bc3f3870b1e8a1f7213ac1bb1d4109a635d84c71eb1097e8198a10849f225416f888c849b103405f8b2e831715140c5424586721f1a107c23b145907760278f0515090706025864f007106361238fcb1eca106c2f4405b9772016c6e341419d1a0402067c4ad0281001e29f80070fe1029e4228c991079013e0679090809b06340e080470cea2cdc3ca8ef10d0200bc023867512a62cdc107804f009a029c0e187951d9a096c0b58a208383011c83781c103ba011c51a825d0d02406c1308c6f0f860aac0b541dd808e1a0483781c12036097451a859b0f85070612e841f225906362a18681048a011c0c6824503ba0704023906f011a095c4cc824d02d6024c0a78bbd0ab619d40c3c187020109360118047048a02344cc81dd0382095c837857b049a040409485a11d2611e2126c0470ce909160ee906f0e1608ac5b7825d225a02642d0901b0f8507060238e18819f070406742438da631f2120c5bd0b82186211ec33f1e4d046e08d8942846f1c941a2826a83db003400981ed1f69027e06e80e31f62042404f4235815a002a0ecc00914320762032c26100ca1e6a10fd0cf0836098412d86530d9a150c0b581691b0219a480d8a20843319ac33784cc841f3fac4b7420d89ae32c41d64181846a0602105cdb316fe369a102c0bf115d01fe03f8cb68407134c77e41ff98ba317c71783b51c4d0556175856d12ce0da434a864682371e24346403586660a8441582cb023600d40aa89df20a107f626987b706523ff20fbc97b0442085460a41f5825e28420f9c645127d05ee12d817b04b9078e338910e83bb011c212406d87fe01b20ecc00903f9075635f8d6a80e7083c03941cf8c5e12920e6c0091345072e01f9110821f043c011402d8ce200b2089c4630225029e27680a6837f007c22941bd807e35020dbc0bf101906ce2a1877483533d940d4901a836330cc4b54171898e31420aec60d0c362442083c425000903161ff830f202a386205bc3e707aa106a04fc023016e027c0528b64816f038c03780dd020e3ec204fc0a500160b8c46280b70046002c1718047005e08c401380c51d3a0b74354869b05ee039404f80e51f020572062c0e50046002c171803d008e08c405b802f00de07ec0fc85270a920df430a8985039e1c44372917d0c8215d40d8409f9422027a05bc02300160b8c07180dd13aa05c405b84b122f902de17188c4807b00bc04781d9008e037403780e501c6043c118801916ca00f44a48eb1017202dc09a8baa807b009c01e90b11d5500f601e852d0a6244ac6ab80c4807b00641d78fe7202a44042b0400b804600f404781d90016043e0718178801700f40ec808f0046002c1139059021e) (ReplayFast.packedGroup 6 0x442b586d514223ccc54b81cf1f22092c868404b80f200442b589e70c82010407a841500e2034403e8c1d1b4e012c0398ebf1af5012e03880f5008201e4008856b00fa36a46d98537183a19040688da700421d0c1cf401180f2012c008808b062a37aa045c01100f2012c0928fe900e2010403c808b017e03d47a483cf01f5004603c804b008203d405f808f002228444c981451f21023e18a8e1b00fb27c47a4404b8daa010407a8415017e220c0478c93075e012c76e8a9914223d246d840798156029403c804b008203d403e8a11131e36ca03ec041009603d420a8a11075e14a41be83ad131e369c1e98daf016e135c2518e1080f3279c02080f5131e01c407a804100f202fc2c6807d1c1e30b47068221013101f603880f5008201e405f858d07fe01f45718e1b0442217a03ec315077a17340578c2a80f3263c7f4405b877a36aa025c41511062912020c0710082001c11980710082279c00380ab014a07ec06f81c701ea105405f80d11d7e0b0415f82ff05e6096c4d3804b142201f4225805b0312142c89585870346025431f8483094e1fca025c2ff014a079403c8f190c261894488404180e208e405d855d0072004405d855d01920d2405681c70e7e012c02084f08193096c4618038817701c4117404b8a16004403880df038e10542ae804b0b0e00e42a185bf017607e2025c55d00e2029410684d70a16004405681c702b6078c02540bb8dd2263204cc5cd1279022680d8a10804f084c00240258f72001c44e401f8112009c012801f0ab6150c2c4812f029d025e0cf8102804f007c0708025004e3d9412585c30112007c2ad81c0804f02241718ebf0112007c012822f0bb229a2012c089003e0094002802705c6026405d8009009a02640028025003e022401382e3017608bc84282c71ab6084404b8c3d037e1c5439d82ed0c82156c01c40bb8552286431b4099804e0b8c19d836b033606641b6869b05fa127c0e4826d0112007c2ad8025000a150c09b825b090a11e443c8100804f009c6fe80bb0009009e002808905522864100885e803f17940028ab3003e009c72780c9000a2dbc04c81fb192e098c6ad878b0e261cb414a80d3187a089c09440c9804e0224727801f192e0e5c12580c90132098c0028dfd157a356c118829303ce0d7c8688d1c803f02240128ad901ee095c70f8d5b004e091c7278005156602640fd8e510a6e098c61e801f037e1cac38886e50ae607ec28f88a3064a223a07bc089072e009a04cc089000a0aa449e82211879009e0138261013202240128ad90f3d009e01383b916dd009e6ad8e51013207ec72782571b3e009c044800513ca1c3c64a82091b19009e12b8099011208c415c8026819f082439440998112001450c8265156624f2044c005019e022472785e5156624f410a8d5a8113033c04c8025000a022413f80f6811302640028a110df6281c0678099000a401428c8023187a217c10382fd0112363207bcb7b1001033e08c8099000a284406781fb013238ec012800501ee37f4116822706022acc72783931b1a14d43d386e30a323b8c239828681ef0264171833b18ca0dac34d819b090e072401281370009033e0fd8e511ab6033c61e40e1800e37f2067c53f003e074438b86f10b4a38ea04cc0cf03f602646ad82631c76009407b80e117da025c1158af51b1903860fd8d5b000a30f400f80e081ef07ec71d80051ca214fc07b8c3d037e1c3c388871b0dca27b45018d8d0452393a07bce3b000a394c51d8e4f15662c7c6c640cf9ab6008c61e801f000a033c6fe82111c760386728853f212e06fa067c023187a394471d80051ab614fc0df87110dca280c0038e4e813340cc18d402581ee033c0718025000a356c07081fb008e393c0e987130e5a034412e8e5116de065c04c886b1c61033e07081fb1ab603440028c3d019e3944003853f1c9e08cc0df8b070e2638ec396895b1c61033e07780a501c23edc11c822f0aba04d40678f430072412c0b341359ab6001461e8e510a7e03444698e3a81ef03dc0708d5b01d2035c0028f21142103de0028f0901ae2842074c0ad00de027a072cca91e122372070c0051ab6008c61e8213017e24f455980e11bfa00146ad8023187a084c05f893d17aa035c2c68e510b4e03941e7909c81cb185c44440e1817e00146ad8023187a084c49e80071565035e01f8914815f088449e40978a7e3942029c047000e08ba00dc4051ff5002e15a82bf000e096c005801b00a60bec17f8233142209bc18b8b670896388c041809701ae04340f0845b1c4a389c2e688ae812f22f4130825b04de07942258e2300f230640e1831080f302ac65881c701d63a7c084856280a7001c005885f168e116c04b401b80160afc12d8261000e112c78c848b0ca2185c17f861b0c1a462c17e80790a6628440c988150b822a2432a80df038e0544086801a80170afc13088bd056a112c09f80af0d9603a41718e9f221a014c77b800a815f0afc09f88bd0896038405780e501d210f482486a90e4d03a66b38f18815f03842258d67057e096c13080071b260aa421e84110e66020c057829a81c30384072c1bd142103862258441057e254409a8015027e098445e80e120923af43548a091fd6254a070c2bf0896254400a8d6704c2001c15482270e66179405788bb1b36254c7d0900109e1)) (q (ReplayFast.packedGroup 6 0xb8c11a8d711a4e37646968d73019e38c2025c0ad09da002c04f8916804b0dd400580050046009401f822701120c6a012c00b000a0dd4012831b128a097a012c0470f76002c75f88171f9e2724130837500ee03b4518844b1585004600580250016304418387130e5a005c4ab80a504fa12a405f80d1000a016461b825705862ffc02f8081189a150c3ff845b114e192402580f900210166005800518220c1c389872d0e2a1d144ab8c4f01a20c8412d8059185e017e0038c4d010101661b082970522169c1318305065500ee00580d11ade3b6c7324017801603ba00ac00b0009004632784548017004430b86230016388a008c0110076017c008803b04c202fc005841b00b201c406f8985002e328c11c86df002a170c2c389110c4a40e202fc0530aba032202cc079108d00ee03c805911b601644a0801700760ca43d182048077016401d8a55125501762e18fa68077016401d80d710b900ee02c886900b201e401d8329107900ee1af8059002e24fc03c83ff017e20f429284cb05c63d6c7c5887300761f2c42d403b802e01e402c835f00cd0046190807900160cec315805d002e0ffc10280590666004401d807d00bd019e005862b07fe3f4441e405d80b221a415f801100b9017e42d889300be23bc29284cb02963e2c4d08b8280bf210c29284cb0f3a3e2c4d0828510d90046008803b8676265c102803b00f2002c19d862b0642005c1ff807c80770cec1998976802301e4005833b0c560ccc1908205002e01c41ff806700ea149426582e31f160a140b68011045e017c436401187fe005c190806700ea132c7c5807900160cec315816d040a0a1429282e3066601640088071123a0684319803a80eb019c03c800b067618ac1998321002e081402c83ff00ea235c03ec65b02e101d61908205002e01e403883ff05fe328c117856b00be057c47140678642081402c801700f201c41ff806711be0bfc651822f0ad6017c0af88e680cf0c84102801700e20ffc03382e300ea328c117856b02be017c43d407580b221a2033c01707fe13243a94059817e019c1a98075113e022c03a8017017e019c1a989a500f2002c315807107fe016428487530f221cf403e408b80ea019c1a98079001602fc4768ab71f4d01f61a981fb017e0b8c17288650c6607b442888d102ae0b8445f82990615016603a801700f202fc02c407580ea01e4005806706a618ac00b807107fe106c2e18fa700fa15ac4be810d0b921a842eb8f8b132d01f6033800b0836170c7d38075002e02fc1a989a500f218ac1ff808b11f214243cb87b50baa169c03e408b93061f6203ac06706a6005c03c828b00ea173400583ff0836265c47885c3064e3e9c4bb4075851601d403ec06706a6265a03ac28b00f2002c03383530c56005c1ff88f90b4e174c34885ab1de63e9c0864067802e01e400583ff040a1b14033807501ae18ac03e828b1fee0554005891a80fb1b1400583ff0c5623e403e407580ce081400b807907fe0b8c48a807511f20ffc03c8017040a019c171891500ea002c31586c500fb14243cb87b510de0754450407585160bac6bc88531f15019e102801700f20ffc03a828b00ce21ec096883e80eb01f4033c07514aa081400b80791166002c315806680fb2954437407594aa07ec05f887280cf16bc2eb405992aa214200bc0d70016264400589d1002e016442f403b83da055c08b82e103de0a8c7d8803b04a6434202cc07d00f2002c31583ff051601644278329012101662d3807c802f005c02c405f83ca022a02cc0790016213a00bc01700ce017400ac00b00f218ac03882bf000e0b0415a826104b608cc3cf80b901ce00547d880590e7201d4098823f034e056402f4075801606da00ac071057e098412d82b50172001c3cf823305e6002c00a8cc7036d019e00580bf0dbe01f403c801100e20304351858f00ba0afc00382c104c2096c11981e101ce09c40f280eb0212161c488862509e6019c4538e3503e10176038822f02e608e200bc07105fe328c1178075002e068c0cd81ab02ba1eaa00bc0711946005c17f822f0af6160403c800b0116005402e808f0f5206dc04a83331876056477a4095802e1ecc80b82aa811f0984199807105fe08bc045805d03ca328c12e8017001602fc8498f2e811701d40388ca305fe08bc2bd85f303f101d603882ff045e328c2c08011001602fc31981e902ae0b8435b82a31f6228ac01d8251015201d203ec0bf0016273203cc071086d01d6211809a8077233c04b803a80e722cc42388950a4a22b2025c2411f21004600889e71ff101060fb905e802301c409282390e86217a005c04b008201c420a800b01ea0044508807302d60a0c82289bc808301cc0258041001603d40388239131e32445f5810b0436217a039c04100e2049411c81250096010400881c701ea01c405f898f10be01d478c87d7115e17ac45985a71c35012e00584150daa03d40088a1118362d344de4041857e002c13040118016071c03889688017279c00882c1001601cc0208011009603d430e83030c260afc312825b142224847f54073809603d450886130c4a3cd2005c04b114e002c008404b8022001c05f88af0022012c056826503ae0b8c02080f5082a225445288470faa11dc2d6874911661c946738d7707ca21c2025c04110bd004602580f500f2) (ReplayFast.packedGroup 6 0x10641af801f017e00541b187490e4a009c7f0825d0ff6238c47d823b21c1009e004800313e616cc4248c8b13360464497806500be1af41ff80bf013a3c1401383470ff627fc47140278db202fc00a816f1f763ba401b400380ca017c35e811907fe10641af801f017e0054013809d00061024871801500a9000e02f806500ce04641ff841906be007c00a8003064a01a2001c05f0d7a04641ff841906be007c00481fb0b8e00541b18dbf007634cc3a485370a0a1c4437285730a9a152c0018069a1c625fa033c347108d019602f811907fe10641af801f017e005419489430a4a1d3c03282031051019600a805f12861d2439e811907fe00244248c8b08320d7c00f80bf13e6266c2d58065013a098412e833304763f140d64065802a050c4a187490e4a1d3c0da83290d7a134c0fe82030fda064440388271026083c135405f933e225202ec3ff0bc9016e70c810680b3002c2124053836a050c08d8329078a291a00bc03d002d012e0628846807b004400a805313ce00f41718235009500f6029802313ce13b406e80e3015a004400a80e91a6a3ec4084803d076a34e2029c00b0022014c3008f810d36047c0e38ff9184a008c0788fb700de02f402c905122f90166005907b1ff22f8a029cfcf00a320b4008404b9a860f2469a404785d2217a01dc0151b7900ce05f807b0012011c01d80bf00f600245f68033009500ee05f807b001200ec5b4404b802a007c6094049861e106c0024047848600ee05f818f00761792012c0250012322c028403b8076049405f80328077072401d856f0012212451b801e807704e420986d90bc616cc00a8da71b660f5c6398f0500b500d62b582e30c8a28dc49f402f8f82179a00dc0a1003500960048f6c803f22540128e81017e1fa400f917d131e00bc438800905c624bc45285b11696075c11c806101b500be0049018804b263c0048025125e22b4360917d05c62af443880bf112a1fa405981b9003e04ec31e8015005e09a413a8e23097640ac31189ca805f02fc3f4809d0142009e7f08846804b45f41719186803f007c416801f131e0ffc08c8e18803f0ffc4c7801f023222ba00fc01f1162009420787e8804b22cc4c7917d05c6009c012888c804f02fc457917d131e268443885af0d860b8c00a832515121f54423836705be1d2414c80031d9201aa012c035129d007e4c783ff003e40043f4401f803e103c457401f87fe0462002c005002b005400f81fb004a284401f81cb0e85009600a800b003e07ec0118bd5094202ac05280110caa0c3c80d8f6507f240cc5d587bd04963bd47a1863d087a121200fc01f04c2005400f8069142200440058025004e28ec32a882c804f00440058fa100d202fc80d8129005e210432a811100de027c6a94025802a007c0348a11002202fc012901b04e62102012c015003e01a450880ab004a092412580110016009c017824d07f22eac0f28fe71d3e12640a28238804f009400a801f00d2284412480c10016071c32a8be5235a1e4c0bc82c4804b005400f80690075007e00a801f1422009c0058fa10692011c0128846808f005400f803b9422002c7c88f650d3a3e040174025802a2844060800b017e08ec12b8f37115e22344598025115900be1878010804f00440608fa700ba091c527830f0016071c79b831f235a3ec200fc01513d21a7401f81c9038a002c0088043068201b4052830f2172030c07980591d31005600a801f093e0054003801f0db6009c791888a804f0cec00fc7e9002a007c42f8289112900661a4892d16cd005600a801910be22bc14687e8804b173c33e401f80322844004801f05c60bfc2f280831e7210241ff8895115a223409188b2803f002400c8a110b72453400c8a110b7200244f980191422007c2dc80090666063200fc01f0032284400481190836406c0f286b10471007e08c80090032284480c83ff003e00940248f7102960b9c7e887ea804b0ffc00c8072803f07d400cc019003e0c0424f401f8032002423a401980322bec45640198032206c2838e8d1f921fa444681bb21562e644238fd1116500668558b9905f6072440d900d116622b47b2823b1c3222341aa8846802b2254457828f0fd10046005801100c203bc0058005002a02940088061017e006412b801f0f722a4449e89e70472245c01f83591421007e00a800b0022018400c8257000a02947bc891706b228440058eef14aa05ac82240198016001400a80a5015a355403480191ef2007c508825b1ae6245c123824b030a42c4032401980d2002c00a8d55000a02b400880610f72002c6548a110222006200ac0110016009c00880610016034400a8257000a217c4f3801f0a823b6c012802f00763afc0618eef142100ee0298232805f004400589e7003e03442a08edb1cce0f4c70b803b0502128c8278e62804b002c1cb8f911eca399c6368e16802b00540528011001602fc06889e7000a007c2a083071db61c4c714872d004a156c12d81ff0b42028c0e0402598ce020200ac015004a01a40568111142100960058011015a00540308ca900d2006650889250bda2462008c00b0022007c83d8017001600444f3801e80230dd40088025005e038c01180dd09da02b4052804b008e089c00c8059821200f2023c3751392009402580a5021e002c0028023008e034482c80b90462))) (q (q (ReplayFast.packedGroup 6 0x146c85b8dcb07c21bac6f386e320ce11cc089400d99ba008c0088deb001a014c6e9854f003636cc0098d428037337401180111bd600340298dd303f628ec6a18d8300520ad400d81d316561234596401b99ba350c51d8d83004600446f590a11b4900360068dca802308b48378db31a86372c0018a270021004e0148645172900460268dea801b337401181fb2012350a004cdcb1a8615040048cdd13ee1d7438c8d430a82008403081d112fa085c0038db28013350c00680091ba60044027804b058622f2008c043007e05ec83f80fe801b372c6a18541190226f4542800d03be1d7438c8eca801b113c5a08de68013372c2a08045058220ec6d9400380260024013801f002227cc2da85b3219a007c2f283ff00120984006800300350046012801f001200340018049002201ac1818edf0d69009600f85e507fe0024130800d000604bc00dc01b116d007e0098009004a049400f40258012004c013400d80260034004801506610036012856b22f6000c0068025044607ca012c00d004a004c00480030b8e00bc092831500fe37ac10e80d300bd00be0048027802a26f2006c025002600240068b93024a21240048013001a00945c98125004e437c00480651829009e0048013001a00945c981251626000c01a40258026002400fc01506dd004e012801f0026000c09e802f03b2009c7a2402f801a007c3ee40258006009442f402787fe006a012c01f001a13a200fc0130b6e001c00f86d30bc5007e003805d002600141f38007002224bc0018ad68027002460d400d8006008a004c0030046002400385e5001a0044009400d8012015c1ff800c8027002415f805707fe0124791800d8006006c18140098012015c3ee86d300063b4c012857d004e17f4017400980060034004806302e9002600a89e70012112c6d38a051a6100362f283ff1092279c3ee8003002a006c50980471d3627cc6d38db31d020ef424084071b56082c2968af280133eec00987dd0012000c01d800d09e61b640bb8f6d003e217a006c00d00261c2401c80150012000c105849f0f8a029c4309031099e060c086832f0bc236ea009c0151c46018c6d98da70f323fa41e98b34801b1f740018a070df6388c36c899b024e0034009803700aa3f0a032cbe7078a303a02dc58d1b6217ac42f402d84f60b6a00cc6230d5e03f400bc2bf04b6005c01d86170c2218840038009057e02344dd80190d061a1409087d10c7a092c02d800b057e3c8c1814019811a014400b86231f760ad430b86110c42001c00482bf005a1a647ed866700323c8c03982331c5900667f8808d0762188430889bb0c463eec004806500da248400c81a8805b0ad430b86110c42001c41b86890d9e01b4016807113f601ce4908019060501c62058059020100b61198809203621cc02740178c463eec15a86110c42001c00482bf066e19a458685cb0632091401681a3091225243368ae5192a301c6c290e50242005a032c009024215a4042838f13ce005a02dc065117a096c618823280170054005805a80df002c099406d801609e2035c00b02f901a6005819480cf002c04940658016076a02fc00b08d50156005851680a7002c4ed405180162662025c00b182d010e00590a6807f002c854403d80163eaa01dc00b14fd00e60058b30806f002c058403380161fa2018c00b083d005e0058140802316dc419400b840a00442d3800a802300c40288011007a32c401c400b8066002c02880370dfa1f5428784b9002200f405f80170652041200bc015002e0b8c3d0874b0f6219fa01bc011006200dc01c8033002a02fc20189ad097e014c54489048073100c4d84037806e0142019c051002e00fc008803d080632c44c54031801640040284017802220b400b8031038e00f40058f810d363edc0528f5501c900c601881c7007a002c5ad8a5f038e010c00840318062071c0088033008500de01e8cb0806700f41174031807a1982015c03d0ce9009e13b8552804b1b4c51b8f331eda0332004c9a30012008c4d18007001203f40ba401f9916059200dc82f112a007c456835f0022009c08e802505c6005400284130056006c37b874d0e6200c200dc01b108d009e00f88ad004a0b8c00a802b006622c4361802707160362013c02b004e0012019c2f5004900c617a88b0805700443f44025803e000c0088025006622b401588010c821d0c52f803880571b0c002841300060d7c320898f002a009c06c809d1b660f1460d8daa804f104c05a88a48037005400d88a4804b007c4568025004e001445887a500c6015c36c801518263cc432b40259162009c1af80050da6000c00a80250cae15dc2ee813d0ffa2f6414c804a804f000c1af8633131e18f434d801500223a0401388b111663c64774811d108e1cc4194874f04061fa2013c6330c7a188c78c401f803e03f400a802702fe13244234027803e0d7c001800505c6263c012c0871589007e459835f0006005400f898f21c5007e00f8633004a0b8c0158a36804b22cc00a90e2803f0054459812d108d000e00181cd1165000e00488491916017c05f86bd00ca000c36c89f3133616ac013832104b6098445e8f15003e2f040a68a590386009415983350ede19d4119401f82320ffc20c805f06be007c05f80150ff600c44714027801221246458003133624bc032805f0d7a) (ReplayFast.packedGroup 4 0x443118013022a25247ed800f06f6051a009c6cf06921a243328fef1912004600483490c46001436784e50d121994310866d0022004c01c8709058a3da40f7802c80270454008c3490c421b3c3448ff11cde002427282610492198c01c803d058a3da449090108007004c001400980323ffa002c6171fa613841f786cf09ca184400e800916de00ec01c84471d66066c00285631e3100261a484e500dd001600286830d0a185c004801108be187c307846909ce031c065853306e2252c7458b6f00a2005c0c04011800a280400a8ef88013150c0b440058012002c00240098012004200ec9490d0e096a001c00300b5006e00188ae8027000c03440118006102a006c0030061002e001805900131a1c26c8dfa800f000c0054001800200246e54001800e309c0008375001a113c22b8de71bd217ec1338067137900360018007184e01340068d431bd6374437a400d85820002004cf770001001e0008f77001100060088001000e37aa000ccdd0002372c6a1800d184e116c87c4001801a350c00980411bd63374613801d03a61c5c37f86f1216e000422c83f31bd1004e0038011801a309c00480111ba600346138db3002637ac111812a8027062c30e8033001a309c582812501a9004666e800d184e36cc00e80451a861a9c10b8b490a3a)) (q (ReplayFast.packedGroup 1 0x18841bc8621001e1a0c002800b0c2e08f431186cf09ca00340b48f1302423c6431e87d122fa2c5c01d802b035e08e4001400f8d9e0d247f786891fb2) (ReplayFast.packedGroup 0 0x7000622cc00d80150b4e0002001c0090c46))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26691 : (runProg 6 (evenMask 217) (s26691,get4 s26691 0) p26691).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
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
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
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
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h12 h36 h44 h76 h82 h86 h88 h90 h100 h102 h108 h118 h122
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4081 u12 12) u36 36) u76 76) u100 100)
  have u81 := (R (R (R (R Z4082 u12 12) u36 36) u76 76) u100 100)
  have u33 := (R (R (R (R Z4083 u12 12) u36 36) u76 76) u100 100)
  have u97 := (R (R (R (R Z4084 u12 12) u36 36) u76 76) u100 100)
  have u38 := (R (R (R (R (R Z5012 u12 12) u36 36) u76 76) u100 100) u102 102)
  have good : Claims4 f s26691 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4774 u36 36) u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z973,Z5966,Z973,Z973⟩,⟨(R u38 Z2032 38),Z6744,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u113 Z2953 113),Z7648,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z200 1),(R (R (R (R Z4981 u12 12) u36 36) u76 76) u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1189,Z6108,Z1189,Z1189⟩,⟨(R Z2236 u108 108),(R (R Z6957 u88 88) u118 118),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R Z3203 u58 58)⟩,⟨⟨(R u65 Z437 65),(R (R Z5152 u36 36) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1438,Z6256,Z1438,Z1438⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7130,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3420⟩,⟨⟨Z717,(R (R Z5670 u36 36) u100 100),Z717,Z717⟩,⟨(R (R Z1763 u97 97) u102 102),Z6547,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨Z2688,(R Z7317 u88 88),Z2688,Z2688⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4860 u36 36) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z989,Z6006,Z989,Z989⟩,⟨(R Z2080 u102 102),(R Z6799 u88 88),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u122 (R u90 Z3009 90) 122),Z7691,(R u122 (R u90 Z3009 90) 122),(R u122 (R u90 Z3009 90) 122)⟩⟩,⟨⟨(R u38 Z262 38),(R (R Z5010 u12 12) u76 76),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u90 Z1262 90),Z6139,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2319,Z7009,Z2319,Z2319⟩,(R u127 Z3252 127)⟩,⟨⟨(R u90 Z491 90),(R (R Z5212 u36 36) u100 100),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1500,(R Z6350 u88 88),Z1500,Z1500⟩,⟨(R u49 Z2515 49),(R Z7176 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3517⟩,⟨⟨(R u79 Z746 79),Z5749,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u38 Z1873 38),Z6587,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2745 113),Z7450,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4908 u12 12) u76 76),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1045 u17 17) u22 22),(R Z6036 u82 82),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨(R Z2130 u97 97),Z6845,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3071,(R Z7739 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z5044 u12 12) u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u122 (R u90 Z1330 90) 122),(R (R Z6180 u82 82) u88 88),(R u122 (R u90 Z1330 90) 122),(R u122 (R u90 Z1330 90) 122)⟩,⟨(R u38 Z2357 38),(R Z7046 u82 82),(R u38 Z2357 38),(R u38 Z2357 38)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u15 Z621 15),(R (R Z5276 u36 36) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u86 Z1540 86),Z6410,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2551 49),(R (R Z7212 u82 82) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3595⟩,⟨⟨(R u79 Z787 79),(R (R Z5775 u36 36) u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u38 Z1932 38),Z6632,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u127 Z2850 127),(R Z7522 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3861⟩⟩,⟨⟨⟨Z141,(R (R Z4930 u12 12) u76 76),Z141,Z141⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),Z6071,(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨Z2169,(R (R Z6903 u82 82) u88 88),Z2169,Z2169⟩,⟨(R u63 Z3140 63),(R Z7774 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z386,Z5090,Z386,Z386⟩,⟨Z1393,(R Z6211 u82 82),Z1393,Z1393⟩,⟨Z2386,Z7108,Z2386,Z2386⟩,Z3317⟩,⟨⟨Z688,Z5491,Z688,Z688⟩,⟨Z1617,Z6472,Z1617,Z1617⟩,⟨(R u113 Z2633 113),(R Z7254 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3644⟩,⟨⟨(R Z940 u17 17),Z5842,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1983,(R Z6695 u118 118),Z1983,Z1983⟩,⟨(R Z2906 u118 118),(R Z7549 u88 88),(R Z2906 u118 118),(R Z2906 u118 118)⟩,(R (R Z4736 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4806,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z977,(R Z5976 u88 88),Z977,Z977⟩,⟨Z2039,(R (R Z6750 u82 82) u88 88),Z2039,Z2039⟩,⟨(R u122 Z2992 122),(R Z7658 u118 118),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4990 u12 12) u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1199,Z6118,Z1199,Z1199⟩,⟨Z2241,Z6974,Z2241,Z2241⟩,(R Z3227 u118 118)⟩,⟨⟨(R u65 Z447 65),Z5177,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1464,Z6270,Z1464,Z1464⟩,⟨Z2478,(R Z7135 u118 118),Z2478,Z2478⟩,Z3460⟩,⟨⟨Z721,Z5706,Z721,Z721⟩,⟨(R (R Z1788 u33 33) u36 36),Z6556,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R Z2696 u100 100),Z7340,(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4864 u36 36) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1005,Z6015,Z1005,Z1005⟩,⟨Z2086,Z6808,Z2086,Z2086⟩,⟨(R u63 Z3024 63),Z7698,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z284,(R (R (R (R Z5015 u12 12) u36 36) u76 76) u100 100),Z284,Z284⟩,⟨(R u90 Z1268 90),Z6147,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2329,Z7018,Z2329,Z2329⟩,(R u127 Z3257 127)⟩,⟨⟨Z503,Z5257,Z503,Z503⟩,⟨Z1516,(R Z6363 u88 88),Z1516,Z1516⟩,⟨(R u113 Z2526 113),(R Z7185 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3545⟩,⟨⟨(R u79 Z750 79),(R (R Z5761 u36 36) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1913,(R Z6594 u118 118),Z1913,Z1913⟩,⟨(R Z2775 u22 22),(R Z7503 u88 88),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4913 u12 12) u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u86 Z1052 86),(R Z6046 u88 88),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2135 u97 97),(R Z6861 u118 118),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u122 Z3099 122),(R Z7746 u118 118),(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z5051 u12 12) u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1343,(R Z6187 u82 82),Z1343,Z1343⟩,⟨(R u38 Z2363 38),(R (R Z7051 u82 82) u118 118),(R u38 Z2363 38),(R u38 Z2363 38)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u79 Z645 79),Z5447,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z6418,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨Z2594,(R Z7228 u82 82),Z2594,Z2594⟩,Z3614⟩,⟨⟨(R u79 Z794 79),(R (R Z5780 u36 36) u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u38 Z1936 38),Z6643,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2860,(R Z7528 u88 88),Z2860,Z2860⟩,Z3873⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R Z4936 u12 12) u76 76),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1142,Z6080,Z1142,Z1142⟩,⟨(R u122 Z2179 122),(R Z6910 u82 82),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u127 Z3154 127),Z7799,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z397,Z5120,Z397,Z397⟩,⟨Z1403,(R Z6222 u82 82),Z1403,Z1403⟩,⟨(R Z2395 u102 102),Z7114,(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3325⟩,⟨⟨Z693,Z5506,Z693,Z693⟩,⟨Z1631,(R Z6488 u118 118),Z1631,Z1631⟩,⟨Z2645,(R Z7268 u82 82),Z2645,Z2645⟩,Z3651⟩,⟨⟨Z951,Z5869,Z951,Z951⟩,⟨Z2006,(R Z6717 u88 88),Z2006,Z2006⟩,⟨(R Z2910 u88 88),(R (R Z7562 u88 88) u118 118),(R Z2910 u88 88),(R Z2910 u88 88)⟩,(R (R (R (R Z4741 u12 12) u36 36) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4811,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z981,Z5986,Z981,Z981⟩,⟨Z2050,(R Z6757 u82 82),Z2050,Z2050⟩,⟨(R u122 (R u90 Z2998 90) 122),Z7669,(R u122 (R u90 Z2998 90) 122),(R u122 (R u90 Z2998 90) 122)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z5000 u12 12) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1203 u22 22),Z6126,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u44 Z2254 44),Z6979,(R u44 Z2254 44),(R u44 Z2254 44)⟩,(R u63 Z3238 63)⟩,⟨⟨Z455,Z5183,Z455,Z455⟩,⟨Z1482,Z6280,Z1482,Z1482⟩,⟨(R Z2501 u108 108),(R Z7150 u118 118),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3489⟩,⟨⟨(R u15 Z732 15),(R (R Z5713 u36 36) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1809,(R Z6563 u118 118),Z1809,Z1809⟩,⟨Z2700,(R Z7360 u118 118),Z2700,Z2700⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4886,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z6022 u118 118),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R Z2108 u33 33),Z6826,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u127 Z3050 127),Z7715,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z295 u102 102),(R (R (R (R Z5019 u12 12) u36 36) u76 76) u100 100),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u90 Z1315 90),Z6159,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2343,(R Z7025 u118 118),Z2343,Z2343⟩,(R u127 Z3261 127)⟩,⟨⟨Z512,Z5267,Z512,Z512⟩,⟨(R u86 Z1528 86),(R Z6370 u88 88),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2534 113),(R (R Z7203 u82 82) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3557⟩,⟨⟨(R u79 Z757 79),(R (R Z5767 u36 36) u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1922 u97 97) u102 102),Z6608,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u63 Z2826 63),(R Z7509 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4918 u12 12) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1059 86),Z6054,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u44 Z2140 44),(R Z6881 u118 118),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u122 Z3110 122),(R Z7752 u118 118),(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨Z353,(R (R Z5055 u12 12) u76 76),Z353,Z353⟩,⟨Z1371,(R Z6196 u82 82),Z1371,Z1371⟩,⟨Z2367,(R Z7084 u88 88),Z2367,Z2367⟩,(R u127 Z3294 127)⟩,⟨⟨(R u79 Z656 79),Z5458,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6442 u118 118),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2598 49),(R (R Z7236 u82 82) u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3619⟩,⟨⟨(R (R Z887 u17 17) u22 22),(R (R Z5785 u36 36) u100 100),(R (R Z887 u17 17) u22 22),(R (R Z887 u17 17) u22 22)⟩,⟨(R u38 Z1940 38),Z6659,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2878,(R Z7536 u88 88),Z2878,Z2878⟩,Z3879⟩⟩,⟨⟨⟨Z179,(R (R (R (R Z4956 u12 12) u36 36) u76 76) u100 100),Z179,Z179⟩,⟨Z1168,Z6089,Z1168,Z1168⟩,⟨(R Z2184 u108 108),Z6943,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3165 127),Z7812,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z5138 u36 36) u100 100),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u90 Z1421 90),(R (R Z6228 u82 82) u118 118),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2399 u102 102),Z7120,(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3357⟩,⟨⟨Z705,(R (R Z5610 u36 36) u100 100),Z705,Z705⟩,⟨(R Z1656 u88 88),Z6535,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2669,(R Z7275 u82 82),Z2669,Z2669⟩,Z3682⟩,⟨⟨(R Z964 u81 81),Z5915,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2016,Z6728,Z2016,Z2016⟩,⟨(R u49 Z2927 49),Z7594,(R u49 Z2927 49),(R u49 Z2927 49)⟩,(R (R Z4746 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z4853,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z985,Z5996,Z985,Z985⟩,⟨Z2076,Z6767,Z2076,Z2076⟩,⟨(R u122 Z3005 122),(R Z7683 u118 118),(R u122 Z3005 122),(R u122 Z3005 122)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z5005 u12 12) u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1235,Z6134,Z1235,Z1235⟩,⟨(R u44 (R (R Z2266 u12 12) u36 36) 44),Z6997,(R u44 (R (R Z2266 u12 12) u36 36) 44),(R u44 (R (R Z2266 u12 12) u36 36) 44)⟩,(R u127 Z3248 127)⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z5191,(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨Z1495,(R Z6294 u88 88),Z1495,Z1495⟩,⟨(R Z2505 u108 108),(R Z7161 u118 118),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3496⟩,⟨⟨(R u79 Z742 79),Z5735,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1814 u97 97) u100 100),Z6576,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u113 Z2738 113),Z7424,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4899,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1022 u82 82) u88 88),Z6031,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2113,(R Z6837 u118 118),Z2113,Z2113⟩,⟨(R u127 Z3061 127),(R Z7730 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z5034 u12 12) u76 76),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u122 (R u90 Z1321 90) 122),(R Z6170 u82 82),(R u122 (R u90 Z1321 90) 122),(R u122 (R u90 Z1321 90) 122)⟩,⟨Z2348,(R (R Z7039 u82 82) u88 88),Z2348,Z2348⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z556 79),(R (R Z5272 u36 36) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u86 Z1535 86),(R Z6380 u88 88),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2544 49),(R (R Z7207 u82 82) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3578⟩,⟨⟨(R u15 Z766 15),(R (R Z5771 u36 36) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z1928 38),(R Z6622 u118 118),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u127 Z2841 127),(R Z7515 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4924 u12 12) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z6066,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u44 Z2149 44),Z6893,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u63 Z3127 63),Z7763,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z377,Z5062,Z377,Z377⟩,⟨Z1388,(R Z6202 u82 82),Z1388,Z1388⟩,⟨Z2377,(R Z7091 u88 88),Z2377,Z2377⟩,(R u127 Z3298 127)⟩,⟨⟨(R u79 Z660 79),(R (R Z5467 u36 36) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6467,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2622 113),(R Z7249 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3637⟩,⟨⟨Z922,Z5824,Z922,Z922⟩,⟨(R u38 Z1944 38),(R Z6666 u118 118),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2884,(R Z7543 u88 88),Z2884,Z2884⟩,Z3884⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4964 u12 12) u76 76),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1180 u88 88),(R Z6095 u118 118),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2229,(R Z6951 u88 88),Z2229,Z2229⟩,⟨Z3197,(R Z7830 u118 118),Z3197,Z3197⟩⟩,⟨⟨(R u1 Z414 1),Z5147,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1429,Z6244,Z1429,Z1429⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7125,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3397⟩,⟨⟨Z712,Z5659,Z712,Z712⟩,⟨(R (R (R Z1759 u97 97) u100 100) u102 102),Z6540,(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R (R Z1759 u97 97) u100 100) u102 102)⟩,⟨Z2680,(R (R Z7290 u82 82) u118 118),Z2680,Z2680⟩,Z3699⟩,⟨⟨(R Z969 u81 81),Z5959,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2027,Z6736,Z2027,Z2027⟩,⟨(R u122 (R u113 Z2943 113) 122),Z7643,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩,(R (R Z4750 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4781,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z974,Z5968,Z974,Z974⟩,⟨(R u38 Z2033 38),Z6745,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u113 Z2955 113),Z7649,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4987 u12 12) u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1190,Z6110,Z1190,Z1190⟩,⟨(R Z2237 u108 108),Z6965,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u122 Z3209 122)⟩,⟨⟨(R u65 Z440 65),(R (R Z5153 u36 36) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1445 u76 76),Z6260,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7131,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3452⟩,⟨⟨Z718,(R (R Z5671 u36 36) u100 100),Z718,Z718⟩,⟨Z1765,Z6548,Z1765,Z1765⟩,⟨Z2691,(R (R Z7318 u88 88) u118 118),Z2691,Z2691⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4861 u36 36) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z990,Z6007,Z990,Z990⟩,⟨(R Z2081 u100 100),(R Z6802 u88 88),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u122 (R u90 Z3010 90) 122),Z7693,(R u122 (R u90 Z3010 90) 122),(R u122 (R u90 Z3010 90) 122)⟩⟩,⟨⟨Z275,(R (R Z5011 u12 12) u76 76),Z275,Z275⟩,⟨(R u90 Z1264 90),Z6140,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2326,Z7012,Z2326,Z2326⟩,(R u127 Z3253 127)⟩,⟨⟨Z492,Z5219,Z492,Z492⟩,⟨Z1503,(R Z6354 u88 88),Z1503,Z1503⟩,⟨(R u49 Z2518 49),(R Z7178 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3521⟩,⟨⟨(R u79 Z747 79),Z5750,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1897 u33 33),Z6588,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R Z2750 u118 118),(R Z7494 u88 88),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4909 u12 12) u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1046 u17 17) u22 22),Z6039,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R Z2131 u97 97),(R Z6846 u118 118),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u44 Z3088 44),Z7741,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z5045 u12 12) u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u122 (R u90 Z1333 90) 122),(R Z6182 u82 82),(R u122 (R u90 Z1333 90) 122),(R u122 (R u90 Z1333 90) 122)⟩,⟨Z2358,(R Z7047 u82 82),Z2358,Z2358⟩,(R u63 Z3271 63)⟩,⟨⟨(R u15 Z622 15),Z5295,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u86 Z1541 86),Z6411,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u122 (R u113 Z2569 113) 122),(R (R (R Z7213 u82 82) u88 88) u118 118),(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,Z3596⟩,⟨⟨(R u79 Z788 79),(R (R Z5776 u36 36) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z1933 38),Z6638,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 Z2852 127),(R Z7523 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3864⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4933 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1129,Z6075,Z1129,Z1129⟩,⟨(R u122 Z2170 122),(R Z6905 u82 82),(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u127 Z3151 127),Z7776,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z390,(R (R Z5092 u36 36) u100 100),Z390,Z390⟩,⟨Z1394,(R Z6212 u82 82),Z1394,Z1394⟩,⟨Z2387,Z7110,Z2387,Z2387⟩,Z3318⟩,⟨⟨Z689,Z5496,Z689,Z689⟩,⟨Z1628,Z6479,Z1628,Z1628⟩,⟨(R u113 Z2634 113),(R (R Z7255 u82 82) u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3645⟩,⟨⟨Z948,Z5853,Z948,Z948⟩,⟨Z2001,(R Z6702 u118 118),Z2001,Z2001⟩,⟨(R (R Z2907 u88 88) u118 118),(R (R Z7550 u88 88) u118 118),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,(R (R Z4738 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4807,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z978,Z5978,Z978,Z978⟩,⟨(R u38 Z2044 38),(R Z6752 u82 82),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u122 Z2994 122),Z7660,(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4991 u12 12) u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1200,Z6119,Z1200,Z1200⟩,⟨(R u44 Z2243 44),Z6975,(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R u63 Z3232 63)⟩,⟨⟨(R u65 Z449 65),Z5178,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1470,Z6271,Z1470,Z1470⟩,⟨Z2494,Z7141,Z2494,Z2494⟩,Z3464⟩,⟨⟨Z722,(R (R Z5709 u36 36) u100 100),Z722,Z722⟩,⟨(R (R Z1789 u33 33) u36 36),Z6558,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R Z2697 u100 100),(R Z7341 u118 118),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4865 u36 36) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1006,Z6016,Z1006,Z1006⟩,⟨(R Z2104 u33 33),Z6819,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u63 Z3025 63),Z7705,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u86 Z285 86),(R (R (R (R Z5016 u12 12) u36 36) u76 76) u100 100),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1277,Z6155,Z1277,Z1277⟩,⟨Z2330,Z7019,Z2330,Z2330⟩,(R u127 Z3258 127)⟩,⟨⟨(R u90 Z504 90),(R (R Z5258 u36 36) u100 100),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z6364 u88 88),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2527 113),(R (R Z7186 u82 82) u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3546⟩,⟨⟨(R u79 Z751 79),(R (R Z5762 u36 36) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1918 u97 97) u102 102),(R Z6596 u118 118),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨Z2806,(R Z7504 u88 88),Z2806,Z2806⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4915 u12 12) u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u86 Z1053 86),Z6050,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2136,Z6865,Z2136,Z2136⟩,⟨(R u122 Z3101 122),Z7748,(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z5052 u12 12) u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1355,(R Z6190 u82 82),Z1355,Z1355⟩,⟨Z2364,Z7057,Z2364,Z2364⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z646 79),Z5452,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u86 Z1546 86),Z6426,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2595 49),(R Z7230 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3615⟩,⟨⟨(R Z810 u76 76),(R (R Z5782 u36 36) u100 100),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u38 Z1937 38),Z6644,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2871,(R (R Z7529 u88 88) u118 118),Z2871,Z2871⟩,Z3874⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R (R Z4953 u12 12) u76 76),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1153,Z6086,Z1153,Z1153⟩,⟨Z2180,(R Z6914 u82 82),Z2180,Z2180⟩,⟨(R u127 Z3162 127),Z7800,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z400 u88 88),Z5134,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1412,(R Z6223 u82 82),Z1412,Z1412⟩,⟨(R Z2396 u102 102),(R Z7116 u118 118),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3351⟩,⟨⟨Z694,Z5508,Z694,Z694⟩,⟨(R Z1653 u88 88),Z6494,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2647,(R Z7269 u82 82),Z2647,Z2647⟩,Z3661⟩,⟨⟨Z952,Z5871,Z952,Z952⟩,⟨Z2007,Z6719,Z2007,Z2007⟩,⟨(R (R Z2911 u88 88) u118 118),(R (R Z7564 u88 88) u118 118),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩,(R (R Z4743 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4839 u36 36) u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z982,Z5990,Z982,Z982⟩,⟨Z2064,(R Z6761 u82 82),Z2064,Z2064⟩,⟨(R u122 (R u90 Z3001 90) 122),Z7670,(R u122 (R u90 Z3001 90) 122),(R u122 (R u90 Z3001 90) 122)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z5001 u12 12) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1204 u22 22),Z6130,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R u44 (R Z2263 u36 36) 44),(R Z6980 u118 118),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,(R u63 Z3239 63)⟩,⟨⟨Z459,Z5186,Z459,Z459⟩,⟨Z1491,(R Z6286 u118 118),Z1491,Z1491⟩,⟨(R Z2502 u108 108),Z7155,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3491⟩,⟨⟨(R u15 Z734 15),(R (R Z5714 u36 36) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1810,(R Z6564 u118 118),Z1810,Z1810⟩,⟨(R u49 Z2706 49),Z7374,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4891,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z6023 u118 118),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R Z2109 u33 33),(R Z6827 u118 118),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u127 Z3051 127),(R Z7716 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R (R Z5020 u12 12) u36 36) u76 76) u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1317 90),(R Z6162 u118 118),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2344,Z7031,Z2344,Z2344⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z550 79),(R (R Z5269 u36 36) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z6373 u88 88),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),(R (R Z7204 u82 82) u88 88),(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,Z3560⟩,⟨⟨(R u15 Z760 15),(R (R Z5768 u36 36) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1923 u97 97),Z6615,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u127 Z2834 127),(R (R Z7510 u88 88) u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4919 u12 12) u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1065,Z6058,Z1065,Z1065⟩,⟨Z2141,Z6889,Z2141,Z2141⟩,⟨(R u122 Z3112 122),Z7755,(R u122 Z3112 122),(R u122 Z3112 122)⟩⟩,⟨⟨Z365,(R (R Z5056 u12 12) u76 76),Z365,Z365⟩,⟨Z1375,(R Z6198 u82 82),Z1375,Z1375⟩,⟨(R u38 Z2368 38),(R Z7085 u88 88),(R u38 Z2368 38),(R u38 Z2368 38)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z657 79),Z5460,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6454,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2608 49),(R Z7240 u82 82),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3620⟩,⟨⟨(R (R Z888 u17 17) u26 26),(R (R Z5786 u36 36) u100 100),(R (R Z888 u17 17) u26 26),(R (R Z888 u17 17) u26 26)⟩,⟨(R u38 Z1941 38),Z6660,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2880,(R (R Z7537 u88 88) u118 118),Z2880,Z2880⟩,Z3880⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4958 u12 12) u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1176 u88 88),Z6090,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2189,(R Z6947 u88 88),Z2189,Z2189⟩,⟨(R u127 Z3166 127),(R Z7813 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z404 u88 88),Z5144,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u90 Z1422 90),(R Z6238 u88 88),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R Z2400 u102 102),Z7121,(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3359⟩,⟨⟨Z706,(R (R Z5613 u36 36) u100 100),Z706,Z706⟩,⟨(R Z1657 u88 88),Z6536,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2670 u36 36),(R (R Z7276 u82 82) u118 118),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3684⟩,⟨⟨(R Z965 u81 81),Z5954,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2022,(R Z6729 u118 118),Z2022,Z2022⟩,⟨(R u49 Z2930 49),Z7606,(R u49 Z2930 49),(R u49 Z2930 49)⟩,(R (R Z4747 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4855,Z35,Z35⟩,⟨Z986,Z5998,Z986,Z986⟩,⟨(R (R Z2077 u100 100) u102 102),Z6776,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u122 (R u90 Z3006 90) 122),(R Z7685 u118 118),(R u122 (R u90 Z3006 90) 122),(R u122 (R u90 Z3006 90) 122)⟩⟩,⟨⟨Z244,(R (R Z5007 u12 12) u76 76),Z244,Z244⟩,⟨(R (R Z1256 u17 17) u26 26),Z6135,(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨(R u44 (R (R Z2267 u12 12) u36 36) 44),Z6998,(R u44 (R (R Z2267 u12 12) u36 36) 44),(R u44 (R (R Z2267 u12 12) u36 36) 44)⟩,(R u127 Z3249 127)⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z5192,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨Z1496,Z6310,Z1496,Z1496⟩,⟨(R u49 Z2509 49),(R Z7168 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3498⟩,⟨⟨(R u79 Z743 79),Z5740,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1815 u97 97) u100 100),Z6578,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u113 Z2739 113),Z7426,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3763⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4901,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1023,Z6032,Z1023,Z1023⟩,⟨Z2116,Z6840,Z2116,Z2116⟩,⟨(R u127 Z3062 127),Z7734,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z5039 u12 12) u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u122 (R u90 Z1324 90) 122),(R Z6172 u82 82),(R u122 (R u90 Z1324 90) 122),(R u122 (R u90 Z1324 90) 122)⟩,⟨(R u38 Z2350 38),(R Z7041 u82 82),(R u38 Z2350 38),(R u38 Z2350 38)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z557 79),(R (R Z5273 u36 36) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 (R u86 Z1537 86) 90),(R Z6386 u88 88),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u49 Z2545 49),(R (R Z7208 u82 82) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3585⟩,⟨⟨(R u15 Z767 15),(R (R Z5772 u36 36) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1929 38),(R Z6623 u118 118),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u127 Z2846 127),(R Z7518 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4925 u12 12) u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),Z6067,(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨(R u44 Z2151 44),Z6898,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u63 Z3128 63),(R Z7764 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z378,(R (R Z5063 u36 36) u100 100),Z378,Z378⟩,⟨Z1389,(R Z6206 u82 82),Z1389,Z1389⟩,⟨Z2378,(R Z7092 u88 88),Z2378,Z2378⟩,(R u127 Z3299 127)⟩,⟨⟨Z669,(R (R Z5468 u36 36) u100 100),Z669,Z669⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6468,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2623 113),(R Z7250 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3639⟩,⟨⟨Z934,Z5833,Z934,Z934⟩,⟨(R u38 Z1946 38),(R Z6667 u118 118),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨Z2885,(R (R Z7544 u88 88) u118 118),Z2885,Z2885⟩,Z3885⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4965 u12 12) u76 76),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1181,(R Z6102 u82 82),Z1181,Z1181⟩,⟨Z2230,(R Z6952 u88 88),Z2230,Z2230⟩,⟨(R Z3200 u58 58),Z7837,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z5149 u36 36) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1431 90),Z6248,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7126 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3412⟩,⟨⟨Z714,Z5660,Z714,Z714⟩,⟨(R (R (R Z1760 u97 97) u100 100) u102 102),Z6542,(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R (R Z1760 u97 97) u100 100) u102 102)⟩,⟨Z2682,(R Z7308 u88 88),Z2682,Z2682⟩,Z3703⟩,⟨⟨Z970,(R Z5962 u82 82),Z970,Z970⟩,⟨Z2028,Z6737,Z2028,Z2028⟩,⟨(R u122 (R u113 Z2946 113) 122),Z7644,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩,(R (R Z4758 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4802,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z975,Z5970,Z975,Z975⟩,⟨(R u38 Z2034 38),(R Z6746 u118 118),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u113 Z2956 113),(R Z7650 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4988 u12 12) u76 76),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1191,(R Z6114 u88 88),Z1191,Z1191⟩,⟨(R Z2238 u108 108),Z6968,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u122 Z3215 122)⟩,⟨⟨(R u65 Z441 65),(R (R Z5154 u36 36) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1447,Z6262,Z1447,Z1447⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7133,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3456⟩,⟨⟨Z719,Z5703,Z719,Z719⟩,⟨(R (R Z1786 u33 33) u36 36),Z6554,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R Z2694 u100 100),Z7333,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3730⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4862 u36 36) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z995,Z6008,Z995,Z995⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z6803 u88 88),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u122 (R u90 Z3011 90) 122),Z7694,(R u122 (R u90 Z3011 90) 122),(R u122 (R u90 Z3011 90) 122)⟩⟩,⟨⟨(R u86 Z276 86),(R (R (R (R Z5013 u12 12) u36 36) u76 76) u100 100),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u90 Z1265 90),Z6142,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2327,Z7013,Z2327,Z2327⟩,(R u127 Z3254 127)⟩,⟨⟨(R u90 Z495 90),Z5247,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1504,(R Z6358 u88 88),Z1504,Z1504⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R Z7180 u82 82),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,Z3536⟩,⟨⟨(R u79 Z748 79),Z5751,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1911,Z6590,Z1911,Z1911⟩,⟨(R u38 Z2756 38),(R (R Z7499 u88 88) u118 118),(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4910 u12 12) u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1048 u17 17) u22 22),Z6040,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R Z2133 u97 97),Z6856,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u44 Z3091 44),Z7744,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z5047 u12 12) u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 (R Z1335 u82 82) 90),(R Z6184 u82 82),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R u38 Z2359 38),(R Z7049 u82 82),(R u38 Z2359 38),(R u38 Z2359 38)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u15 Z630 15),Z5297,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1542,Z6414,Z1542,Z1542⟩,⟨(R u113 Z2570 113),(R (R Z7225 u82 82) u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3602⟩,⟨⟨(R u79 Z792 79),(R (R Z5777 u36 36) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u38 Z1934 38),Z6639,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2855,(R Z7524 u88 88),Z2855,Z2855⟩,Z3866⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z4934 u12 12) u76 76),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1130,Z6078,Z1130,Z1130⟩,⟨Z2171,(R Z6907 u82 82),Z2171,Z2171⟩,⟨(R u127 Z3152 127),Z7778,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z392,Z5100,Z392,Z392⟩,⟨Z1399,(R Z6218 u82 82),Z1399,Z1399⟩,⟨Z2390,Z7111,Z2390,Z2390⟩,Z3320⟩,⟨⟨Z690,Z5503,Z690,Z690⟩,⟨Z1629,Z6482,Z1629,Z1629⟩,⟨(R u113 Z2635 113),(R Z7261 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3647⟩,⟨⟨Z949,Z5861,Z949,Z949⟩,⟨Z2002,(R Z6703 u118 118),Z2002,Z2002⟩,⟨(R (R Z2908 u88 88) u118 118),(R Z7554 u88 88),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩,(R (R Z4739 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4809,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z979,Z5980,Z979,Z979⟩,⟨(R u38 Z2045 38),(R Z6754 u82 82),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u122 (R u90 Z2995 90) 122),Z7664,(R u122 (R u90 Z2995 90) 122),(R u122 (R u90 Z2995 90) 122)⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R (R Z4992 u12 12) u36 36) u76 76) u100 100),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1201,Z6122,Z1201,Z1201⟩,⟨(R u44 Z2245 44),Z6976,(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u65 Z450 65),Z5179,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1471,Z6272,Z1471,Z1471⟩,⟨Z2495,Z7148,Z2495,Z2495⟩,Z3465⟩,⟨⟨Z723,(R (R Z5710 u36 36) u100 100),Z723,Z723⟩,⟨(R Z1791 u33 33),Z6559,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R Z2698 u100 100),Z7355,(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3746⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4866 u36 36) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1016,Z6018,Z1016,Z1016⟩,⟨(R Z2105 u33 33),Z6821,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u127 Z3045 127),Z7708,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u86 Z287 86),(R (R (R (R Z5017 u12 12) u36 36) u76 76) u100 100),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1280,Z6156,Z1280,Z1280⟩,⟨Z2338,(R Z7020 u118 118),Z2338,Z2338⟩,(R u127 Z3259 127)⟩,⟨⟨(R u90 Z505 90),Z5261,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z6366 u88 88),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2530 113),(R Z7195 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3547⟩,⟨⟨(R u79 Z752 79),(R (R Z5763 u36 36) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1919 u97 97) u102 102),Z6603,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R u63 Z2814 63),(R Z7505 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4916 u12 12) u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1057 86),Z6051,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u44 Z2137 44),Z6866,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3106,Z7750,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z5053 u12 12) u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1366,(R Z6194 u82 82),Z1366,Z1366⟩,⟨(R u38 Z2365 38),Z7071,(R u38 Z2365 38),(R u38 Z2365 38)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z647 79),(R (R Z5454 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1553,Z6428,Z1553,Z1553⟩,⟨(R u49 Z2596 49),(R Z7231 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3617⟩,⟨⟨(R (R (R Z885 u17 17) u22 22) u26 26),(R (R Z5783 u36 36) u100 100),(R (R (R Z885 u17 17) u22 22) u26 26),(R (R (R Z885 u17 17) u22 22) u26 26)⟩,⟨(R u38 Z1938 38),(R Z6646 u118 118),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2872,(R Z7532 u88 88),Z2872,Z2872⟩,Z3875⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),(R (R Z4954 u12 12) u76 76),(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨Z1154,Z6087,Z1154,Z1154⟩,⟨(R u122 Z2181 122),(R (R Z6915 u82 82) u118 118),(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u127 Z3163 127),(R Z7801 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z401,Z5135,Z401,Z401⟩,⟨(R (R Z1418 u12 12) u26 26),(R (R Z6226 u82 82) u118 118),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨Z2397,Z7118,Z2397,Z2397⟩,Z3352⟩,⟨⟨Z695,Z5591,Z695,Z695⟩,⟨(R Z1654 u88 88),Z6495,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2665,(R (R Z7270 u82 82) u118 118),Z2665,Z2665⟩,Z3665⟩,⟨⟨Z960,Z5879,Z960,Z960⟩,⟨Z2009,Z6721,Z2009,Z2009⟩,⟨Z2912,Z7590,Z2912,Z2912⟩,(R (R Z4744 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4849 u36 36) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z983,Z5991,Z983,Z983⟩,⟨Z2065,(R (R Z6762 u82 82) u118 118),Z2065,Z2065⟩,⟨(R u122 Z3002 122),(R Z7671 u118 118),(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R (R Z5002 u12 12) u36 36) u76 76) u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1205 u22 22),Z6131,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u44 (R (R Z2264 u12 12) u36 36) 44),Z6993,(R u44 (R (R Z2264 u12 12) u36 36) 44),(R u44 (R (R Z2264 u12 12) u36 36) 44)⟩,(R u63 Z3241 63)⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z5188,(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨Z1493,(R Z6287 u118 118),Z1493,Z1493⟩,⟨(R Z2503 u108 108),(R Z7156 u118 118),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3493⟩,⟨⟨(R u15 Z735 15),(R (R Z5715 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1812 u97 97) u100 100),Z6570,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R u49 Z2707 49),(R Z7375 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4893,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1020 u82 82),(R Z6024 u118 118),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2110,Z6829,Z2110,Z2110⟩,⟨(R u127 Z3056 127),Z7719,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z5032 u12 12) u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u122 (R u90 Z1318 90) 122),(R Z6163 u118 118),(R u122 (R u90 Z1318 90) 122),(R u122 (R u90 Z1318 90) 122)⟩,⟨Z2345,(R Z7032 u118 118),Z2345,Z2345⟩,Z3264⟩,⟨⟨(R u79 Z551 79),(R (R Z5270 u36 36) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 Z1532 90),(R Z6374 u88 88),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2541,(R (R Z7205 u82 82) u88 88),Z2541,Z2541⟩,Z3561⟩,⟨⟨(R u15 Z761 15),(R (R Z5769 u36 36) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 Z1925 38),Z6616,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u127 Z2837 127),(R Z7512 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4920 u12 12) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1075 u81 81),Z6062,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2145,Z6890,Z2145,Z2145⟩,⟨Z3115,Z7756,Z3115,Z3115⟩⟩,⟨⟨Z366,Z5058,Z366,Z366⟩,⟨Z1376,(R Z6199 u82 82),Z1376,Z1376⟩,⟨Z2371,(R Z7086 u88 88),Z2371,Z2371⟩,(R u127 Z3296 127)⟩,⟨⟨(R u79 Z658 79),Z5461,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6455,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2610 49),(R Z7241 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3632⟩,⟨⟨(R (R (R Z889 u17 17) u22 22) u26 26),(R (R Z5788 u36 36) u100 100),(R (R (R Z889 u17 17) u22 22) u26 26),(R (R (R Z889 u17 17) u22 22) u26 26)⟩,⟨(R u38 Z1942 38),Z6662,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2882,(R Z7539 u88 88),Z2882,Z2882⟩,Z3881⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4962 u12 12) u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1177 u88 88),Z6091,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2191 44),(R Z6949 u88 88),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3175,(R Z7815 u118 118),Z3175,Z3175⟩⟩,⟨⟨(R Z405 u88 88),Z5145,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u90 Z1424 90),(R Z6240 u88 88),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2401,Z7122,Z2401,Z2401⟩,Z3392⟩,⟨⟨Z708,Z5637,Z708,Z708⟩,⟨Z1712,Z6538,Z1712,Z1712⟩,⟨(R Z2671 u36 36),(R Z7287 u82 82),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3686⟩,⟨⟨(R Z966 u81 81),Z5955,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2024,(R Z6731 u82 82),Z2024,Z2024⟩,⟨(R u49 Z2932 49),Z7633,(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R (R Z4748 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4856,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z987,Z5999,Z987,Z987⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z6794 u88 88),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u122 (R u90 Z3007 90) 122),Z7689,(R u122 (R u90 Z3007 90) 122),(R u122 (R u90 Z3007 90) 122)⟩⟩,⟨⟨Z247,(R (R Z5008 u12 12) u76 76),Z247,Z247⟩,⟨(R (R Z1259 u17 17) u26 26),Z6136,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2295,(R Z6999 u118 118),Z2295,Z2295⟩,(R u127 Z3250 127)⟩,⟨⟨(R Z484 u26 26),Z5210,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1497,Z6311,Z1497,Z1497⟩,⟨(R u49 Z2511 49),(R Z7170 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3512⟩,⟨⟨(R u79 Z744 79),Z5747,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1817 u97 97),Z6579,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2743 113),Z7427,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3764⟩⟩,⟨⟨⟨Z88,(R (R Z4904 u12 12) u76 76),Z88,Z88⟩,⟨Z1037,(R Z6034 u82 82),Z1037,Z1037⟩,⟨Z2122,Z6841,Z2122,Z2122⟩,⟨(R u127 Z3063 127),Z7737,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z5040 u12 12) u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1326 90),(R Z6174 u82 82),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2354,(R Z7042 u82 82),Z2354,Z2354⟩,(R u63 Z3268 63)⟩,⟨⟨(R Z562 u76 76),(R (R Z5274 u36 36) u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u90 Z1538 90),(R Z6390 u88 88),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2547 49),(R (R Z7209 u82 82) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3589⟩,⟨⟨(R u15 Z768 15),(R (R Z5773 u36 36) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u38 Z1930 38),(R Z6624 u118 118),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u127 Z2847 127),(R Z7519 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4926 u12 12) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),Z6068,(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z2167,(R Z6899 u118 118),Z2167,Z2167⟩,⟨(R u63 Z3136 63),(R Z7766 u118 118),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z380,Z5066,Z380,Z380⟩,⟨Z1390,(R Z6207 u82 82),Z1390,Z1390⟩,⟨Z2381,(R (R Z7093 u88 88) u118 118),Z2381,Z2381⟩,(R u127 Z3300 127)⟩,⟨⟨Z671,(R (R Z5469 u36 36) u100 100),Z671,Z671⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6470,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2624 113),(R Z7251 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3641⟩,⟨⟨Z935,Z5835,Z935,Z935⟩,⟨Z1977,Z6690,Z1977,Z1977⟩,⟨Z2891,(R Z7546 u88 88),Z2891,Z2891⟩,(R (R Z4733 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z4979 u12 12) u76 76),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1187,(R Z6103 u82 82),Z1187,Z1187⟩,⟨Z2231,(R Z6955 u88 88),Z2231,Z2231⟩,⟨Z3201,(R Z7840 u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z5150 u36 36) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1433 90),Z6254,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7128,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3417⟩,⟨⟨Z715,Z5661,Z715,Z715⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),Z6543,(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩,⟨Z2684,(R Z7310 u88 88),Z2684,Z2684⟩,Z3706⟩,⟨⟨Z971,(R Z5963 u82 82),Z971,Z971⟩,⟨Z2029,Z6738,Z2029,Z2029⟩,⟨(R u122 (R u113 Z2947 113) 122),Z7645,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩,Z4769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4803 u36 36) u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z976,(R Z5974 u88 88),Z976,Z976⟩,⟨Z2038,(R Z6748 u82 82),Z2038,Z2038⟩,⟨(R u113 Z2958 113),Z7653,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4989 u12 12) u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1192,(R Z6115 u88 88),Z1192,Z1192⟩,⟨(R Z2240 u108 108),Z6972,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u122 Z3222 122)⟩,⟨⟨(R u65 Z446 65),(R (R Z5156 u36 36) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1452,Z6264,Z1452,Z1452⟩,⟨Z2454,Z7134,Z2454,Z2454⟩,Z3458⟩,⟨⟨Z720,Z5704,Z720,Z720⟩,⟨(R (R Z1787 u33 33) u36 36),Z6555,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨Z2695,Z7336,Z2695,Z2695⟩,Z3732⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4863 u36 36) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1004,Z6014,Z1004,Z1004⟩,⟨Z2083,(R (R Z6804 u88 88) u118 118),Z2083,Z2083⟩,⟨(R u122 Z3012 122),(R Z7695 u118 118),(R u122 Z3012 122),(R u122 Z3012 122)⟩⟩,⟨⟨(R u86 Z281 86),(R (R (R (R Z5014 u12 12) u36 36) u76 76) u100 100),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u90 Z1267 90),Z6143,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2328,(R Z7014 u118 118),Z2328,Z2328⟩,(R u127 Z3256 127)⟩,⟨⟨(R u90 Z502 90),(R (R Z5248 u36 36) u100 100),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1510,(R Z6362 u88 88),Z1510,Z1510⟩,⟨(R u113 Z2525 113),(R Z7181 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3542⟩,⟨⟨(R u79 Z749 79),Z5752,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1912,Z6591,Z1912,Z1912⟩,⟨(R u38 Z2767 38),(R Z7502 u88 88),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R (R Z4911 u12 12) u36 36) u76 76) u100 100),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u86 Z1051 86),Z6042,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2134 u97 97),Z6860,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R Z3093 u58 58),Z7745,(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z5049 u12 12) u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1341,(R Z6186 u82 82),Z1341,Z1341⟩,⟨(R u38 Z2362 38),(R Z7050 u82 82),(R u38 Z2362 38),(R u38 Z2362 38)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u15 Z634 15),Z5436,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z6416,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u122 (R u113 Z2575 113) 122),(R Z7227 u82 82),(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,Z3613⟩,⟨⟨(R u79 Z793 79),(R (R Z5779 u36 36) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1935 38),Z6642,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2859,(R Z7527 u88 88),Z2859,Z2859⟩,Z3868⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4935 u12 12) u76 76),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1141,Z6079,Z1141,Z1141⟩,⟨(R u122 Z2172 122),(R Z6909 u82 82),(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u127 Z3153 127),(R Z7780 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z394,Z5101,Z394,Z394⟩,⟨Z1401,(R Z6219 u82 82),Z1401,Z1401⟩,⟨Z2393,Z7112,Z2393,Z2393⟩,Z3324⟩,⟨⟨Z691,Z5504,Z691,Z691⟩,⟨Z1630,(R Z6486 u118 118),Z1630,Z1630⟩,⟨(R u113 Z2636 113),(R Z7265 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3649⟩,⟨⟨Z950,Z5864,Z950,Z950⟩,⟨Z2004,(R Z6714 u82 82),Z2004,Z2004⟩,⟨(R (R Z2909 u88 88) u118 118),(R (R Z7555 u88 88) u118 118),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,(R (R Z4740 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4810,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z980,Z5982,Z980,Z980⟩,⟨(R u38 Z2046 38),(R Z6756 u82 82),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u122 Z2997 122),(R Z7665 u118 118),(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4999 u12 12) u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1202,Z6123,Z1202,Z1202⟩,⟨(R u44 Z2248 44),Z6978,(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R u63 Z3235 63)⟩,⟨⟨(R u65 Z452 65),Z5180,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1478,Z6279,Z1478,Z1478⟩,⟨Z2496,Z7149,Z2496,Z2496⟩,Z3488⟩,⟨⟨(R u15 Z730 15),(R (R Z5712 u36 36) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1808,(R Z6562 u118 118),Z1808,Z1808⟩,⟨(R Z2699 u100 100),Z7359,(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4883,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1017 u82 82) u88 88),Z6019,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R Z2107 u33 33),Z6822,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u127 Z3049 127),(R Z7710 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u86 Z290 86),(R (R (R (R Z5018 u12 12) u36 36) u76 76) u100 100),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R Z1287 u81 81),Z6158,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2342,Z7024,Z2342,Z2342⟩,(R u127 Z3260 127)⟩,⟨⟨(R Z507 u76 76),Z5265,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z6368 u88 88),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2531 113),(R (R Z7202 u82 82) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3553⟩,⟨⟨(R u79 Z754 79),(R (R Z5764 u36 36) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1920 u97 97) u102 102),Z6607,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u63 Z2815 63),(R Z7508 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4917 u12 12) u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 Z1058 86),Z6052,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u44 Z2138 44),(R Z6867 u118 118),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u122 Z3108 122),Z7751,(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨Z349,(R (R Z5054 u12 12) u76 76),Z349,Z349⟩,⟨Z1369,(R Z6195 u82 82),Z1369,Z1369⟩,⟨(R u38 Z2366 38),(R Z7083 u88 88),(R u38 Z2366 38),(R u38 Z2366 38)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u79 Z648 79),Z5457,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6438,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2597 49),(R Z7235 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3618⟩,⟨⟨(R (R (R Z886 u17 17) u22 22) u26 26),(R (R Z5784 u36 36) u100 100),(R (R (R Z886 u17 17) u22 22) u26 26),(R (R (R Z886 u17 17) u22 22) u26 26)⟩,⟨(R u38 Z1939 38),(R Z6647 u118 118),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2875,(R Z7535 u88 88),Z2875,Z2875⟩,Z3878⟩⟩,⟨⟨⟨Z173,(R (R Z4955 u12 12) u76 76),Z173,Z173⟩,⟨Z1167,Z6088,Z1167,Z1167⟩,⟨(R u122 Z2182 122),Z6929,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u127 Z3164 127),(R Z7806 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z402 u88 88),Z5136,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R (R Z1420 u12 12) u26 26),(R (R Z6227 u82 82) u118 118),(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨(R Z2398 u102 102),Z7119,(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3355⟩,⟨⟨Z702,Z5601,Z702,Z702⟩,⟨Z1655,Z6534,Z1655,Z1655⟩,⟨(R Z2668 u36 36),(R Z7274 u82 82),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3677⟩,⟨⟨Z961,Z5890,Z961,Z961⟩,⟨Z2015,Z6723,Z2015,Z2015⟩,⟨(R u49 Z2926 49),Z7591,(R u49 Z2926 49),(R u49 Z2926 49)⟩,(R (R Z4745 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4852,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z984,Z5994,Z984,Z984⟩,⟨Z2066,(R Z6765 u88 88),Z2066,Z2066⟩,⟨(R u122 (R u90 Z3004 90) 122),Z7674,(R u122 (R u90 Z3004 90) 122),(R u122 (R u90 Z3004 90) 122)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z5004 u12 12) u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1208 u22 22),Z6132,(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨(R u44 (R Z2265 u12 12) 44),Z6994,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,(R u63 Z3247 63)⟩,⟨⟨(R Z481 u12 12),Z5189,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1494,(R Z6288 u118 118),Z1494,Z1494⟩,⟨Z2504,Z7159,Z2504,Z2504⟩,Z3495⟩,⟨⟨(R u15 Z741 15),(R (R Z5716 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1813 u97 97) u100 100),Z6571,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u49 Z2719 49),Z7380,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4898,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1021 u88 88),Z6030,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2112,Z6832,Z2112,Z2112⟩,⟨(R u127 Z3057 127),(R Z7728 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z5033 u12 12) u76 76),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u90 Z1320 90),(R Z6164 u118 118),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2347,(R Z7034 u118 118),Z2347,Z2347⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z555 79),(R (R Z5271 u36 36) u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1533 90),(R Z6378 u88 88),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2542 49),(R (R Z7206 u82 82) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3572⟩,⟨⟨(R u15 Z762 15),(R (R Z5770 u36 36) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1927 38),Z6618,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u127 Z2840 127),(R Z7514 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4922 u12 12) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 Z1110 86),Z6063,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u44 Z2147 44),Z6891,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R Z3122 u108 108),(R Z7757 u118 118),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z372,Z5061,Z372,Z372⟩,⟨Z1382,(R Z6200 u82 82),Z1382,Z1382⟩,⟨Z2375,(R Z7088 u88 88),Z2375,Z2375⟩,(R u127 Z3297 127)⟩,⟨⟨(R u79 Z659 79),Z5462,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6460,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2621 113),(R (R Z7246 u82 82) u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3633⟩,⟨⟨Z917,Z5819,Z917,Z917⟩,⟨(R u38 Z1943 38),Z6663,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2883,(R Z7542 u88 88),Z2883,Z2883⟩,Z3882⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4963 u12 12) u76 76),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1179 u88 88),(R Z6094 u118 118),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 Z2198 44),(R Z6950 u88 88),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3177,(R Z7828 u118 118),Z3177,Z3177⟩⟩,⟨⟨Z406,Z5146,Z406,Z406⟩,⟨Z1425,Z6242,Z1425,Z1425⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7124,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3395⟩,⟨⟨Z711,(R (R Z5653 u36 36) u100 100),Z711,Z711⟩,⟨(R (R Z1736 u33 33) u36 36),Z6539,(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,⟨Z2678,(R (R Z7288 u82 82) u118 118),Z2678,Z2678⟩,Z3697⟩,⟨⟨(R Z967 u81 81),Z5958,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2025,(R Z6734 u88 88),Z2025,Z2025⟩,⟨(R u122 (R u113 Z2940 113) 122),Z7637,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩,(R (R Z4749 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4857,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z988,Z6003,Z988,Z988⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z6796 u88 88),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u122 Z3008 122),Z7690,(R u122 Z3008 122),(R u122 Z3008 122)⟩⟩,⟨⟨Z249,(R (R Z5009 u12 12) u76 76),Z249,Z249⟩,⟨(R (R Z1260 u17 17) u26 26),Z6138,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2300,Z7006,Z2300,Z2300⟩,(R u127 Z3251 127)⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z5211,(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨Z1499,Z6318,Z1499,Z1499⟩,⟨(R u49 Z2514 49),(R (R Z7174 u82 82) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3514⟩,⟨⟨(R u79 Z745 79),Z5748,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1871,Z6580,Z1871,Z1871⟩,⟨(R u113 Z2744 113),Z7446,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4906 u12 12) u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1044 u17 17) u22 22),(R Z6035 u82 82),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨Z2125,Z6844,Z2125,Z2125⟩,⟨Z3068,Z7738,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z5043 u12 12) u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u122 (R u90 Z1327 90) 122),(R (R Z6178 u82 82) u88 88),(R u122 (R u90 Z1327 90) 122),(R u122 (R u90 Z1327 90) 122)⟩,⟨(R u38 Z2356 38),(R Z7043 u82 82),(R u38 Z2356 38),(R u38 Z2356 38)⟩,(R u63 Z3269 63)⟩,⟨⟨Z618,(R (R Z5275 u36 36) u100 100),Z618,Z618⟩,⟨(R u90 Z1539 90),(R (R Z6394 u88 88) u118 118),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2548 49),(R (R Z7211 u82 82) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3591⟩,⟨⟨(R u79 Z786 79),(R (R Z5774 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1931 38),Z6631,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z2849 127),(R (R Z7520 u88 88) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3860⟩⟩,⟨⟨⟨Z139,(R (R (R (R Z4927 u12 12) u36 36) u76 76) u100 100),Z139,Z139⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),Z6070,(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨(R u122 Z2168 122),(R Z6901 u82 82),(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u63 Z3137 63),Z7769,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z383,Z5072,Z383,Z383⟩,⟨Z1392,(R Z6210 u82 82),Z1392,Z1392⟩,⟨Z2384,Z7107,Z2384,Z2384⟩,Z3316⟩,⟨⟨Z683,(R (R Z5470 u36 36) u100 100),Z683,Z683⟩,⟨Z1606,Z6471,Z1606,Z1606⟩,⟨(R u113 Z2632 113),(R Z7253 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3642⟩,⟨⟨(R Z938 u17 17),Z5839,(R Z938 u17 17),(R Z938 u17 17)⟩,⟨Z1978,Z6691,Z1978,Z1978⟩,⟨Z2902,(R Z7548 u88 88),Z2902,Z2902⟩,(R (R Z4734 u12 12) u76 76)⟩⟩,⟨⟨⟨Z194,(R (R Z4980 u12 12) u76 76),Z194,Z194⟩,⟨Z1188,Z6106,Z1188,Z1188⟩,⟨Z2235,(R Z6956 u88 88),Z2235,Z2235⟩,⟨(R Z3202 u58 58),(R Z7849 u118 118),(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5151 u36 36) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1435 90),Z6255,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7129,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3418⟩,⟨⟨Z716,(R (R Z5668 u36 36) u100 100),Z716,Z716⟩,⟨(R (R Z1762 u97 97) u100 100),Z6546,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨Z2686,(R Z7313 u88 88),Z2686,Z2686⟩,Z3725⟩,⟨⟨Z972,(R Z5964 u82 82),Z972,Z972⟩,⟨Z2030,Z6741,Z2030,Z2030⟩,⟨(R u113 Z2952 113),Z7646,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4773⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26691 ok26691)
