import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s38173 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227907) (lf 1044909887320621064) (lf 57349)) (node (lf 1269911) (lf 1008898686447255592) (lf 1098976173398556722) (lf 1269911)) (node (lf 7047094343) (lf 1080969474155085852) (lf 7047094343) (lf 7047094343)) (node (lf 15638257863) (lf 860280997248581652) (lf 15638257863) (lf 15638257863))) (node (node (lf 756683911430455428) (lf 3227955) (lf 990873288056373268) (lf 756683911430455428)) (node (lf 57727112241161) (lf 981897979403911246) (lf 8117540281008563880010) (lf 57727112241161)) (node (lf 62128917192721) (lf 9297978763947629002798) (lf 62128917192721) (lf 62128917192721)) (node (lf 2072813) (lf 990896932791222314) (lf 2072813) (lf 2072813))) (node (node (lf 44531361882121) (lf 3244381) (lf 127550328537124) (lf 44531361882121)) (node (lf 11216124826914795094032) (lf 8264898028930557345808) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 66526426882073) (lf 1080977173152399438) (lf 66526426882073) (lf 66526426882073)) (node (lf 1135043461982863588) (lf 1044957722384859206) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 84628054144109948558278664) (lf 105564056190992) (lf 93462246850602) (lf 84628054144109948558278664)) (node (lf 138001260109995) (lf 1116985074618007576) (lf 138001260109995) (lf 138001260109995)) (node (lf 1843423) (lf 9150666047623862812768) (lf 1843423) (lf 1843423)) (node (lf 68727329235005) (lf 8707529810309797806088) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1597575) (lf 3178773) (lf 666609713080860684) (lf 1597575)) (node (lf 12953329821) (lf 1135002774548742190) (lf 115454224498744) (lf 12953329821)) (node (lf 1663051) (lf 6715398561528040243240) (lf 1663051) (lf 1663051)) (node (lf 132506789404841) (lf 1062954525352886292) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11476885643) (lf 3350935) (lf 8117414150532183326740) (lf 11476885643)) (node (lf 127554691580040) (lf 136352529055828) (lf 9002984000946279481426) (lf 127554691580040)) (node (lf 5973385299) (lf 8855364992568851546158) (lf 5973385299) (lf 5973385299)) (node (lf 16040714415) (lf 115455096930352) (lf 16040714415) (lf 16040714415))) (node (node (lf 1204243) (lf 3195245) (lf 972886377069330468) (lf 1204243)) (node (lf 8929061901273685835922) (lf 8264961079325340647440) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16644776150) (lf 1117012567241195610) (lf 16644776150) (lf 16644776150)) (node (lf 16577781975) (lf 127556167467088) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698111123) (lf 1135014318145765392) (lf 1098971775352045610) (lf 14698111123)) (node (lf 12685107357) (lf 117660629778456) (lf 12685107357) (lf 12685107357)) (node (lf 1153045214564941984) (lf 74773166325768) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304224522429) (lf 6936723444023752441864) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 172037) (lf 3359007) (lf 76971183112204) (lf 172037)) (node (lf 10773348921001831055364) (lf 927848738104918074) (lf 1099008059235991608) (lf 10773348921001831055364)) (node (lf 15906463885) (lf 9150422822457658785832) (lf 15906463885) (lf 15906463885)) (node (lf 7181262891) (lf 115455096930340) (lf 7181262891) (lf 7181262891))) (node (node (lf 9731940485) (lf 3260747) (lf 7969939277134040809492) (lf 9731940485)) (node (lf 12684976269) (lf 1080987068958376032) (lf 12684976269) (lf 12684976269)) (node (lf 6241820693) (lf 927847088569040950) (lf 6241820693) (lf 6241820693)) (node (lf 1153054011731837160) (lf 1044940128856637490) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1220629) (lf 3309941) (lf 1098997064119549988) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 8855364976076177129488) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191345281055680184474) (lf 9298140911126400680014) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905775456473) (lf 990910671653404760) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 103914386186389) (lf 131954482479128) (lf 972880879511109680) (lf 103914386186389)) (node (lf 516151) (lf 1117010363385823256) (lf 516151) (lf 516151)) (node (lf 1892547) (lf 1004423672310235144) (lf 1892547) (lf 1892547)) (node (lf 2105591) (lf 1044909887320358920) (lf 2105591) (lf 2105591)))) (node (node (node (lf 11208351879) (lf 3424553) (lf 990873288056274964) (lf 11208351879)) (node (lf 127005875364007) (lf 117660831973462) (lf 1044943972181082182) (lf 127005875364007)) (node (lf 131405532717199) (lf 1080956277062533160) (lf 131405532717199) (lf 131405532717199)) (node (lf 1639371844329750628) (lf 91265841102886) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 5301723143) (lf 3342675) (lf 972868784883023908) (lf 5301723143)) (node (lf 91277957943850287122169870) (lf 1008885487810838544) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 135804116164807) (lf 981890284366020666) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315731) (lf 134153237332024) (lf 16846315731) (lf 16846315731))) (node (node (lf 1677910035) (lf 3359103) (lf 1062940778772693030) (lf 1677910035)) (node (lf 11511308765289750265880) (lf 9150666003643397701648) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 12839366271999406669852) (lf 1135030259721961556) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8255135803) (lf 630578717038575624) (lf 8255135803) (lf 8255135803))) (node (node (lf 8117414155484147122316) (lf 981874339434151964) (lf 990907372917112880) (lf 8117414155484147122316)) (node (lf 5839118407) (lf 8855193845887406506012) (lf 5839118407) (lf 5839118407)) (node (lf 7315693605) (lf 891789698409218060) (lf 7315693605) (lf 7315693605)) (node (lf 8658034785) (lf 7969840191345168711688) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 90119) (lf 3293443) (lf 8117513223126915891208) (lf 90119)) (node (lf 1237135) (lf 1116985074618007587) (lf 990895278289027128) (lf 1237135)) (node (lf 7047012361) (lf 8265069172313467502620) (lf 7047012361) (lf 7047012361)) (node (lf 16577781959) (lf 846758100181942292) (lf 16577781959) (lf 16577781959))) (node (node (lf 1138699) (lf 3424567) (lf 891794094777892884) (lf 1138699)) (node (lf 31338833158153) (lf 1080977173353726030) (lf 1062964968028782672) (lf 31338833158153)) (node (lf 12470512453668972429395) (lf 9150422825756193669166) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 7584211023) (lf 1098983323848310826) (lf 7584211023) (lf 7584211023))) (node (node (lf 82209907356971112272592904) (lf 3408225) (lf 103358120001572) (lf 82209907356971112272592904)) (node (lf 11289668611578869858322) (lf 6715398548333900709904) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 8120901717) (lf 119859653066836) (lf 8120901717) (lf 8120901717)) (node (lf 8121147479) (lf 972888583004946506) (lf 8121147479) (lf 8121147479))) (node (node (lf 84628054252200188107194376) (lf 89619862028304) (lf 8117369126630537445418) (lf 84628054252200188107194376)) (node (lf 9224227824150620029082) (lf 105564793585688) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843297) (lf 105013293342740) (lf 1843297) (lf 1843297)) (node (lf 114852675792889672658288700) (lf 74770549080072) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1335443) (lf 3375385) (lf 9002677717688710758412) (lf 1335443)) (node (lf 15101075617) (lf 105565331415094) (lf 134148203872312) (lf 15101075617)) (node (lf 1486237360290619402) (lf 8264925063722461151272) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 136904835899561) (lf 105014769303588) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1155085) (lf 3227973) (lf 7969885233938512265236) (lf 1155085)) (node (lf 32438747488267) (lf 1080981569252753494) (lf 8560280160873489334360) (lf 32438747488267)) (node (lf 64327672045651) (lf 1080959575597416494) (lf 64327672045651) (lf 64327672045651)) (node (lf 62129722695761) (lf 120952655151152) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3422740499) (lf 3342701) (lf 972888576092618788) (lf 3422740499)) (node (lf 16443220117) (lf 8855274904083629555728) (lf 16443220117) (lf 16443220117)) (node (lf 51133398278219) (lf 1135030264285593696) (lf 51133398278219) (lf 51133398278219)) (node (lf 66528440393785) (lf 134148203995216) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 8043618171440365453450) (lf 107214597963800) (lf 972875381952888880) (lf 8043618171440365453450)) (node (lf 139100906021021) (lf 136352327729176) (lf 139100906021021) (lf 139100906021021)) (node (lf 942181) (lf 860290892048072712) (lf 942181) (lf 942181)) (node (lf 9445872513900345131228) (lf 765686706665242632) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 10000375941) (lf 3490079) (lf 8560181039900245147660) (lf 10000375941)) (node (lf 30239724216359) (lf 981891933633462330) (lf 909830484191166524) (lf 30239724216359)) (node (lf 15839346828) (lf 981890283158061096) (lf 15839346828) (lf 15839346828)) (node (lf 15906726059) (lf 127556167467044) (lf 15906726059) (lf 15906726059))) (node (node (lf 10537246853) (lf 3408207) (lf 9002956945263654748180) (lf 10537246853)) (node (lf 12617859212) (lf 1117024662070427760) (lf 12617859212) (lf 12617859212)) (node (lf 1761367) (lf 1008911881861857334) (lf 1761367) (lf 1761367)) (node (lf 140753663525096) (lf 105015977410616) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 15944596496389) (lf 3424633) (lf 1099008059235991588) (lf 15944596496389)) (node (lf 135801968418983) (lf 1008885487811330064) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810525) (lf 9150666037728258162766) (lf 1810525) (lf 1810525)) (node (lf 141303956185305) (lf 1062968266563772504) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 103914654638229) (lf 756694358065217564) (lf 972886377069330480) (lf 103914654638229)) (node (lf 1564855) (lf 1135026961187029016) (lf 1564855) (lf 1564855)) (node (lf 1925283) (lf 1062924286098661384) (lf 1925283) (lf 1925283)) (node (lf 2056431) (lf 846751500763332616) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13356032135) (lf 3260715) (lf 6936723450620822208532) (lf 13356032135)) (node (lf 8486322021408760414342) (lf 123158390112352) (lf 8117513257211776352326) (lf 8486322021408760414342)) (node (lf 1071978770998050958) (lf 8855446054063609479208) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 139104396091627) (lf 990896932522786854) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11745239183) (lf 3408215) (lf 846770192460890148) (lf 11745239183)) (node (lf 131403384971431) (lf 6198808649475800924176) (lf 131403384971431) (lf 131403384971431)) (node (lf 9076798002144061571222) (lf 1135012671696896058) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007157) (lf 972882535489667132) (lf 2007157) (lf 2007157))) (node (node (lf 3691175955) (lf 3506559) (lf 7305757421183091310630) (lf 3691175955)) (node (lf 32439015923739) (lf 105563585478680) (lf 32439015923739) (lf 32439015923739)) (node (lf 16980353243) (lf 8855419057754612645974) (lf 16980353243) (lf 16980353243)) (node (lf 16980598971) (lf 8559919828922833928200) (lf 16980598971) (lf 16980598971))) (node (node (lf 778273) (lf 1080971123422527516) (lf 990910671452045360) (lf 778273)) (node (lf 127008023109831) (lf 864786796436111388) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906709733) (lf 945832893937762316) (lf 15906709733) (lf 15906709733)) (node (lf 17249050849) (lf 7453376393276635529224) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1106053) (lf 3178765) (lf 8560262102494514708488) (lf 1106053)) (node (lf 1318945) (lf 837765199141748782) (lf 108857020432440) (lf 1318945)) (node (lf 860249) (lf 1134992876326518812) (lf 860249) (lf 860249)) (node (lf 1908841) (lf 945860935041040404) (lf 1908841) (lf 1908841))) (node (node (lf 5033287691) (lf 3277113) (lf 990873288056438804) (lf 5033287691)) (node (lf 57728186064937) (lf 1135020368882270286) (lf 1062968266563715152) (lf 57728186064937)) (node (lf 12470512453668972421138) (lf 963875885051199534) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 16175194347) (lf 105015977410608) (lf 16175194347) (lf 16175194347))) (node (node (lf 79724190736521) (lf 3514795) (lf 118753161838628) (lf 79724190736521)) (node (lf 12550856883) (lf 7895990169053459496976) (lf 12550856883) (lf 12550856883)) (node (lf 6510288921) (lf 138551351017556) (lf 6510288921) (lf 6510288921)) (node (lf 7986798647) (lf 1098989367538212938) (lf 7986798647) (lf 7986798647))) (node (node (lf 3959660571) (lf 981874338628845584) (lf 8117414162626811232298) (lf 3959660571)) (node (lf 68723570860061) (lf 1116988373152940056) (lf 68723570860061) (lf 68723570860061)) (node (lf 106390194929471084095471648) (lf 115461539487826) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 139105067245789) (lf 945830694041714696) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 872488965) (lf 3490073) (lf 945832893064970252) (lf 872488965)) (node (lf 319523) (lf 100066497560630) (lf 1098993765584617528) (lf 319523)) (node (lf 14698537163) (lf 864791195287994408) (lf 14698537163) (lf 14698537163)) (node (lf 1080992019110461608) (lf 105015977410596) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1206980094170578948) (lf 3162439) (lf 9002902902068126203924) (lf 1206980094170578948)) (node (lf 12550791339) (lf 1135024764781297750) (lf 9003056064037875679324) (lf 12550791339)) (node (lf 64327135158293) (lf 9150593962542034059310) (lf 64327135158293) (lf 64327135158293)) (node (lf 62129454063665) (lf 134148203995184) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013707411) (lf 3441009) (lf 127550328799268) (lf 12013707411)) (node (lf 16376021140) (lf 981890281547448336) (lf 16376021140) (lf 16376021140)) (node (lf 138003542139091) (lf 981897974504915022) (lf 138003542139091) (lf 138003542139091)) (node (lf 66527500640313) (lf 990907373118521426) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 51131384569877) (lf 13087801368) (lf 5369167920) (lf 51131384569877)) (node (lf 12953559197) (lf 117653516222488) (lf 12953559197) (lf 12953559197)) (node (lf 13060808272824844976162) (lf 105012487913480) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 9445872510601273245884) (lf 801715503818473480) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 4764803079) (lf 3227941) (lf 8117540246923703418892) (lf 4764803079)) (node (lf 88859811084653856798556166) (lf 1080971125435793466) (lf 1044938474622943292) (lf 88859811084653856798556166)) (node (lf 1695823) (lf 1135012670488936488) (lf 1695823) (lf 1695823)) (node (lf 16846250155) (lf 134148203995172) (lf 16846250155) (lf 16846250155))) (node (node (lf 1171471) (lf 3539279) (lf 8707854076080038838292) (lf 1171471)) (node (lf 129754989936780) (lf 756683904919994384) (lf 129754989936780) (lf 129754989936780)) (node (lf 103366625961301253300994070) (lf 981884780365381686) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986896947) (lf 115461539381304) (lf 7986896947) (lf 7986896947))) (node (node (lf 10182981046451145187346) (lf 3219847) (lf 801731996492890150) (lf 10182981046451145187346)) (node (lf 1107989974220161174) (lf 8043744265628499492880) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 68725718605909) (lf 1080981565829988436) (lf 68725718605909) (lf 68725718605909)) (node (lf 1121531563521933528) (lf 1044956066809110620) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 103914386137229) (lf 878301993364799516) (lf 972888576092618800) (lf 103914386137229)) (node (lf 1153027620231151776) (lf 1117024657037197336) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 8929278100447367282850) (lf 105012755988492) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1958111) (lf 972852292208754696) (lf 1958111) (lf 1958111)))) (node (node (node (lf 22541666230281) (lf 3457327) (lf 765693305882492948) (lf 22541666230281)) (node (lf 31338833174565) (lf 136352328081528) (lf 9002983994349209714758) (lf 31338833174565)) (node (lf 7583965263) (lf 9298239969427482083368) (lf 7583965263) (lf 7583965263)) (node (lf 1941739) (lf 1098969576328912934) (lf 1941739) (lf 1941739))) (node (node (lf 11745222791) (lf 3211609) (lf 3758489636) (lf 11745222791)) (node (lf 1071961176664227982) (lf 8264843985735028801552) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53332287348821) (lf 1080966172667183162) (lf 53332287348821) (lf 53332287348821)) (node (lf 13724918087124272316500) (lf 122608834707526) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12282159239) (lf 878287698908119056) (lf 8707773021182350671910) (lf 12282159239)) (node (lf 94905178124558541550665754) (lf 1134992876326060056) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103322218653) (lf 9150593984532266614870) (lf 139103322218653) (lf 139103322218653)) (node (lf 16846250171) (lf 666607515399782408) (lf 16846250171) (lf 16846250171))) (node (node (lf 188431) (lf 783718697226534947) (lf 1062970465587003440) (lf 188431)) (node (lf 1035941177349128326) (lf 864791194482688028) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7047274567) (lf 1044940126306500620) (lf 7047274567) (lf 7047274567)) (node (lf 17249018049) (lf 8117459179931387346952) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 1597573) (lf 3375377) (lf 8707854069482969071624) (lf 1597573)) (node (lf 2214797329) (lf 1008901984982138926) (lf 1062958370958917688) (lf 2214797329)) (node (lf 5973352457) (lf 9150566931048665137180) (lf 5973352457) (lf 5973352457)) (node (lf 7584161833) (lf 990896931314827284) (lf 7584161833) (lf 7584161833))) (node (node (lf 11476770955) (lf 3440955) (lf 7453331363877431509012) (lf 11476770955)) (node (lf 128104447402121) (lf 123156241842260) (lf 1098999263142838352) (lf 128104447402121)) (node (lf 1089990970954113218) (lf 1116998272382074926) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16040943823) (lf 111057050353712) (lf 16040943823) (lf 16040943823))) (node (node (lf 79724123619464) (lf 3309923) (lf 134148203675684) (lf 79724123619464)) (node (lf 16308986035) (lf 9297942718657935556624) (lf 16308986035) (lf 16308986035)) (node (lf 136904298930391) (lf 1117010368217940054) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712130775) (lf 118753631862864) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537361547) (lf 1080953530431176720) (lf 972870983906623530) (lf 10537361547)) (node (lf 12953559227) (lf 105565598990360) (lf 12953559227) (lf 12953559227)) (node (lf 141302345474209) (lf 134153237332063) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304224719085) (lf 1062924286098178056) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1409392645) (lf 3440925) (lf 76971183046668) (lf 1409392645)) (node (lf 1400995) (lf 1135014320695902262) (lf 1098997064119550008) (lf 1400995)) (node (lf 14698504331) (lf 8855256902879259574312) (lf 14698504331) (lf 14698504331)) (node (lf 1925227) (lf 111057050353700) (lf 1925227) (lf 1925227))) (node (node (lf 9731940491) (lf 3424585) (lf 972858889278717972) (lf 9731940491)) (node (lf 15772115115) (lf 1080983768276009050) (lf 15772115115) (lf 15772115115)) (node (lf 7852466261) (lf 9298276001523035996206) (lf 7852466261) (lf 7852466261)) (node (lf 111225898279995991730552880) (lf 945860937054306354) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 12013756563) (lf 3539313) (lf 1098993765584617508) (lf 12013756563)) (node (lf 31339772796967) (lf 1135012668878323728) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139035) (lf 8043744299713359953998) (lf 138003542139035) (lf 138003542139035)) (node (lf 113643749955258445145505848) (lf 1062964968028889170) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 85837127663781805736280084) (lf 117658683621400) (lf 127550328602672) (lf 85837127663781805736280084)) (node (lf 2072765) (lf 136347495596056) (lf 2072765) (lf 2072765)) (node (lf 1876163) (lf 972852292678778888) (lf 1876163) (lf 1876163)) (node (lf 974959) (lf 74772159791112) (lf 974959) (lf 974959)))) (node (node (node (lf 9597689991) (lf 3162407) (lf 846758097832935444) (lf 9597689991)) (node (lf 127005338443943) (lf 113262785462350) (lf 7748542346939895201862) (lf 127005338443943)) (node (lf 100949364644900102929465358) (lf 8855364989270316662824) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727060930667) (lf 105014500982822) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5301739535) (lf 3195219) (lf 91262686642212) (lf 5301739535)) (node (lf 26941189349391) (lf 105562780139536) (lf 26941189349391) (lf 26941189349391)) (node (lf 135804250415315) (lf 8855446061760190873654) (lf 135804250415315) (lf 135804250415315)) (node (lf 16443662547) (lf 120952453587000) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537312403) (lf 3441021) (lf 945847186716229670) (lf 10537312403)) (node (lf 66524279136297) (lf 9298140877041540218896) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332555767837) (lf 1117012562409111636) (lf 53332555767837) (lf 53332555767837)) (node (lf 8389615723) (lf 1099005865245966440) (lf 8389615723) (lf 8389615723))) (node (node (lf 6936696433977169445004) (lf 927848736091652124) (lf 127550328799280) (lf 6936696433977169445004)) (node (lf 1728707) (lf 7600815248872875294748) (lf 1728707) (lf 1728707)) (node (lf 860261) (lf 105012756086796) (lf 860261) (lf 860261)) (node (lf 8658067577) (lf 1098953083654176776) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 92918464454791) (lf 3244337) (lf 891794094777827348) (lf 92918464454791)) (node (lf 26940786663433) (lf 113260637093966) (lf 972888576092667978) (lf 26940786663433)) (node (lf 62127843434513) (lf 819750795330633774) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980517101) (lf 93464864358442) (lf 16980517101) (lf 16980517101))) (node (node (lf 1187857) (lf 3473755) (lf 5369102372) (lf 1187857)) (node (lf 62125695688721) (lf 6862945479326081286160) (lf 62125695688721) (lf 62125695688721)) (node (lf 66526963769431) (lf 113262583251022) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980549875) (lf 990900776048754758) (lf 16980549875) (lf 16980549875))) (node (node (lf 31337759285257) (lf 819744752043212816) (lf 1098969576328790054) (lf 31337759285257)) (node (lf 138001394393267) (lf 105564390883352) (lf 138001394393267) (lf 138001394393267)) (node (lf 794719) (lf 9298167939321234718810) (lf 794719) (lf 794719)) (node (lf 68727732084845) (lf 7748299118475156291592) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1319063) (lf 105564391890984) (lf 1099008059235991600) (lf 1319063)) (node (lf 729159) (lf 105563585937436) (lf 729159) (lf 729159)) (node (lf 7986798631) (lf 105013292859412) (lf 7986798631) (lf 7986798631)) (node (lf 9482761497348356702400) (lf 909801896888844296) (lf 9482761497348356702400) (lf 9482761497348356702400)))))) (node (node (node (node (node (lf 90117) (lf 3252619) (lf 1062924286098538504) (lf 90117)) (node (lf 1269903) (lf 1008913530189774888) (lf 9003056040948131495986) (lf 1269903)) (node (lf 5436399625) (lf 1116998271174115356) (lf 5436399625) (lf 5436399625)) (node (lf 15638257831) (lf 105013292957716) (lf 15638257831) (lf 15638257831))) (node (node (lf 92368171745412) (lf 3277107) (lf 1062930883168043028) (lf 92368171745412)) (node (lf 31339370061861) (lf 1008919577168183374) (lf 9002983996548232970314) (lf 31339370061861)) (node (lf 12396716473473078771728) (lf 864793394713935918) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1957999) (lf 1044940128319766570) (lf 1957999) (lf 1957999))) (node (node (lf 44533509398541) (lf 3277149) (lf 129749620228132) (lf 44533509398541)) (node (lf 1369155862660448272) (lf 8855193839290336739344) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 6510288981) (lf 1117005970171428942) (lf 6510288981) (lf 6510288981)) (node (lf 2023543) (lf 1062958370959122502) (lf 2023543) (lf 2023543))) (node (node (lf 84628054252200188107210772) (lf 107215269789712) (lf 93463857463338) (lf 84628054252200188107210772)) (node (lf 138001260044443) (lf 1134999473395925016) (lf 138001260044443) (lf 138001260044443)) (node (lf 1827035) (lf 9298240000213807661152) (lf 1827035) (lf 1827035)) (node (lf 68726792364093) (lf 9002677715489687502856) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1204363) (lf 3277077) (lf 666609714423037964) (lf 1204363)) (node (lf 15100813469) (lf 837769597188259894) (lf 118753162035256) (lf 15100813469)) (node (lf 58829979639883) (lf 6862972514117985091624) (lf 58829979639883) (lf 58829979639883)) (node (lf 136904835915945) (lf 1098983322371915796) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 13624369291) (lf 3547567) (lf 8560136008302017871892) (lf 13624369291)) (node (lf 127554691580040) (lf 138551552344148) (lf 8707854110164899299410) (lf 127554691580040)) (node (lf 64327403610195) (lf 9150512897748741242926) (lf 64327403610195) (lf 64327403610195)) (node (lf 8855513644349823500462) (lf 118760074313776) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1543675923) (lf 3244397) (lf 1044943972181000228) (lf 1543675923)) (node (lf 12685041813) (lf 8855256889685120040976) (lf 12685041813) (lf 12685041813)) (node (lf 136354476007638) (lf 1135026965750710362) (lf 136354476007638) (lf 136354476007638)) (node (lf 16577781943) (lf 127550328922192) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550627467) (lf 107212852920344) (lf 9003001993354556440618) (lf 12550627467)) (node (lf 16980091067) (lf 119859653066776) (lf 16980091067) (lf 16980091067)) (node (lf 1153045214564909216) (lf 860278797419986952) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 139104664527069) (lf 7305658325498614562824) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 303109) (lf 3408159) (lf 972854491232010252) (lf 303109)) (node (lf 10773348921001831055364) (lf 102265520816186) (lf 891816085681651772) (lf 10773348921001831055364)) (node (lf 15906611341) (lf 927847087629516840) (lf 15906611341) (lf 15906611341)) (node (lf 16040960235) (lf 118760074313764) (lf 16040960235) (lf 16040960235))) (node (node (lf 10537279629) (lf 3293515) (lf 8117513229723985657876) (lf 10537279629)) (node (lf 15906349227) (lf 1117015863829921888) (lf 15906349227) (lf 15906349227)) (node (lf 64327672045589) (lf 105565330767926) (lf 64327672045589) (lf 64327672045589)) (node (lf 132507124990184) (lf 1044932977064927282) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 15944596496403) (lf 3342709) (lf 1098999263142838308) (lf 15944596496403)) (node (lf 93696104730989123407757334) (lf 9150512881256066826256) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675162) (lf 8855446074954330406990) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141303956283625) (lf 1044953867785855064) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 121506572230805) (lf 136350381572120) (lf 990895278289027120) (lf 121506572230805)) (node (lf 516143) (lf 1008926169741606936) (lf 516143) (lf 516143)) (node (lf 1892515) (lf 1044940126038065160) (lf 1892515) (lf 1892515)) (node (lf 2105583) (lf 1062924286098276360) (lf 2105583) (lf 2105583)))) (node (node (node (lf 13355835527) (lf 3162411) (lf 1044916484390027284) (lf 13355835527)) (node (lf 6715398561535624495238) (lf 119859653664858) (lf 1062958370958999622) (lf 6715398561535624495238)) (node (lf 131405532684431) (lf 1134999473396285480) (lf 131405532684431) (lf 131405532684431)) (node (lf 1639378441600868458) (lf 945860936248999974) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 5301985295) (lf 3375445) (lf 1044926379994693668) (lf 5301985295)) (node (lf 91277957943850287122137102) (lf 1080943082922508304) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 118211661586583) (lf 1008911882130292794) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846315699) (lf 134148203995192) (lf 16846315699) (lf 16846315699))) (node (node (lf 1677910023) (lf 3383707) (lf 91264834273318) (lf 1677910023)) (node (lf 1405189058262794264) (lf 9298239956233342550032) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 15101305051) (lf 1117024657037197396) (lf 15101305051) (lf 15101305051)) (node (lf 16980599027) (lf 630578718380752904) (lf 16980599027) (lf 16980599027))) (node (node (lf 8117414157133615890572) (lf 981891931620196380) (lf 1044950569250865200) (lf 8117414157133615890572)) (node (lf 6912860231) (lf 9150341751067296202780) (lf 6912860231) (lf 6912860231)) (node (lf 958565) (lf 909832137485139980) (lf 958565) (lf 958565)) (node (lf 8657969249) (lf 8117414143935113560072) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 155655) (lf 3318163) (lf 8560235080896750436360) (lf 155655)) (node (lf 1564823) (lf 1134999476013858856) (lf 1044938474622779448) (lf 1564823)) (node (lf 729169) (lf 981870486714220572) (lf 729169) (lf 729169)) (node (lf 16577781927) (lf 891794096455729172) (lf 16577781927) (lf 16577781927))) (node (node (lf 1006739467) (lf 3506487) (lf 81369229623316) (lf 1006739467)) (node (lf 57728185999397) (lf 1117005968225271886) (lf 1098993765584617552) (lf 57728185999397)) (node (lf 12470404365078758055954) (lf 9297996778346138517550) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 7584210991) (lf 1098971775352168490) (lf 7584210991) (lf 7584210991))) (node (node (lf 82209907429036952849072140) (lf 3440993) (lf 108856349229092) (lf 82209907429036952849072140)) (node (lf 11289920815357227327522) (lf 6862972500923845558288) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 5973385241) (lf 123158187999316) (lf 5973385241) (lf 5973385241)) (node (lf 8121147447) (lf 972888576562495562) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269787) (lf 107212048072720) (lf 891806189405798442) (lf 1269787)) (node (lf 9224227824150619963546) (lf 95663149137944) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 106390194929471084095537232) (lf 105014501302310) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 114852675792889672121417788) (lf 846751500763168776) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1597587) (lf 3408153) (lf 76969035464716) (lf 1597587)) (node (lf 1008911880453062800) (lf 107215270101046) (lf 972892974139195448) (lf 1008911880453062800)) (node (lf 1486246156383641610) (lf 8855220874082240544808) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 136905372803241) (lf 12818186276) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 15944059559947) (lf 3260741) (lf 8117459186528457113620) (lf 15944059559947)) (node (lf 58827831894059) (lf 1080981571400237142) (lf 8707854113463434182744) (lf 58827831894059)) (node (lf 51132995624981) (lf 1116988373153251374) (lf 51132995624981) (lf 51132995624981)) (node (lf 62129722695729) (lf 127556167467056) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5570453523) (lf 3285391) (lf 115454224498724) (lf 5570453523)) (node (lf 12617924756) (lf 927847086018904080) (lf 12617924756) (lf 12617924756)) (node (lf 104576584825608357357961242) (lf 1117024661869101168) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66528306077785) (lf 972892981051457618) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1286173) (lf 107214866432024) (lf 103358120001584) (lf 1286173)) (node (lf 1581245) (lf 138551351017496) (lf 1581245) (lf 1581245)) (node (lf 876647) (lf 891817738707189768) (lf 876647) (lf 876647)) (node (lf 9445872513900345131196) (lf 765686707202113544) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 81373256810629) (lf 3522847) (lf 972854491232206860) (lf 81373256810629)) (node (lf 56628540203047) (lf 1008908582051905594) (lf 7969903270327254335548) (lf 56628540203047)) (node (lf 129757137682572) (lf 1008911880922333224) (lf 129757137682572) (lf 129757137682572)) (node (lf 16040943819) (lf 129755190755364) (lf 16040943819) (lf 16040943819))) (node (node (lf 10537246853) (lf 3440975) (lf 8117540251321749930004) (lf 10537246853)) (node (lf 15839232170) (lf 1135039058432458864) (lf 15839232170) (lf 15839232170)) (node (lf 65426781003847) (lf 1080969475899916342) (lf 65426781003847) (lf 65426781003847)) (node (lf 1990771) (lf 108858027065400) (lf 1990771) (lf 1990771))) (node (node (lf 46731190542357) (lf 3449251) (lf 765703199339659302) (lf 46731190542357)) (node (lf 135801968320663) (lf 1080943082922999824) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332555817045) (lf 9298239990318203011150) (lf 53332555817045) (lf 53332555817045)) (node (lf 9445854497302812360920) (lf 1098997069152944216) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 121506840682645) (lf 878294296783290396) (lf 1044943972181000240) (lf 121506840682645)) (node (lf 1564847) (lf 1080987063388209176) (lf 1564847) (lf 1564847)) (node (lf 1990851) (lf 1098953083654496264) (lf 1990851) (lf 1990851)) (node (lf 2056383) (lf 891787497708126216) (lf 2056383) (lf 2056383)))) (node (node (node (lf 7305658333200028598407) (lf 3309867) (lf 747678907372978196) (lf 7305658333200028598407)) (node (lf 8486322024707295297670) (lf 131954281570416) (lf 8117540278809540624454) (lf 8486322024707295297670)) (node (lf 1071978770998018190) (lf 9150593959243499175976) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175177963) (lf 1044940128051331110) (lf 16175177963) (lf 16175177963))) (node (node (lf 13892722831) (lf 3424599) (lf 93463857414180) (lf 13892722831)) (node (lf 855780147877691534) (lf 6420169578360718196752) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9076798002144061472918) (lf 8265069188806141919290) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727329415253) (lf 909835982755938374) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5838921751) (lf 3539327) (lf 7453331373773036159014) (lf 5838921751)) (node (lf 67623924949035) (lf 85767544340504) (lf 67623924949035) (lf 67623924949035)) (node (lf 14832853149) (lf 9150566962934502342742) (lf 14832853149) (lf 14832853149)) (node (lf 16846315739) (lf 9002641686692668473352) (lf 16846315739) (lf 16846315739))) (node (node (lf 221207) (lf 1116999920441557020) (lf 1044953867785797680) (lf 221207)) (node (lf 118211393151111) (lf 8264925057125391384604) (lf 118211393151111) (lf 118211393151111)) (node (lf 16443580645) (lf 972882532268441612) (lf 16443580645) (lf 16443580645)) (node (lf 17249050817) (lf 891787498379329544) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 1138821) (lf 3244301) (lf 8707836055084459556872) (lf 1138821)) (node (lf 2214830105) (lf 105564793585699) (lf 972886377069330488) (lf 2214830105)) (node (lf 729097) (lf 8043744272225569259548) (lf 729097) (lf 729097)) (node (lf 66528037642341) (lf 945837291984273428) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5033517067) (lf 3326265) (lf 1044916484390191124) (lf 5033517067)) (node (lf 57727649128457) (lf 117658683621460) (lf 1098997064119550032) (lf 57727649128457)) (node (lf 133605361377491) (lf 981890283560714286) (lf 133605361377491) (lf 133605361377491)) (node (lf 16175194343) (lf 108864469516336) (lf 16175194343) (lf 16175194343))) (node (node (lf 88520417976457) (lf 3539297) (lf 120952453529636) (lf 88520417976457)) (node (lf 12282388627) (lf 8264925050528321617936) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769369) (lf 981902379396579414) (lf 66526963769369) (lf 66526963769369)) (node (lf 7986667575) (lf 115461539381328) (lf 7986667575) (lf 7986667575))) (node (node (lf 6107144219) (lf 981891930814890000) (lf 891806190077001770) (lf 6107144219)) (node (lf 173726931304476) (lf 1135002771930857496) (lf 173726931304476) (lf 173726931304476)) (node (lf 106390194929471083827036192) (lf 118760074371160) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 139105067245757) (lf 972852292208590856) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1409359877) (lf 3522841) (lf 972854491231846412) (lf 1409359877)) (node (lf 352291) (lf 1008913531129298998) (lf 990910671452045368) (lf 352291)) (node (lf 15772278987) (lf 7600878305864728363048) (lf 15772278987) (lf 15772278987)) (node (lf 1117020816129425576) (lf 108864469516324) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1206980094371930116) (lf 3211591) (lf 7969903248337021779988) (lf 1206980094371930116)) (node (lf 11745452171) (lf 1135024766928781398) (lf 11745452171) (lf 11745452171)) (node (lf 6241853525) (lf 9298167915131978907694) (lf 6241853525) (lf 6241853525)) (node (lf 111225898279995991999184976) (lf 105015306289202) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 14161191059) (lf 3457393) (lf 129749620490276) (lf 14161191059)) (node (lf 134153036513428) (lf 1008911879311720464) (lf 134153036513428) (lf 134153036513428)) (node (lf 121510733439131) (lf 1008919572671791182) (lf 121510733439131) (lf 121510733439131)) (node (lf 113643749955258445950943320) (lf 1044950575089516626) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 51131384569869) (lf 113262784528408) (lf 115454224302128) (lf 51131384569869)) (node (lf 16980123837) (lf 119852807913496) (lf 16980123837) (lf 16980123837)) (node (lf 1892581) (lf 74773166686216) (lf 1892581) (lf 1892581)) (node (lf 1056863) (lf 74770549178376) (lf 1056863) (lf 1056863)))) (node (node (node (lf 2617368583) (lf 3260709) (lf 9003001976861882023948) (lf 2617368583)) (node (lf 88859811120682653817520134) (lf 1135009371618508858) (lf 1062952873400860732) (lf 88859811120682653817520134)) (node (lf 44535523139655) (lf 7896134297435675148328) (lf 44535523139655) (lf 44535523139655)) (node (lf 15772246187) (lf 860280998456541222) (lf 15772246187) (lf 15772246187))) (node (node (lf 1140973579) (lf 3211601) (lf 9003001981259928535060) (lf 1140973579)) (node (lf 15839232140) (lf 783705503086870544) (lf 15839232140) (lf 15839232140)) (node (lf 103367511432038939215151126) (lf 1080963973643927606) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7718199347) (lf 115455096930360) (lf 7718199347) (lf 7718199347))) (node (node (lf 10182981044251920580612) (lf 3375485) (lf 91263223595046) (lf 10182981044251920580612)) (node (lf 1107989974220062870) (lf 8265105194513416765456) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 51133398294557) (lf 1117010363385823316) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153058410315186392) (lf 1098999268176199772) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 121506572181645) (lf 837759151358033948) (lf 115454224498736) (lf 121506572181645)) (node (lf 140750441922720) (lf 6420223628153316507676) (lf 140750441922720) (lf 140750441922720)) (node (lf 1876069) (lf 76972189581324) (lf 1876069) (lf 1876069)) (node (lf 1958079) (lf 990866690986672136) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1677860873) (lf 3506479) (lf 9002776801278559600660) (lf 1677860873)) (node (lf 22542605918217) (lf 136352529645688) (lf 8707854103567829532742) (lf 22542605918217)) (node (lf 5436465169) (lf 9298275998224501112872) (lf 5436465169) (lf 5436465169)) (node (lf 16175177957) (lf 105014769352746) (lf 16175177957) (lf 16175177957))) (node (node (lf 13892706439) (lf 3277145) (lf 103358119936036) (lf 13892706439)) (node (lf 8781505959233624260750) (lf 8855139796094808195088) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5973401685) (lf 8265105217603160948794) (lf 5973401685) (lf 5973401685)) (node (lf 13724936101522781798484) (lf 945864779774967878) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14429642887) (lf 756694357259911184) (lf 972868784883367974) (lf 14429642887)) (node (lf 94905178124558541550600218) (lf 783718697226534936) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980353181) (lf 9298167937122211463254) (lf 16980353181) (lf 16980353181)) (node (lf 16846119099) (lf 6936642379230459625480) (lf 16846119099) (lf 16846119099))) (node (node (lf 778263) (lf 837761900606865448) (lf 1098999263142838320) (lf 778263)) (node (lf 1035945575395639430) (lf 8043600157037493141532) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274535) (lf 1044912086343999500) (lf 7047274535) (lf 7047274535)) (node (lf 17248952545) (lf 8560181037701221892104) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1138823) (lf 3440913) (lf 9003001974662858768392) (lf 1138823)) (node (lf 6509830169) (lf 1080959575597105187) (lf 1098987168514752568) (lf 6509830169)) (node (lf 7047094281) (lf 9298140883638609985564) (lf 7047094281) (lf 7047094281)) (node (lf 8121032745) (lf 990873288258060308) (lf 8121032745) (lf 8121032745))) (node (node (lf 13624254603) (lf 3506491) (lf 846758099175309332) (lf 13624254603)) (node (lf 11342758024) (lf 123158389325908) (lf 1099005860212703312) (lf 11342758024)) (node (lf 981902380672499858) (lf 1135012670891589678) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16040943791) (lf 12818448432) (lf 16040943791) (lf 16040943791))) (node (node (lf 87970662170764) (lf 3342691) (lf 103359462211620) (lf 87970662170764)) (node (lf 16308920467) (lf 864791193677381648) (lf 16308920467) (lf 16308920467)) (node (lf 136354476007638) (lf 1135024766727454806) (lf 136354476007638) (lf 136354476007638)) (node (lf 16712130743) (lf 122610042732624) (lf 16712130743) (lf 16712130743))) (node (node (lf 12550643867) (lf 1080971122617221136) (lf 990885382684540970) (lf 12550643867)) (node (lf 12953559227) (lf 102260219002904) (lf 12953559227) (lf 12953559227)) (node (lf 141302345441441) (lf 860264503768612872) (lf 141302345441441) (lf 141302345441441)) (node (lf 141304224719069) (lf 1098953083654012936) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 2483134469) (lf 3473693) (lf 972854491231944716) (lf 2483134469)) (node (lf 1466531) (lf 105565599850554) (lf 1062970465587003448) (lf 1466531)) (node (lf 8634058124478159274122) (lf 864793394311282728) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8255283307) (lf 12818448420) (lf 8255283307) (lf 8255283307))) (node (node (lf 10537246859) (lf 3457353) (lf 990873288056635412) (lf 10537246859)) (node (lf 15771984011) (lf 1135026963804553306) (lf 15771984011) (lf 15771984011)) (node (lf 5973385237) (lf 864793395250806838) (lf 5973385237) (lf 5973385237)) (node (lf 132507192107241) (lf 972882534818578482) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161240211) (lf 3178869) (lf 990910671452045348) (lf 14161240211)) (node (lf 31339772796951) (lf 927820693713305616) (lf 31339772796951) (lf 31339772796951)) (node (lf 138003407855819) (lf 8265105228598277226574) (lf 138003407855819) (lf 138003407855819)) (node (lf 113643749955257345633878072) (lf 1098993770618060882) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 85837127663781805736280076) (lf 117660831105048) (lf 129749620293680) (lf 85837127663781805736280076)) (node (lf 16980091037) (lf 138546787287064) (lf 16980091037) (lf 16980091037)) (node (lf 1876131) (lf 1004421473286946824) (lf 1876131) (lf 1876131)) (node (lf 974943) (lf 945830694041813000) (lf 974943) (lf 974943)))) (node (node (node (lf 10134560903) (lf 3211559) (lf 81369229459476) (lf 10134560903)) (node (lf 100616656707719) (lf 12886237268) (lf 945864778902536262) (lf 100616656707719)) (node (lf 100949364644900102929432590) (lf 9150512894450206359592) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930661) (lf 860290894061338662) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 3154239499) (lf 3227987) (lf 91263223513124) (lf 3154239499)) (node (lf 61026184060971) (lf 927820693310210064) (lf 61026184060971) (lf 61026184060971)) (node (lf 119311441748119) (lf 927847088837476410) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443662515) (lf 120952655151160) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537312389) (lf 3473789) (lf 972868784883105830) (lf 10537312389)) (node (lf 66524279136281) (lf 8855446040869469945872) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057693) (lf 1135026961187029076) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389615707) (lf 1099005860212703327) (lf 8389615707) (lf 8389615707))) (node (node (lf 8117288054694580748428) (lf 89620667334684) (lf 129749620490288) (lf 8117288054694580748428)) (node (lf 827477) (lf 756690504942682140) (lf 827477) (lf 827477)) (node (lf 7047258149) (lf 860285394758287372) (lf 7047258149) (lf 7047258149)) (node (lf 8658067569) (lf 7305757404690416893960) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 92918464454789) (lf 3309873) (lf 81369229557780) (lf 92918464454789)) (node (lf 57727649128487) (lf 113262784577614) (lf 1062960569982255178) (lf 57727649128487)) (node (lf 7584096337) (lf 8264961095818015064110) (lf 7584096337) (lf 7584096337)) (node (lf 1974509) (lf 945860936517435434) (lf 1974509) (lf 1974509))) (node (node (lf 26939175854093) (lf 3490139) (lf 115454224236580) (lf 26939175854093)) (node (lf 62125695639569) (lf 864783497095872528) (lf 62125695639569) (lf 62125695639569)) (node (lf 53332287348761) (lf 963883582840553550) (lf 53332287348761) (lf 53332287348761)) (node (lf 16980582645) (lf 1004423676470984774) (lf 16980582645) (lf 16980582645))) (node (node (lf 48929945329673) (lf 878301992559493136) (lf 9002956955159259398182) (lf 48929945329673)) (node (lf 138001394393259) (lf 92364614205464) (lf 138001394393259) (lf 138001394393259)) (node (lf 778331) (lf 9150666044325327929434) (lf 778331) (lf 778331)) (node (lf 70926889558125) (lf 7969660047360073564168) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1319055) (lf 107215269986344) (lf 891810588123512882) (lf 1319055)) (node (lf 860231) (lf 963875883843239964) (lf 860231) (lf 860231)) (node (lf 6912794663) (lf 81370236092436) (lf 6912794663) (lf 6912794663)) (node (lf 3162371) (lf 945830694042075144) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 155653) (lf 3260675) (lf 1098953083654373384) (lf 155653)) (node (lf 1564827) (lf 1080956280485314600) (lf 891816085010481208) (lf 1564827)) (node (lf 7047159879) (lf 1135012669683630108) (lf 7047159879) (lf 7047159879)) (node (lf 16040911047) (lf 860285395295158292) (lf 16040911047) (lf 16040911047))) (node (node (lf 92368641532038) (lf 3326259) (lf 1098959680723877908) (lf 92368641532038)) (node (lf 26940786647049) (lf 1008919579315667022) (lf 972892974139195472) (lf 26940786647049)) (node (lf 1728595) (lf 8264979110216524578862) (lf 1728595) (lf 1728595)) (node (lf 7584211051) (lf 1044928579018416170) (lf 7584211051) (lf 7584211051))) (node (node (lf 44533509398537) (lf 3318163) (lf 134148203610148) (lf 44533509398537)) (node (lf 1466419) (lf 9150341744470226436112) (lf 1466419) (lf 1466419)) (node (lf 66526963769429) (lf 1135020368680943694) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121147507) (lf 1098987168514957382) (lf 8121147507) (lf 8121147507))) (node (node (lf 84628054252196339615170568) (lf 927831143100301328) (lf 972870983906361386) (lf 84628054252196339615170568)) (node (lf 7010609527555859234970) (lf 819750793317302296) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827031) (lf 9298276037806919712880) (lf 1827031) (lf 1827031)) (node (lf 114852675792889672658419804) (lf 747672307484622856) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1335435) (lf 3293461) (lf 6936642381429482881036) (lf 1335435)) (node (lf 12953329809) (lf 878304194132918326) (lf 127550328799288) (lf 12953329809)) (node (lf 50033081278475) (lf 864786797241417768) (lf 50033081278475) (lf 50033081278475)) (node (lf 136905372803301) (lf 1098959680724262932) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13624500363) (lf 3178821) (lf 8707709960891962720276) (lf 13624500363)) (node (lf 15570641032) (lf 1008923975214694486) (lf 9003002015344788996178) (lf 15570641032)) (node (lf 48933972369429) (lf 963865983540953134) (lf 48933972369429) (lf 48933972369429)) (node (lf 1974385) (lf 118753631862832) (lf 1974385) (lf 1974385))) (node (node (lf 3422724115) (lf 3260781) (lf 1098987168514752548) (lf 3422724115)) (node (lf 16443220147) (lf 864793392700669968) (lf 16443220147) (lf 16443220147)) (node (lf 16644833497) (lf 1080987068757049440) (lf 16644833497) (lf 16644833497)) (node (lf 16577650871) (lf 129749620613200) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698111115) (lf 92361661374488) (lf 97861903990832) (lf 14698111115)) (node (lf 12685107357) (lf 123158187999256) (lf 12685107357) (lf 12685107357)) (node (lf 843877) (lf 105012487651336) (lf 843877) (lf 843877)) (node (lf 139104664527037) (lf 747672310303211528) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 9463472261) (lf 3440927) (lf 891789697402585100) (lf 9463472261)) (node (lf 1315106069256880132) (lf 963872585778118714) (lf 7969885255928744820796) (lf 1315106069256880132)) (node (lf 15839494346) (lf 105564391243816) (lf 15839494346) (lf 15839494346)) (node (lf 16846266603) (lf 118753631862820) (lf 16846266603) (lf 16846266603))) (node (node (lf 10537279629) (lf 3342667) (lf 8560235087493820203028) (lf 10537279629)) (node (lf 15906201741) (lf 1135030262339436640) (lf 15906201741) (lf 15906201741)) (node (lf 7852433429) (lf 963875885588070454) (lf 7852433429) (lf 7852433429)) (node (lf 140753663541484) (lf 1062954527366152242) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 46730922074131) (lf 3252619) (lf 1062977062656868388) (lf 46730922074131)) (node (lf 93696104730988573316399126) (lf 9298086833846011674640) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9224371956933029609626) (lf 9150593980134220103758) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141303956283609) (lf 1044957723592818776) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 121508719730843) (lf 136352529055768) (lf 108857020432432) (lf 121508719730843)) (node (lf 1581247) (lf 1080983764853276696) (lf 1581247) (lf 1581247)) (node (lf 1990891) (lf 1044909887320743944) (lf 1990891) (lf 1990891)) (node (lf 2105535) (lf 1098953083654111240) (lf 2105535) (lf 2105535)))) (node (node (node (lf 11208417415) (lf 3195179) (lf 1098959680723779604) (lf 11208417415)) (node (lf 8486322024707362447522) (lf 119859855229018) (lf 1098987168514834502) (lf 8486322024707362447522)) (node (lf 1071978770998051014) (lf 8265123222106065813544) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1639378441399517284) (lf 972882534013272102) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 9731956875) (lf 3539285) (lf 1062940778772611108) (lf 9731956875)) (node (lf 91277957943849737030778894) (lf 1116971880478343184) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 9076798002144061571270) (lf 1080969476168351802) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16309182643) (lf 103360469008444) (lf 16309182643) (lf 16309182643))) (node (node (lf 3691192343) (lf 3408255) (lf 972868784883171366) (lf 3691192343)) (node (lf 1531963) (lf 756690501989793816) (lf 1531963) (lf 1531963)) (node (lf 139103322218715) (lf 1135039055815114836) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599019) (lf 7305541231908302716936) (lf 16980599019) (lf 16980599019))) (node (node (lf 270363) (lf 1008895937198424092) (lf 1062964968028782640) (lf 270363)) (node (lf 5302181895) (lf 9297915703657241051164) (lf 5302181895) (lf 5302181895)) (node (lf 7852564517) (lf 76972189941772) (lf 7852564517) (lf 7852564517)) (node (lf 17249050873) (lf 8560136001704948105224) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 155659) (lf 3326211) (lf 9002956938666584981512) (lf 155659)) (node (lf 1564815) (lf 1135014319756378152) (lf 1062952873400696888) (lf 1564815)) (node (lf 860241) (lf 1008892084881096732) (lf 860241) (lf 860241)) (node (lf 15503777959) (lf 105013293219860) (lf 15503777959) (lf 15503777959))) (node (node (lf 2885787659) (lf 3522871) (lf 945837291111645204) (lf 2885787659)) (node (lf 57727112224777) (lf 1117005970372755534) (lf 990910671452045392) (lf 57727112224777)) (node (lf 12470512451469814947858) (lf 927847088032170030) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 7449927727) (lf 105015306240048) (lf 7449927727) (lf 7449927727))) (node (node (lf 82209907429036952849072136) (lf 3473761) (lf 5369167908) (lf 82209907429036952849072136)) (node (lf 11289920813158002606098) (lf 864786795630805008) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 66526426865689) (lf 131954281152596) (lf 66526426865689) (lf 66526426865689)) (node (lf 7986896951) (lf 1044946177043005514) (lf 7986896951) (lf 7986896951))) (node (node (lf 1946378259) (lf 963859940119330832) (lf 972870983906426922) (lf 1946378259)) (node (lf 9224227823600260169882) (lf 1008901980485435416) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106389051217826615441096736) (lf 105015306608690) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 114852675792886373586534460) (lf 891787497707962376) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 7158066364012550996100) (lf 3424537) (lf 891789696731217932) (lf 7158066364012550996100)) (node (lf 1335331) (lf 927841589735833654) (lf 990907372917112888) (lf 1335331)) (node (lf 1486246157188947978) (lf 9150368779262130241576) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 1117024664621465828) (lf 105015306240036) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1206973497100812292) (lf 3293509) (lf 8560181044298291658772) (lf 1206973497100812292)) (node (lf 10994736874783047434250) (lf 1117010366271782998) (lf 9003002018643323879512) (lf 10994736874783047434250)) (node (lf 7852433491) (lf 8265123225404600696878) (lf 7852433491) (lf 7852433491)) (node (lf 70926084186161) (lf 129749620613168) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 10134659219) (lf 3375473) (lf 118753162035236) (lf 10134659219)) (node (lf 16376103090) (lf 105562780631056) (lf 16376103090) (lf 16376103090)) (node (lf 104576584825608357357895706) (lf 1135039060378615920) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66528306077753) (lf 972892974609006674) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 33537050976269) (lf 12885188632) (lf 108856349229104) (lf 33537050976269)) (node (lf 12953559197) (lf 981897974504865816) (lf 12953559197) (lf 12953559197)) (node (lf 942183) (lf 891787499385962504) (lf 942183) (lf 942183)) (node (lf 9445872513899808129212) (lf 7305676339897124077576) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1105927) (lf 3178789) (lf 1044912086343876620) (lf 1105927)) (node (lf 88858040197222780681601030) (lf 1008913531397734458) (lf 972880879511273532) (lf 88858040197222780681601030)) (node (lf 129757137682572) (lf 1080969474960392232) (lf 129757137682572) (lf 129757137682572)) (node (lf 16040943787) (lf 129749620613156) (lf 16040943787) (lf 16040943787))) (node (node (lf 1155205) (lf 3457359) (lf 9002983966861419020308) (lf 1155205)) (node (lf 15839084684) (lf 1135039060579942512) (lf 15839084684) (lf 15839084684)) (node (lf 47834326425623) (lf 1116998272918945846) (lf 47834326425623) (lf 47834326425623)) (node (lf 7852679251) (lf 12818448440) (lf 7852679251) (lf 7852679251))) (node (node (lf 46730922074117) (lf 3506553) (lf 8117333095634495160358) (lf 46730922074117)) (node (lf 855784546461073558) (lf 1116971880478834704) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 68725987057755) (lf 981902372551442516) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153058410315284712) (lf 1098997064119607384) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 103914654638221) (lf 783715955829489692) (lf 1098987168514752560) (lf 103914654638221)) (node (lf 106115624304800) (lf 1117015860944044056) (lf 106115624304800) (lf 106115624304800)) (node (lf 1990819) (lf 860268902083624972) (lf 1990819) (lf 1990819)) (node (lf 2023663) (lf 74772159856648) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1122313) (lf 3326251) (lf 7748380189865518874644) (lf 1122313)) (node (lf 1384489) (lf 131954483134576) (lf 8560262136579375169606) (lf 1384489)) (node (lf 8781650092016033906830) (lf 9298167911833444024360) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175177963) (lf 1062954526560845862) (lf 16175177963) (lf 16175177963))) (node (node (lf 11745222795) (lf 3473751) (lf 990885382684229668) (lf 11745222795)) (node (lf 1071961176664260774) (lf 864776900026007568) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9076798001593970114710) (lf 981886979388637242) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727597867093) (lf 108864469598278) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12282159251) (lf 13087801379) (lf 846767994779959334) (lf 12282159251)) (node (lf 94902964506261946789871642) (lf 981870486713761816) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16980386013) (lf 9298140915524447191126) (lf 16980386013) (lf 16980386013)) (node (lf 16846315707) (lf 666607514057605128) (lf 16846315707) (lf 16846315707))) (node (node (lf 221199) (lf 1134996726765027356) (lf 1062968266563715120) (lf 221199)) (node (lf 1035945575865442498) (lf 8855220867485170778140) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16443613413) (lf 972854491702034444) (lf 16443613413) (lf 16443613413)) (node (lf 17249018097) (lf 7748524298456525225992) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1204357) (lf 3293453) (lf 9002983960264349253640) (lf 1204357)) (node (lf 2214830097) (lf 105564794544174) (lf 990900775847247928) (lf 2214830097)) (node (lf 860169) (lf 8265105201110486532124) (lf 860169) (lf 860169)) (node (lf 8121098345) (lf 972882532805312532) (lf 8121098345) (lf 8121098345))) (node (node (lf 9597722763) (lf 3359035) (lf 1098959680723943444) (lf 9597722763)) (node (lf 57728185999369) (lf 117660831105108) (lf 1044956066809086032) (lf 57728185999369)) (node (lf 120410953375891) (lf 1008911881324986414) (lf 120410953375891) (lf 120410953375891)) (node (lf 16175194319) (lf 108858027065392) (lf 16175194319) (lf 16175194319))) (node (node (lf 720655664502898824) (lf 3162467) (lf 127550328602660) (lf 720655664502898824)) (node (lf 16308953267) (lf 8855220860888101011472) (lf 16308953267) (lf 16308953267)) (node (lf 8120901657) (lf 1008923977160851542) (lf 8120901657) (lf 8120901657)) (node (lf 16712130803) (lf 115455096930384) (lf 16712130803) (lf 16712130803))) (node (node (lf 6107389979) (lf 1008895936393117712) (lf 909820588586516522) (lf 6107389979)) (node (lf 173731159187514) (lf 105565330522136) (lf 173731159187514) (lf 173731159187514)) (node (lf 141302345474265) (lf 120959097626716) (lf 141302345474265) (lf 141302345474265)) (node (lf 139105067180253) (lf 990866690986508296) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 2483101701) (lf 3375389) (lf 1098955282677268492) (lf 2483101701)) (node (lf 417827) (lf 1080963977066709046) (lf 1044953867785797688) (lf 417827)) (node (lf 13893197963) (lf 7896026211044618059816) (lf 13893197963) (lf 13893197963)) (node (lf 1117024664621465768) (lf 108858027065380) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 86321394720907) (lf 3227975) (lf 9002920916466635718676) (lf 86321394720907)) (node (lf 15772016811) (lf 1008926174237950042) (lf 15772016811) (lf 15772016811)) (node (lf 64327672078421) (lf 9150666020136072118318) (lf 64327672078421) (lf 64327672078421)) (node (lf 111225898279995991999184944) (lf 860290894866645042) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 12013723795) (lf 3482023) (lf 134148203872292) (lf 12013723795)) (node (lf 16376103060) (lf 1080969473349779472) (lf 16376103060) (lf 16376103060)) (node (lf 138003542139083) (lf 1080977167783460942) (lf 138003542139083) (lf 138003542139083)) (node (lf 113643749955258445950943288) (lf 1044950569250971730) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 85835946946058649289785356) (lf 5637431320) (lf 118753161838640) (lf 85835946946058649289785356)) (node (lf 139101174472861) (lf 123151745450008) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925349) (lf 122604673957896) (lf 1925349) (lf 1925349)) (node (lf 1007735) (lf 846751500763267080) (lf 1007735) (lf 1007735)))) (node (node (node (lf 2617434119) (lf 3309861) (lf 81367081975828) (lf 2617434119)) (node (lf 100617059377319) (lf 1135014320964337722) (lf 1098981670956695612) (lf 100617059377319)) (node (lf 61028197556295) (lf 8043708250025619996712) (lf 61028197556295) (lf 61028197556295)) (node (lf 9224444023324234301610) (lf 105014500917286) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1140973575) (lf 3293521) (lf 9003056024455457079316) (lf 1140973575)) (node (lf 1433647) (lf 819734300642705424) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215052822) (lf 8265123229802647207990) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577896691) (lf 118760074313784) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182981046450943836164) (lf 3391869) (lf 846767993437683750) (lf 10182981046450943836164)) (node (lf 9076653868811560468630) (lf 8265123208911926280208) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718605853) (lf 1008926169741606996) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153058410180968664) (lf 1098999263142862940) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 121508719730837) (lf 105564056289308) (lf 118753162035248) (lf 121508719730837)) (node (lf 1630403) (lf 6862945485923151052828) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 860278797688422412) (lf 7315726437) (lf 7315726437)) (node (lf 9445859000902036996286) (lf 1044909887320424456) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 2751602697) (lf 3178801) (lf 81367618945044) (lf 2751602697)) (node (lf 57727112241189) (lf 138551351337084) (lf 9003002008747719229510) (lf 57727112241189)) (node (lf 62128917192783) (lf 864791195690647598) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175177957) (lf 860285396771553322) (lf 16175177957) (lf 16175177957))) (node (node (lf 13892968591) (lf 3359067) (lf 108856349163556) (lf 13892968591)) (node (lf 26941189333009) (lf 6420223621556246741008) (lf 26941189333009) (lf 26941189333009)) (node (lf 66526426882133) (lf 8855419042361449857082) (lf 66526426882133) (lf 66526426882133)) (node (lf 139104933028083) (lf 972886377539240006) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14429905047) (lf 878294295977984016) (lf 1044926379995037734) (lf 14429905047)) (node (lf 103916399648939) (lf 819747494782369816) (lf 103916399648939) (lf 103916399648939)) (node (lf 1135030266232520860) (lf 8855446081551400173658) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9298289549712696230074) (lf 7305577260705321746440) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 86441664369572614215221262) (lf 878304193193394216) (lf 1062977062656868400) (lf 86441664369572614215221262)) (node (lf 8486466157489704943750) (lf 864793393505976348) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449927719) (lf 1098983321835044876) (lf 7449927719) (lf 7449927719)) (node (lf 17248952513) (lf 8707754990291166740488) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 1204359) (lf 3457297) (lf 8707908112678497615880) (lf 1204359)) (node (lf 6509830161) (lf 1080959579020197934) (lf 972888576092618808) (lf 6509830161)) (node (lf 7047159817) (lf 8855446047466539712540) (lf 7047159817) (lf 7047159817)) (node (lf 108807751488355205487820840) (lf 1044940126843371540) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 11476787339) (lf 3522875) (lf 7748479269057321205780) (lf 11476787339)) (node (lf 15570641062) (lf 131948912214051) (lf 1099008059235991632) (lf 15570641062)) (node (lf 1089988771729391762) (lf 927837186387722286) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16040911055) (lf 6375997488) (lf 16040911055) (lf 16040911055))) (node (node (lf 87970662170760) (lf 3211625) (lf 990895278289027108) (lf 87970662170760)) (node (lf 133602945163411) (lf 819734302656217104) (lf 133602945163411) (lf 133602945163411)) (node (lf 15034163414) (lf 1008926176184107098) (lf 15034163414) (lf 15034163414)) (node (lf 16577880279) (lf 120952655151184) (lf 16577880279) (lf 16577880279))) (node (node (lf 14698127515) (lf 1116999919636250640) (lf 1044928579018293290) (lf 14698127515)) (node (lf 106115557187741) (lf 113262583201816) (lf 106115557187741) (lf 106115557187741)) (node (lf 1153045214564942040) (lf 860268901815189512) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 141304224719037) (lf 747672308155727880) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 106501) (lf 3490077) (lf 1044912086343614476) (lf 106501)) (node (lf 1315073083908046852) (lf 107215270133818) (lf 1098999263142838328) (lf 1315073083908046852)) (node (lf 15906611403) (lf 8043618178033072422952) (lf 15906611403) (lf 15906611403)) (node (lf 7315742795) (lf 6375997476) (lf 7315742795) (lf 7315742795))) (node (node (lf 1155211) (lf 3162443) (lf 1044916484390387732) (lf 1155211)) (node (lf 102816082649227) (lf 1135026965952036954) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327403610133) (lf 8855274924974350483510) (lf 64327403610133) (lf 64327403610133)) (node (lf 141303419347177) (lf 972875382422962226) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14161436819) (lf 3228021) (lf 1044953867785797668) (lf 14161436819)) (node (lf 65424633258023) (lf 8043708236831480463376) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003407855771) (lf 8265123242996786741326) (lf 138003407855771) (lf 138003407855771)) (node (lf 136905775554793) (lf 1098993765584724050) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 85837127663781805736230924) (lf 123156241842200) (lf 134148203675696) (lf 85837127663781805736230924)) (node (lf 1564735) (lf 981902372551442456) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 990896930509520904) (lf 1925351) (lf 1925351)) (node (lf 115457138689183988937637950) (lf 972852292208689160) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 11208302727) (lf 3227943) (lf 945837291111481364) (lf 11208302727)) (node (lf 127005875314855) (lf 13087801428) (lf 972886377069412422) (lf 127005875314855)) (node (lf 131405532717255) (lf 9298086847040151207976) (lf 131405532717255) (lf 131405532717255)) (node (lf 13429788193594314408036) (lf 909832139229970470) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5301723147) (lf 3277139) (lf 846767993437601828) (lf 5301723147)) (node (lf 25841409253391) (lf 79170474541072) (lf 25841409253391) (lf 25841409253391)) (node (lf 135804250415303) (lf 105565599203386) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577880275) (lf 127556167467064) (lf 16577880275) (lf 16577880275))) (node (node (lf 85771907383428) (lf 3506557) (lf 990883183661023270) (lf 85771907383428)) (node (lf 66524279021593) (lf 9150593946049359642640) (lf 66524279021593) (lf 66524279021593)) (node (lf 68725718556701) (lf 1080987063388209236) (lf 68725718556701) (lf 68725718556701)) (node (lf 8389615675) (lf 1099008059235991647) (lf 8389615675) (lf 8389615675))) (node (node (lf 8117414157133615939732) (lf 107212853379100) (lf 134148203872304) (lf 8117414157133615939732)) (node (lf 178127595274244) (lf 8043537106642709839900) (lf 178127595274244) (lf 178127595274244)) (node (lf 7852630117) (lf 105012756152332) (lf 7852630117) (lf 7852630117)) (node (lf 8658067553) (lf 846751502105542664) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 756683911430455428) (lf 3162419) (lf 945837291111579668) (lf 756683911430455428)) (node (lf 31338833174537) (lf 963883580894396494) (lf 1098989367538090058) (lf 31338833174537)) (node (lf 6510223377) (lf 8855256906177794457646) (lf 6510223377) (lf 6510223377)) (node (lf 16980484325) (lf 972882534281707562) (lf 16980484325) (lf 16980484325))) (node (node (lf 44531361898509) (lf 3539291) (lf 118753161773092) (lf 44531361898509)) (node (lf 1369121227842846736) (lf 7600815242275805528080) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 8120901719) (lf 981897981350068302) (lf 8120901719) (lf 8120901719)) (node (lf 16712114405) (lf 1044943978019749958) (lf 16712114405) (lf 16712114405))) (node (node (lf 48932092846101) (lf 837759150552727568) (lf 8560262118987189125158) (lf 48932092846101)) (node (lf 138001394393243) (lf 1008898681950502936) (lf 138001394393243) (lf 138001394393243)) (node (lf 778327) (lf 9298239996915272777818) (lf 778327) (lf 778327)) (node (lf 68727329366109) (lf 8117233999950018412552) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1564833) (lf 927848736896958504) (lf 9002902918560800620594) (lf 1564833)) (node (lf 581641) (lf 981890282352754716) (lf 581641) (lf 581641)) (node (lf 16040927463) (lf 860278798225293332) (lf 16040927463) (lf 16040927463)) (node (lf 3187075) (lf 972852292208951304) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 286725) (lf 3285391) (lf 7969939270536971042824) (lf 286725)) (node (lf 1826971) (lf 1080971124227833896) (lf 972880879511109688) (lf 1826971)) (node (lf 5973270537) (lf 8043708243428550230044) (lf 5973270537) (lf 5973270537)) (node (lf 16040911015) (lf 105013293023252) (lf 16040911015) (lf 16040911015))) (node (node (lf 92368641532036) (lf 3359031) (lf 846758097833099284) (lf 92368641532036)) (node (lf 57727649128485) (lf 1080977171206242382) (lf 990907372917112912) (lf 57727649128485)) (node (lf 50033618231379) (lf 8855274920576303972398) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584211047) (lf 1062954526829281322) (lf 7584211047) (lf 7584211047))) (node (node (lf 82208726765350394861289480) (lf 3375457) (lf 97861903990820) (lf 82208726765350394861289480)) (node (lf 63225878470707) (lf 9297915697060171284496) (lf 63225878470707) (lf 63225878470707)) (node (lf 53332287332377) (lf 117660629778516) (lf 53332287332377) (lf 53332287332377)) (node (lf 8121147495) (lf 111057050402890) (lf 8121147495) (lf 8121147495))) (node (node (lf 84628054252200188107210760) (lf 927848735286345744) (lf 1044928579018031146) (lf 84628054252200188107210760)) (node (lf 9224227824150620029098) (lf 837765192095219736) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827023) (lf 105012756471820) (lf 1827023) (lf 1827023)) (node (lf 114852675792889672658419772) (lf 74770012209160) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1597579) (lf 3326229) (lf 7969660049559096819724) (lf 1597579)) (node (lf 15100813457) (lf 105565330522147) (lf 129749620490296) (lf 15100813457)) (node (lf 1486246157188972619) (lf 7600842277067709333544) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 132506789388457) (lf 105014500835364) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7453250302387237781643) (lf 3195205) (lf 891794095449096212) (lf 7453250302387237781643)) (node (lf 1400875) (lf 1008923977362178134) (lf 9003056058540317540434) (lf 1400875)) (node (lf 6241820755) (lf 1008901980485746734) (lf 6241820755) (lf 6241820755)) (node (lf 62129856946225) (lf 120959097602096) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 5570207763) (lf 3309933) (lf 111056043720740) (lf 5570207763)) (node (lf 16443138197) (lf 8264979093723850162192) (lf 16443138197) (lf 16443138197)) (node (lf 1794139) (lf 1117015865776078944) (lf 1794139) (lf 1794139)) (node (lf 2039929) (lf 134153237332048) (lf 2039929) (lf 2039929))) (node (node (lf 14698373275) (lf 95668450738200) (lf 945853783786012720) (lf 14698373275)) (node (lf 16980091067) (lf 131954281152536) (lf 16980091067) (lf 16980091067)) (node (lf 876645) (lf 105012487716872) (lf 876645) (lf 876645)) (node (lf 139104664395965) (lf 8560036922513145774088) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 10000343173) (lf 3473695) (lf 7969885229540465754124) (lf 10000343173)) (node (lf 1368103) (lf 981886984287633466) (lf 8560181066288524214332) (lf 1368103)) (node (lf 14765605004) (lf 963875884648546344) (lf 14765605004) (lf 14765605004)) (node (lf 15906726091) (lf 120959097602084) (lf 15906726091) (lf 15906726091))) (node (node (lf 1187981) (lf 3359055) (lf 8707809040083765051412) (lf 1187981)) (node (lf 15906349197) (lf 1135030264486920288) (lf 15906349197) (lf 15906349197)) (node (lf 102762974726248130400632852) (lf 981890284097585206) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140753663541480) (lf 1098976173398679602) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 46731190509587) (lf 3375481) (lf 1099005860212703268) (lf 46731190509587)) (node (lf 100617327796375) (lf 981863889644453904) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956382669815962) (lf 9298167932724164952142) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905641238745) (lf 1062968272133914712) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 88521223348365) (lf 138551552344088) (lf 945864778902454320) (lf 88521223348365)) (node (lf 1564859) (lf 1117012562409111576) (lf 1564859) (lf 1564859)) (node (lf 1925315) (lf 1044957718224109576) (lf 1925315) (lf 1925315)) (node (lf 2056439) (lf 9002812823478508863496) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13355901063) (lf 3244331) (lf 747678905225494548) (lf 13355901063)) (node (lf 8486285992611741450374) (lf 123158188548192) (lf 7969939304621831503942) (lf 8486285992611741450374)) (node (lf 999912930287337614) (lf 9150566937645734903848) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1639378441600868452) (lf 972868785353195558) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 9731956871) (lf 3359063) (lf 93461709930532) (lf 9731956871)) (node (lf 96218744414351) (lf 1134986279256260624) (lf 96218744414351) (lf 96218744414351)) (node (lf 8191327264458147414166) (lf 1116998273187381306) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9224480056519836713138) (lf 945859282216828988) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5838675991) (lf 3473791) (lf 1044926379994841126) (lf 5838675991)) (node (lf 33539064487979) (lf 783712100156669976) (lf 33539064487979) (lf 33539064487979)) (node (lf 123709890977949) (lf 8265123247394833252438) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980599003) (lf 7969624018563054534664) (lf 16980599003) (lf 16980599003))) (node (node (lf 270359) (lf 1008913529384468508) (lf 1098993765584617520) (lf 270359)) (node (lf 12027736550504854511622) (lf 6715398554930970476572) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 827429) (lf 945860934504169484) (lf 827429) (lf 827429)) (node (lf 17249050865) (lf 9002857859474782650376) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 9518673074317735018500) (lf 3350935) (lf 8117540244724680163336) (lf 9518673074317735018500)) (node (lf 8191210140627507527822) (lf 819750800632234030) (lf 1098981670956531768) (lf 8191210140627507527822)) (node (lf 663561) (lf 1080949679992766492) (lf 663561) (lf 663561)) (node (lf 9076870068535266164902) (lf 81370236452884) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5033271307) (lf 3211577) (lf 972858889278521364) (lf 5033271307)) (node (lf 31339370061833) (lf 1135020366734786638) (lf 1044953867785797712) (lf 31339370061833)) (node (lf 12470512453668838203410) (lf 105564793897006) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 7449731119) (lf 12818251824) (lf 7449731119) (lf 7449731119))) (node (node (lf 82209907429036952849055752) (lf 3490145) (lf 115454224302116) (lf 82209907429036952849055752)) (node (lf 11289920815357025861650) (lf 783705505637187600) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8120967257) (lf 136352327729236) (lf 8120967257) (lf 8120967257)) (node (lf 7986798679) (lf 1044946171204460618) (lf 7986798679) (lf 7986798679))) (node (node (lf 1946378251) (lf 963877532305375248) (lf 990885382684344362) (lf 1946378251)) (node (lf 1548349) (lf 1080959575597105176) (lf 1548349) (lf 1548349)) (node (lf 106390194929471084095537184) (lf 12818571320) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 139105067245805) (lf 74772159692808) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1089541) (lf 3473689) (lf 76971182948364) (lf 1089541)) (node (lf 303139) (lf 927848737836482614) (lf 1044950569250865208) (lf 303139)) (node (lf 12175328519692063694858) (lf 9297942731852075089960) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 9150666052579048063144) (lf 12818251812) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1206980094371930122) (lf 3342661) (lf 8707754996888236507156) (lf 1206980094371930122)) (node (lf 10994736881380117200906) (lf 1117010368419266646) (lf 8707908156658962727000) (lf 10994736881380117200906)) (node (lf 5704933397) (lf 8855446057362144362542) (lf 5704933397) (lf 5704933397)) (node (lf 62129722499121) (lf 134153237332016) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10403094675) (lf 3408241) (lf 120952453726244) (lf 10403094675)) (node (lf 134153036513428) (lf 963875883037933584) (lf 134153036513428) (lf 134153036513428)) (node (lf 121510733439179) (lf 1135043458425127032) (lf 121510733439179) (lf 121510733439179)) (node (lf 66528305946681) (lf 990907379560972370) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 51129237020685) (lf 12886237208) (lf 111055640920112) (lf 51129237020685)) (node (lf 16980123837) (lf 1008919572671741976) (lf 16980123837) (lf 16980123837)) (node (lf 942187) (lf 1004411577682149384) (lf 942187) (lf 942187)) (node (lf 9335178535360133824700) (lf 765686708812726280) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2617319431) (lf 3195173) (lf 8117513225325939146764) (lf 2617319431)) (node (lf 88859811120685952419553314) (lf 1080966176089964602) (lf 990895278289190972) (lf 88859811120685952419553314)) (node (lf 15839494284) (lf 1116998271979421736) (lf 15839494284) (lf 15839494284)) (node (lf 16846250187) (lf 134153237332004) (lf 16846250187) (lf 16846250187))) (node (node (lf 1286285) (lf 3490127) (lf 8560280123490093989908) (lf 1286285)) (node (lf 129754989936780) (lf 702640708586242064) (lf 129754989936780) (lf 129754989936780)) (node (lf 65426780905495) (lf 1135012671428460598) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852679219) (lf 6375997496) (lf 7852679219) (lf 7852679219))) (node (node (lf 46731190509573) (lf 3187075) (lf 8707628905994274553894) (lf 46731190509573)) (node (lf 1107989974220161190) (lf 1134986279256752144) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 53332555816989) (lf 1008923970718318676) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153058410315284696) (lf 1044956072647655516) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 121508719763613) (lf 819744752848519196) (lf 111056043720752) (lf 121508719763613)) (node (lf 140750441922748) (lf 1135030259721961496) (lf 140750441922748) (lf 140750441922748)) (node (lf 1597603) (lf 666609717040283660) (lf 1597603) (lf 1597603)) (node (lf 2023615) (lf 945830694041878536) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1140924421) (lf 3359023) (lf 9002758786880050085908) (lf 1140924421)) (node (lf 26940786663461) (lf 136352327729187) (lf 8707836089169320017990) (lf 26940786663461)) (node (lf 6510223439) (lf 9150666016837537234984) (lf 6510223439) (lf 6510223439)) (node (lf 16980484331) (lf 1098983323579875366) (lf 16980484331) (lf 16980484331))) (node (node (lf 13892706443) (lf 3539287) (lf 97859890708516) (lf 13892706443)) (node (lf 1071961176664260750) (lf 8043483056850111528976) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1777753) (lf 1008908577555513402) (lf 1777753) (lf 1777753)) (node (lf 13724936103172250681444) (lf 108858027147334) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14429642899) (lf 107212047581200) (lf 8117414160427787976742) (lf 14429642899)) (node (lf 94905178124558541550665770) (lf 1008892084880637976) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101304989) (lf 8855446079352376918102) (lf 15101304989) (lf 15101304989)) (node (lf 16846250203) (lf 666607514862911496) (lf 16846250203) (lf 16846250203))) (node (node (lf 778267) (lf 1135014318951071772) (lf 1098997064119550000) (lf 778267)) (node (lf 963883583311200390) (lf 9150368772665060474908) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 134156258181349) (lf 990896930777956364) (lf 134156258181349) (lf 134156258181349)) (node (lf 17249018081) (lf 7969885227341442498568) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 1335429) (lf 3326221) (lf 8560280116893024223240) (lf 1335429)) (node (lf 6509830173) (lf 107215270035502) (lf 1044943972181000248) (lf 6509830173)) (node (lf 7047159889) (lf 8265123215508996046876) (lf 7047159889) (lf 7047159889)) (node (lf 66528037642281) (lf 972858889748545556) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10403029131) (lf 3391803) (lf 7305757411287486660628) (lf 10403029131)) (node (lf 89464347790445215167578120) (lf 119857706909780) (lf 1062970465587003472) (lf 89464347790445215167578120)) (node (lf 133605092909203) (lf 1080969475363045422) (lf 133605092909203) (lf 133605092909203)) (node (lf 16175194287) (lf 111063492804656) (lf 16175194287) (lf 16175194287))) (node (node (lf 720655664502898824) (lf 3228003) (lf 129749620293668) (lf 720655664502898824)) (node (lf 12550824083) (lf 9150368766067990708240) (lf 12550824083) (lf 12550824083)) (node (lf 103972048137830297584173080) (lf 1080981571198910550) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 16712130791) (lf 118760074313808) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537361555) (lf 1008913528579162128) (lf 7969903260431649685546) (lf 10537361555)) (node (lf 173731159187484) (lf 100061195714584) (lf 173731159187484) (lf 173731159187484)) (node (lf 123709890961569) (lf 127556167467103) (lf 123709890961569) (lf 123709890961569)) (node (lf 139105067049149) (lf 1044909887320260616) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 73733) (lf 3391773) (lf 76969572433932) (lf 73733)) (node (lf 1368227) (lf 1135007172595253302) (lf 1062968266563715128) (lf 1368227)) (node (lf 15772377291) (lf 8264961092519480180776) (lf 15772377291) (lf 15772377291)) (node (lf 1117024664621449384) (lf 111063492804644) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 9731940491) (lf 3375433) (lf 945837291111841812) (lf 9731940491)) (node (lf 12550758539) (lf 1008926176385433690) (lf 12550758539) (lf 12550758539)) (node (lf 51133264076821) (lf 9298239972726016966702) (lf 51133264076821) (lf 51133264076821)) (node (lf 111225898279995991998988336) (lf 97862910869554) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 14161207443) (lf 3506545) (lf 990907372917112868) (lf 14161207443)) (node (lf 1499191) (lf 1116998270368808976) (lf 1499191) (lf 1499191)) (node (lf 121510733373595) (lf 1117005965339295822) (lf 121510733373595) (lf 121510733373595)) (node (lf 113643749955258445950812216) (lf 1062964973599031378) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 85837127537679366701088780) (lf 13086916632) (lf 120952453529648) (lf 85837127537679366701088780)) (node (lf 1548445) (lf 131948912214040) (lf 1548445) (lf 1548445)) (node (lf 1990885) (lf 945830694914506760) (lf 1990885) (lf 1990885)) (node (lf 1007711) (lf 891787497708060680) (lf 1007711) (lf 1007711)))) (node (node (node (lf 4765048839) (lf 3326245) (lf 81367618846740) (lf 4765048839)) (node (lf 96218610196615) (lf 113262583898190) (lf 909835981749305414) (lf 96218610196615)) (node (lf 43435743043599) (lf 8265069178910537269288) (lf 43435743043599) (lf 43435743043599)) (node (lf 1941613) (lf 860285396503117862) (lf 1941613) (lf 1941613))) (node (node (lf 3154255887) (lf 3162451) (lf 9003074038853966594068) (lf 3154255887)) (node (lf 26941189349415) (lf 837748699420622864) (lf 26941189349415) (lf 26941189349415)) (node (lf 119311441748167) (lf 8855419040162426601526) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846332147) (lf 122610042732600) (lf 16846332147) (lf 16846332147))) (node (node (lf 10182981046451145187332) (lf 3416479) (lf 91264834207782) (lf 10182981046451145187332)) (node (lf 31339772715033) (lf 9150566924451595370512) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725987057749) (lf 1080983764853276756) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056315) (lf 1062977062656868447) (lf 2056315) (lf 2056315))) (node (node (lf 121508719730829) (lf 107215269888028) (lf 120952453726256) (lf 121508719730829)) (node (lf 1663171) (lf 864783497901178908) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 860280996711710732) (lf 7852597349) (lf 7852597349)) (node (lf 2105473) (lf 1062924286098341896) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2751668233) (lf 3211569) (lf 846758097833033748) (lf 2751668233)) (node (lf 31339370061863) (lf 138551552901244) (lf 9003056051943247773766) (lf 31339370061863)) (node (lf 53331750412305) (lf 7600878309163263246382) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980517101) (lf 105014769418282) (lf 16980517101) (lf 16980517101))) (node (node (lf 7600842263877932630150) (lf 3391835) (lf 111055640854564) (lf 7600842263877932630150)) (node (lf 62125695688745) (lf 6715371526736136437776) (lf 62125695688745) (lf 62125695688745)) (node (lf 48934106603545) (lf 8855446063959214129210) (lf 48934106603545) (lf 48934106603545)) (node (lf 16712114419) (lf 1004421477447696454) (lf 16712114419) (lf 16712114419))) (node (node (lf 963870385950048390) (lf 783715955024183312) (lf 1062940778772955174) (lf 963870385950048390)) (node (lf 103916399648923) (lf 837761893560287256) (lf 103916399648923) (lf 103916399648923)) (node (lf 1826911) (lf 9150593986731289870426) (lf 1826911) (lf 1826911)) (node (lf 2072701) (lf 666607517010395144) (lf 2072701) (lf 2072701))) (node (node (lf 1319067) (lf 105564390883363) (lf 1099005860212703280) (lf 1319067)) (node (lf 663623) (lf 927847086824210460) (lf 663623) (lf 663623)) (node (lf 7986798663) (lf 1098955282677751820) (lf 7986798663) (lf 7986798663)) (node (lf 17248821441) (lf 9002902895471056437256) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1335431) (lf 3522833) (lf 9003056017858387312648) (lf 1335431)) (node (lf 10805813393) (lf 1116988376039227438) (lf 990902974870536248) (lf 10805813393)) (node (lf 12101532535098593296392) (lf 9298167905236374257692) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 136905372803303) (lf 1044916484390510612) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624270987) (lf 3277117) (lf 7969840197942238478356) (lf 13624270987)) (node (lf 127554691580040) (lf 131952334995540) (lf 8117540285406610391122) (lf 127554691580040)) (node (lf 1089990970752647314) (lf 8265069182209072152622) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16040911023) (lf 115461539381296) (lf 16040911023) (lf 16040911023))) (node (node (lf 87970662154376) (lf 3178861) (lf 108857020432420) (lf 87970662154376)) (node (lf 133603213598867) (lf 8043600150440423374864) (lf 133603213598867) (lf 133603213598867)) (node (lf 136354476007638) (lf 1080983770222166106) (lf 136354476007638) (lf 136354476007638)) (node (lf 16577880247) (lf 122610311200848) (lf 16577880247) (lf 16577880247))) (node (node (lf 12550627475) (lf 1134996725959720976) (lf 1062942977796210730) (lf 12550627475)) (node (lf 1548475) (lf 12885590040) (lf 1548475) (lf 1548475)) (node (lf 1013431976714764448) (lf 105012487553032) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 141304224653533) (lf 747672308692598792) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 2483200005) (lf 3522845) (lf 891789696731381772) (lf 2483200005)) (node (lf 1315106069458231330) (lf 927843788759089210) (lf 1099005860212703288) (lf 1315106069458231330)) (node (lf 14832722061) (lf 8855274917277769089064) (lf 14832722061) (lf 14832722061)) (node (lf 7315742763) (lf 115461539381284) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731940485) (lf 3244363) (lf 1098959680724140052) (lf 9731940485)) (node (lf 8633913991695749628042) (lf 1080987066810892384) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7852499029) (lf 9297996782744185028662) (lf 7852499029) (lf 7852499029)) (node (lf 1153054011731837160) (lf 990896933328093234) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 7748434236364146507923) (lf 3277173) (lf 1062968266563715108) (lf 7748434236364146507923)) (node (lf 65424633258007) (lf 8265069165716397735952) (lf 65424633258007) (lf 65424633258007)) (node (lf 9224371956933029675210) (lf 9150566958536455831630) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905775554777) (lf 990910678095855704) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 86322065875085) (lf 123158389325848) (lf 103359462211632) (lf 86322065875085)) (node (lf 516155) (lf 1008923970718318616) (lf 516155) (lf 516155)) (node (lf 1990887) (lf 990866691188293640) (lf 1990887) (lf 1990887)) (node (lf 2105595) (lf 990866690986606600) (lf 2105595) (lf 2105595)))) (node (node (node (lf 13355786375) (lf 3326247) (lf 972858889278357524) (lf 13355786375)) (node (lf 100617059360903) (lf 117660630409302) (lf 990900775847329862) (lf 100617059360903)) (node (lf 113813078204559) (lf 1008898681950863400) (lf 113813078204559) (lf 113813078204559)) (node (lf 13429788193594314408036) (lf 105014501179430) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 3154239495) (lf 3293523) (lf 91264834125860) (lf 3154239495)) (node (lf 61026049810471) (lf 981863889643962384) (lf 61026049810471) (lf 61026049810471)) (node (lf 119311441649815) (lf 963875885856505914) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577880243) (lf 129755190755384) (lf 16577880243) (lf 16577880243))) (node (node (lf 1237015) (lf 3539325) (lf 1044926379994775590) (lf 1237015)) (node (lf 1405189058262908968) (lf 9298167898639304491024) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 12839492374438441861204) (lf 1117015860944044116) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8255332443) (lf 5460866824533992112136) (lf 8255332443) (lf 8255332443))) (node (node (lf 8117414157133615939724) (lf 963859940924637212) (lf 972892974139195440) (lf 8117414157133615939724)) (node (lf 1630279) (lf 8264898035527627112476) (lf 1630279) (lf 1630279)) (node (lf 893029) (lf 891817738975625228) (lf 893029) (lf 893029)) (node (lf 8658034801) (lf 7748479262460251439112) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 79174032212100) (lf 3195187) (lf 972858889278455828) (lf 79174032212100)) (node (lf 57728185999399) (lf 963883583041880142) (lf 7969939306820854759498) (lf 57728185999399)) (node (lf 7583965201) (lf 9150404811357684154414) (lf 7583965201) (lf 7583965201)) (node (lf 1941733) (lf 972870984376451114) (lf 1941733) (lf 1941733))) (node (node (lf 26939175837705) (lf 3195229) (lf 120952453464100) (lf 26939175837705)) (node (lf 1369155862660497448) (lf 756683907872915472) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 5973401625) (lf 1008919579114340430) (lf 5973401625) (lf 5973401625)) (node (lf 16980549861) (lf 1044943972181205062) (lf 16980549861) (lf 16980549861))) (node (node (lf 48932092846089) (lf 878304191582781456) (lf 8707854085975643488294) (lf 48932092846089)) (node (lf 102816351084699) (lf 1080956277062172696) (lf 102816351084699) (lf 102816351084699)) (node (lf 778319) (lf 9298276025712291807322) (lf 778319) (lf 778319)) (node (lf 68727329366077) (lf 8559955857719852957704) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1826977) (lf 981877088682983464) (lf 1044932977064804402) (lf 1826977)) (node (lf 5973352519) (lf 1008911880117026844) (lf 5973352519) (lf 5973352519)) (node (lf 16577798375) (lf 747678908379611156) (lf 16577798375) (lf 16577798375)) (node (lf 3219847) (lf 990866690986868744) (lf 3219847) (lf 3219847)))))))
set_option maxRecDepth 524288 in
private def p38173 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b028bdc8ad128141b6836917aa78b01849df8266a787182c301874ca78301a430683f4a77f03c4076802ca18312e425684c5218112761ec849ca0db12b4262906ca77b0f2c0748946a77706440dc53b9834a039410753b78bd218ca9dac2172767244c0dc883f914620fa9d8c1950ec2121c29553af8ed20e1a2c9c5790b254eb6301863289eb143428284f5177d4eae34986910ba14ea64858949929625229d3c579042e15642c7435986b22de41ad8c3086b30d741ac8b94a74b180c31753a3a1a612bc952449d8dca12729cbd39717514e863f386790f5545ee83784af22f54e7e84284af23cd127609e849ca73b0f5c32985d0a7371704010826887130f1c1c453998c7e02342d882ad123621b6450886ca72f313c1ab8ccca72b04cc24f53938032008403e5391808e057400e807ca71f0174134538d8c16181c3ea538b85620e1a186c23506194e2617c8c98a70f0f64099849ca70b1da41c45061a70a41742539060a70b13042579136917b1f9c45e538387b212729c0c04701054dfe1a9817101054df61ea860107e14ba611b860304c921be974886e901f035c171433d8bf21b4419e85b104a6203c48d438b878e0e2a9bdc19b03bd4de610f80c302350bc61e582f0a6ef0f1411083cca6eb0bb49b9c69f0d3617429b8c233011a0aba813c41507fa49b2811d02702fe05ec8115027a08605e481343d38fee0f4a9b7d2e510214db69b68fb3020240da9b6c103020a3d8a9b5c7c70f7e1d4a9b4c7db0f114b8632092e126c94d9e01e9362a6cb08cc04982aea6c7177c1ee48ad920a22b2412c9051049209e4508826a0374024256901aa6c316f42df8774a59316d42db8774922f183496448678a0a163a234c58101d611a242ec7f70b4120763f587ac82d3120410e87e30af21a2c1e180d706ca241c4868963126a21044378961103a24cc9ae82e30216043435b86b9054e17cc027808d006218fc2ea82af10d6219c48289451012245c42e800f0b62094c0b4870d03ea1ef40c5875707154d7e3fb822907a14d7634583c305f2035c170492f92aa255c497535b81d2046a1dac3b526b31fac1e853578af21f8c2408590923b177448e53558ec61f943ea45a38fee168a43ec0930559047e4a7887c8233047c0fd8118a6a70bdc58645a38b0208a42d1535181d6045a9a7c5df0bc64a721a0c3c106814d361ea806301ea0fd218ec02d259a0c741a8534b892a34c29a4c96310dd4d1e0fe820d022d4d162bc8591036e4d0e484883792ae20da9a0c513010d1d8e3b287630ba14cfe87c915704e63ee299ec64b0d45099e11b8266a59308dc964533b878a1fc41e95339878a0f4a99bc1930a594cce34582f70d714cbe345824905c54bb62c380f525d94c8e0748118921f24444875321809248ce977802c92471d840ca8370917b1a443ea480b8b060f1c3b987d483c708a41e941e183c207dc0f148038b624ccc33242438bb6090a3fec6970d891d562e99111045e010c1229323246a17ac91c8855101622b43aa9207109a1ff445e85e9246e4c8482191110086174c2dc85b707ba4cbc25692332456487424f863d0a4e10b404982c123191d5642a880b115a21444018923264648d488880430bd648e42f492370ba61dfc1ee8665246618f490e47518eaa1f043a85319a64e2142919c4c5097e12b48479233245604cc2dc85b7095a4c6299ac28704814cce48f894f122908fe117823ea62b08bc98a53318c7a1982997d31107ba423c256813324554cb631f8660a6571994994c8a9264f25144915325a42610049115323881a488a403c807127e1bca990d111007648e411785d3048a174c2dc85b7109a21543fe880b117a22b41ee9311097e12b48479233245604cc24f85270a5e4874047863d08594c7e392817506a14c762069234a63708bc1225319a45614bc24f5317917a253c452531580760912989c01b002601fa988c5e3008213141ee530f8d7a1aec3ea530d8962049c0aa530b8bca0912984c72502ea13a2983c21703ea163c4208963120d4c160aa930390a6208e4958822a60322f44a78810a5ff1cf43a187d4a5fb059c38492fb830e4be639c92f7906224444a652f58d2a1b12979c1fb03f20bc43e68352928f1a5c17840878782059438583430e72221c4b18946810b021c00880848d9316042d146678e821d243ea46638cce169c33146c38d861f0c36452f18c7a1992977c12f025a083a976c6a108d14bae1e586a105e14b661e582ee8f63161c350846c8f5f1ebc3df87b090bf161c234480f901e217a431d2d910c54ba64b1892ca5cf253c45e48b18ffa22c2972c94f10c5001e00380030c7e0ab248ec77f0cc9224e407889291bb201c46e47ff8ffe2472441c807110522ce3ff88b2a5c722fc4a288daa5c310ac96fc8c310d54b7633292db917a4b664a7891e90b7254442d42eb87960baa461c80b1185219642d895110c94b5e3ef873690b3253c42c52d59102251443352d3921a4b4649a881ca59f05bc0b9802ca59b05c40b6802c87a30f141e852cb8d8a17a436352c980d209a2963c583086211a2962c89512c6254a961c07900f600b2960c5070a0a13c45e052bf83f208040ef52bd846e00842e0826aa57712fc2539230a5730fec20a84111fdd09061178240a56f29b44c182f9142d4ad60308065041d4ace25084b32185) (ReplayFast.packedGroup 6 0xdcaa41c7f30b4152063f993d4a8ff1fd4363547d91762432a3dc25506a608244a35479919e2462a3bc8eb09a951d6039810ca8e70674a1653ffa7fe1adaa38c593279a061a9eec7e327ba4d5aa37c06d048e0a7aa36c7e90ada500aa35c82d103551a642b88ae821f01cc288810f28cf4b4c2c95465a692206205fc07b017e0462a31d2cd06a55186071845aa8bf1dcc2a3545d858e0462a2dc6750ba1516605f80b70059515e389816b09a9515633d86c28d1b1d740c883bf0ab61f7410b8579120e242444a8837127e0dcc1b881b903761e2c3c492fd011a18fc36781250cc2247c972811f0b620ab418687110d1a2452a06c6892819514e3b6819f063e0e32a28c57f01c62032a27c0e9289b0ac496c544b88761122a24c78b12bf20fc4af5447832a1d841b95445832a14b2a21c2bf0599510615382cca87f03a49bc543d80ba099aa1dd3dd0b2150e630182668ae3088c2b885a0a86f15b42d053d584464f52a00d401030150d60ce8544a8671a2422c54318cae113aa17c75b0a5950b62188544a8574f44a14d3190cc9504e10b9412a84f031410f9416a84b10d4053542388624bb2a10c431283f069c3b98544a83b052c0dc541b818e046aa0cc181106623f2a0bc0eb0235505607492d8a8274d5c9a181baa82319dc97a540f81d24fbaa06c0d908b1502e2f58632a8131a04a03c0c7089d501634483e108b5500e11385a0a80320dc41553ffa7e6164a9fec3e1083d4fee0c9875b27f3121c29553f78ac612629fac59127e7243c49b537fa6fe04329f8c0e905624fbe34b92d8a7db1a8496c53eb8d1e0b8a9f4c603271d4f9e7de84b91f894f96086937f0d714f8e46e88aaa7c31d6c29553df8b1e4f763c593db927e24229ecd35727af4b4c08643d3878a0f4a9eac56f0b4121b6436884aa78b245448353b9901a241a9d8c22126714e6602c805b041d4e5e0fa8918a717042c35b937f903e24e29bac69508d54d4e34a86bea68b036408653418bc6441299bc7dd266b156c2c7532f8cf61ff2985c69705d94c1e44e8912a5fb1e242ee878a82d30f1c0b452f384664e6218ec3c906394b862bc930685df08dc177496b87924dfa19ec231067925a61e5937492cf085c9a249658a024bf24b1c2372789219e3f08866810f0d6c043495785ee4cba4aac35b2681160e2c193b8917b15ec9d847658eca22f24a8c09325c1203e1e1880e929f0f2c9c5435986b24e5a4a5c2fb26a521762c0885c90fb190443e49458fea1b1249ac57b266d24460fe92f283c71fcc0f14905807e4c2a47dc5e52635090e11782429147176c99a4309846a0c2211ec22f04790b861e182e0855f08cc15742ad84660ab22c8c5790b210d0e1e0834284a708c4129424f8462093a128c23104a10936118824c85c70f0c171434587820d121b7c3bf06dd0b961e182e4861f08d4187430b846a0c2a296c57b0a5911662bf8458908b228c422489d91462272446c8a3111920ce4518832903f228c40f41f5922207d241ec9111079233e48888ce9143244447d4831922220c2007c8a1001d215e4508856902f228440b488591422212404c9051011235648288d4902b241440a48df920a237a499c9351265233649a88cc917724d445d4871926a21c2475c94b11d522e64a588b8927f255c4aa48f792ae23da44bc957112d24564b18914901b258c40648f592c623d2473c96311cd231e4b188c6912b258c44a488792c6221a495c92b127d240e495890291e724ac479489f9256227a448c92b112124064a28900917f251445f4879928a21e2409c945102523c64a888f091a72544469488f92a2223a43bc95110ed16c64a785b08ff7253c3fd48d7929e235a3dec9670f7925864b587bc923725943de491992d21ef248ac9610f7916c648a85b09097246c2d84849923216c20fac84903e9211e42381f4908b212c0fa4841908a07d2406c84103e9003e406800e901320240074805900a003a400c801001d1fee3fd800e848b08bc2ee824486db0efc1b64371877e0dc21b9c3bf06e514ae2bd852a89a715f426944d18afa134226ac57d09a9116e2bf845a8b1f15e42c7458b8af2162a2c6c5790b194ace25d92b2a75f0f1c9d743d384520f4a9c7c237271d4e7611c939ca70b0f1c9c2539587b24e529abc21d26ad4d963209364a7a708949ad53d18bc24c52491c3bf1245251e1e5894685db0f2c17642f387960bca236c58708d914fe2c1853e88770f5c21d44678b0e119a232c58708c911ae2c3846a869f0f241a7435387920d4a1aac3c906a912661ec8498871b0f1c1c64387878e0e1a1c2c3c7070909a611b826884cb08dc132426b846e09aa24dc3d90935098e11b826287e70f541f944ed8b0a13b2275c58509d513a62c284e8869b0f241a6435187920d42190c23b06410afe11c82be87eb0f541fa43f187aa0fc21f6c3d507d90fbe1ea83ee893f0f6424f44e58b0a1392273c58509cd0f3e1e283ce879b0f141e653c18d2a4b1a2a3c5830a8d150e2c185428a83160c2a045458b0615122cfc5810b3d16762c0859c8b4316042d0539b87aa4f022e7c5cf27350ed611083b4a6131614984531f87924c7a9e7c183279b242c416c94b10590bbe13182690c0e0bba9e5d1050efa43fa9e4c2eb01e203a403e4843908607d2430c94b10c122264a58888a2f745ec37853c78d2e)) (q (ReplayFast.packedGroup 6 0xf246fec13d0dca0c826d1ce271bfa39741948e6f0bca368c7368e271cb23954141823f10a24c9cace95a8ab5b02a4a204da3ab6a39741918e57065239bc3678e270bca4c6c429892b2b5a1bc416383b71b46011c0ae8133095a398a6d1ce551cb20a6c6d155ad9cba0ca473795ad0dda39641e483c5077256aead58cceab5b39641e483c52b5d397671383c70792397472b83270262396473783210bca1b2cad995b52636214c49595ad2b621bc2adac0431c4d56ce1e383c902620c843728e63064e12b473755b187920f1437695af99860d6c5cf55ad878e0f2409883210dca398c3658e27064e39bc2f284ad0de556ae1ad8baaab3b18fcace8e529cbb39547138e5d1cda178472c8283047e214499382cb2b3a56a633086af1cbd397671383c70796397416286491baa395415f803b011256ac42a88152b5156ae713823d05063962ad4ce27007602b40818e5eab4f08f4ad2c7ff0159397672d8e271ca60d9c16485e700864c6c42692e51cb94b560018005055e4b5418755a39a5656861ad8cca9cbb4d942208e5c9b47375410681fd078a368c08a80ff051e2beaacfc08d016156761e383cb0c7218f415f80a51cb94dc631f93708fff204c428461d909e1ffc42893270bb61aac33085ab0c394c0e01f815326060902acdc4d7270d566626b95978c020fcaacac6d302561232ac9d31b0de224ac42955918d9e1bc2ac7c6d9272956361e483cb2b17017413155118d165442ac4c3bf0eba2452a82c1fb04065412ac3c5bf07e2560aac2c239046e0bb2ac1c49709d91b7e37186deab03332423e8b1aaaff1d743c5557d863604fcabdc6d9066153a601693bf29d155e601f823caaef08540dd55758fe6500aab9d2d905e20ad412c85d0aae31c2427e8732aadf089cab6c7f30d9155ae1008546aad31f043e686c0aa17087406c950b0b25559e062821f03bd55960d387730a854f6e3ee93daaac71fbc3a740e781ca039c01654378fd250daab0c1912abf1d741b8555d8ada557242ec22910b955763f48681074e1eb2aadc7dd0a9a1642a5fc21d08ee52faaacc21d08fa164aaabc225267555562ad81baaa9b225c2bf954caaa70c143748332aaa3156c631554f85124402aa6c689123551261c89448aa97552caa69115050a46e2aa6c293051a43c2aa5cfb31faa0a1c7c45549868622364468912aa8f4b34016831306a1551606393d2a643026411c93208e6b1c2c1ad8734aa8715542a98d60aa8308941d583ccaa570d6ca95434386b605943858342aa7f13f45df553d89fe14546b8553b8a22143c2818bb8a64b4c9491a553982ea13b2a38c21b28e12dc62a68b70aa6f1d6ca1d55358436061aa99c7090e6d54ae0b2952aaa6304ec09b820eaa5f011c0ae552d8026006c041552b8fc2086c289947099eb1d743ad8cf4aa5308949acc7f5267123961d7935891c70ebc1e748338eb615449b444c7898e238c47288f5106614ac0f58180aa4f0f1c0cd820e9a93159c2d04b43968611cc23f8d4896872d842388b42aa4b1fd497a54b780e652daa91c6a101ea11aaa12c0ef284951163b09444aa4318dc5ae84731a8918de23e846f168518d631a85b30c6d52ae10a84810fc61564a55551f81b2085423b94912a3b4b4c085538b8fc608749c5551b81e2097c17854b3a966042a9dcc57909f6059c9dc8592a9fb1a84a7e551985d608241aa551780e6061aa8ad3ed1a05544e3ad878aaa230be435b550f830e20c444554efa9de06e2a86c04700fd542e22c9509919a2432a83c0cf074a4deaa82c0cf03b1540e0ba84eaa7b7163c9ed87889947036406b8ca2a8771f74a1d5501a77e0bc2a7fc3d907ae1502a7ec0f505e153de21894f6a8ef51dc46554fb908a2342a7cc16b0e264e5aa7bc7bf0f861514a7ac20310bd53ce99c87c10f865372a78c95f037553be41e889aa89306443ae9449037551aea358108908320b442054ed92be1e22a75c2fb00e24f5aa74c2b325b1539e1df8895101a0dc40af94e5860a0d42a71c8a1113553860c9852aa9bf080c2a254db84aa0bb417587cd29b5212622d84590be2212421654dd84aa0bc4a6dc20906a55366306806907e552e61cd94b8a7db03d49f654d7902e22baa6ac2af009e534e404886aa9a301b412386110545520e1119482a99f03149a854cd808e4e6401654cba7b6163aa16c767285952c633c86c4a74f085c283814b29624e9aa64c8370375531e0ce856703bd53160d38388a987052c0db54c191ee2422a5fc0d902154e2e34480d9271515c63f48570a97b1fcc99754bb8fce19e43fe54b9a91e0ac41e881f703f6521a402c7c92899058e0b18161061a220c4025485832252120cbc197033200b2a42c391290952de0b28186a6b308949ac54b5833a077aa59d2d1108d232647b88c8a7cb186403a93e4a9634f340c454af8f821f1c3d654ad902e24a2a55d48d26ad52a638e87d48dbf1b7c3ea54a78fea0f42a52c7c305e1522648785929187066ca44484991862122a51c03d0161528602f807ea93f194415f549d8ece15943d6549b8ff65266426931aa92f242ca4ac8b9083d524e10a94910d1b0e4434654918ab61f742c8548f85621efc3e1838b04065132a46c90d12664b44483934905f6035c3459333101e0a04086548b8ada1eb20b4c2f902d152261589487a89a1f241c554858eba) (q (ReplayFast.packedGroup 6 0xb5c05e8d9d008a367c14d817916e5367606d95fd1c520b5c0208231005a0134af5809329a621f26cdc2d71c55361ead8894092872164128482191564c42296c5e3012239741e383c91c9e1b6c1908327024238fc6fc84af008217642ef85d30b52036c11883c707921b6c190801d064a38c47248dd11c9638bcaf78e290a5a208446b848d0992110471b80930ff6015cacb8e328a5b054c0aa817d0362390c9868e468123179c72e80db078e0f247668943008614b46ce8de71b9a049c25780911bea1b6c1908ddd002a0074138824110aa20940a9817900fe366a048c9431d9a14b46ce8dcd1cba379c25781271b0e010c3668dc30482024442a8853104a24ac0a995f90de1370e06d826f1bb1367606d8d9d1e6e370cad98f3384de3aaa6e1ce5d1e6612bc093804301b60f1c1e48f590db60c8476e8015003a09c41208855104a054c0bc807f1b853cde79b87270086397406d95ff098a4c4445788ab10ae24ac12086f104de1b3474f55ff80863974afb83dd115e215cafdc0431e260902afbc4bb095e3cac3a38f3a9e6f010c72e80db2bee12bc26084c51e763cbc2f586db0e023b443bb87a304e2090479b8851264e199431c863f2bfa39eaafbcf132bc3010cafb4f13abc2036a70cc3dd265219826cece1d1c0e3974708804301b609c41208855115a36747118da3895a0f726cec0db04e2010c120885311220f1c1e486db0642005400e8da30e4e1d1c1b18e1502fe01fc6ce4da381b6091c1e483c506b2093603f829a80130024126452d8086250c7668e5d01b614b41388f131c3a38446d18e23095a57da6d1ce5d1c22036c13880430db6090442a8851115a21e41ee85eb0942129c70a8e190e8e1c043d18e2101b609c407c8e031b463832789c0db0a5a09c407c80431d9a3974120885510a222b443c93112bf612ec25784c11e663cec7958f2f0bd61b6c3a38e9f1e261c043d18da31e6d57ee06d80432bf5575609095d4abf30f241e2835b198557d610681fd023514b64a1852d1c0e010c72e8ed1095e57da986c7a30e8e1c02048c091048114b606d826f1d1d024636684b1024e036c11883bd109a215442988d7104a24ac246848f261a054c37886f30a021c240b3875b0aaa064c10987d90e7225944a6804f114207d43fd80910a59368e357830292873b3406d80431b46250c42b82412bc309bc1388e8e9b47010c1938e5d01b6368c6f38df51bba12b4afd4da3ab9616dc2e285bf02620c9c72e83052bf257d439395fd2bc2010c6d188fa860f036c16b8306abc3010c06d8f592bc23a24138824110a221e431686a51d5e0b5c17f55fd878e0f2cadb55f59cba0c9c09895f90086036cafa95fb84e257daafcc0492bf2012425684bf2b863cbaafccf3b094e570c7a955f79b460902afad5cb0d960c14af086f11cba0c14af095f3895a3b42766d5f3064e103430887c50f9e1d3406d8247053a0f241e283591d9957ceaf9840d1c1957ce02180db04ea090c72e95f3081a3c4aaf9c855115a57c625783dc9b47368c42a55ef878e0f2c32495b6abdb16fc1354efd847e3bb698c866081b73bf406d8e69081a0fec77655db82fa054a77ec0db2bb639a477e83f71e4157ae21f8e36abd32044973842aabcf0be45c455e58db24e0aaf1c12702a556ce01f95b30481578677083271d65577e1e383cb2b9d576eaef95db01b5577e06d8e692bbb0ff42078eecabb70f241e592e9053239a46d583f71b6157662e282beabaf1d1c31655d5824e0f1c1e48e5d06421b6c79d55d386560cc472cc5eb0f4e3962ae8c125024e38b472e8e3eab9f0b4c1648649057d57362ec85e71c9123b646688ecab970f1c1e495c982620c82ae3d2f7030521be17c951110de203aae2c2f9191d570e0e9815cab8312bc26284c11c7e393c72386d92b7f17b43d18700ab7b14bc24c55bb8db24e1aadcc2bf059556de04c82beab6b023405655a98b7a09aaacec3c70796522632980a5057d39be320842a911752244454e6d8d9a1232735c5e5048139a61e483cb1ccb1834034826a9cc7010c2f38e5f87ba22bc42b931a9cb7213442a885125ce2054993842b015a11e43304d8b811e362a72bc4d71ca7017c1f94e27812619042164dd5811e02c26d1c8ad07b9036e06d8e6b081a397a6c5c855102a02c21cbc85312561bba183c3c907960f1406fcc7506b62e2206dce270bce389c6d1803f26362154429889f2b6a39bc18380db1ca6037c1cb83b91cb5037e713803f263621449938d8b1cb606c473487a301bd362e3d280df9cda567433240db904a56a4713803f045e362c1e383bd07920f2c1e2815302aa084c6888cdd191e330c37d819102ca343c1a1888b03ea037c06d8808860f56d47378e271b4600fc98d8855104a56a43bb8e5302aa37541e383c9078a33746618391060e396c1928e569ca756d47378e531b4539663a38e558db21c02729c5eb097639943a387010db212bc7314dd5ab6a39bc7138da3007e4c6c42a8825109a047cad483c502a60554adb8e531baa06b472d83251cb2395c0be830d1cca0d6c3a38d0e9ca7152405482131b160f1c1de83c907960f1466e8c8f19860e440c881651cb606ec16088351ca6395416c880cab6f1f140fe83c51cd2156c2d08d0aab6b389c6d1803f263656ce42a95b1915a4c42ad4c127024a398c72b8e5d878e) (ReplayFast.packedGroup 6 0xc3296ec41507f6103496acef11d8a36d28bdd47908b53d4ea7d8458908321040c04f4f88ee036410e946702193d1602f93809e6f02a42234e878bb64c52070c5810b0a03847434f2f8fc2163c789d3a90e713c062f18edfa2f60f72768c35d12c93b3631e88db11ba22fc455842d00064d8a762c5850b0e397a403c8071155038607083f91e013afe0528653087537763d38574899b01046ee931088ab1334265845708aa4e5a6e3c5810b0a1472070c5850b0e104c1f7805f1b8d037606e80e10ff53ace1a88353062a2f2612e85d096db2db47598bc30ab62f22759c54f0aaa2f3a6eecddd115d3a1e28e8f449d031f8c240935710274fcc35c48019026200273dc67b0d8139de02e80829ceb0b5c1284e5f80be0fba3c6c7dd0f193046608854d1815396e3b981a70715393e31e8e198bbe3862725c2370539219e2bc85570dda219c9d4873696e30e8c9c24b6d96da2dc45b74e478fda1d4a71fc7ef280538ee02b82509c6f4f44719c08f0c7a396a718c85727a138a63b3853e9c4706b4982931a9c430eec1694e078eee198a702c2d51bf30b34169839f057d37d604780ac9bdf14946f187ed0fa9379e0ce85469bc7149438c851c9bbf023c31e842a9bbb209c0a94ddb8f8e1f046ebc6ff0f55374639295389b9b023c31e92dd0855370e15b81a307090136095830f009a4c6a65ecdc30b5208fc42692e5023e32f26e1c30b25aa220c429823c9b4709bc1204d9b8a5e4e5265ec30b061216bc00682ae972f010c2f383dc860f179cafd42a985ae3a8a127c5e50d9e0904186804d823e2132004ccbd0a5a024406d83c90086179c0048ddb1b9a04941278dd71bba0ce41388241109a216408f830d0b5a1b2c36982531bce013402b8ddf055237ac25d817d172d0aa61e383cb09ae0fcc9c185bd00460afa127c24f060e3772127c1250bce010c25784c1097613146f38def1bd637d436c8ddd01b60ce41388241109a216408f92e7061a0c242d785ad049e094c154804d00ae377c26b83ef09321144293852f085e378a004c0db048e1f4c3e283cb0582398c0048e051cea12bc26084bb1d723afc75d82c71d66574c7628e8d04e23b043608dc28013398c2f3804301b6366c6d18009098212fc25384b31c3a388c7088e150bd61b643a387010eee1e947038e2104e218fca1482408013398c6cd8da3001212bc25d84c51ba23d4c7a78f2f1e7e17ac36c874707721c026e8cd9b0bce010c7898241109a4b9408f8331097612bc06d8231048e0f241e587a71ba20b5c43e8df91dba0a7419c8c209bf3131425d84af024a036c2f58df92bee3b4438083390d960c326fcd5d3087e3c226e8ceab1d3e574c75140098bce010c06d82c72636381c7108e03109a0ce4138863f05ae4b9442c80090559368e06d82750c220b1c6d187d30f8a184436080db048e0f2c76f8e8f1b870a7416b86ab1855368e06d824707920f1419c829d1861366e16080db048e1f4c3e283c91c0212bc26084bb1cf63a0473e95d3058e39dc7418e871ce61b0414e833904e21aac61c4d878bce010c98d4cbf8086397a65ec0910655250618788851095247632b82ca8a5b02442968e2e910337e42628e4e8a5b37442968881123a38fc25784ad1bf20ca4727491d910238b406d8339048e0f241e5891d1bf2130425d8e471c86574c72482c11281247602481d1127922064408e2d01b60ce41e383c9078a38c4195832d197a38fc09986d9093e32fc48e8e28997f01243e582052b3a570c2a24cbd81b60ce4369812b061a21fc4478e2b04ee0d7a49ec13302b922063938d87009224f471680db0672220472784ad097e38fc72381332b8522067258cbd1c7e1b4c095830d11024c9c65f83291c62366c1b38e292bfa36762da85c50e01366e1e383c9078a32ea65fc5df0eee32fc71486658c7e199265fc5df2bfa18e43324cbd9c961f2c3e2820502661b6424f8cbd1c8e1514ace8e29197e0ca43d64cbf878e0f241948e310f060d9c65f4cbd8db204cc24f8e4b078e1f4c3e283c9065238c42b48e3b0e0216d42f595fd1c921afc71486a906ce32f26c3cdf9095e131426084bb1c7e393c7238e431b0e1e9c1954d878db238b406d8339048e0f241e587012ba616d472495fd128309fc7148e2b053a0b5c610493d8e4e24f4ae08df8927b38b449e82c7065924f6af78e2901b60ce41e383c9078a0ca4718891d86ce32ea296ce2d060f036c19c83c9078a330a0aac6011cad024672e80910a5a374471f83071c9e0c9c1928df91c62575425781551c5238ac06d83cb078a0b5c647415580820f1c1e295ef2bfa392c31c83dd115e22a4413932702aa1994247c39119b90c1e048852d1ba20c1cae58df900820f1c1e483210242397471f84ad0d9a361c3789311115e209c0a995f91c5d0c1e72e8e3f095a1b342e295fd1c5224747258307088611047238e3701261904294848f25c610b2183c5c52bfa38a472e8e3f095a1b340028e2f127a22ac4958306927b368c71f43078de20c1c715491d8b8a57f47148e5d1c7e12b436680db0c7e247400695d11bf20c8c718877f0de624ec9728d9b055924762e295fd1c5218fc72e8e3f095a1b344a08df9064638c43bf86f3127a4c9c48e49419cba38fc25686cd2b62250437985c52bfa38a418d85cb0476036c12383cb0efa391c7178e2b04ee)))) (q (q (ReplayFast.packedGroup 6 0x119ab72c24705394ae623d92b8adc720c44a680b2adaf11ecb6b56e186220ccab6fc5630b3951dea3b845aad2f1f8406c9696adbb1f343e1874cadb757f489856d988ea5b5e10d96b8adab05bc24f56d384aa0a72b68c3fb2325135628a816709a95b3e1008354868305941a056cd8a8a14fc0d09382ad971f8444544d587c21c2426a488b8436222ab64c7e30b255b160b28182a5731854b62488b8686144c4455027a04e4ae2b50c6150a2a5a82b63c5e905495b1628796b8ad874bbc0bb56c188e233fab5fc0c125995af62388cc0ad771c2c1ad8738ad731f8cb238592ad6f04e410756b381d65acab5ad2f7030d5ace04b809b2a7a59ac23356b18f061dfc91e43e78bf60f9ab57c1a7033e127ab56c525093e13a2b55c5130fc25aa60c392f70e6d5a9e0ba8352ad4b14643a956a380fe017414e56a18fbe021a4a1c94310995a7e00e807ead3b11f43f09696ad371444aac5699ad32400a003c63f0cc2247c49492e510ae001c120569987fa498ab4bc21d0a1e164c969d2d3021138ee2fd8e3aad2b17ac19a56939f9a0ff49085691a3260ff47d7568f8a2a021ab46c03b03ce56d239dc03b0006079e3ff82408313062480983f91fe906261fe841324dd061639d894d106206240f38184ad1707ac0dc41bd8ab652449a181bcad131314731534da7364d34175568787e203c4175563dace201a4b1e5657a6b6595ab42c37506615a0e13b90e2ad031524227567f86ba2e9ab3ec06504d159ee0ae8330acf30a3c13b8f84976313f42848bb0acaf595c08d41d783ae1112b3ad6752cef102c2098f8eaceb3e4c207912cacdb59b45e88d630a0e3602b39c1a7071959c60348266acdf34042378d24a5f31c2c97c94b6acbb59747c7566dacda2f2c2828bb6acdb144c2868d5c90cf1c2c43352b9a572404280fcff707f6407ab35c06709be0fca561cac31abd59a686790d4accf0c942f75665acaa0212b31c70b02ca4e5a870d13d04f64382885c7e10436144c2c94865a2163e22128c86504a159861fc911eacbf597c20983f91f195256a4a88caacbf3e4c1fe9120acbb0ff488f48b787c24ff426a88e7116d592eb258f98a2170ff4885536f80724dbab22c7c30f9a1bf4314874ca6df58b49b795b4a8fb51f42c949318fbe24c28a2c2270d9102beb2280af228959163559644a79f4f3c2c9565b87c21352b2cc2090229595e07586a2acab089499c4f138a1e3c4c2c95653881e44d2059c70b0e7102be3579130800702cc00180aeaca3017c9be564fa752164ab26c19b071124c638586b30e722524498564b881e44cab24c0e905d5591e48689330d6559163589132ac870ba43515641843e0762b1fc05f07e158f6350960aac2f0494ae04dd78f921f0c6eb4efd8bc23bf2026c6d3009953a6ac294e8aae74dccab953b984364ee2087c219021d0c762e5831cac1f1444b0b53f3811a4fcaaf8c0412be1388e01d8e2290cf1f64433461d850e1872a9bc54d2a6d542e23b950a90df1a2c437538b88f24e2aaaac2172aa952de10c94b6a58317f4b0749bb842e26ea27ac4f52581547610e951cab97153cae5563b80760902b1cc03f048158de01e83dca5e3177c97855438a9e550a461c3a5118550162389404a7f7154c9fd49578786255a4aac7e112a958a614c9628ac0f05c4b0355838e3a560ab1ac3912ac155763b4955c9a93088c6a454c78446531aa48c217292150b62b4942ca8e715aca39487d846621f20f1c3c503c524161178904a6eb03ac9ba563383ee080c08d5631947629d41c889d4997f179c2608cbeac5f552c14182911f2d58b6046863f055958ae21a80ef08cd540e3929502ac5317ac3a393acac4f17f42ff87d4ac4b08bcb11c7fb109a08f29eec55b27b9219e282886686831c2c1a056218562396ab0fc099012a4b62b0ec5912a12116ab0dc19d0a855866111859eac2f01dc1ab9534ac2b1f343e486e72755584e2e085b90c59350e3b58d42ab0f019c1f74fef881e0fdc7f74d43833a124c2b58542968300740b79586967f2d0459f847308fe350a59fcb41167e11c45ad56118c9610eab07c6430bd217425a0c47d08f611bc5a0560d8ad6127ab05c60507e15826031820eac0f096c1a9554f851e0a54aa7560588e633fab01c5030a222b725e7d6031ac2142c5e756038a0614445dd55ffabfe5806b008101020a40eab00cf6702063ef2affd1d52bf73ff407f904aa19f12fc26290ceabf357e420795faabfb0fec206911ea53757f41fd83f7253557f693b840d24c957ee20a83fd24c157e6afc900107f63faaafcc40d07ee3fca799c0db04ea3ccaa9fc0db04e609bc6d2553d8b0e03ac10749bb8a9e163a4dcc9b913761742561c7272a7a54fa556caad09f62b0a6b8c5790afa35c2960d2c1179a4b0427b8d70abef1a642e855ef8ac610c4af5d4f70b4207dc0fd85450f92217aa8ec2f901ae1204a8e9356abb7036423c868908b5574e36d8700aba3089c08d541b81d60894a0d54cf843e533aae5c1931021570e10b81b89023085c0dd40dd81b2037440880acab831b3c18655b380ba01faad8c2fb021930466088c0caa7334d46ae84771695129609384a52bb553ee25886f0a8f331a42378c58a8cf08cc16b887ca85318f42d853f3836602c2451c03b11454e1608f830aa61b4b7407053058eee15d2971c6d30672) (q (ReplayFast.packedGroup 6 0x3c4e10e87e108fa3c4abb0cb1b16722cb4bb08aecaf4b328cbd284731a05601e3ef8b34adc734b4b718ccaac9b0edcb2682cab003600464b564d847256dcb2685d0b00b088c364527187fa49c2c01cd0300e611cc7fe56e3a96e1f64b7158018fbe4be463a57ff8d765ea2bfed7fd165d5fd6bfa8b32affb324417c8d16afeb5fd469257fb9752143c5d257f7a7125fdcbfd850f1a495fee17c850f19295fe62878b5aafef143c5995389966e4e2469555e7974e579c56c57f585f23252be1d6051665357e28a8d5eac033ff4be19222abf75804afd57f38c7e3bf2a62d4c52739255627a85231fdd1ac63588954afe313d42918fef2fdf536414d57df876e05640ec57078f921f34b8340b7af5602dc3e697df018e5154b7c829906a55bde31396f6afbf5eac03c80b70fa61f243e887cd2f320a7498797deafdb0644b7557eb8fb234a2bf4c03b2e255f961eb8448a9a34b3ca6857a7a4465d3e1fb9212a8a3333464c8ce71a060f040c89450816f5eacbef97a90c8601e472597a7053a5e6405b87cd2df25f92a65c55b2995370e1cf83111b8502de03d87cd016e5d3cba957e5ae3e5f92bf3c6f9062a0cb2bf2d74f0cfe57dab5bc7d30fa204d4b5b57e3876e0b4aa0bc227282d510605097ca85cb510417257e18a4a1d52befc0c7059a0b4cbeec39f2fb7522422457a7af4e1a8c303829ca8fb51f420f57d984365aaabebc23b02724b0aba7c3d52e9d5f565ff8ce3072234a2355d7d50d621aac80157d5a0021abc80e574f87ae5d3cbe9c0eb08cd5f463e482c107125f2abe7d5a3174d5f3610b821b16d15d4eb0395469aa7403c1fe926a978315f4ba94bb1976213fc28a850b1aa52ec65d88bb909e62f02be5c64d057d5f26be38d270a2a2e92be3c5110a1e2ea27f7cfef1ffa0ff492e57c59ffa105494757c382f242e2be0d50309e95efe2f5973eaf7b004ca2157bb8c0a0fb2b2cc1f92cb15ee66968c0107223392bdbcba917122e745b48ba10fc2085cbba53a187721be49d057b5ac0e0c72b87d7252e1d53463e694d0af670b3416983a5057d5ec65d2821317fd2b0e00d82be89eb13d4a9d8ac2af5f08e416657ad8c9a0b32bd5c0c7023106f610b81bcaf5317a4b9f57a78fa61f243e887c32c4e5cfc2da86a2ae9f1704ba757a59a32340ca3b8cccaf331f4c3e487d10f865e62bd1d2b107f649d2bd0c7d30fa25e7e04b8095041d2bf6580846f15f95e7603183f0af37186c6265799a71a09aabcbc49309d95e562378a58af270fec92f4b7186222dc4bc8c20106a1357e288850b1abd5e3e011815caf1b0d6cbb05673847208ec531967314755e2eba58a28addf1844b77568b829615743ee85072d155be60fc96f8af130f4c5c65787a58a55fabc2c829296d5e0e0368186a687156c9a19554af0314842ce55c7ab8e1ce2bb0c7d9042614340a586ed2ec10db610b81912d924c1c1b6577f8106011408d43a18742593618c964ca7530d6c9d4577d93620d6c5155519847208dc11d9518aef71f34b03931f02ea582cb9184ec89a30f840b3850b28c2232c41688eb030212bc268577588de0f84bba8592aef317f431855c38ab2052c283821900e611f42c69739121207acae1577787ae1112bbad50928c15dce00f83f0aee308dc14d576f89261b9abb6c21d08ee164abb5c5bf0b8a1a8abb4c3ad26bd5d9e0fc85a0aecb05d42905763ac1613b2bb0c1650e165beabafc1f909d1531618c94c4aebb19dc222575b86a20d3c0b88266adf3082408d54d18a4a13aa9d4c21b2df24ea428987e129a15d660fb83d0aeaf19dc3d457038aba5c0abaac6930c655d4e3849588aea31464a81574f8b8e1a8aa02d3cd0b1d23b607184d511da5012ba6c19b07420c441c4574b846e08ec1a757498d064ae632b92b8ad17084c2c7890b121220b441b968b03055d1eac4875d0722254c3c457458afa4fec3ad88f712355d0e2ae9741ac6a0e440c894eeae7f17f4316573d81c65012afbc69d2bed5cee18c8388ae7315640a5858d2e6f4f340c05735a1520ff47bd57338ade500ab98c7d30fa24bbc0ae572f8dee558ab96c22926755cae0a0832eae4f0954b93572980920572b93c315069d05ce27484e502e60fc2b92c3d907aa1392b91c23b07b21b942e8572181521122a79d4f304aa2442a68c88b2a565344059571f862a0d42b8ec5630b415c6e0228082ae331f0c3e686f70e995c5e10d85132df20a4c48557158ec2065429557138bc20902b88c47301b251da8bec239046e5922870d17d21c15c3e96784eaa2fb0a1c137917cac5f58bc147954aae035c0464d44fd89fa51dab86c6ed0f115c2e2b48544add75bac2c653b388de140c10b855927655b5627596d509c95c2694783fb24b95c1e2a3820109d9583e0b2960eab8720dcae1570581c651de0b59476ae071e244afc95f03715c0664c86ed191d532ea65957ea8ef0f843899476adff48941fd9210a2eb5bfc898826f22e95bfe143827b21bd5bf60b381809003200405856fbab8e1cdab7cc5130fc2164ab7bc6730d854ece9d9858cadeb0c4498f56f382ea0d52b78c229286d1e36a65878c89a705ac269429382ca20b44a48187052602caa37d46f2a555bbe036829ea76b4ed42c84c3582ca059c61a56ed843608645805343a686163ab75d34310215ba619083309263185449856e780be) (ReplayFast.packedGroup 6 0x2f0405b84fd2712579cbfa92b90c6e144c10c87c90d065f8c1db82c90cae4e84a20948910ce33945b685490a9a151468f4b6d8eba1f842bc858f120e2424ac4893f0e521e12433c08709fa5f8c32183b7059202dc3e193b12fea4e24af38bc125724e84a449441047218dc2898219256e1f3443394512b8a4afc1a9971f16d9571605b87c3010e4ec427e93892bce2f0410c97f50a264ae431b93a12fc6195c3f085490b1e242449f856b19ea1e143768d0c90cf1f843e4868310ce57142c785490a9a15146ab55c58e161f842bc89072b1233929d0c087076e13f416482392fc602dc3e193b12bce4e242898bc104324adc3e4819b07425d341c492c128a25f3c182816511160d04082950ea573086434192b92fc50eee1dd87c90f8615cc9d04bc1810e13f405b87c32762579c9c48bc12fea5714abdc22309fa0edc16487c92e9a55eaae2c7c3016e021c9d893892bce13f45e097f5076e088c16482392fc64adca37d46f2af751042b781dea8df1f241d092c128dd2f063e193b1166a5f8c10d974896db097433f85d0810f1f0c95e808685b31a3499a4087810e13f405b92b72af602dcaf3964d010e086405b938912aa2f0431b87d92f722db464b8ce503220b6444d883d1a1a50762ae941ca66b1f6428993349783255410c80b727121a0c3ef82f90c6e2db464195c50aba052c5e048b780e611fc30a870902ce22da5e0c19107225d040dc8305106a4c7c5e097fcac9b02dc95b808709fa5b8cabdc7cd07720b4c164974b12aa190c33e82bf0026008cb26957b25815b8e05b95e7010e2ce405b8aed016e255459289312c0a4e24c038191161a5b8c16c889b107a06e42ae8b2c85b306443ae83bf0d061f34b1a9485060a0b6498f83512ffa057c2be8709272d5b8e05b814b165924c657683911649021e3e192bd016e4e24af38515016e5b8c9c495e728a2021c1cf83b906b62db431b8931192e3394bc28887910e22541a182d7290924c605b9389010e5b8c1dc95e728a2086431b87d916da0e7c27e82f919065e0c49882cc810f02dcaf393890a2a021abc3d7872909021e05b96e307722ce41cf95e72c0a4e24c03945109fa2cd45768b252f060b3405b9389300e0d6cbd48615010d5e0e0b2835b054e193415f948500362264bcc882d1292061cb7780b2926311fc341835b0cae24c2bb0c047025e0572b71d46f09fa5ea41695451a8a22c6a64fc56728690a7e06c80d7193d021e0b280870166091c4a696e3053d5ba6ae28d0ca9171a04a45564d853a09742e8957b862a55eab02c21315d956ce1cf838aaaf7057419544fdaaf613f4a2a481d87662072abdd57b0f864af2ac0c67d0ba155ee05b84fd0f9a5604a37c2a5053a0174bcc5429871e4e8634087ac91171f84a37888aa5a75adc0165227853a0114ad9481d8d022072908d2d30b213c4e3e493a10cf25a5c9d541cd839a08aa383c13d093d1c161fe8fd880df01bc67f960524223452037c7e108fa3c4c9138fcd221a1c14383870900de08bc2f08cfb0482542ca14884ca4230f84908546ba4ca0ff48025451b016332a9fed79d09d913f63e184fd257b0eac1e74ca3873e5ba25b6cc0112cb0be45f449558f921f341cf881b86225e441c446379a5a0be464d44fd8c6e18443e689550c4e1a545b684fd2e965314bbd93ab14e626c45308a5900e61454384816708e622da27ecb6d12aa1a5434886270d7618dc2fe8611015202dc3e48683257a593405e80cd2916328c40d89af172a2e745d593ab0e160364239896509fa2e824b2c7d9173a15fc5b486830f9a2d045cf815d0dda1574ba38b99073e0c64195481b9946145410c86950d221f344b2835b18ea5e2c660807301ae4eac2398109103622e49fe841f198a0f7c9678b4109da0574b91957a92cb086434a87cd00e651443ec896525f25e2c6608bf1198a4eac2398b41198605740a5908aa8a301cc10c8ccf193651ac6824ca38d2a1f245d48ca314e208649d58d0319323334601857f08e601cc1e1816502122064406945103160e7cb9d4b6d816e2b644aa8b6d0c4e1aec31b85fd016e1f34bb0974b298a5dec4c193aaaef71f0c3e6971f03f2148436457618d221f24bfd92bd2c9a5d84a45c7c90f860ee4a4556e390625e0a95ec021257a534414d4b6d816e2cda4aac5fd0c2202dc3e692b72712579c31697a92d2e5dec5b689550a2a600417c96e2aef717f431697a9016e4adc3e68b6d2712579cb4b97fb019e5d82b4bc3b91bad25561ad980b2b450f9e02b83e68c6f17f405b87cd0c6e581ca6896970d2a53141f88954ad2f02dc3e686372b034adc5b654d1808a01fa5b6d74b017a2db2a62c5fd0c4e1a4434a977a96db0334ba946378a4a17f405480b704da1f24bfb86a50d76189c34886950c6e5f24a6294d12b025df4b2686950f921a0c3e689af173a2e94bdb93ab08e605cc9d084930db22eac5cf857516da1bb494c558186b63304664958100e65a5aa68c6950d062ea453897a5300629cc98980452c7e534231bc0b70bfa5fdc31b980d966e2b64bfdc35b163518de34a86270d761a942fe80b704da18dca6285152ff553163e4923722223bf431e863f243a463404d961129120b04a62463795ca2d74288863724455fde9c495e72fee18b43aa95a306b62c6cc05c2f918e951aea5b80d708e651aac04c7dd2c39))) (q (ReplayFast.packedGroup 6 0x2d021d0c76d07415a9e39296a6ace31834b38558382de560ab12c03f2c4911562bf845481bb022c06e4f538afe3d4a4a0c23512814f9623f93e482c705940b1515fa2be09c4880563d8c0e58f2c2fc6bb302109d613a9152b0bb18142e85469a8d24f42c2dc7e10b1d5cde10d9736955b005400e80829387616c55689c2b0b7616c4de85011549616e28984f9137161661fb91c8b0af12e425d9084b07b45d4c1e585581420dfc09c81a8b0a7005c00f8082b0a3017cb05526187f210442059260b09f44b48b9904b23324a3c2ed82752d1961362fe86a2a18b430425d84a1219141b687e91eb04ea456a82ed06d081a4174862584b808e5cc2c24c3f7081a491ac23c60508ba58fac22c05d304d610e1ee98418abe607e48088a8a54f40c42569034a18b4a9c25790d4a0bb12b4262905d04ea4312c0cd05d303e419282ec4ad098a4172ae2c0410086416a9cfd8192b8a4e7ac1fc4c1097e4212c1ed0f923b209d48ab583b9252198ac1cc22726a160de0c98191187960d60748114b067086c4d858318c0e0992c17c2b12b6560b66648357174921b6320886d10f94fd63f193f50d6d60ae18893aeac8f1f8cb238590ac87181cb215829a37210547d95479897e0f727b4d47908e211ec62b4f659eca0fec7b45277882a0ff493b56978c3618645e84e6f812639ba871c2390595425617b8a149f4f4254256908c9f3b0a247ce4f97866a55ec1964f85925621a214ac2951f4e3e5c7c2827f1f113e9e871828b04e23e9a871d6971fa90a56c14829504fa0a248715829b052436c1409114b0530a341399166b04f181c1335825a3f21314841569784ea3e7a9a0c5e7268119f633e9696b047138c2a35821898a12bc918500da01a3de42568f82a01b1314257900cb03f12bc89c581da3de131483f581b809224f27e0cfc105163e1ac0cc4c5273d1bce36686f2af235e4420783f71f6d5e46bc88fb8b02f604c29297eab02b3fbcc09c40b08263ee2b75c2172dd560462fe980f8bd218c2c05cd2505ee3252c01d803300f3ee420a91d8b00710342078fc09baf1f243e187ab1bae1be49d558019f9a105491257fbaff6143c2888b80aff72df428a8c6aafef146424e57f1afe23f942068fdcafe310542079250af531a04bd457ed881a47aabf5d1d5081e3ef2bded05f02f24442bdbc45d26795ec625084b920194b4e11d92d2af53031c16c502d87fa40b2383c6e50e0d569e04695a6af4b119c21881a8af230ff48e2578ba35a0ff47d957858dfe17babc1c4131f81472ebc1840d07ee472abc1d1c507f64762bbec4d70a395dee10b97ecaedb0d6c66055a1ab422e9aba6c40d2dfd5d26be697b0adc7185435c56c18f9a18140b997baad7f5df453956b5af9a5ae2861c4ad218559beb37847b2d8154ee52c89b114da5b645345185a07647ac87e91850bb65a325e6d53b1abe2ed42848bccacc747ac20691d4ac9b13ac27a55c5895a41f2abdc13102b941261fe9048a7ff1f8c9ff54c58426530aa5bc17b210d51be37d874ca8831bec3a753c58862119a9d0c93d0dcd4c1e759974b2cb202e4b5f4eb3ae963aca5e4d74b02ea5a9cb8f8bc8a0830c8c0254d1b818e11221d2c2b103360e941c54ce98eba06444af4ca385620e9c1654c0581520b225e0c75b03261554295495f92be1e2a513c0c72ba126b6158839f0595222ea488887a60e521243acca306691f464988b3889fb00740d443038fa61f4432682bf2882027410740878dda14142ab93da80df021c33d806f09fa5f8a172c4ed14c101be04384fd00de19e416cc3b905a50a7e28a94b6816f410407f8fcc80df021c27e829f05b213f4043806f2dee1a4c34885d110ce021c33d82e5010e02dc348839f09fa0b3415f931300365e6414d42e5862a4c7cbbd42d9804e19ec16982cd073e5f2a14fc67b2f5d058611c82c880df1f0c95e806e8167015c129406f80de2e940b0806f1a52021c34a829f28de5fac05b84fd17821a4434187cd0432338c5ff8cff077e06443ae857f2cc63324b0382d9054a19ecbde807e80df13f4043816117821a54352806f17562e745b48b99135a11dca49406faf9a51bc3f084fd010e05845e086a50a260b94037835b0166515416cc7cd2c0e021c34884fd016e1aecbde94c500fe5fc2059cbf106064cd2037c0870d4a5f3416c85130d2a13f405b8683016601bca2a46758cf60b32037c7cd2c0e1a54348826d0d06184435d937d2f7a531403f806e81670f0c28987e10af202cc5fa8bf117ee1d7438593c52ed902ce28987e1266a242c48389490606221c0598cdb0c2211dc4454303944e1a3465d42d997d2284c16c8c8285cb15e434a86930d221a0c3e68d0519d2301464d80d908ee5db41df81912772241c68d9349118e203422d815f02ca0f7c66784ed263e5a9cb9182470cea0b920b0c0b716664e84a3780870d2a02dcbe68ad90fc21a941368513167224c45768b0d06062cac59293350ab60f0c43a80e303221d7448392e1023e4f6c44a888702c25704b1a5533a9120b329d0d3a1010d51be04386a51a4e5f345d48c031a5e1f742ad93a128de14442c7546f94de1a3467353a189fa2f0295cd4e7120d2f061cf88678cf60b4a043c0870776219a5b6c1672d6a54ca433c08710ce088c05b87c327624adc27e97e3076e55ec164823928dd219e3e180872762) (q (ReplayFast.packedGroup 6 0x24166cc8e13262222bc42b89051c813cf62bf857b1a6120862068d991e6a387c25688d311ba2082773cecd081a174c7738d989e23103c6e24f059de63b8c967815d09da04c43008f049dcf14d429783d70afe15dc2bc843d0ac615a42188a831a66351c26284ad0dda3cd479c8d911c263514771877f0e923b9cb1383231e0b1b9c2e84f03ac4e1742779c01700520572775c0132f1d3b8e2ff871d0ba13b3621b8d990afe15ec2bc84331a7a14642b68d311d8f34fc3768d409d43011ca504e1b9206158225ece1b097a3d0225ac4b50986385a217c57f0af6024c320842e9ca30b547324e4d83561cea722c63d084e4b6c32e4e3987da58fc6dc84d71b6d38d679884d71e8138ce00e815c8ba7174c6cc4dcb8afe15ec6e5455f8af615e42af48d38af615f436684888ba716ec2dc85d30b6615ec2bb857d11a6103c206840b07ee37146cb8f431dfe58fcb35805f1ca6135c79a84ad0d9a122446e88ab1c6603ac1ee9311005e00f470f8df31b923932719c07f005e0f726fdc1132a793726bcf811329a1368604c802c91a716ec2dc85b70ba616cc2bb840f08160fdc6e488d31b723bd46c98e452ca2017c0218dd31e5a138c6d083dd262212fc70b93951e82011c0998533005a03bc10781cb1279368602f85bb0b72229445792e710ae109c78589051c2e011c09984350059234e2db85b311a636846d680431ba636dc26b83f3003a4e0a6e9c57b0afa37ea469c57b0afa234c71a80431ba63bcc6fdc4ad0d9a39449b14dd3808616dc2e98dd31bc2361c7318e33097e13147758ef91b36382a6e9c57b0af2374c9b188a511564b9c48184271dd610fc77c855f8efa157a6e9c4bf098a3be4c0d8e0a91a716ec2dc85b30aee5944729966b00be135c6e98d911c82234c25f84c51e62384c7a280470c5201fc29280eb0b2e505cbcf923291a7010c2d98e5309ae017c9b188af114e215c4698dfb1bd25fa4482826d2702384a6fdc04500fe15fc2bc80f909061abc7504dd380be16ec2dc85d30af615dc2be84ad0d9a122446e8ecd11560f749889367005e010c6fd8dd30a5a38e404d845f00fe3936016811325dd37262f485d30b6615ec2be8f031c9a37247a48e530086135c79c84ad0d9a0f74728d3e30911025604a809b10bd109e2bf857b0c7a109a712c28b2c71372e04784289b3336647128041081e103420583f71b963d6c7a68f050c02394c26b8f3d095e3a2c46e88ab07ba179c7284eb1835e1582745c57b0afa049c2454e71826600b26fbc7f30b3936666cc840f1b9536667588d991bee040c72880430bce15fc2bc840d08160fdc7ad8f4d1e0a3d143008e5304da135c1208f3d10aa205445688d5015a0f74241808f094e1abc7888f55087a3d726ccceb1008e36642bb840d1eb6102c1fb8f4d1e0a3d141ea805f2ca21804b358e53053201fc07596a71ce24bac77181132d664c84977820f1d164b0cbeb82d7141e0ce476358d58da61242c69c6d3061963463f583ceb19f129c7314da38bce368a9c2c7e30b2132f61388339047a32f442685af270921b6119886cb19b0f2438d87d4a8b719b4a2d52f98a2a4be2768c21900e23b42c65c5152d75438603490e0b193189430f85d0b18f1c643a652b5a56a09aa870c60d07e141b6870906cb18b1c8427558c38b7a16d43194fb787f23edaac9c5e52b2553be0c894ef29091b7637086dd0fa944de2569136b183180c13458bf8fb24b163ae9485258a1e22c5ec6d70daa1f52c5dc75b0aa21e12c5cc15902b64efa9f5c7ed0ff93b5e07193ea9dab3b5c76a820eb16f17a431655818e2e1c542e8466f8cde5602c5ac7f127611ade34484790d6d62ce1c7935eb16348ac2569238b15f082423553019bea4c046ef58ad8fe61b1aa8bc2192a2d62a63f198a8b1571f7c24098a9121624344a489330e661ee435c58a9843a12042c944e389c6629e03383f2b14b1c6427558a18b7a1714c5040cb82b6032c0f058a38b6616dc0b996d53143127c00e83f0a2bf457c7de841523d5627ec498c4cb13b47bc25991f2af075ba4596515f88225e0a13ac27522be0a2c13f90d8b137191c21d58998c121f52c4bd6270c596256c428634a4e3180c14d521ba4e24052382c7052435624e61282f915f56246a6c82f10d425eeac47d585005a4efc02e82f0a2cf09bc1419166b11b08dc1794081802e007c04056e38fbe5b8ac33d867217955f62e585cd2afa00b2c45d87d08c9622636c8498b10f475c260907ab10b0a6c301862cb0af16fc316581db0ae6072bb9c5c32ee5620e2df979cb07f60fc8f984c52101620619a832b0db60c82c3fc08100b2017c2354275a37209d487857118d125c42c3ec3f300c6217abefc05f0101319e30a861918cd59060fd820301865904bef815b01cd61ee30d968eb0f31efc3e3946eb0ef0ee43d758758f921efc36258738c42189c3b158718fde1b22c37c62b30db1fb436341578bce12bc093930282a3055c0028150b0d718043185623845e09cc0279622b0d317f4aeb586787f6429ac2ec3d530b961965fb8cdb07223412c31cbd718a20e4461d584585d26112c30c7e30fba34b2c05cbff1a52155468e574db016312ab7fd6ff2e9a0fdc90b56438c9a590ac0dc1d33035581610c960491c71fac471571f8e3e5c7ab93c71f2e4d0d061ad8340a8c31a3ca304b418e3a) (ReplayFast.packedGroup 6 0x351c5d7809f09de15ac604814b153206e46754a99834e517a0dcc1ef03d207cc1c881b9081e50023d4c101013e10346cc85690ece14fc2a282050afa15e42bf8d3b092613643b38a85150615dc72085250e921ea496087d4904304042bf85791a6604042be85791a9e33444108101013e174c2bc8a99153635846e787672bee124c677c5690a7d3346080857b0af23552410c1010af615e46aa81010afe15e469985d3013e0404410857919a211941ea8a991b9d334634a87c90f9a174c04f810110421edc3d9857915322a6c6ae95f708fe124c5a497070a7e379c2a386e701d60fac2a48c0d03ee06940d3830525a633bcb1a80c1072222544a9878b1833195c2244bc7892657da410c1010afa15e46a741019042040404f857f0afa2f1c0fb81fb0b2e08a42a287c910be33ea5e3c821178e1fbcb8e4821978e1fbc080857b0afa20842cb93391a252f1e0808d99178e158c2bd857d1ad615b46a686ed1ad92f1e0808821013e57ac42e810108c315fc2be8cfa8203027c20685d31b3215fc28c846119a234fc080885d1a722f1c6ac8d051a052f1e42f846503f60fa42d087f30c59040669f8d990ba61034277809f0a321184668857b0b2a158c2b78d5908d2119426b81010dda39140f18d22820336642bd81ef03d207cc6bf8bc718322d5c0a5847f00e635ec0c0882b106e50743bf867b020134fe6cc85d3081a027c28c846119a215ec3e193d51a7e34e42cb85631ab21a547228d7b178e306423f814b16ae387c07597313096012408b4e459b3215ec3768d7d08fe348cb2a8b589ab315fc2bd8ec69a7f15fc2bd973f2ffe17f435286950d2e18cc0378e991d5a177472286ed0efa34fc2b18ea899a315dc2b6943710ba34e40fd8d591da6334442f4ed38afe15ec67e4e35860a5d026e7c46510be135c1f482031a6e151a545d70708c9118654585950b2e15ec23085632caa4d646dfcb4708fe355a69bc76b0ede1742545c85d08c33b342bf95ef19f110e634a885e813f11842188439013e15f42bf85791a76217467d443988c210c46cc857f1b9e3b9c28c8d37097e373c2bf846108623b9c28c8a8b1a6e3b4c21c8437013e0f5c27785d31b3215dc6ca84ad1e6238d424a8edb1df21fcc201863516864b0c6df4ee79da6373c2308431086e027c2e98d990afe15dc2bc8a831a8a1d246998ee71b2a3b6c77fc4ad1e613b6e1eb8eda9dcf15fc2bc8461086234cc25f8d989db714ec2498f029da7373c2308431013e10346cc8e410afe146469c8d369b9f1184218809f081a36642bf8dcf1c82217469c8cf89c8315fc2bc8d391a65373e6e787270a49373e2308431013e15fc42e8cf91a0b15dc2e987271ab221746cc857f0dda34126acd4370fd21d9c0fe9757312d118604f84ef0af620846e78e4110ba3b345d1885d0af634841eb840d0ba615fc2bd84611da635641ad8cfd1892331c219872517913b4e20684611b320f5c2e9857f0af601b420180731da63b6c1ad8cfd1892331c59884330e4a4c1a76dc7bb03d207cc3d995c69da7130c2588e351df13b362bd8d089c83373c2924e0b87ee3bfa230c07708c137a6075846a9b9f027c41083d7081a36642bf857b0aee15e428c8bc3156a34f46aa84331a721d2468e83c51b121a5431598c918ca1b7436f931f19aa0d5c76984a91db536262bc857b1aea11fcaab8b549a7312fc7a848218afa15ec2bc8d6710ba344a04fc57f0af615f42bc809f087e10f44108d391ace16546c48d6908fe505c5a84d898af615f42bf92f51a7124169af8d12904315fc2be85790ac610c469d446186ba3562080c4ad1e71028eb9f862d0c0211aa04fcee71d9a10342e98461013e080c051843b020214641fb882108d6334477f48218af6366477381010a323b34230809f0146103c2b7843d087610342e984d707d233b448288210c5a54946844ced898a12b470997611b6d04062078ee71d9a118404f80a30876080c1eb8ced09ae04ec23586950af615e46ba8ab5081a174c1fb810099db3b9c7668461013e028c21d820304020f5c2e98d9911a611ac26e83e90af215ec55a82050aee355467684c5095a070c70944619dce0f5c2e98d990afe15ec2bb857903f207ec0fe8597156a34f423088d308d613741f48d55098a12b470981cb19d935663dd81e903e61ecc97d4ced8aea4d5429248d38f9a117427644618ba61034773857f0af615e42cb8d3d03f6135c2358695156a0f5cafb95831aea58ac1fb840f020311fc77f8dad16aa4b0cbbc409f9dce3b346cc857f0af615dc2bc810109b6118421d8d3d1a62004c04f856f098a24f46c4820e88c3040426b8461041a1f4c23544619dce040426d84d707ae36642bd85770af2083ca9e809f08c203cc4698ab51aaa13142bb83f7081e382c6d681332999234e26b85770b2a1b7424f801500fe0fdc2078dac8203234c7738ecd07ae10342e98d990afe15ec2bb8579087e24142568f351b2237a46768ab51a7a3b8c21a8c0b09da4b3c02396591b6e04045aa4ced87ae14642b78eeb1de610ec7718c0b09da08242358cd18d2a5cfa605c4df08be083a482c1410a9213bc2bd81ef03d207cc3d985791aaa14642b7856d176635646058d5b081e06044158831106e25340dc98cb07223344b7a8cec91a736642f1843f120a12b446988dd11564c441ee803d1b9d))))) (q (q (q (ReplayFast.packedGroup 6 0x102c2078db8953715f42bc8cad0182027c6cc8baf1536151c101885f0f9a1f0c6a786ed0e9e35c254dc0c10afa15e46568aa5154e10342e98d990f9234dc23286011536353a656c0c1013e139c65687cd19a31f2422e956b09d132b60608cad04124b1a656c09f09ce030427487c7258e1ea6101845f0a8d139e27384e5041212d63e6846a8183366404f80c1096a1ea25e3c35b25f12cf63e1874e8f5315ec2bc8d551786142c3a5c4ad1e5912d604f857b0afa168c6898b3d0182027c20685d31b3212d43a583d518ca35641f487a9153618b4ab6869503f2088c42f84e9086610d43e38ee3178e005c7824c65b0e21c64baf44b598ca027c06084e903f21b243f9987109ca2cf42e98d99096a0fa4316859898cb027c2bf857b0f821f3436481fb18ca217c6984c65813e03043e086c903f2139c1ea87210e321c7459e85d31b3215ec25a8a9702012cf604f88218fd215b42ce474b8b4615fc2bd874b03f207ec27587cd08d633f23a5d8710d921f043e187e909d662bc25a4599813e06662068598818303043d4809f081a174c2bb8199228a55bc11387c50fde54c424f85bf0c5a16662058f428333030404f8d990af606642ce87ef0fe61fa43a5419981821ea404f85d30afe15ec2bb856f0b321b240fe819910422eb46038b3d1a62142c0a580731c2e36e4593c0471279208634a882083330664060809f0af615f459384bd1ad12c9e04f857b0afa11fc5a884bd8e32558a0ccc0c1013e166436481fd0ada1ea42e98d990af615dc25a819908fe208434a84bc90430f6436e846b10be126424f83e9086600a42e84599818215b43d4809f081a174c6cc857b0aee1f0c3e287ef0b321fcc25a81992a6211ac23f849b07d2355c31688208f53027c6cc857b03f661c436487f30fd212d4075874b833211fc25ecd571af61bb46be44b58afe15ec6ac8d3083332d1c5ab86ed16b103061ec809f0ba636642bf857b0afa15e46b38d3d156a06641f583e909c21d2c060820d01d603bc22f8b5508fe35d425a84bd0ba219ac0668448897b15ec2bb85790f521b743f68d76896b15e42bd8ab50afa359c1ec8577005a125c09985d11aaa12d43358765097a11240678574818315fc2bd85791a7a1d2c42f857d1ace066427083e907d62ad41ec809f081a174c6cc8577086610d42e886e1092e3554016882101821ea46bb87ed0c561f54c668c650796036c66a824919591ea62bd85791aaa15dc37685091af2364c3f386dc818315e42bd8d750c6211fc5aa80c10f51208625c8f428f5315e42bd8ab5258604623a5c57b0af215f46b3819909c215fc69e809f081a174c3e186951aaa1d2cb9f8d891a391d2e2bd85790e963d0c2848d76833315e42bd8ab50afe34f42be8d6707b2027c20685d3033211ac3e686951aea2f0c23f8d550a162d547a18ef52c565de4201970f00f636e20ccc5790af62ad42bf8d3d0afa359c04f85d30412631427587cd0e3a1194080c4330ba1027e2bf857b0afa15e404f81010f52359c69e819909ae1194be9869516aa11fc6ba4199813e04042bf857b0af21ea469e8821081a36640cc885f01d62d5423f8d75164e2a6a5e3c4ad098a384a593c57b0af22d545e1852500e618ac04284ad1b6d2a6e2568f34833315e43d481010af6027c2be8d670afe34f454d83e907d6137c26e92ed156a2adc41085d31b321f243e986952bee118c6ba86e708fe2d545e3953d2d6e2c9c60b81970332533c02392c3287a3194c35905c964f15ec2bc81010f5215fc69e86951aea11fc5aa88211b3206ac5934bc7843e2c9ebd4857b0af2305c6bc85750aba3bfa54dc46508ce1f34545c20909d91ea63d48101013e174c2be8579164e2a2c1ec8cd1153635cc5628bc695371ea404f8ced0ad22a6a676c1012efa2a2a668c57d0af2217c232820309ae50b46b94a8b964e1ea4080809f0ba615e45d78a8b07aa334442f8dcf04062b143b3854699a3027c3e485471bce1ea40808b27175e2a2c1f58541104236642bc8cd108fe15a45af8ac519d9334604f87a90d2a040459385410af215a46c14baf8a8215f42bc85691ae52c9e080851d013e334454c85d3020220843d48baf09de15e454583d5164e373c52589bd037215ac4f24ceb82965d0a593c5d3020220843d48d99013e2ebc2a48cd115322a2c1ea84dd0f92379c675854707d613bc2bc847f164e33b452589e5037226f2676c1a1034a07dc1ea802d01824d440368cec99d71a543e481e90af22afc67b8c1d2bee33ac5e54b278f9207a42bc899515e22c9cafb8ae119d71b9c0a58e3499a3174c04f81010f5215e41ec851d09ae124c23297d30d2a57dc4ca847f157d2d4e23297d30d2a2d4c23f8d6e975f1504bbe8a9b88ca119c3e494de8a8314fc2a087c929e91ea64108101013e10342e98d990afe15f42bc8d3b15062a143d48d470dda351438c8a9b1c822ebc29f85411a6e0804604c60109d92ebe6cc840d0afa15e42bf81011a7620843d48d470dda351454d8e41175e027c27784930afe15e4a0f8ceb150a2a0c0dc8c09286a1dbcc648b3f018a111a0dcc55d03712a6e2bf8579020215f469d8d9910421ea46a386ed1a8a2ebc5428a8309de174c2bb85491536124c298856b181206e467583c719a22cfcaab8cfe99a34eac6f741b9829606e254dc5490afe15e408088210f52) (ReplayFast.packedGroup 6 0x33cc0d38a99093a1afa552d4f126d1292e0c38727013e1504060857d0af235cc2bd8d670dd21edc0f781e90f661c0436c84310ad62a6460a8cf30722139c5df45418af615e42be80c11ace027c2b4857b0af215f46b3876708625b3436c854093cb069c35fc7730711061e0c38579018215f435f8bbe920b51cc6b346bf8182061c6b8809f0afa15e435f8c15316a34523a5c43108891afe2be8579154a2a9c2bd8d670dd21edc0f781e90f661bf437d86f71ae657dc273838f072233cc72d82b92b02202a0c3d5ef030d15963b385650faa07f42d0445d8c02394a0c3c0c10af615f46b58bbd0a161174c02914518262d440a5847f00e6061c70b8d691b7218ac9c8445d8af603042be8bbd013e1ba43db81ef03d21ecc3a3818716a24f54a368c131ada139c1c78904830f03042bd857d08fe35a434a8e7a8183027c2bd8577018207ec104820d01d6061c22e86bf0d9214642d08b5708fe15b46bd8695317a56fc3a587008d7f027c2bd85770af22adc55a8b551aee1c6423f8d750d2a62f43ea84850e8e1afc2f686450ba20fa446944858e3213a424f80150d2a06645d7862b30fd11762bd8579030e0304075845d16aa027c23f8d750d2a12144dec5ed0e9717ac35f4485841a15dc04f857b0af203ac5aa847f1aea1a54c5e872728221c0222ec45d018207ec364872701e603ac04f8485081e0fdc6d6962929a25a9c6f08ecb1d2a4ce4081980c890b234c22ec0c103f61b242d0872701e603ac106809f0aee118c22f84dd317a1f54adf87910e0217ac22494d1085310347884187830e0304101942d2bde08342bb809f317a10a43808525090910a60c3843108ca0304101942d041a15dc04f98bd01e603ac10487b703de07a43d985790e32202c3ea876f085213a4298844729a22eba214c3e907aa57bc21886e909ae15042b589bd0e95061e0608209013e1f3423184eb030e06863a388d2830f1f34060820908c613b404f86d9040650b457787008183061c96380c116a614940c387c901822d4c9e284d708ba151c0d081a5153215046f3869907d6027c37487b703de07a43d985790ad210a44decac5137a279458f8a4a88530f54016809f0e8e033422485ed085261725e2c5bb0b9a1c025a9d5ef030d139e2ae84e6963f15741c884e7a9da50720c3c0c1030e139c42f84670d2a135c58f809f0a325efc2068f35081e12bc2538dc51c3e3d44023859727aa5cc258fc6950d32027c2bd8579156a35d4c2e847f0bda17ac5aa8449088a0314bc2857489cf0f5c0c380c1013e139c24f84d7005211acafb8aef8bd6234a54dc5eb0e01221634e83e908d5139e060818709ce2a6c23583e911092a6e04f869508ba5efc469c40d1c15221620680c108d61374442818709ce027c2bd8577081e234c3ea8a9b1e6a371425784a71c3e3d44023859718164bbc0e1815c9537193c1eb85eb0e021744b788a6291a707f46cb85a10bd618b4adf92f4910b03040c3852509cf0f5c04f857b0af2146455a84e708d60fa4219874b8dfa1742273cab507ae1bf4afb41878182027c27386f7013e15dc0c3874b110a62f23a5c57b0af235dc04f86d90b9a172c34a845d11a65efc6bd958303f211fc2d08b57086a10fcc1c92c318ce382a0c3c7b303e607a42bd87bb013e1b6427786e90aee061c2928885317a1a5422e97bf1ba21d2cb7d8bc50c2a382a3a5c74b06b6331c66b965508fe2c7a442c6d90db61b2c2bd857d01b636446c6812b092223846c7888525c5061e2bd809f0db613bc29281870e972e8cb2a81e315be11fc5e241878af6052c0c3835b263e331c9d88bf2830f027c37487bb0af607a40f987b30e6e253441881872a2e01b49ea8aef280610fcc1c44e78182217c34a809f0b6e61a4214c09f0db21b6c365840d0af615f47878ec31e6a04ac24888db117e109c2178dcb1eae3a141628df28183027c2bf857b0afa15e40608a9b0f9a1a843a586cb0db61b6427384e908ba08040fc86c91786142c7858f2d1d7a04ac24888db117e10bc2148dcb1cfe0224be88dec8e971f34b9296d507d6027c3a584852bed2a6e060809f0aee217c23581b907d20fac3a5848507ae04023a5c57b0af2005c55a8baf228a01fa060c0c1258d06e6c5e86d90daa082c27440c189c2027c0dc86d90f9a5c9434c869d01821742270c09f090b17ac0cc41b98f9a334427340c18f92030410084313046119a060c6950fa61f243e6857909d613a422e95ef157e11fc4ca80c12a7a14cc0638446818315e4af7947313ca08ec11c81f7285a0e344de8ac51496142c0dc409f813e030424296df018212142b1809f018212143a587f30f7e36642bf859f03ee089c2a284e11a6a11fc59d474b890a57bc0604599834200b2270c4b9095a12fc796852f1e81121604f84850ba5124e2498598890b138424245998e3a05ca270c6010b3112162bc857f09c215f469d809f1b3212140b987191a8a15e42bf8d330a121d2a242c4850816103c71c44e1813e13842e9c40b07ee3bd2270c0c10862102c2cc92ed16a60fac1f48a9b09c2030424a83d9013e174c2bb85791b26103c6dc8cad10be07ec07580ef19aa4d645338d37005a4c3c022844899ab15e43168ea526765fd2656c7c30d2a1d3cb9f4b538182027c2188b530b3218047298bae96a715f42bc8b52953703042188a9a975f)) (q (ReplayFast.packedGroup 6 0x2ee439cc7f1079d0a0613e82810e7126d61d589b526be2ed24dac9b516f61c9caa08add0b1202142928bcd08fa01d47fe4bbb8fea0f3a5cdc47729212dae3b6973a936b09b4aa08add195a2dac1e98bb50fc2238c5dd855b07564af43fa8bb709024d5c484893f136a2e6c1c8888b2afe0a9c48e49b5aa822b744da94b902d22e2a668c225198f0e641e64cad84420ec41e64c6784e209cc7d94c1d9f3a454a185c6cf06ce0c2a60ac71b0ea5304e288859290270be434587e3315212044094c0b8a621262562c5e11589301ec108fa697fb0924c3d4bf38e0e37425e1d31f0a412efe09598d2977b18ac3614baf88e21a24a3b4bad8c4618a42e84b578f8e0e225a9d6c3041d2d46223989b089d2cc62e185bb0c592c7e5ce8471174d2bbe91584af211d2b1601d8e36956b4a4c2569284954b170c2dd862e951716f42da862c937b08e4c4649438ade5862425c3cb0fe61a5c3ea46d18e360d42094d3ab0d81015601d823d109a4b94b1682dd0c7e17844289327023e216442b82312d1a4cb410a87db0252094c02a86d1109504a62d685f9061a246409481f48da31b449cb4905807206b405848e98bc23bb4bf448d3adca036a3fbc74728151eee34797048f6f19bc3d547a98fea18d23c6c5850b0e1212128c2d704a116ae2c38f1f25ba0fdc20780e11df659446e045a58fba1e32128c08d0b56169c2d28251055916ae12085d3109a16ac97282ac8ba7250c1204599ace203d487045778ab6085c9ed45718aa222f22b2c073030113862a994e088c307e499c41ef8e3213920d0c8f711d106661e5869f0fa903069d586c6813f1ecc0f481ef0af615fc3db809f0dd203040d081991e7a2eb42308c0719fa2174469935f0f4e3502230c57f033203042bd81a12ed233f21f5d64126f106660d0856310ba0664060809f0dd21eec2bf857703d207cc3d984610a322e746818cf90aca2fdc1f5814b06b63304392931f2dea0c941938e0930ca1fa427045658342158c0cc84610a32027c2b88d49033a2a943df85430e02135c5774541864a4c7a286c47f1a691386a45856488c306842b1885d01821182242c60107d906960d285988343066404f81a108531d1c29241a18332027c24281a1018215e42bf842930a233fcb2a947f167d06862e985250342027a1f5c14b0a1a5bea0ccc0c1175e0664b2885d28373607c2b04101a9e21e22060c54109c203041f5810103721f143e187bf013e15dc2bc94f7086251cc3cd885f0e021ea410180eb0fe24bfc48287f71b0611fc5af49059aba11fc5a447f78af20fac06089bd0f7e027c37487b703de07a43d987f702820c9c194970307125f523fbc57907d626f448287f6937b307423f8af0920b15040a58e17082e387a3fbcbcb08fe2b823d4c7ed0fce1c022a0c3eb0a811afe26b851e87d757bc0804187853218d2080c0c1120a1fdc3f487f30f52040439381b90f861f0404f857b178a1c042dc85ed0bd613842ca86bf137a4c7c1898707030e0fac2148d1f08fe11142278b31086a4b0cb8d4a4b844a0f323d4c7a9120b15ec2bc8d1d018215ec2bc87f51aea11fca0d8b548f5303043fb87e902021c9c0dc809f0dd21eec2bd81e903e61ecc3d484ef0e0217ac5d196a900da10a23d4c0c10fd2040439381b90f52027a080c0c102021fdc48241018182292c0dc87c3013e15ec2bc8ab7156a35dc3a287ed1aea138423f8b5501d62214080885e920b15ec4824a4b8af615f42bc8d670fde35aa482c7ef1a411ea627087008e97089c2cf41b9818215ec0dc874b0fde1fdc690874b013e030436d81b90fee24142bd87a9263e26f65d1835b198d1ea6060874b013e1ea437481b90fee13bc76687bb0af607a40f987b30e6e25344188ba32df65aa4a8b814b00da2cc4a678bfc920b15ec2be8d128f5303043a587f30fde16dc2df862d03311d2e0dc809f0db217342e580c10f8a1f0c3e0857b0afa15e46b3854109d208040fc820902de2f0c42f84350e9615ec2bb85791aaa142c7968db9299a12bc70b474b80da2eba2a0c0c1013e12163a285248373027c36c80c10f861efc21884650f52217a0c3ca8b08d503060c380c10af24af46854187830e1504060809f0af615dc3a580f903721464af7856d1b7e3b341e28a4a837357bc2a0874b0d9207e407c80c1013e15ec2bb8dbf0d2a15b40dc89bd090a1c023a5c0c10af657bc5a396551d99150642e80c10af657bc6844187818215ec2be95ef1a9903060c380c10a821c9cbc0874b0ada15023a5c5412bde027c0c387270e961c04060857b0aee15f448298bd0d2a35a423f8d132caa2d42482c57b0afa0f1468948d3b166139a3a5c0c10d7f027c2f585b30852394c4694541830e1c9c060809f0af615f42bc8d670a821afc4828c15154a1c042f6874a954b1b5c36c961a920b15f42bc8d730aee15746ca890514971a54c5e89bd0e0124162be85790af6359c3db81ef03d235bc6b986e90862508467983911e6e2a9235fc0c10afa15e42a08d730af6359c0c38727013e1ba43dd87b703d21ecc2a486bf0cae56fc3c286d70db225644a48905182a10c42a38a99040633cc9e0839119d235bc25d86150e65241636b857b0af215f448246bf818215f42bc85411ae615ec6b3809f0dd21edc0f781e9149617ac9a98d6f0a9210c42b58449182a02a4552838f0722) (q (ReplayFast.packedGroup 6 0x3b1402f83d50c3a4e0445187ed1ab21b1c36287472ca203ac32086472e36614cc64811b03fa1b7c19848a380be228c0758db7173e61ac2da85e91b7f020cb8d8dbe9b6f0894bbf4b9face2017c13d88a32e36509ca0b97492e9a1874277851d2d4e36da13dd175173e09ec20696829b6f01b45bc8c3117ae31340b2847b2e723112451c61d2ce20f7cb288e5f0a3213bcaab974d2cde60f45bc821b189a309462196c92a12518230ec8a32aae1872451c05f07aa1fb46ac86c70d8a1804b288e5301d6190432388a29ab31a54c2848a38fda5c6cc2996f9023663246ac81fd0dc2350230ec05f1146044c041861d30d616d42f48dbe8c3b017c45181131b5a03e4b38861d1b6e19c42198d1a9b6f020c6db8dbf84160e7c1694db79b5a020c023974d01f236dc23d8c4d081641b230ec05f0106011cba687272ce259bcc1e8b790a2236dc30e48a3ace2017c1ea80c7023603acbb996511cbe0fc42de96f91ab2046c07280eb1b7e346c451844e9b7f36b408d80eb2cde0394b7c8d5919da5d3407c8db7b07a2de4288984f20964a3c89690b90586176439d814b0286388c9264dad844e61c26d0cb0105f230a26cfc6430c8a1f526ccc51302ca0d6ca9a4d9796e60be45684d9596f20bec56c4d938cfe19c42e8471185621c426c8d3730ba2192496c4d8f876e07826c6c7bf0dcd362629785749aff1f742ad97869afb1bf42f748a38a5e10ea30ed291225a4a3c825861d1145218e996886310f935ee15980bd059935de3f798049aeb0ad41654d7382de35626b8c6d9093d35be3e687c30ea535b689e872d228135ae6278d2b05f62cda6b4c2fb1889359e61682f916090fd6304871907e9358611c805f07aa01146d04d598e3213a26abcc8f05ee34326a4cc8f05ea2cb2199c5c5066532f64a58c9705ea2cd2645d5d306551fee1ea82370c1a1fec48b427b973e436c13d9114973f0a1c8b3472ba22a1cac88c4ac58d2e01ba4dac2d301320b2a497c325228d23264da8b9e8ff75c7c2e8477bace2245c9f6931f27351de607482f08c8303ac21c45f988f6525cb6445f58fde14648a244e1925e1ad21dec6152f350dae39296f286d314bc3834333856a25a2185c6252b010b7e2df85b70c590abe13492e900c24b62156c0471ced094636c852f093d09160c88391037508c610b854f270a5304295420b80260114a21405598a20bec59c40078bc209bc16b86af000d014e06781de809b0944026805306520022029c04d1c8609440298f3f197e0ca470a40539c8601547a3804d058639f42f38043263621544568815109a4b9c972808d04a2091475d80db04620ca470a81250ff6015c029830b0c8258dc9b2887d1cde57c421695b52b3e0dac16f847308b62324270404d84a2390c1228ebb0086179c02a8f47078e0f2c774820b055a4c6c42a8815009a39f432482bf01123a8c05681031e2d013698d884d023e4b940468367055e01349b285af1e563c2418786d90a5e048424f420b9c86091475d8ee900aa3d1c02180db041608340fe82051bd60b1473e8367197a3b52156cf3f1c86094402185e70f96081498d98cf197e21547958e15102a563c9f985452b3a39f2128ce43048a3d2c15682511dd20ccc02188fb10aa205402a8f47078e0f2c1b48e7d0c920afc04480b103563baa1b4c5e7008623ec42a88ad05ba3cfc42692e5048a3aec02a8f4706ce4d94185c43d1e1109461228ebb1e96010c2f380551e8e036c105820d03fa08141618e7d2636213408f8ed5067209c4ae08ea30016094216ec4bf2c6d0ab672180551e8e37ac15682c71dd10ab602a8f47058a39f41228ebb008623ec1b3884d25ca4d942208f08848b397479582451e9612b473142459cba3cac04885e70dd20c9c70a95d5095e0c947118ee880ab09147a580551d7639741938e431e5638542578e6280ab390c02a824ba5ca21346c340559c86092c73e85df00864c6c428932700aa02a400482451e9619941948ee906ce1e0c02693651e7e3cac78482a98a5e563a02ac24b1cfa37ac721808d007a18fc2ef8d9301b6082c10683bd03fa0814a4c92e526e258b41b4836b05ae0b7416f93d1285621544288815264e02c40568661042a1f6c9f28ed506720152125c3cb078e5224784863d01b6390c751826f1dfa1abc78b42458bbe036c1188d93078e0ef41e58d49095a3cac72e8ebb0d9e390c02182451dd2092c73e948905823c246f5863d011e2b149e8942b109a21543bc877b25ce16c440a8ddf0bf617e42fa80ad01b245ea125ce43008635242568f2b1cba3aec2ef80db0c7e4c6c42692e5023e092cae0800d05520ab2125c0db041608340fe820506723b52122ce43008635242568f2b1cba3aec36786e90bbe195c06d82310f960f1c3e283cb071e1dfc12287ab109a214408f932725e23c24ace8e7d0c7e0d9c18585b10496322a6a7c5c5093d35267318e429a8b0fdc8234d418b0a52a269fc633278d34f62df85b70c6534ee06797e29a731b7c1904d358fe634c633d86c49a4703a4ae887f32aea110c3624d1d81d2289a388c39f05911c3644a855b0eba0644a4283912b1255fc97e95550e1a1c449794d0586ee0c8267bc2992ffe0bc2679c39f2c412f46ad18bd099db011c7384cd7878205944224cd581b6367c13c8e2a977308041c44bb58fe24af24dac3ab136a) (ReplayFast.packedGroup 6 0xf5475dc3fd24e53856a48955b1c293a96211867b1d493ab6188832c9d5315ac5328a5d0dda62ea752cea507ae033c2244ea58a92277452c8983084652f45348477043a275c3fe94bb0fae29dc2c88909106e39ea751c5490b1a3a562818a5c9c830f5c33d84448847260c74a84228be329b43ed89dd14b2260c010801907b217c44eb8e4100fe26c453280730eb6154480d895b0dd21e122f8ca6d0fb6277452c83d707b2175c2ae895b0f16544c2f8495b8d12260c23c895d12b6233c49995db07f61aca74cc9dd14b20b5472e89d714da260c52e8101872206443ae83bf0fb61a2423c80d90afe15741229449020220d432d8ea29d2b391453689dd14b21a2423c80d90afe0b541eb8e95088a11242a485630ade15b40548a6513ae29dc52e81930eb61f6c74c865b135a28f41df8245072220d40808ea3912a231c48a86eb290a50ccaed85f710d93a6653687db2892397274ace4514da195c3408a770fb6257c0548443019e0b1416389d725b2080c0fd94ff0b422994a478555289228f24afca6d0d0229dc3ed86571c8a0f5c22385490ac615bc53289d714ba064c3ad85d712be052c4d8442394da260c29489dd14b21a2423c80d914d208743f1842313ae3a5453b855b2922602448488371cf6195cb238e990bae394ca9b8a649d3308740548409242139ee2ad83d71cf6112274aca6d0fc608744ee8a5908f20f5c3408445089215242b480a90b22299452e890903263a1641b94c3136139fe7148a649cfb057c1724e7b815239c61228e5d935a28f2729c3d707b22a6451e8a5d0322354ea0e89b08be31d5c6a945d7871e0e4451e82b10591108e4ee8a5914da033c3f1821d0d1211e406c896d07aa0f5c22484470cae1a042a4856b14ee1644b0e964714ca297448389090c2217c43ad88c7127e1e14a1986eb0bae108c2d8884d047e5b6a720c5671c1538d638c85192e4914a64ee8a5914da1a244c180d905f614a453b87db1c8a4f92468c3912afd14a6294881f99de2992294ce41130601d453682fb13ba296423c80d91c6a29a4294943311a2207c0868e45843226c2294c26d14da16e42e083d90ada18c430c90170a52402a720c26d272538d617d8cef14ca087408692d1121a4d5c2a58a5c99df0f5c1ec876719dd277635089dc9c2f28f43ad8a9914c938565328e0b13ad354e29f8a6493bb0f541eb80f508d9077670b89dd1c2a38d471b81dd1c72172c01085b900320f541ec851d253e49ac6a984ad07f6020c95692a90c561c020eece371c6a0f541ec8e450e325c94276820103f20774720874707aa57e401080192ace01fa720c02107aa0f6472092752f460ff43159381203539061ea83d9095a3902722ce391c6a172c2dc83d90e021494721d29f095a4ab2720d26907ee4a1a71cc5030a1626fa71bc6772eed38d670583d71c6a2adc2a8975d158d38d670583d70aae152c55e86771c47033c2264e159c2e38544ee4e1f8d2a119270ac9e707ae38542ab975d13dd38564f383d5005600640ae8e1526ea276423783d9217612bc9434e159346008400c897100fe385270bc9dd0056008400c9575290225c403f89a302ba38560398e15094e12bc7be4e1587b23de426090089c170674a7f49dd9c162772709c7c30b411ec607a87b09c17033c704c3d7088d04a62d985bf0c3e04a26d0c71b069e4f0cbad488d84364cd444683409b030eac5dd4cd9ad0a0cd22ccc59925b11fee1ae8baa8beb36042fa8d590bf21b1c6c085f51b4216649f7891719b21fec2fc805f01065c6c433859921c2245c0ba82c30d8634f400a87f327825ab23fdd4d929fa397a2fcc67b27d517d604287fb30d617a46c0965127da53f49f486011ca618d498f83131ac20b4c1d5838f05b25f8cb7a82a70c2201b41ef85f52e92382c70485f927da0a9c5ff8d2919c61f6ca4288991172107c357942330165e1a704ce09174a142c6854e099c2614445b48e091731384e2888baa9c175d246928e0b0a22140c5db4e0b9a5a30043ee855b0b1e241c44a948519c938266bf8df38d5e222a3fdcd81010a03a4c48805f1bd6245c0ba90e127da020c023971b263e0ad43fd8df3066a17b41694df38586599a0e2c015002607140d44deba9fa582c178479f8faa14ec66847958f3e1e543ea4d918bda36426f3d093095e48ba6dbc6fd0ea136866c0805f29fa582c17880e9010936061de808499a31b7424f46c78d8a1b1c30093b697fb3684634461d99b20d4a1dec3bd00be54b4b8d8cd10756573a1decd810cf62ff430e8de7189e2de42c497fb00da0f7c1de4d8197fa162430e8de72ff636dc03683df0d862de462783bd877a11ec62643bd8fc2086c1de947c99b318243928e5297fb017cc29971b1b6e187403683df07aa37ac5fe8de71b020fc42d985bf189637cc5bc8c4f0a2a310c66c8c4c9be71fcc0604d81a82e312a5fecdeb0c3a0f4c5fe941b2ff631ac03683df18ae3364a948c6899b318542388dec97fb59c430e83d311ca37ac17b941b1cbe54a45e58d811b061f645fe96a719b137b6a4a94609bd736dcb388deb07a609ec6144deb984a379e6db967104f5378618895ce9b9f1f8c30a850f28f9371694984c52171370610b854f276936fe85f84af251536de30e805f0c02630c9db8dbe973f156c10b943a9147182438c8e5286f719441bd82be8c3b)))) (q (q (ReplayFast.packedGroup 6 0x289452680d929e6360423b89f514a253aca4843a585f64f5a07ec2332972042c10a854913ba0f5c1ec83c102ca0eac1e983a501fa2904526857f01b211dca488907101a062c0c98a490a8e1efc95e40fd82ca0f0410a854913ba06441c883bb150a1f7422b92e1268603ec07e91be88af141c53d43bb832205941e082150afe036440681f5106a226c122948501520a9c16443a5875608545488a55158e15fc06c819119ae244c9ab8bbb159908ce08589dd046603644d9423393ba0e94a5c810b042a152411989c7135226ac3ae839103220eac1e98d81079e26fc4e087c125724d5a119c9dd074a52e4119819113550e962bf89b28467277411989131366271c1e98b9b137d08ce1e08215108a057c0b585cb0b72171c2e083d507b226e427687c1257908c6471803283ff0f541ec816502ce28cc6e88aa68217042c1e989968217042c4cd87f5265d042e0858bb51339042e3f18549195a25c410b89dd130e11d42c8890f0d1215fc1ea83d9297225fc1df810b12321c2c384897b1ba2263a085c3d707b21d5c3ae87611342264c3f583b32eb2151a028c03300a2042c3fa93b112e207fc4ce810b046225bca79897506ba0f541ec8dd1131e059c1e9899709f21f844ee898707ae4d640fb94ff1326153c0c99215243e3b6422b92e0846307fc4ce810b07a6265c4bd823113424d6410881fb0442251c4b8896f048e552499a423183fe267408583b5077625c44c983af07a6265c3f094a703f625bc4a38513048e55244dd41ff821607fc34b80210b824d640fd894730de09a20ffc7f50d2e0f2c2e585c70e364cec1e781f703f207ec0ff94ff0da24fbc3ea83af06ea1dd2085c10b2c26008400c83d500fe57e2085c9dd2e5a262c4cd898708e2265c08585590a9625c47058992821738e41ea83d9251a4a1c92f83fb095a4a54214929880a300cc656803313ba172c2e38e09015252e44ad823107a627ac1d288e30eea14a402885ab02161a5c3fa82331776633416085cf261514a647188090a522a8c50683d92726271c038901a9013172c2dc8bb50e0114fe34084448a5314a456343a590120b0429f42338b7217043fa867b1a7d042e10a810b048a27d45268a4114a20beca8f410b842a20ec41b92d1121252445018a851582036417d810a84630f4ca798215297202a44ee89eb156e08c45208a2501b208cc4718a54846715e4a488909122620dc119838f101226ac524819319ad08ceaaa95cb074908c64ee89eb046208cc2a788e30756202455e4233832252e401585cb29e60c84408838f0466259c0a0832a9023064410a8811106e24242c882338fae4af2118c19104620e44a48888b282608cc3464ab7a9e60854a5c80a913ba2a145268a330afe03641df819111c62b1c1188245106a20340b289be93d70f5c222867b12be2b0423c8a8492bf11dc2408a8892b727744ec895b07a6279c23b94f313a2279c4af89e3976a27aa4afd3a91345256e4ee89d91c120f5c4e584450152195c33d885d13d2279c17d938a8a7f0f5c1ec94ff0a7e080c3e492d890130f5c1ec94ff0a7e17c60fb87bf07a1175e1c88d7e8a53153c55e44cb8c2e3b421ddc3d707b238a21d2ca49031653fa17fc75d173d0b96346949084630f5c1ec92bd0f7e14fc028c0510aaa156c55b405193ce15344f1403393ba0f5c1ec8a5905fe1f2434b8a6d12be14fc53282e513ae00cc22686570d0229dc3ed875b0aaa175c4ad878a8067260c17f86830f861f2434b852912be0b944eb803314d208541ec83d70a7e299453680a9291629dc3ed855500a2195c70982c7058a51240fb838b1479014617f87c912be0b944eb89830d2e14a434187c3006629a4a458a770152085474c403387b20f5c29f8a650326085453689dd14b211e406c87e30a9e1644b0e8909106e3824054921100a200cc408942914ed00ce53687e30a9e08544ee8a5908f2036490881930b22242441b81b70066241c4639433084a25b416a875b0462091451e81270562202442a886b2af221f487642e587b20f5c17f87c912be14fc532869714da260c4ee8a5908f21a0c3e680d9019e0e941dd844d147a29dc32b83bf0ec206543ed84cb14d2087417244cb92be0bfc34b83d7019e113432b83bb14ee17c452e42e58afe0f541ec955b0a9a6024a9b8907071e23d448a92bf0a56132c172495f85fe1a5c53689830f921f344ee8a5901b215fc1ea83d90a92257c534821d26ae241c48988f51832275c2b583a514ca297451e83bf032a22f473e88449833277452c82ff0d2e29b44c1847901b21524294895f14d24d5c48388c72866242441b821d0d061f8cb0e896d07aa306453b85690d02299452e842503260b640549211036e01b40288033028e202442a95792cb9391615882ce9833260c2a482ff0d2e29b44af8a6926ae242449f88370fc608741eb8e450bae394c5328c192a2539162218e7a92bf29b44ee8a5905aa39142b7856d13ae29dc52e895f0152110c0808e5c92bf0f5c4af84489ce323f441f8d529c2b1c64b92492187aa0f643858709084728ac6e88a6085ff108c352898313ba296416a83d7297a29a410e84771d4a19ec22680a9019e275c17f8a771c2a156c48488371ce10bfe74a83d707b21ddc17f854f1cfd0bfe23b821d01b2163448692d1297e042403a8ebd05fe198c43b89209d7b) (q (ReplayFast.packedGroup 6 0x14453b81dd14ba19dc35280a9007229640288a770ada29a406e856914ca15ec2b989d7032608542a483a50066285c06b83c312da0f54751890712122434463880d106e4b4422d8459036e04241f284250246053c036800f30765a620eec0511c6e29da07ec4ef21890376240847714da00e452c405180a2275c06780dd0cae5f9206eca5d03fe29a402889d70776382c532854d01fa0e943ee8579084600cc50b83c301ba246448a890f1142254c2c8858b0f0a0794251852a81bb07fc534805113ae0eec7058a650a9a03f406e8a6d0fba108c38182290b16242449f878b071e07721ddc3a501ba29b40ff8a690fba15e402889d7084600cc50b83c307aa0f642a4856b14ca29741dd8ea90f0a29cc37487ed0996242c483882d11ea24542d58a611ba228ac4d8960f13f618acc6345ab8e061fb401987130ae228ac51e83110e9a18ac6d044cb8a92108c0ff8a690fba0eec3c28a5d01fa12e42c543bb94ba152407e83a503fe29a43ee8579084600cc50b83c312ba254c48789150b161c0c114c4ef09e25c9453040fd81ba29b40ff8a6900725e5206ec6a507ae01444eb81ff14d20eec2a48229018a0f54be98a5901ba00cc50b868b0fba0f64b7c8e95136254ec10d86112eea5c2407e8a60877707fc534805113ae382c532854d04520374c1983ba81bb0f541eb847501b90eee0ff8a6900a2275c7058a650a9a08a4211943b071e030cb199566845300cc50b868b0d4a260c95b821d09024fd20ffc05113ae0f5c2b780cf088d01462118033142e0f0c1eb805114e624843ec83a5077629a41148391099624544a981ff042a260c0638d1b088e195c2a4878a83ff08a40288a730fb2108c1d28033142e0f0c49083bb14d2132c4b0819103fd132e2bd857f14ca57bc52c42298996108c1ec83d7147a2a64532819300a229cc3ec89210066285c1e183a50af625840ffc1ff108a16ac1148a608b570f541ec85299ba228ac0b289b088470f5c1ec875d1c2d0eee1d2805114e61f644908033142e0f0c1eb83d90af2085c2ad8e950b1e241c48789192b12385a1d2c033142e0f541eb86830d1e119452c422982ce26c20ffc033142e0f541eb80d701c6260c06ed7d314b101460288a690ab6085c3ee83d707b2297406e8a99147a06441c881ff14c213c42c78909106e354a0ffc3d907ae2a6451e819107aa1c64b8384ed136208240a5846d2766296206eca5d00a229a42ad821703561ddc015801907aa0f64532857501ba29846e8871914565c944d8815d02ca13bc0a590ab07ee0ff4b9c40dd8ab6085c3ee84f127f653042c740518066285c1ea83d700a229b471a8a6114ba15740ff8a6501ba4fec4c188f9119a5f4cb9e8a5883ff06ac52e8e3514c200ac00c83d52bde158c52c89b102ba052c1f090aa81bb064c2bd82150066285c06b868b0fb60f0c1ea83d707b24fec243974511f223dc738884310e223341c884cf26ba576c4a8925880a300cc50b83c307aa0f5c1ec803914b226c42bf80e3042639042a485630cf629942248a5d032602a40a581b7106a23d440693fb02ca108a01cc3d507ae387a019c1ff00660144aa28a77077628f43ae89d703220e941148a6d0fb6277452c86890afe25b416a8d1d14d2085c2ad8475270a4ed44838909112a562441b893f2c6a1c0c122870d024a00e451580dd29cd132e10989b0877700cc02881ff2a8a0e9453b822914da275c4ee8a5907b20f5c54c8a6505620e7c68e80c714d20b3c10b84750cae54da1d2c03300a207fcaa28a7713ae0e3c1c88a3d04670ac4118c0c7059108a60ff803300a2551453b89d704520e449f88a3c8453014401981ff2a8a275c1148a69042e503c1538a7707ae0f6411894911116242451e883715322994a9b95cb0cae5c82118c0332a8a08a453489dd2f2908a634b8d2283ff00cc472881f00a2275c1148a69042e07fc32b89dd14b200cc1ea83d9046211bc74a867714da1a24b5c84430c225be40859708846301444eb822914d207fc4ee8a59042e195c2378e950cee29b434496b908de153c1ea9792845351b401941ff806651b452e97e5015229a41eb844500a2275c2b48a650326156410b89dd14b211bc7518e851211042e28e80fd9bc613b2028d43f006700cc02880fd03fe3604471810b13ba08a465689d913de27a43ed8231074a272a118c9dd13b211e41e989e72752278a114ccad134507fe07e803300a2042c2a4823104661fac1d781ff29e627746c0822907a108ce4ee83d507b208cc6e894f31b020eec4f48a07155662d41d693b100e2059c564935f0fae14041ae8ac112be51c21ddc9dd077614a44ec8a7f13fa62d42658a8c8a530eec1d28cad13950e9610c83a487771f5c3ed93b113dd0e9617d80d90d124f92114c219044208a44ec89cb13ce27a406c807112be1f8c1d28590846732b44e8423181fa268c656803283ff0ed44e840fd806601440858549046208cc07e94b913ba0f541ec83d303fe2a4452a8a39158e03641df81911ba2360423b8ab3159a1f8c9dc41ff875627741dd839103fe28bca798d81272627f4544807105f63ed20ffc3bb03220efc1e983ab042a15fc06c8529146607fca798d81101a280c560881900e211e4ad8452987221d7410a8477173e5244445865712120a9c41b82cf08af02a412243bb87a652e410a89dd1482) (ReplayFast.packedGroup 6 0xe3434184cf148e265c4e944cf8afe08c4ac2823704724c2c17580d10f9a546434183bf0ae227b45658a37157608540c88479099e1c4c0b5876129661ab49cb4571877e15fc11895850f9a546411c823705d60344341930b0eba15c454b8a9f13b628c40ca87db042a53e22b8c2312b0a1f34a8c823704724c2c2b889e11572040610a81008ae322f42b8819511fa273c41f957692f3267c4bc897d132226242b8898c931f2a3c5168a7914fa28fc2b88a809317262c4c789cf13a627844ed857113d9263e4c78a47132f288c5218a4f14a6264e1e087130fb65d124c7d7af0cae133c51a8ab9159615c454f44cf899e0f4c53a44cf83220efc10a857f0eba1f6c468895d12a6233c0fa8915099e576a2b8c7130ae1262e1e98a5e92ef1f34bb14959977a2b123c3c3b7076914261dc832c88c302a40b043b5819e0582118c23114290ec61dc829e846308c451083b3053f08e434082ca84630ed44c789cd07620884a538a1d0fb6262c2848a110eba265c3c38959105a269c11889771326118450798b5053e287a4cbc2390cae033c168498f8756263a4c9c461141e269c1ad8bb5143d263e2848a110eba0ed411c823105964d7c4bb865714324f7433d8a1c88c308ec11b834f069a1f0423043b5871e1424508823b065a0cac1da8a2107222734c5a8bc4876b0ed47794231847208c24c5c6e904760eac1964509847608e41cc8508930f0e7c1964921834e24824c1c23b04720e8c9d74097801e03ac1e481750e4a0d44a9e97d7012e046a4bfc2132c6a156c44d9741121e05f42e548e78f8e1f041cc975907111ee61f088c711ce116c3dc965a92f7005c00f807e92eb0edc19a43eb801e0faa4b8c70b02ca20b4444894903060d0439b896f8282554a4b6c60305324e3a4b0c4d729b1257e39f87450fa9256e2f385d9220103f638b860e8067430407e803292a33fbc4a3c41308160fe47f549358aa615742ac8d78924308ec11c877307191e2e2ad878a91f332f4c4f48f79a1a35a459648e59b2a2e9a43fc3fd07f63f92438c0c72df1216e3f185aa901320247e5481f9f960fec7ea481187fa105490b480987ee3f32401c67b05951ffe14c863088471c4c21140198d9a010c00c47eb873e08c23c2c7e528dd1d7e6338c1c8e1b0f840398fea8be3095414d45d5911e213a00cc4ad2b25003e0078bb500311346347847109a108ce1cf82328b9f1c6c1a945cb8fba163a2e3d27d0efe49222b8c423034215c22e0c7df0c2a2f1a269c7cd09d9108e24384d28753413c256905280330ea400c84230a4916e63f394b08b57086c9e7439da79a616a010c39d004116361cf8311065515ce17d93e48a9f2064084453f8fe61b12295c391277514261c285f1070d128e0678d8e87b312e42509230875314ac27785cb0b72171c2e083a91c2a128c54a43a987b214241d48aae8a5713fc27989b68a5311d4344964687530ea429489b6875313bc70a83a90a53142c2778e150a122712251c50b1371108e1e9800e87b32a8428a89b687af1c6c3a743d584e609bc7d843a98a2a2a82103c3f724dd077610387d48247179c11f40c58e360d3a015c339177e21fc42d80388043066c1c240198032488c1ea974e80330ea40ee802100320f5403f808301f209b406281232242179c021823d10aa2054456802b1bea411a015c3d907aa499c01583dd095e128c854412383ba006401080830a520a64136807f07ee0f5c8ea904b22e644b402b85fb0bce010c11e85d3109a0b5c42c919900720cdc1608a4b249a048cb5f43d787ee03140ee80190042020c294829900fe03e401e808f23aa45cc89680ad0ffe368a062c0210032077403f83d723a203141c784228a530f5429483f72e1114a61ea926d081a5c2213ad70907ee103493640c587ae44a492585e700860a0c1208855115a0f74062827506524a0a265c57d0af61242251c1d32e5108be117803b011e526a212c5e72bc10ea61ea83a9077744841fb912c87530eec1d444239496003a1ddc1dd00320084041826d07aa0f642f380430482215445683dd094e499c1fb928487530f5493583f725190e960b48481291909d61eb83d924fe12bc8594229895e42e20ffc0350bc23bb412041e58fba4d0a0eec3d51fdd048e1c78739001d0376188834f069a1f1c5dc40c587ae0f64256927e81671f1c3df874e80a31f94a2040398bf602ca019d0cd095e4a82013c27b04e9003e01c8a6907aa003c1eb97d314b211bc0198a1701c61a3c74a857900a229dc1e183d919de03740138a6513ae153c10b858d120e231c406845b07c214a4530402799de009c2b980c516a103760288a7719de2994007818b032606544eb8a3d0ae60ea4ab34039801e0144a368a76801f014453b83d70a7e00e4054800f14da260c0198a170a920374a8e8a688073014453b803914d215b422780510d0229da06ec0510ada29da01cc00f14da260c0198a1702461524a8e805114ee00e42b48a648073260c019800f256e29b406e821d142e1a2c2a493f500724d5c0288e810baa37344839349101e17cc9ae863f11ea29dc4b685731006275c3af89348247260c06e821d0066285c0078a6d0d164adc22786571d2a4ffa01cc98301ba08740078a6d0fc600cc50b868b256e035c2a493571d02587448692d108120432007c05114ee0f5c33b84491306))) (q (ReplayFast.packedGroup 6 0x4a2503c00f2a010c2e007830a8667003c1994a05801e33b2501c00f17591ede00787b69403003c69b49ff801e3b8a0d2c00f0349030600780c093fb003cc474197801e065a4fdc00f30e527d6007958093e7003cc5c49ef801e518a4f6c00f319127ae007945a93d3003c96949e7801e375a4f1c00f1d6527860078bc893bf003c78949dd801e5d4a4edc00f2bed2766007961493af003c96049d3801e53a2073c00f01cd27460079572939f003caa349cd801e4c824e5c00f26e5272600794cc938f003ca2c4963801e258a4e2c00f275525a600789689387003c9aa4763801e1d8a4e0c00f259926fe00792ce937b003c961402d801e00b22e8c00f0ba126ee30a957093731df4331498185d20b324a0c6cf2b2516ee01083ab13010ebe09286cf12810eb601083ad075e173411d80290b76005c380967a87ab0f5422449b78a862d4213fc0db1c9209fc71741dd840a077245bc217116d079610b81e48f17141c3c542358fc208d21b3c36713f126ce10d8c12936309bc63344938b7e124a4d5c0431b4526a62f598689297252cc4949a781325f4232ec5cd0cb90c762e6831c93471b8460549a1aa7e33524cfc1391a0926763b3970a91f700ec47d42dd8bc60b722edc5db1c49212e2c0884a933714646324999874660aa04fc09f1c1d265e04f8e9c932b027c6d94991813e3c8a4c7c09f1e39263604f8e609317027c75b4989813e3b3a4c2c09f1cf125f604f8e3c92f7027c6f24979813e3c924bbc09f1e0d25ce04f8f1492af027c7944937813e3bba496c09f1e31248600782d502024efa149c357052524761c88ce8917b085c9da48b78fba532a3c5c2132e7108d61ad971682c708d40b146b78076569a35ac2132839197638f97b48c831444b6b45c98d125b62087c47d021d0c7638f831c89c3084c99a44cf8e2a5cba229d3ed26990f56227856b087509f63af90d921e209f47c343bd8bbe197214ac0eb10bd01f603e829486cf040417b8a6a85571fa4a4e429f947606444ea4021853e0082139c9d50ab6299a125c7570eb61d74b39424986e20aac1b94161806a588a010c02102c208dc14d80c712f5030e04f8ee480430084080801f0472005c125824913f228ec0b083bd2c62030c4c082f508a60f541b390e704e601f47d443d58476007c00b90ef00fa0f52229c23b046e08e48a5836722a10ef601089f90842040416a8237099e0bdc17a8a6b1302190452b84e121ba0a147d083bd22d2114c8b644e1820208e416b826f21d1133e0b0802113f2031c4bb43b5820229ac531868b099d09260108249076911860ce856b2acd0ed61da89d48493092c0108249032228ea124c021049606acb1884e108c208e435a895d13f228ec53386b70eba1f7410b855b106e1e2c48486570b1e0b4408082370b9228a4124916b087e45ba35bc2391476299c3ae87dd2aaa25e43c546b5907a008412581ab2c621384230823914ce3014aaa446189c2008412581ab2c62118445b89f921c61ad40808237047245bc8c882d723851ad632b8101047608dc2aa8a6b14c61f6caf78a5701c61ad449b892d119e4d2435b895711791adeb9e81008d6b040416a90950d161ad435b8617130238fc53848b78472438c22182c8899f1f6c2674461804206acb188a3b0042248423088b70aba296a45bc9f9116e2472490c021042626ba48ec23722de4474aba827301023f8a45bc191048a20d447a942f0ac6298a125c24b09c3008453a424b847608e41c2819b004227540808021047227e42708a29049224845318555116e0b2408082370496110c8ae82f5018e2602125c365046e08e4872914f22fe10fc8b8824b26c922de11c891c900708ec11b80c489c308ec11b8239070e0e143e396ce8043292c010824d803e08dc00b824c87a307e41e844cf89c2544a010c0810042200c11b88b7154a0a52110c22129690086401935f099e040411c8973140a282c17c821d0d16120401089f312fa272411089852a3a25e49fa49858a9215344ff819d00a525f63ae82390722156c0c893dd282625e632b80a905a100862408101047608b411c802102d252444e4433d82ce1f741ae87092d5654d43c0940485570aac19e44cf900622dc500801f002e01f455284ce92ef007c11b801721e6455403e82731f69200e11c8802917b28a41b58a5e916f62d411d8ef30655172611d823706d617342dd85c90b8603144e144cf846e0a52118c93325a208dc34493452dde1ae2080c231020208dc11c917d2b0a0bac3e181fb26722602080c101046208dc11c958505d61f0c0fd84cf267227e2267c23701f225ec14d4101846208dc11c930b0462133c8be8101117a22dc4cc8477150d22f62dd85c304da08dc318983c820308c48be826d020208dc11c8017157e265417d88b727924cfa45bc1010462133c45e88b7132922f60808231099e120423c8a82916f11d44c245718a2a22da267c0f50d4226f2080c231046e08e4ac282eb020215bc0fd8e12820308c4ac287c3047208dc17581fb020216820d0c1a111790406118917d2b0a08dca7e823926160bac06881fb0f9a546411d82030f920e3410487c30d061734014801f0a921b2427794370ac6127c4bb898f12f2262c054844305960e3c2678a93156229144ef81011551133e1189585046e08e498582eb0f9a546411d82030f92) (q (ReplayFast.packedGroup 6 0x302e32485d0951b281454646b18d625b2a55ccab9081e0fdc7ed4b5386b62e925a3cb5302fe2d1a5e8c40b1fc12f267e483fd24092f167b183fd207d2ef6c24925107f6490a5dcd6d123392aee4fa874c90ff21fc55d4bad879a0f3c0fd94a49737347c6728ccb0342345a5acd8791599279e01087e713ce1b025a9cf7302fa3f825a3c179213d2c7e7e494b7240d2bf612380db0dbe0d2451f85d0959b1bec3f287aa959709a40cb89c1041d27f600e89fc88df5f0c2378b2a95931f1c3df874c958f12542ba4ac1895a40c255fc04706692af625784249577491c20a8fda956f0f2c1748603156d0c7e18f85d09573490c1fe8fdc956f18b44fa89c295670c641964ab18f3228c2112c22502352abebb589d69557092cb6e4aa99c8e1d442f689f4954f04c40164aa580b25b9a551c9c50d892a864df84ec953f06942a1444b817a112c05282cc90e3016c438807e952f007c4e083530ba62a563e087cd0d892a4e160833495230cdc01c4a8f826a05da546cdfd0661174e544805b00fd0f969898df887c70f8c1f285d294fb29f45e884711a0529f653e96bd2b412a262e783530bfe18b2543c2c306691e0e3c1878125392a0e2f296388b4f079c2d38a82950b17940f34a7fa63226e20f3c1030076079c53f4a838206023caf48a7e950308ec1984a7f807637d253ec35b163d29ee88691b104de458a53cc2770506437a53bc64f087514f629e81dc94eb28042a24a7385ea3242538d15b23de43f48e4903b23a21794117c057045d068e0d1819f005929b634a977894d32bf4239847d18ad29967f083fd2489298e531847b08e22c046f48c5694c731a4581846f1bd23162530c9ff2e1d21061e08165108109ce188839904e5297e9ce864908910af615e81a3290d29762f4986a8b0f15742c34a5b92420bca52cc06500c2083a52bc6cd01011666b1e85992ce129560df820e94a7294c25384bf2191294e86190d294a34c7c7324a4f8a261f84b5d92f71b312936050820e94931c6c3a64a4785d25f2a522c67b280d290e5218a4502fe05ec82b4a459f1205f47b64a43af7a3e4a520d8570e0103862f0823e80cf03840334a0d81c22832211c0e108451d96070876492bf03844af4a3f81c2367a3cfc0e10f3d28f60708cd08f2b03843ca4a3b81c22d4a333c0e10ccd28e60708d38833303840cc4a3781c2372251ac0e1312d28ce070979e8dbb038436e4a3181c262f2517c0e1256928b607098cc94570384b134a2981c237ba36fc0e10dbd28960709526939b03844e64a2381c254c24e4c0e113912886070939893f303849c649c381c2270a4efc0e125fd239e07092ee8fab03843ea420f81c2083a3c6d54f2c5e3f022c3c7d92e19161617a8b2e89e32e942788ba08b0327d43a743ff81c2019c1f840e1a61a03841ff85810b0a161cb2883f70816147477b40e19b8e0382202d4d72621038678d83f911ce101407045bb80ba0a64a1c4417a6324cc2203d5a51d0d10062df85b70c610ffe1ff84ef0b02161428e840087ff0ffc200c40708020382203c78d0b750ffe20383ff01c2105c6da43ff8f1a0ffc6d749d583263702203c41d080e106407088e78f1a3bc2423cb6b0ba1201e15a85d08f0f0ce45df45bb8b763bda0ffc28503fd153e301863087ff101c1ff441b8b7a50f2202c417080a107496a44019e36106c200854f1b7519e62a68bdc8b7716ec6dd83ff87fe36d22ddc40708063c6a2a7cec51ded0fae0088e32849b093469943d1968e155c5ac43b58432153a060d6f7138a0304362862113d50ec63e687c30d3a1a641b5c24b0e9d09fe799827e853f272c503427391ce206c1a887bf07a1093623b84791ab9092e37e86f70ba1041e3f38106845b0edc1f541078cf2277c3624081824e12bc246407d8bc612fc3be880726c5007e01083b100420eac1db89d50b7600841d583b7053e08b408082f501ae0204126801f015201f4122883b25a2041c03889ae80fb09cc2aa95ef14c5007ebd7865700420eac126824b045a04042dd82f504da02041c7801f046e005c33d8a6b27ba299caf78a630aaa0ed4308807c853f08544ea424d80420eac1dc8a74846311f4a49422d849a00841d589f883c71fbc42f846503f61b2428c83f2810316ec04081e308e6295a040c1e301021e1c4ea40818b7600841dc80210756085408080d7010208b40d5868b14ea295c14f87db046215cc4fc42318fb608544d7857f0202035c17c83c306d628a40b28231108d0dae2bf810101ae0be41e1823b046e0dac52f823102ce211a040c08100420ec61d58021073e28ea116c39f004102063c3808100420ec411683ab14cd0ec601083ab13a908b601083ab045a0ec41728a748103020453581e387560082040c5bb0102078c4acc67b12b234d20f1c08104da08e433d918321f25fcc8ed408183c608dc0408a21267e27e2510c10105ea27e2033c0672c11287e079802c87470e8c33782b91bb6174250ed67125da4382005c481043a4f62000c0010016054a50cd013081e4a4250bcbe917e22fdc3dd8bfa942b5b743604a118eb6153448a89070b951d962e887650c59153e06c816700e61ee42a74a0f843201cc9bf96e2941b180c11b85eb0e864bfcc5e86510ba11ffe30187fe88471814c4c41a18342108a007c00f1b21282e0078d928cdf003c3374129801e) (ReplayFast.packedGroup 6 0x3e4fc800e955f1aec5574f0b8bc219924ddc7df1375281eac28a06866716d419949e18e4a27824e8c9f913a125a64fc8968870f1db41c34c1b9dea306a70bc7df1c2d3c2610b9336857b03b415e4f0588f250324fcd17d003d13e612389f8867b13e419e44e78426139a51bc01b146d3bfe14b965690c7177c4314dcf88f6373a769c391317d3b3e1c894ee9c8f604cbf549cfae96273a705c12521dd297e18a832a948b0d7459b4a29aba6622409f431f833e0c7a4e0c4b30972382a4cfc4a1097642324bfcd49188925162e28a5e90cf607476945378a6e1122430c331133e0cd22dcc40b1d9d14feb30912c852f19ec06382972aea1fcc97a853f2ba2039468d85632c21163e1a8974b13810a5e063829686d7391c11b834c852f19ecb7c829706d62a541a84355859a0dd415f4297852e1fb433d823b06d61b0c36286251db10a5e33d835506d6219c9ba86c3152a3c14b3893f1018e16e4433835526ea0dac34a867b0d862a544a28f052ce24fb41598069048e509cba492f50fae1844300987504760f2408c806d0bea273c31980470bd628a47838eff148a1524be3858f1216218473182968b73031c433942706aa19ec34a89450b724dd41b586c3152a3c14b3893ed056601a43009875060a08ec1e481190bea273c31980470bd628a47838c4b16f230ec5eb897f18a13c1e73190f09e0b18041a996a702e20fca433c0c710cd3c0e1418fbc9aff3f34142910c86eb0b341ba82d290cf54a433d823b06aa0dacb7c8119152a1b0c1a996510b760174301940f10ce0acc18a89cf0ba2011c2f58d7f1a3610ec52285250a5e1d540198ed3188a0a0c1dd4eff974a0d746934287850e48921aac67b06a93b6e1a68353047631624f7d74b13dd0d56063836b0d863b6c1aa4efba42a0ff47e94ef98dba13a277bc4ef2c992b361dc8acc87170aec166431f80420c7c1c54ef18272083a1b5c0c706d65eaa433c2b5281d0dae77888668617187c3f6830b06d53bbe1648eef2b9d3bd606d827104ee38aa778c67b059a51544b693bd2fb9306e60d80da9ddf0e041954ccf999e2eaa606c31707090e1e18c838696df2dbc2858c0c9dd35f2c00d9798863f0ae418f838893b31f4c4ec4ee7937e13a2772c0a1057d127e2df849e9dc726fc26b806a9db709549de435582325be42dd8353069a1f043e685ff152a08ec96583549db30c544e24d3f9a7e1f5245bc391116d3b563af90f11f1209e486d4ea38fce1eb21aac3c90d7a19ac4f58c590dbe0d524d8c69730611d7e3af89b1050a0a0c7cf4c1b9d1e09bc7174a7b9d46102cc2c4a7994f629e460d4205840a46d2769ce6321f93b3e73190f89b675be41a9419b833a066a102cfd1050a44420eec15902b600b20cdc20503ba066c6d9428da41644241468fc89d9b49341fc92429b6b0c946da86d0838b07140ee461dace21872765c047155a0572555c40b1cc65982349c6910d262aaa763c24704ca27e606d89f8822f089c08b4ec58042077c0f08047032d2f6eaa88bda814f080405389c09477065c51d4ec3893a00ca75ec5ed0e01333e6288357199d3ade3ee93de9d67326c5f48c952d162e22754c8e702b92f962ac855717c91e363c6954a9d4b28c43804275a4c209d2511c041204127a6205931c93b327a40168a2313b13a8e8e283f923a9306e87c915704e246c22a5c54b18353a76c008e99881e10347ea4e958b6616fc3804537887614dc2274d4580d60692103c40b040d1b062058d4486fb102c1be41298fda04a4ab486c10e9a3a16348824a9d0310547e14e7f881e3e1a73ed0e12f2139ee2068425220139e6371832c9ce30c5c4de4e61a3620fdc8d64e5d80824152514ca293039394eaf090f89c2b044c70a4af184322bc2723cc5906a13416989829a99d334146744e41881e403271ec6450ee938e60398ae89c6f158ca254e358892113c719c5631d7d133626284cc9c531fcc3fe4e259c120a6a70bc7e10fb2360a70ac11111ce26f2709c5e30bce177c8a44e0f8bd61e4c51a4e0b8976434a704c603145d37d60bc81569bdf0ba414d4b3d8f9a2cf26f2d0af07fa3e026edc72513b9375e3b687711405373630098c494332864209840b20053726209840b1f99371e911840f1fa114e67eb83fd24310df61fb9120838b0df429c81c49b83422c91092291b774c449f18a569b6b05d428e4db3947e1dd26d7d5fd2db60fdc8914da39cca368698f94d89b3f1b749c14a15886a217a3d0c7ed14291e5e3cb87a09b3331643ea4d9587960bb496c80611af1364e030826893fb006c4fe4d919eca10548244d8f8a32019c1f74d89a02610549574d7f89de5f026bcc9f904d1294e2608a529ad3294c26293a29aa719143b685d093fb00444fe4d3f9a821c842e84d398a4a631c28e4d1586524e8227dc8c91a0e13ec6854ce1aafe544c6704c13ab5634ba278c4f10a0e13dc68a4b538a4a304a5a7ccc916a6349a1e8c3d10a9615345a74d3784362b621c6d453071a34ce3b885d09a472cec23a8b489a0b408c7af817d1ecd33be500976e99db14bc75f47a18f421f52674d0231ec5073e0e78597045533566c4844899a3108c1f84c6798ce3dfc1fe90ac98cf10541fd8f7498cb424491e84b124593166391871f0ba1193e32787d498af5cdc4d94c1d84960cc260cd04507f64132609cbcd204d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16d44a2451f8a3e4c7c1b48dd089f73134b3f8d2a877716f42da86308107020c78783bb2ef218d437e8b3c89e3092c59e43bb9e22020c3e1966501060eec2fe8f0f09e22cf42f5863089e33c3c31a43bb8106000c04296f91ade1f345118359059a61141a940839d0e020a114c3ab05a5020ec2980851e1e5be404180031e2208b431a8dad0bea37a407c82cd0b7213c41dd828314c6398c13d92851d9608a2278c6350bea62940428dad09e213ea2dcc5f5010a5be47878f110c6a62946d697a709e22aaa041cf0f12b618d453d805f30d6020c37e8047303a16e4433495b810a000c51287511b5a5be407c8a2305a60b341cf83250da210148e589170ef252244ad8f16944b021400182d3059a0e7c22494891a3a2f34b314a23a36a102c8d849e5889e57440728e36908f147466a84ec8ef71f543bc837a8e9700f451142ef85de5222377c70b02ca5f62112c0e7044916963e685298f921b9c4ed438399aa113a177c9e51d7d09ee2248ced089d083671b844e801f129c950400380060834556952d30a6021478782ef2bbe0b24324800f0a520afc33f827b2ef216944ef8eef07063aca2d2c003010a614c17782c90c92003c294952d057e577c5568335065a0dfc759427bb0a60b24324867f001e54b40428529057e03745da8f0f0bea09ec2d286f7049603f43418d6f13b613bc37795d10a3203446268c4318621dec62346ef988a17d4c298085045a2f5c765966f0ddd169616496dd065a0dfc42345298ef2617cb6e869f0495003e556952d010a39dc023832b066a1bdc00742ef80062ed410685f5010a195c78782c3076e0e7c1dc82ef0bd218c4bbc94150c061844afa8de90a521fbca018a2b0ac64d82294d74d2e9259bc53c8bd7189a310c34485290c82156c5c142ef8586000c10680850cae0bbcb24867f0ce23c3c1db8bb504f62f5c2fa8aad2a5a614c042806d2bea58ccb7c96ff1b5e173c2d28227282e27242028c4d188611c4377cdb330cd169613a84ef0b9e0edc5eb83b9073e0e3cba697490e9611ec37786e90b491bbe13a84ef13ea1c9cb6e929b01fa17942e8823f0d96214c49586ef116e54dc28e979718790bbe1618003176a08342fa80851e1e39dc1778047144936ce0a58b78944b1c6cb7c86d1064a5b743a68de90fde59bc94d98672d1236ba1c3c3872d5e0e123bdc47128ed10166228cc306ae2322106caad2a5a614c0428003080a17b437b820d008e0ca476580831cee039c10f805b06ce2894ae7420d880a17b400186f7155a54b4c2980851e1e0834aef832b001e1decbbc89df0ef23bba3bdc77b2395003e1649845001e562ca278320801f0b24188800f2b9d1dee2f682c90c9227d437b8a0b2bbe2ed407c985d0c1a1de40138eef12be1f546228f150fde256a106c405000608343bd874714f5256e281850b17491dee8e5820d810a0b0c202839f0bda000c5da98531e1e228cc3583250ef603e40138e530dee1bec4ad8db30e8a28fc12584230eea083477b8f23081a40f435b91869e4740e435b91829b6703e48c28dad0a06312a202c003080a011c6d9832d1cee020c02d85cf00be2ab4a968f0f0592577c8e585e90c625de42df83210702199c53d4db3880a0edc7654405866a0b0c1988003010a2ab478784050bd218c42df87170c0636cc43a4405810a03e43a88405273e127426b91ca9d673b2c10f89c8908f1de407e88472b9d1016731902b220a439c82a803d080a56d22d2cbd72e9a5d241c78eb3188a15642d28cce9e37419c25791589def43ec25790549deb627425c84bf23d13ace6ab974d30c20e3c1cf8eb317ae4e9c5bc4eb39aae5d34c308eb305ee3bda6abcd57188939ee1b282be9ca737647478e2b1ce63bd435b495b92b639ec729400380063a1eaa080848a771ca429d4c2185f230826b3cd6705ee0bec58c4d6796c60bd465b474b97c231c463488b7187d1ca639482f705f62c5a394ccb505ea2d8229dcd6718dd101e4ed846a86cf272c178420d8a7614c42234003810a03e4787820d06b2000c2fa86352dfd000e787903721e200ec31a91b91d0e101c42a808d011e20548c091af00060b0c21e91ab036646da106cf1b010a3c8c3a585f5010a3c6ca0b820d1e1e0e3c1db839f077219fc3388d1d2df20d9cb8f836b18b21744182832506a64e9430594030fae5bfc6d7929b05062f5c6128c3b18a2313c6218c4d07861d740c883710e5255323a5c0851e361d2c791c2c90c9219fcae88d1d2df20394ae7831106d51d2e0428f0f058619fc33896f906d608ec62c874b06a53c7ea8d89d29e3714941064f198c3218546274ef7974e30046968ce5123b084c0a5855d123925ae69688b719c91d2e9d285992395182e2b1859526c213e2007c261001d0836787863504190bbeac6805d2b1603a4177449f9cee25aa106c0851e360d6478c860b004e2ab4bfd8227282e57443a591450406082410685630f822ec427584e9093e0ffa305c9172b164e3c074860b2ba25be477b4f1b9e363c44b314f1d84c2174278dcf1b2d4e2ec278dc085179a505c870950317613c668da85f526493c5e8f5903b23a243f401e808f080d3c568f5903b238243f4743803b10aa101c40a808f000647440d9843d23d1003e173800e9e27466435b904a9e2317d413a4f0f852e0212713c87d25be389a1dac4730769) (ReplayFast.packedGroup 6 0x269c03589d98fe64bd471a82cc934f0a6c03582790a425a9c3f986c50bfa09e43fb852125ea2a5414b801f290202f406689bf134e24f4b9484ed003a582a4d3cd3d10ea0cc400e813d26fa13b2097d7292af604bc4d38d1505951e7e26c879e8f033bc479946bd87ee3dd2336c3d300d5195628e8cd109d901ae35e806b0b3b0a5c00f869330d911661f4851c87c701cc10e93d713650c2eb5892410f0248ea0e6cb9906ae32ea035c6bd00d61fb414b801f018a0c544f688470c4a2a8a035c67b0d7a18943f68297003e1b1497a93eb138a01ac224877b03990bbebc8828f04ee3e941fb8fa2839b0b3ca44831905dd01ae35e8625052e007c3f686c5138a1a4431582790e8e4fac97a9875152a3d5430f86110616261cadb81071eb60edc0e6974904fa29a49a78f5d199e310c62587dd1dc601ac7c78fa51f5e51f402182d707c501ae14b801f0d7a18ac30f8f5504f22a54c3a87ed0d8a4bd43a38625138a4fac34889870616041c7ad83b7039a09f47ae8ee314d2312cba48ccf0fba164c48388c718860edc34186a5017a033403580d12f3a1164b2e96990c7a07fa035c297003e276400e806b2e520cc2035c7dd0b26241c463838f01520c146fe83230caa01ac21f8a53080901ae22285470a92062c10096eb00d60f7c2ce46558caa19b2771d7911dc60044b054f5d94d23f347abcf5715f53d6e3a389872b6e0b2a7abc07316f13b8ebc8966b2c165e74bdd97a11dc61b9c202957b273d261e18c89869eab2ed435e4f4b87ee3fda73cce791e6d1b1e31f8eec8d7b19ec7a586bd054636041ac96a70a4609e235ec29b1b023d2c1ac96a70a4609e435d86bd0d8e25427a8cf7b098a40521dec3bd26c53d361fe92129e970c2c2928dc69a8b08041018d449e932fc45b4835b18053a1631f8e189b93603423e8b4e97bb0a5c00f83590cd63c5a053c209014d2f5636f8a31065d2aa610a8ae08cf3087410b8ace877b4ca41de466d8b96241c44a866d17ba248c5ea466db06e079232ac55b0cf10c2e14b801f09de3a1432a8aa909de0a5c00f866d06152aa63368aa88cab372414d86549d0b13bc14d827984f21b0a32ac4f52d4e36041ac459d97b251845e9427984f216743f98297003e3a122cec279297a1674b3889508b3b09e41e9865504f21fcc97a859d152a158c7a4875531462ec27a4c2792eaa34d27a3c3d931613be66e685d113fe3be2776c5e11dda4c6a7a2cc4511920d7468746dd8dba12627a0ca31153529165228ad89e7f0c14ba14f3d8d2e3c7a79cc2b92b653cde19695c906693cce90983fd1fa109e613c8297003e1fb4742427984f22f3414b8d81040a2bec1ac8a9512a23cccaff465586b25a9c54a895106a61804c534279979a46d43aa8fd1275a459413c8f368137026c15d86549e6f46d46c082972446041457d4f3585060a3c7c74ed7a8ca3b5a799c0cd017a273c03489ee9e6303340254a7f8bc229fc1204485b0fa1212473c4310ae903de07b88e69e5b3ecc795c41323693ca67e6817b211517561b185d504813a16362861f1d0a2cf2304d0e10c113c96a6c80dc9e2b08e478a4f23aa462cfa77bd8c104f93b2e3468f08840b08147658205051e3bda76ac64b08911d7e87c8fb9051246c213ec27d1daa1d7cb3c40b7a6da02dc8d84f1d94561742304d6a707da561c30483529e335f14207840d20210abe30182ae94ef026c53b4f1798b20d3a78acf0f04953c46bad92e89e1f193432889de85e7080c1794f0391ce5ca22a6c54d2ab6002c48381ed11ea4f8277bcfbd051243f2778c41307f23f2a765cf031f253afe34586409d67276c232454b926a155c2a54e879806339c1c88d2e9cef1a2c6464e53a3f60fec8ff4e37889e112429a8a76891f2fe42478d109b6736cc1f94dd1882244c21c1c3d50705360e1cf96e09a8f360c6e88b5f08f2351a6e8c47509022d120cdc19b03b136ce9b084229b331e643c780828007000c04241a5834a151a6cbc02103a23bca1c6c19f0719000e06380029b072d8c6c184771a9535a60168135826a3bc2529ca531ad130563f78c148c3b1f3c3e2874c8837187420d4d798ac638fa6a7cd9716fd289651297ec8c9f09ec166464b8c96193a676cd4f0875126e297849a99ab158c24d4c3da21a48a4b44908a955b0a44141913095570fdc8564a63945a35e2512c40b128b10448ec4287850e4432181c46708ca548c0fd82090605211e1e4871b147d1dee1cf95328c3b186c78c8d2a88373c6462643bbacd2433c26092b081070f246cc4003928a020c30e87411e1e0eec20d85f52a5a02140018df901d25ea4bf195d12df2211c227461d800625146be841b0bea614c04280832df25f8c16982cd05b20e7c22784492912194c68e89f5108d0dfe1bf849fabb20c8220dcaad2a5a02144a2808300063c3cbf182d3059a18743a3874907761d046fc83cb083625b43bd97790b6e3b2c43a441b928a020c30e8741093e0214a9680031e1e0eec6fc83cb05a60e7c16c82cd30a65be42e7841b308a199c964844f0a6a112220dc5cf2e3e201c20d820a900f0ad478e461d800625146be82d3073e0b34c2980852df2472c30e89170892611c3bc94888c3b173cb8f90e10c3a53641f4880694470ee45ac49e58e36273a4adc20f05ce173a4a2c08300060b34042852510cf505c4f285b98b7a)) (q (ReplayFast.packedGroup 6 0x465a433c5eb14811e560638003047242cc03d88672bea089c9ad9417004608e42f482c30c922abcae78d530bfe1e547728fa29aa7192416182391aa60c7a7d1c6231d2a3e5a542d70f17622a123cac7951f4542ce03d80e7137a0264ae84bdb884a4412349c69317b542be3158bb097bf39945ef826aa15b37147d250ab87d213aa7f9c41307f23fca6c6c7c11b19402e1fe925e8c0b1814bdb44a98952402a577cec30661267e4cf8aee8f571da43f487aa8847108c1f950a98ad25022511c6811445425624e8330a123422c257922097e72fcc98f4e259c4a0a92299c5330889419e8338d0aa11b08dc034802ca0db5c64b2289daa0cf33e423a8d0c9dc357cc770505d8e8e18d2829c81f09d9410e1fe90a6a06f6054acb915ea05f43ac86f82d721f1406e15b83209e6b083c09a80a09aff35fc10c8b329553084c5544c23987e308c17c8af89e5f0ae41654d7f9a6e2e926a3c6791e5d1a3634684e08137026c15dc2bb059d2ab655691d49a6f087469b4c6d897e129c8f34be58bda3a92542d223150a46d2556c4bb20f52a168219111243a2a1491c424d9a8e1bb4126475faf0618dc376938885171d7c79a8d7e850f0a2c55682868517476487c828b23611a4e5f2869318d93ce617a8c989c2312ec2508e109c1f13e4135431f80460c7c15f45018fb214022c2c5851621348eaf68f369917478425691f298af322c19a40f79dd603dc0ae4c118db6282a605d76d1a050ef61de965c86ff1ec480d41cb846e072a050c0a106fd0d9e4fc8366871b00a41c64a1f8b12287a041c7ef01051dc63b88f38866727e41994b6d806a00c48174aa784762a9a57ec239181529ae00f829714d509263da8248874b1f8c1d24acb846e2b2a4b8c35b12e12ade11b8ab6942315ec5084aa38f3a383a507c51118ad260e11d8afc8f6f11fc50745018a022db21d1c98307450cf610d833c8a7f00843db437d86fa14fa2a5cc110a962a8a342c6850d0e16c232ec65d04ba282a126d539049a348a62ccc59206d413e0679728a09b0d6c6a7424d890209320efcf95097e3e6a0cbc19703bd41260d891bea08f05f40bf8f768cf3086c33c504584aa5a9a81ec5bf0e3e5d6a81dc9cb25b11bce25686f2a06f029c4f15035aa36097c3e689eea0630be4592481f8f82207a811cfd9095a3f3a810cc5913c53d761598f5c857b0c8415e826aa03f5ee423f87d08987217c233869d07e512ae372813d203d12a625584c3095242da80fc0ef13b6217a59dcb4b08e22cea80dc46508ce0184bcc5015a0b644ac258913480ab0154696500b89564a1c25890ba895742fc94584ab25312d5612b89d287a30f445aa500993a609aa7fbc1c9038228827f6d3111557619c2068aaa9f830054b4f41d985da0bc416281d89f6f03bc2354fa9884a43fa7d3c2b312413e96212912c944b3bac49e8ee6942b00b40778a14928b28944a243978d9e0e5c11f4945928a47527d1c7e928053e8669f8e649f3f104c7db4f9d897e10926d8ce6320a930be6b38c2f18e20be45834dab9b620fdc2078daa9b6357746d84f8d8fde4f5231bc637167134fe9f68d3e87df624407880f507dd3e0622082c89a7f34fc87085b32d0d35162b18d450a853dfe1e389a130c53df60fd85a08607522418147998f1e1e6451a4f65a02a12b48034f5f82b626fc0e14be597ca2f6a490c92105d52d565aa8b489ebb095c0164f5b85f63d6a5afcc7318d6156c5f14b5596be15445aa4c21984230e251dc15b14753d6e5f682f517c11cde3f087369eab0bec17a8cae9e33088c2b795069dcb088c77241e18ade0782772c56f03be4dec77244a38ade128a771c03700823db272dc1c307d535a612380db04720b9c12b82b31ad1072e3c787990df2072a721d4d92612399270bc0ff2069361626b849c92635ee4c31805505f624c269fd3ed21c225a4c4182ea83b3080c0fd81d89a2b091c06d4ccf92424b6262fcf190822102c2099000983f11f423d8b02982f1a2c48c4a1f9c2e1f743f18d8481df03bc50f4bdf80c211aa4d3c9a715d1072e27c866e8387072c0e1820e93b3276460b400f801e2f7a60bd1372285003e25f84b3001d2f6e5ed8c5e949b1f0452643879cb61c1c1c34bdf9c8612e425092a497472e545cc8ba303422e825eec61726652a8e60f8551182d29363e387cd1a7d276625f84a72271269e583839115f1126624c976b0db9239e01e902e903f1f1c3e687cf1a7d204693b901e8a8f28042a346938aba2f7a339c7e12c9e1f84399466d8ec61eaa04ec09d14990386331931901c10ef61fb840f1f1904be22788e70891020e38c96a480d701ac0978083052e007c34998ac810704bc151808284f30d6c65d408384f20ef40358297003e19cc336835917ba3b64041466b96820ffc1f8801b03510fd61f783f52d490ef60978e9c876b204440f42ef897e1df41de4279825e1b0a041c35907921fcc14b801f0cee19ac5ee808318b21b7c188877506a6158cbb3412f8cf601ac4ec806b0fe64bd44d3862b04f2146436297bb025e13bc336829701520bbc5bc8afb18860ed46234a6994d212b47fd83f71fd929a67a59004825f01ac4ec806b0cda269c315861f04f21fdc9f582970fe64bd436285192f76189400f89c50e8261d43f986c5052e52040668e61025e25fc198849d180d29165228afa934f) (q (ReplayFast.packedGroup 6 0x19a62f686690f3129567e094d10a4a5ca402d80590446295251dd7bf0bd61b644e2439d81d20e721eac0cf07a9075e0eb8448929f28ec754403b807656d2354d1150d524432402c31520790f5e3f883d6851f20144a7428d851a0a441478fe4973f1b34a7d4b59ada65cfca6e466d8cda2d620c9c1670426154c0c9814b28312e6e13a963f18bd100e2018fbc949b293427241d985860762598c74b0c0609f255fc1751f412ac61448df495431804542c5eb2bad06c625b81b102a1299e31a93ad00d529065338a411f8e103c9004a41866200945204a81804a5f7a520c04724020fdc52044178bc2105c4d54a6794ce480a538c299000529ae012808494cf10349004a41a94247f2514c75d07222e7a4d7c5eb0e8e26bc54d49ff811e4bc4a5694a293f7415c257910e93872afc03f466d80421f9431186290cd90c86016825b064126be3cd879114623c724b5c681019e388249cc3c91d8e01aa42dc297275a02140354819979a5f82405c0b907b91fae6368c8a8f2b0a74001478f8076362cb1d474b84da1cc6001878c8ccb567ca5686648e571cac398872f228d003e9c1800e8d67011cb5180028cd31f9c2f5878f0cd21aec5588f1c8d1f17ac3ea89fb1d49064e0c993f88b930a64a7e45358e365372234c3052e550de63f78a2d079211a4a018de90a6a53646d980dd06f20312269c0d9268a1ee440c4495800604621cec00302390e36289821b073a060a1a7d35f0a490bfe23d885a845f38dc224933d0fa908b61d8846a844b5d2c1a786db0ba1039e1e283c906b1038e4ef8f408173010c3a5402580060a6407380b9004a031cb7c85cf2aae184414b84950cae0894b24822f1a4a08bc1c68a67199232545d28cff05920e7c1dc822d0d1e038c2bf8ce31a525d245ff81910fb6335c49c86b2845f0e3411784d30b920b241c7839f077208b45cc8b6905fe2eaa2e4c5110c82172473b422f852e29ac5d3822d05920e7c1dc851112d63002112c4950006039c05c80c7045e01ec11c822d0449125600180e701720094063822f0c52188c03c807b059a112411c80a50ca64e7413d802d1c6e27d418d86e6845f57d4311873d0e8608bc125864b147e1122117c7472aae12541174529823614721d4c4c50849046e38c8aa0804b031c00180b90c52039cafa80250f2a046c59e802913b61f3428e8497063614a208dc003017257d4075811b043e00943ca802900460484108829929fa18a4aab862301ce09b46f4845d1146270c3f585c5092e35cc27787490cce1b7c3ab876b0eda15d415f832d089e0e3c32b83a90d6f152caa189351a110ea607c880b0752276401d86b7231e45348c491a3049f0ce4127480b9a223adc68547eb852a10cc501479580521d1c39e87430f2a0a54518864b14051e5601483b0804b000c03c807b004a00b411c82cd000601ec03c8025005a02e4aab80e70c22195c269c10114ce26bc75f8a6a845f09b4117449594ce14444d7422f847203e43ca8a6708f629aa012c0eb0236087cb198003017201e403d8025086a509450a844907621d1c112c2c31f2d02e6001807900f60a5c16f8b31045e008c05c8225142a10d44eb8448844b08bc07280b90236087c001807b052e2cc401182250112039c14c826d01f259445e6852502ba0e34896904b22e6497485c85e7084a1cec02b81472c490e0e212852c845f039c5e680c7052e2a2c1c187eb056237e41c182971662000c03d8079005a1fac063887102422a2c0738299316e5ffc161868109a617fc3008de91496148c3fc880b08760e34896904b22e6497493c85e7045d0e3614b966e8707031cafa82971516039c1c18495057e0b34c5b97ff0d024d842ff838d0fa9134e14b98b70a4a373224ac2971516000c14c94fd01d210ec67b84488707000c03d8871018e0a5c5988079005a2a2c14c8383092a27fc16682bf01d21de46f584d293ff2cc454585e9316e27fc6044383818e0a5c54580e7000609b407c852308ba0e0c15f82cd2ffe37a43ca8911852e5504b3747959e2644b21c1c0c7052e0b7c54580e700060a6413694fd01d21de41b3935b27a633dcbdf8755122242a41c18b4f2f9e11ec55a8fa48b3f10948784499884a44421c6d5410ff1068687891b71f3a46f2073c003053201ec0368795018e505cae895f501ca167c6d687ef0e82039c76a820c81cf0a5c3f795f51b5a1464a0b964907a6574431186290e8235e424c93d5280615243a384ef2df2173c0689633044e28fc77f80e7028255ec0ae838d145213440d08ba289a333e46838baf198506860d08bf11982331463a821309a1068652081a119be2ebc66d4a4199fa2ebc68941a18af606540d0884104262fea514c29717363432073ca291502039a514c029027e1b7c501459f818e574407294172ca2000c03c807b04da0a5c598802d14820a5c16f8a8b2ba20394b7c941728da08342f498b70bfe167c276813d10ce0cc22cfd5d101ca505c106946d2df258cc113859f14e2111c2b18a290a4200cc212837c8b3f08342cf93f7088d167e113843d0a42167a520c0c72ba20394001807b00f20a5c598802d02420a643ca94172ca25be4b19822704da2814098834d059a0b24c5b85ff09da2904538c43d0b421efc4db4a41aba203941e9829701f20ca42908bb1150a29c4be7837d1e261b0423886b70b4e) (ReplayFast.packedGroup 6 0x93c7168e2f067234c4a28424f8652306c048826f01b6091c1e583c513561094426811f0c3a23e4127829a8c3b0ca460d80db048e01ac06d89ab109a047c212824f876e093a137c025268d039e137832901b6091c14e8edd0c3a039a137ce491c3a09bcb448f5884df036c7558e4904de091c1e483c5064a3b0414e8edd067230c26f1c0910011093e1918047049d36f67e0815c9b673804b448e889b57180c7884da9846e271434b903d1361369e26b95e4937b009407280031c9626f26ccd0a1213a129c2124d8b81de119a6bfc81f1dcd35e607f8aec859f0a9c1674d538992295a140c5cd0ba108d61408d5305ee2c4c11a8b089aa72c8c11a8b5a85033d5417a82fb0501287e64d8c5105ea2ce22c8ca1f0b21350626289c109824ab269bc4bb009934a6c018a5d2f21348e0d68e908d7b1af420790428d7b1af47bb4d15881e426a615c6af213511d623a910a850330ac63e910b1216252428987e12d961c2c140952a85c71a2c17147638ba21d8c51f87ac9a27136428d487181223852401c6fb10e11f2e40187ca8e3b177c99845cd8b9a1c7251bc091146d273604889cc89a3155c2684d098fe64bd2390c721215530361748ee8833f067c6064aa99a6e35fa09cc2171551028609c80a083370a5c0cd4cff84d216fc11b85b32076098a32acde30ca92a5e0128a968cd716fc33543a5843a0e9215ec01b05791536240854c8ba700942e94cfd878a3dfa512cef314491e7e3cf8d9e87eb4df41fa495b8796256a508c7dd1421065e0108196872f17941cb4cfb84da3d6a677d7b11ec912ae11d84aa8e3b16fc38e44858c021212403c239100d33662f68d988c1715b43054cc9834e1dccad94cc5a44e0a92645c43105292f960638a17852e285c1694b278c12540a50bc19b059121c61dc866c8f971c6c4ee47bb848e036c5178a5913c9172e2778dac89bb156c22bd4911452222c4848657054e20dc22b82cc89a3086c28385ca856f084c10a8ad88337322c001867f058a192411c96f920420094161819b0f2a000c05f82b6898f5e647328de8856f017411c8335065a0adc0988f5d1a45118626e83ee861f009408c430980065eaa15bc239056e39c210fd8850549066e32482390bda0b0c6458025000601ec34082c5198a091c43880db0f8e1efc3e486d715fa18345f283092e66118410f819b0eea563c28e82b70f950c2664582c3004a000c03d86810bda3314438824701b61b5c57e825d04b22f9430687bf058a0c24a01851d0bda1b5c11c870119923bac593811a8613322c1618025000601ec34085ed0c923314438824701b61b5c57e825d047209645f284ef0f9218346f4875714960b14136806d0dd203e42a4843d0e0233240a083271dd62c9c0ae82bf02362a6409083650a3a574406884d12396336418783091a3e30040c98d16861f2fdc67d819319f90c266d784711756394c50b823f04262134428811f10f20c3c18482fd0da61eec2638d1299b32e9c5d08b95175e2e72268c4d11a193326777832b0046406a5f2c7c90f7e4dac5f24cc5991600943ca4cc1843e3b12438c5ed0d0221c457e86070c1a322c12380db004a3af44af827490e30b0c525824701b61a044388d1d05d228c437b87f890e31b5436d85bf1916000c03c807b04d621c41a84c8b858a0462636c9db05293026be7847b169d2fc60128944978710348514bab8bce176489848d5884a443239dc69d08ca1804330c60d0f2918ee1e688f88aef0cc466c8dfc85af0b5c85f448384da000a16bc40f081a3e0c86a9065210a0b5c85f85f509050b5e85f82d72ca2120e1fb90b085af421414c906f13562134972848321ae15dc81482c520e60b5c43e8441216915de24190d705321144842906f13562154456826d217e169c85a840b07ee2e5c86690b102aa10f4529448385321144842906f13562144993885511aa22b413685e7008642fc32b86af08164d8c1fb84170cc6198486690b1216a18ec0aa8a53087e40a41698103071e1cec2bb848296eb1464c52471d8e3a33ba57bce03095e3a7a520ce0d2d123c9a4dfc3f721e9268621290f892cb5a9c4c1931e927317b4034860d07e613741f88e69046e1d1451f85d10dae1b6c6a086a114a1234e10483511b251f2e4df9052869b3aec80c417182e20d323c3c787257648f23c3d2bb095a48b23a7cc2115ed14b63f6874e860f0d641da427f980225945764091815214b43e58c1b015202441838855115a213408f81d104fe01245cb824f81b624f40ae8ee10242093c52087871e75093e02180db095a093c75c47cf895a10923e5c0a904fe024419642a1800601aa13fc8d305420ca413f42a18f963b7420a8da684ff0c9c15087cb018e24e413f83c70f9e0f140738785019e618a49cc27f01b60f241e28ec91d6a2bec19c8b7500e602146d447cb818e1f2c02682a107920c9c06d83cb078a234c4d0893911f23a3c7468da5067205fc5ba493981b6091c03548d38542000a3e5c2a10f961f141e58a6b0e8e24e431a42a181b6091c15081d305360446024815d02223f021c1c74710cd04460128110854309b405480db048e0e0c46982a100d636ac2f586010c5a1d1c0268413096636f2469c8d3004a3f04827430b8616483c904877d24192e8ead482be822727945e14111822604447818d150f291e66a68805d0f29)))) (q (q (ReplayFast.packedGroup 6 0x20dc07c81ab018e08cc32b85cb19ba123cbbd888b26de14aa2e5c39f1c8908ce514823319b911d646485cb0a22342a1ced5410e4e232414b8c8f1a1a03a43ef86150a2a0e745ea8cc331965a844a68247121e53f467c8475144e342a5eac0e904aa5b4c3bc82eb004a37ba1cec2971e8a18d41ce852524690e76113839c97873d1482280da973b343caa28caa8f4b1e94010866896773df420349fd8ada1a04c3b4385870a2cea3b1c9fd00fd00260048762929f00244a74b6980123aa252ac00914a919a6004866896ab00247fb4af78012363a117c009045d26be00489ae949b0024526468f80121a3a071c00901c5108e0048422959b00247124acb80123cd207bc00901ed2a8e0048f5e94cb002472d41c38012070a3cfc0090f3d298e0048ef88dbb002436e466b801219aa52cc0091e8119560048654948300245ea4a3f8012367a51ec0091e2928e60048f0e826b002409a464b8012192a51ac00914c51e5e0048796946700245514a3180123822517c00919a128ae0048a589443002456543ff80120ffa033c00900cd28360048a0c8ecb00243b2495f8012257a503c009147d277e0048a3c8ccf002433349c9801228e24d5c0091bf5251e0048a34926b00245194881801228c23eac009145d1c360048a2a8dbf002436f4583801227222a5c0090b0512160048a2087c300244ef431f80121f52107c009041d0a8618f86c30c56000c2428297003e1b0c31287ed0d8a27149f5862b0542309403a8b890c5630947e68357100a31d2150c48507c20a5c00f86c30c4a1fb436289c525ea4fac3158611152a152c6218c4b16f201cc2888ffd1bda1d1c1ef8c450c5629a415086e51b55152e17a80751f71121614b801f0d8618943f686c5138a4fac3158afb00062b6403b8fcd06ae201458d43e18d86184431593eb0fda4bd436283e10c560a821f0c003052e26c4b389751090a0f845bc8c430e1a311a1f0d79100ea0bd45398feb07c23232242cafb161a2cac5978ad9128e0f8403b8dec863f0a5c00f86c30c4a1fb436289c525ea4fac315846f063e20144d8446f95f611cc621431d863a11ba18fc00304f90c7623e97c284730a94004831d0472152c00485eb01323a546ce8a9b0dae1b54433829700d636041608c570092033c0ae831f10960b9c1158f02863b0024160809904722204242831d0e8e3c3c125860112a10c7604c8d9d15360c741d095b691034ddc39c831c890b033c24247d380121f4a242c2b505620b0404c831d0012121413e87d385d22832242c7470472618c125860109090c762f58e9518ae2a6c317804907d60c74c60806a8f8b34f454d454b9e1e1bdc50144fd8a96550c49a8d5b0ab635521e3c4c1078d0fc600487ab09da083c27e83f08f5708249fe409d8012027415f476d843251d23b4cc1f160211fc6344759a08e580239bc76915991cae34d84f08427084cb6246b18026008c1d745f3802617ca30ec909106e241c44a861d048918ee3fa8d308c27534416445f380463e9a1d7cb55140d0e36b168f852b2109be2898f0912162524345890f120e156c2bc87df06b6223438581650d625aecac492d704de0e342f986130eb20eba30ed5ad29090e9e1cf83a688db10c423645a7897212ec16b450d967e13d47d2448594ca0fe42098fda879710041b388f8878b0f2c68a8f73078a01745f2829920ee17d484b83f9213e58a44e143c5878a0f2e851840d21350f161e2909707ee426a1e2cd151ee641a483b908704ee41644d5884d10b20f2cb4a860120ee416468a8f73078a429416582d3136a358418f8653213230ac20b431f8042174415f876d063d0f2e83482d529fa38ecb289096879301ac47c43c7897e0b5a1e2d09b078a0f1c221902520ee10f484c840d21460fdc84b96510bea09b422885a720b10f1e33d909b081e2f0c20583f71ee6427c84b8a5d02aa09b46cc9058878b103c7b943a780421c6c06e8ead1036097437e86f71a650e16239850c85471a542428e1e851f0e9c3d5426f8786305a127c2b1070a080c14741fd8e5635b488840e784ae248206dd5af1a1d02466058b9c809b0adcb028b6880130134004840d1d350136048804c81631c2c39b404d8012184406d82470f2a002430880db048e0f2c1e282a300d64d1c47c4009809a093c00480b11d0602446f883cb078e52247868c1b1c9257340f38f208163024413780db048e0f1c0fe83cb05a6573c33d8d050c7502460548de28013093c0268eab1ce60f2c1e394891d2e00240488dd9007a023c07381ab0162205442a8c1b0f89039e74880090122039c06d824705360b4c3408cfc81cf0024048826f078e0f2c98995ce80130f24073800887930f2c1e394891d2e00247158c1b0bce1e3a127c24f054e01346028008849f0a9c02680910591039e6918e02809b039c12787d307960f1400480a904de2bdc161867b197a0134bc1800907b622046d9968d02062902026caf70cf61a041928009015209bc00f83c907960f1447c8cbd28a21874338842510ce1d1c501804d0db2384257bc00901520f1c1e582cd29125c8400447d3849e039c7018e2b2d12398c65f8eaf15ee34dc72c8ea68f8b048c715424f8122039c127826f0f8a103c1fb8da51d423a4a3e2c0e7049e3a6a30ec0db1c5a0ce4717424f812209bc19180db0fa61f141e483cb078a) (q (ReplayFast.packedGroup 6 0x21121fdc0290f790f9e014891a868700a448c42dd80522452154c79d0f260c7a13bd083098247c2110c0431cb907a6553858e83732d54a86413b80b6543209bc2e7144104ae5158268818714748ea40b5938235041e390ca813f17ac44085d08053088449680b5013e06e40f485eb0c021d1c316867b0d4a00a44bc898f161e0b7205ac97d013e06e430081e90fee09b42f587470c5a265c2c984250fce129c2ee409f932210544c4899504ee00a40228991025607a449b897d00be02d404f85db109a235c061897309ae369c72f8137027626ac03f40b58052000ca868d97022202d443842919b423e8213bc92d0443104c4ca822108222642110c029008a0094a5081b9926e04ae09583f9125906ce4eb85eb316e09dc2e8412b83d204ac2f581b282570a44095802503670fec4c8412b836622d445f81e9025625cc014801f07f626443a382211caa19a404f877712f2102421382dd131d06ce0f483e707f606e2095c3f9125a06cc257812b0996236445982a8825707a4095809e844300a40f48747004a29520d9c221114a22c446b83fd07ce0fec74581b2844315ec2be82210916122400285a907b906ce0d982a987f60f9c01481e9052226443a39629004a29546ff429187fa2652110c8d911660f9c1fe83fb036626541fd88d911660f9c0f481b9931a58a44c841b39b72399c5388f42818712bc745402983d200a404f80c302570c9c4c540c392f606cc4bc80c303d206e4090812b12e609441a141b992f606cc4bc80c303d200a404f85df12fa4c54426834311ae06e41548972837315ec2be98d4836706cc0dc8972836700a406181b3004207a43d185ed013e1b64ac784231caa14c42af8990837300a40f4809f064e262c2bd857d02561b4c24888e110ae361c4be41b383d20ca404f40c38052027c0f4852f0186263c4bd857b0af206cc1488560818700a404f81e90652263c2538973096624b4014809f03d21b64acd8937270e136426d81332b1e50c44bc85ed0af2111c32383fd132a0feca97899100060884a6389e313121d1c5a7402992f600f42bd8579037225e4014898f098210bc9b140298052264406184111259030e0dc802913220fec49b81e90a2e25cc36c84d72b7a1122014c1e90a2e25cc4bd81b912f2177c36c803d0bd600a425d892d0e8e39543bb87910f361e9c3868021018617440d6866513fe26143298976805307a42f5851712e625ec0dc89790bbe1b642bf857b097a25dc12895bd005204dc9a5843313b6207c2e889af0c0213aa0dcc1e90a2e25cc36c897b0afa15e40dc8991096e10f4adf89770e4e1d1c6e5892d1312230425d88f2896f06e44c881e90bda145c4b9897b131e06bc25b87a51ca906e628b897312f615ec2bc85d90846263c26081af037258da211c1e90bda1e8c72a841107f610544968937132a1d1402f84d71346108a28bc97b095e3a2c46d88dd117e2404455936712f215ec2bc8dcb12ee10f4758898e896f07a42bd857d0af21c9c3a3892d131212dc0be85610a2e23c447f45dd9caa25ca2afc9d707c1076e2b3819d0446076a0f7ca4d03de3672297c3290185132e369812b099510262bd8579098201042ef984284ef19141f041f384e210920f4c1e912ae25ec0f98277095a25cc262981b013d09de0f9895704ee25e42ee81e912f625f402183dd114a4b9c21382dd887e25da0f9c95704ee25e44c781f30abe0a4648188ab171507ce25f895683d309dc4ab897903d2263c3be829083d3255c13b897903e625cc0548409125a25f40f4809f026623ec4bb849b09ae24dc9e8884d07f60ff44588991132a0f9c187950d00ba26320f4c1f312e6102449685dd015215ec2be9311098a0b7445288ab0a5e0da4458811f125635344c584d72c2e564449b81e9176510264be84b9007a1774a3483dc868725dc2bf88c512f907ce01e8dd283d30d6c28a81e903e61ecc1f3968f06861024a8748fb8afe23166ef8e3111890f9e2bf857d07cd23ce0be88f30a2d10be45581af1c350b764bd89770bc6131425e42918af615e416e84bf308109de4cb842f13120a444c885e911f619ec13682770a9e2632148c42f1312265c14888fb884a25f225ecdcb262e58da217c42f12ae12fc4c7897b12fa23ec42692e71b9610f44bb44418a3212f2217c957058a1104221898512ee263c21784bf25ce22945c5cb9712f92c9e62582f519292c3e21392db0e3928a6142824092ff1f949f682b529fa2adc55d48eba04e10447f942339aae23dc16a8232910f25fc315978289ab323c5da84d48c7707c43b645cb94064daa2c9cac51a6113564438cab171614541198b0f00e608642e58c9d08e6329c29287e10b2654ac4858c7911d613545938ca48b9732ac2e588870c7632a46478cab194e08cc58787e12ab2242c4a4821d171614940398dcf07be28a42e08ca52a0631e2514c233161e01cc23e87e11376059c3748a0f0282289e1d583348c771a5431d8c8e910f0f4c647461d8c22009a2e5c515171511d609a8330873b195c30e4233873a2e74aab8c8f1a3a0e745ce95571a16323c23a80e926f22fe411986a127da513c1538cdd0b9634444438f088b974fb40cd88030006031c9914233af520e745ce9557191e03a49bc8bf91a1634442ad88c9073a2e74aab8c8f1a220a5c68684751a16086c83396c91212) (ReplayFast.packedGroup 6 0x19ec0818081012a0a6c22782970223543402c813b14c9040e06780810222117c04040c1a0be13148a0408182e6040c040862b0b261f9c33d8a950af22f345628621000a09b411280cf019a030421f843109fa109489d422582e6040c040862b0b261f9c33d8a950af22b14310800506ee0334060843f086213f411240c1852e007c42f84450546030456380ee86ef033c0b942258cf6020454a862b0af22f345628005219602d425785a9253d05ce08180810c56164c3f38579179a001433d8297044a57ec98982990892113ca7e8431086605ca112c103010218ac2c987e70af2001433d829708922f341368435086210cc1e8822506ee0a6422794fd02e508965e683d1081e4a44896904b044a4a321bbcf671f26404c80782258bc239342ba4173af6615d2081c62102e60fb400289510cf618840b983ed06ee020422784490c56164c3fa85790c4e001414b826d1f820a6424d8bcd07da5e9c54a82970d4a0df41c586c11b92081c08188e90c7208940198b2c871742e455e928486ef020431585930fea1f9c2bc8bcd0c4e001433d82970d4a3fbc9898299008a2a5cbd3837d1b92010c62b92910d8e0b048cc4173810218ac2c987f50fce19ec54a85790c4e18840028297003e05cc1bb838b0ba2033c05e80cd04565c3cc5083ff086e14ca1c5c4931682033c05e857519da11121bbca950c9e05ca1a6c5b905990206315867b000a18840408a95179a2ec468487f30d9207e4275963f30250206002907f0cf647b487e85e7000a1a941369639084a2144c0e84af264e381c0404277817a0e2a060c4e5018213a20efc04714c235fc02f8a04818308040fc820908720ffa015d7350826163a002c0c10cf609dcb2582770c5615840ef8ac5000a00ac2bc834d20c2344c2d4434d8c5615840ef80c104ee3b8c56280050c420a5c00f86a51c3218e404f87e706ed09de31581df158a0014310826d0bce048c428932704ee0d342b080c100d619ec26c98cf218e25846f244d9997e0d362b080c100d600ac33d84d921a2406491d8ab1254625841a644d984da048c42893270bce18ac0ef8ac5000a188413bc377052e007c35284d883bf03042b080050056189c315867b0c4209b414b801f0d4a08840ef85e70246214499382771f7e47c484091b71562478472a8a3b09b31ddc3f3809f0c72197a13bc561000a00ac33d826d0d4a1094c67827701021ddc07041dfa1fe3e1c881905521e2177c260817907ba393c74288af21ee439c413939d02a61b6c70540058cf6030429e964b0d4a19ec29e857b03be176c3158e130056001401b84d911524c9c4dc965289b30f7429789d90d7e4492002c5db0c561a9433d80c10a7a15ec2ec8ac51c2600ac31386210009077e2ed862b0d4a19ec060853d0af617645628e130056189c310857f07fa00167cd81df1372247c49388d7115a0f7498880051eda13642918f91099239b22bfc67b018214f42bf45db8d4a19ec060853d0af6176431585788bb33e1c8819105006e165e4dc93290a5d15ee29e80c100563e54207912e8a7b09b42128561005618ac29e983e89b30a5c00f813309b214922b0c0c108bf117c03544d98fe613621bbc62b0ac1055e064804a8057189c33d8621052e007c0ab87f31a12165c6988a9530ea27142b194810ada00ac2bd83ed09ae0ffc33586e730aa0ddc165457b8c5603042bd81568b53189c3158297003e1a3c3f38e548a7b15e429244d98f3e28fc4ef8a7509b214f21f8ce172209068609e8330818318ac29282970b52534402d86270cf64c4c14c8045152e2a54061862b0c4209b400f83d30fe634242c980c10bb2068419a8331076e11141cf86e50a42073c2b183f083430f4c21f983f01b606822ecc29714a916a633d862b059a149433d8d091c690dd61ba89c88b1f0fe47ba457f87fa3e622bec7eb1f5115eebc885798fe6164a22fc2990cf6117c68490e112b25e4222fc09502af18ac29240958c560a647238ac50cf60a5c00f8a9512a25364870806902ae02540248ee7026600b20abc62b0532391c5628d350c560a6433d82971c8e2544224859321c210d43f3843108be113c00f8aa30ae9030e3a385eb10b61d1c21487f3018600ac52c40c38cf62a543108297003e1d1c2f586f90ec9020631585eb1caa2a6c36586d5052e007c015868f0fe60204ae9867b04da47948d3907d0bc2049401f8241109a047c186826d081e3eec21291b305320ce478d40818c5619ec13691d320f6476c01f9713109a235c0ab80811abe132406144039cfe43e2015c57908061a543158ac515361b542f58e552ba6188413681732d8242bc8e491df22b646a401591b488071a543158ac515361b542f58e55053243842bc84e5215e472420191d48af31a543a38ac50bd63954ae9826d0af60ca42bc82991ab239842be89bf21f115f621281231e36213442c857d07ee00e419c91a48afb471c25790788af71a5c34a8747158a36742f5867b052e315c2bc8a5507c915e673e806a8ac329642afc7f30a4914c63a389a915160b7c4d7452f8bc651e228bcf39189d136e9948f0a89970d2414d44bd88663aca25bc4251f0d129e14b801f1389040616a81011395124614e82a500ba383a014c0291081122e0148cd6891300a4ba3442f80525622213c029108507d601481f4884700a440644098052))) (q (ReplayFast.packedGroup 6 0x193c7e88025003e1d548b291112f4e001c20b860108ba59448c6921d0c6610cc21a94fd29124e7451e81df044905be34798b6826b04d42f5801d0c0625b40118015046e1764319873d0cd25c3c0afc79b1e6504d600e896d0bb604d488c86f510ca5364acc84c91b76443a09ac01d318209b4212815f026905b62f58603046e18cc33481b30e86163c1f098a5134611320afc01d0bd6180c13580a7046e057c4e585d90c6619a44cf874307c2629450086dc82bf180c36c85d9133d04d62ed81a13041029e0fc80a7022a082423a816d026a057c05381150da505b61a380a7022a0cc20afc0650c060014a1c82692eca17e209ac0650c0604d4002943904d217e40ba94bd0a3904d639380a7022a019410481f90402180c11b8331066a0d1c09a8a8f076e0e7c1dc98c112da28c443a86c9099237f431486cb0dc611040b6815f18ca150c27e415f8bb605b42a1815f09fa00fc889416d8aea151c2188b3f1b81057e2a184fd2226564c91e40a780ca07e410080a702ea05bcc6086c11461029e0fc8065014e63041008a310bd608244e885c50c0608dc1258632814f05b405395e503f21f0c032933914e205b42f581150c0608dc0af8747133e0ec4125869b0c860ddc4438f2c814f17ac30180a70e8618ca053c34b063e180c11b809f0ca2192c0b68065054600b405e80a68547045415182991e610a8e11b860306960c7c04f865100ca08241514183800a05de2fc943882bf180c31941158c06019408e9439022a17e4b35820903f24fbc4e682690cf652f422493eb0a3e113a08ac065023a180c1348175022a18c4156875529b23bc208ac1f9023a0ab4104815f00920454032860304d205d4a1c966b02ee5e2c35f944d009217a42db93870bd618d4310866705b2147447b92c90ac61e1a0bbc11d0a9d057e032812d023a180ca1c8237005a18c42f48d7a823b0a64301862d2cd6202414c862d0c0659ac43281f904120a6408e87930daa09b40fc8065025a001414c86030c5a1764b3587050bca08fc428887909de05040af8765178a0bfc29c933b0f3e05dc1a382552bce0e9c19683b9076e18dc0268d79030615744158b25106e14aa3cfc1f9040205d428c8acd0f3b3c8cb494539acd6001413681f9040262dc290853902ea2b3416a96930d5e0c0217fc62d0daa0194096800509de05040af824715ba2d2c17f8b4907a65e0c12a8177163a1464b508b4c8f270a6436a86030c5a59ac08296928ecb08dc0968065009202f4016462d85321d943c992391fa218b47a647938eca0a6477882990c5a104c7ec4765853209b43b287928f37565c77847938dd2180c8888f3309c63d1c2124765853209b437486030eca138c7a38413084a3e223b2c2991de11c3655f94d88deb3e2420991108dab0a643018fb31e5659acbc546d385be21d2364c9c7306918b62f5800500ca180c316959709c64c2433446c18c0617642f580050c5a0194104823704aa27440bb86690dea1b640f746bf8c061a5cc0789808393040496c41c18382072410746bb8a3235da351c0431dc51a562de85b50c6515ee2bd946a8d231274b538dfc8d1f49c431a466b9f0e3f144a08fb08cd339943e98fa08b431efc2d046338c660014316427984f2339a181d52306051996c06847f2f9d197e929877d249d191e6eb86668c8b0114169462b9cc644122fcc62b019a1a5c315961f0c8e0014001932f0fea1f042fc86451b8d193e20792228c57191c0028003265e1fd42fc82972bfe29143aa862a8c8f4cbc3f985f9179919161ac951b139d18ae0028a668c4f0b0482041f5832207d444d837287830f041df8cba8c434ce499d87a88bb7422c2ed840f1ee1176e83a85db07ee09b42fa90888bbb18042ec436bae460daa2edc40b081a0fdc8479093211218040aa85d920ae301c21245d9950a00143fb45a98006317a28dca530a3602d22c9c47b2d9111b6300870d08da4d822c7c73d0c96027a2bfc03d006e010c7b0457b881e3d2a28dd59909ae007451f87490a3515e61db97e3136a03244ee4561ad4e09744b2453d8cf60202299c3b7059109e613c8b9889cb04dca2a415ba52e1dfc94c4137800a04dc1db84e502b6000c0358603052e007c52f89eb1a7514be30185e9130513ae3fd8c5087ab0c546d441378a7a056c002800300d6180c27583d50a66097c29782b302ae04da297c7ed145a1c6c3128603000a4b6429788d28a671c6c00285331b550f56002800300d61a5c34a86910d76609c00d83d48a7b1894002800300d60a5c00f81f909d61b4476c85338c4a1fb43018a2d0a5f260cc3a44eb8c4a1fb40ad8005000601ac3018297003e09944d882af056a0edc52085d082b70014001806b02b6180c9db8d3a82b70014001806b0c061fb40ac815b12c613ac13289b1055e28f446183b713920cb2275c005000601ac38d815b02b2180c00280cf1e7a0edc1338dab00363782272ccad06b11366c168c4a89a71e443cd831e82e3096c0b840df81be3262249c167043201cc249449ba992109a0f1c85f01e6078a249c47309a5117e5938b328873066ca0a4437886e12bc25d9006886f3dec2508f7887ff016402d8a6487a30a0cabc438b930201ba1bbc297138e60d4bd686a285474b64a1c4225873e0c641974173800a29aa081c25f13c902562098411203902063618005800a) (q (ReplayFast.packedGroup 6 0x56d4045848b084e244c47788970b26515ca428b33165e2ce437d84408213142c0148f61011602b207fc141002a011c0088017002607740948183176a0ea40e2804d009203fc6868ba71802332c285807306ae31341528629036d03fe0238183176a1c9c01782fb01fe2e541af8073112211fc1ec40ff85f6050400a80470022005c00981dd0252060c5da83a9038a0134024802f039a0c1c31480ff11922fe40398165032204240c080291056034406c80fb106e274467c81b50dee25fc2474109802e23243118bb509de13fc2888d071a161104267824b065206cc6ba40ff976a0ea40e281cd05f60c1c314829b01fe13bc281850b09e62e945d084cf0882040412986c10cd205b40f740ff976a013431182fb0e4e042403980ff06c62244429823d206640b42ec959915820fc2084c47f0c52184417d872702120d8c44883d990a608f47c7410988fe0bec5da8165030220a4417882d118e4b4445d890b083e62a41ef83db036e2ffca918bf701b22ebc782810917f61e3c28c965e836f05940c0882b106e064401480d101f627440db86f7097e3daa183c04d318223941198bd729fa01cc28581911886036401441cd85f6013415288e504662f5c23f80730a1605940c8878b0052136407d808307de36420e2cbb5009a071414d8cdd164a2fd465d8ce5173211fc0b280730a1606043c5882f19c622ec1528b990a1601cc23f8611083e0f7ca918cdb01b22ebc66f8b750d8211020e2c1cd1875060e0948011002e004c0ee8047009205040c182a5312a1a542f48df904520b3416c89ad009a0a9c0e28f4901b6304c2ae8ecf04f1071602480470022004c0948183054a62542f486951bf217ac16f829b04da04540e28781000e4df422792ed1b360f642129676838b00440098183054a625440c85e90d2a37e414d82cd05ce0b4c1c58229038a113c11482d3039e083c1168536838b118422781cf0b2a071410741838c6a11640c1830706b23a72183c3d3075614945e68bad000e09a63a7904d0a75060e134891704c616fc0c188e329720eac74a8f36830718d418341298022005c02380491b0201ac24b867b05a60c8c19481833182245c0948306830701ac98f81830e3614b43d0851d1c5236aa0c1c06b29b214840c188ea892f0014152447584120f2a140c5ef0501116677b962e875323e4152829b0c0609aa1d0c66908810e7602188e686f3586c1f58a9e81e703cc2bf42b9afa6007c6c5422daa460b346fc82b9060503ce05c8379073a08b4079950c845b007c750822c873b0de405c80250ea20ca450b4379874203ac01280b9005e0e7402f88a30f0a0de4b6e874d1592217c3f7851d08b2135c26f83a906461b9c98f879504d63e8421c8d7d27390ea67cb81c319810de607587450dee1bf4194802113b631b4325824b110a11641138379129d0e760758025073a1bdc37e83290042101a1d0c0b9005e007c03f808526263f046de805f1f6e2d54a9186990d3a59142e883a12b9d0e76b6e8de885e7245c78f9670850f60bc15882f284a701443f286fb07721f1c2ff853e84a313d4291800684030e7478441b1ace260c4235415388ca362c09885a482a3244459f40c38186417201fc5eb0c650006129907b0002475401f817d2361048614c8200807f43e401f91dd075217ac143825320f601040008aad23aa46c423a882302a612940a88121024a474c8d28325237e06c40d691d72072094402284ab2ca229ea23ac853024609b41008a78807f0004723848304a641ec87c803f000247548d8817d0bca1cbc2ea43a980022512129c00104a62512143c0011c8d094e0008e47004a391c7508a7a8003125c1d4800108ea0a1cc018063ab3616fcb35959900c62992000c287075241ec12991b10002127426b979088eb094c143847523ba14e615280050a3f1d1c24cc5eb312911d68eb84bf08e9094e1d4825307da125e143979087db180426b959907da00749c185b70dc234f453686668753474c1d491dd095a11d6143828b13410ea614398070bba5e42143c28720f60ea41294287850e00941294287808e01fc001805f21f2011c00e815d12d60ffc8eb826d084a472c25f800507064772129d0f90bce010c14382533006000c3ca8e4b00ba472ca86860d12c24384b3580f901d6474c228847520725744b4691830336476c2129301095a473c29291dd0ca6092a23aca3710e1094e1438252882f1804b35425384a641ea1d4c3a90006474c257826d13410ea6012801f02820ea42f585d90e8e030c2fe85ff1caa14c44b588e30552475cc43904917f10ea624190f907524772129d80704a643e48ec841123aa109425791d31cae472a129c661239500060009157234a04940a0826d1f7205e415290f9000a180c2f39303155a131454291dc8003091c14d91a5048e09b414e90f9067204940a08123109a215442c811f104a00e45df830d238a474c2d6815504a64754556817d00010ddeb0087591e510d2e14182891f690bfe2f48632855b0ab4692847d16690ab623f847b16650a8eb7f963f1d3908de6b5851511c908060b9854e800f488c4f491b50c9e3f4400392370cf6488c001826d2222009400f83f72426180422e965100be62dc50584990dee48e459e8f472d12125c2ed80471429001e3278fd10eaa001c2dd82990bf2153a003d2230d5e) (ReplayFast.packedGroup 6 0x2da0f7c0351451079ea3d8b5881ef0fac07b41c584760c820dcc023057906de10e854c832713dc0c941b594e6161209dc9f9053d046e3f783f480b301640dc80471b790166a86805d0f2a01643a3803f0f4a3a5202cc0472a1a01740018795000a17a42e983ff262604ec08d82c50c92007c196805914061b8c3728319057e53f41bc8b5080b317a4001800500b2192467b82bf15960e044a3859b0a49046e023811b1b7905663238e790ccd046ea86896b0006017408d8795000a0e0a08dc05d00be006c00f804702b2149428e811b070e1a44196415982b2006c00f82230b0606fc29941838d52445a08bc183036a2f8c0e28c730b122d7c08b8c41189e06dc63781e72a822c120f3c75d03220e44a0993dd090202a432b888b07560b3a0dbcc4f036a2f8c08b8c41038a31cc50486a50fea19ec0db82e4822f313c1cd8a09036a16240e28b5f03ce30b45258b05022e2eec63741e7a972313a0e6cb7113321c8c38f83a2838b238c62741b7852e2c1423b92f518b506d66568c4e830731ac1e98c4e83032dfc30a8b8082db1bdc37e89d082d30cd400b8f968133008c04c8a5a82bf45dc8cf946724f504a600384bb0bb5047623e8d24822f05a49ab410984322e9a017c2ff05a1006659f8000802f005c024803b06460b4a00bc047005e012401d82cd0026005c3268def1bf1005e023802f054a0a6c301849704da012401d82cd0252006412a82e7002e00fc0248015008e00440848e470a4a045c332800082133ecc08e978a802f011c017829b009200ec1668019056a0a9424b826d002e18a45018ab7002e27d400a8a0d0c06011c0248013002207740af86670dc228040b68441021105b62ba84fd0af9057eab190370b9a5a042ba8ef51f510066023802f054a0a6c301804900760b4c166801500260044135837b263e006433390368033011c01782a5009200ec00980188253012401d8228805f012401d82d30646011c017878d04fa0044c60931f02130044acb8015008e5e42017c04900760b3415382d3002a011c0178017002600440a081dd04520b641cf8323065204247d9978b305204768de859f082612b4acb800709ae46ca084c119009a2f5c08e81091e8a2bfc5bd872700e619aa08ecb83160e13ac0398f871f620e5c7e24109822a30ea056cda1018900ee0088017002600ec2f48015008e01240568497053662543018671141627d412581090f9213c408e82c906461b9cacc9790823b0b0c5598a46821300ec02385e9092e625400b829b0c0619c41258a0b002a0424161832d0dc6199c72341098076011c14d84970bd262540248011002a0b2419181090e925e4430185e92b2e25947d04109a06e605469f8a50815b0054023867b1a5100ee00a80473005005602380490232005200cc6951bf1005602380490252005405680190075022e0268233023a015201dc049008e0044009801702520054056803b066e0774017814101160c8c19483ab07724c7c084826d0be25e0caf3863702be1484393835f1122214c11e83bc82bf142c19b965f243639ac376885311220d7a084c04d263e23e41198055016e0424c0782cd054e047414183bc823b30ec5eb81158aba3b3a084c8eb0a3a148407fc7ef149102de2d985bd04c23c5a045c0ad05a6573c2f880b70b661c8c130869f0116183a05bd80f016e03fc1e98bb516a503fe498887e816f5f9c33740ad84e60e7c3888ead01ba0b4c47c81cb01fd00ee00a8129002e004c0238049007602dc16982c9015a1924158827312aa3ab447c8cd901ff0a941d38866816f00ec00a8129008e0c8c05b83b50c6a1b4408a80c4816f0c8c98f8011008e0a6c152811d0da214840af40adab9e17c4169867f076a022ec4a854f15122ed423a403b802a00ec028d6f5073e3c9201dc049008e005400cc60900760fbc69f94fd02ea4c7cb8f86270032201a01dc0150252011c02480132b9e0c8c1d5931f2fde23e200cc67f05a500560948011008e01240c18bb507521c4400a80b70022011c0948183176a0ea401d80ad00921c4400a80170026077400c805101fe1c145da808a81ff2ed400880170026077402386fb06521f445e440518a920ad45da83ef0e32042402880ff0e8e0a9457d4051800e0144b018b6f179e15745a440ff976a135c3c38b2c80330044023812903062ed41d480490e22005400c80ff1fb2103c91440ff802e011c09480490022060c5da83a90e22005400981dd003203fc01d82b504961bec19486010fa25fc2084c01700221fbc1fa844107d2092a07fc3b51de23bec3828531000d0066008812903062ed4024804707521c4400a803b015a178c00c879d10ca2f1477d95232d2638cc0f3840f07ee3fa200cc6e9176a1c9c1f7844101fe001c26b8019221e12b4596401980323f3c207922081ff580c25c8b488077004402380ad009204a40c18bb507521c4400a802f059234fc19480b70e0a21942f1931b10aa205401d40ad84da116201dc0ad1ec600ec7d540ad8bc60ff481f968d2315022e25f823304da10944324015828200540238011002e004c0ee812903062ed41d481c507820b540268049005e03fc5968b1b15b22bb459a835703222bec17e82a510f621dc40a884f047a042456c8b1b06ae2bec311850b07fa022c819902d0bb25664953408b83222c6c56c8165015a))))) (q (q (q (ReplayFast.packedGroup 6 0x9cc678839103221d741bf8d51263e0c141b8889b121e1384181437f8fb2186c76842e587a63432128cd0d04a2238c6b2425186f2358c6868251061a303c54e8bb707a635749d482e519a609cc6784379976a343219dc6291b6d0c366568d0c84a3098c5a583d304a1084e5db8d63153a3574b368ecb09c233c44858273073220b4669888d06b611a410941f1843a11f44d981f1141d0c260c881f52b5a126a181c3d31ab9098eaa08d0c8403080445b425f91c63432128c47d1ab908f63488a52845b59c4bc842278d5e3bf20f0c5a71b8906c65748b010ab62c1a0d2c5571d6d04e609c867915e1027e04f8743007d068e9d692e90fda20142538a2c8043098c03081b0801f238c0d285b30b7a16fc2e1800f0042276c0d187390fe24cec113839b03f611b20d1c00f004219ec00185a30c6a068c3c6863501d6045cbfd861523d5068e33d86350b8616fc2d985a307560f341e781f903f61f043908251080e18341f7802706a6068a010c5a30cf60e5c59f8bb5000618d4010878d0c6a03acbfd8615251d0696007867b301e16a2010c78d022d003e338867f001e555c00f81e0801f0eac33f867b045a09b42d1802114960f340fc81fb1f8208f40d982df05fe0e1c6e68407034a003c286423d949608b433f86810f2a0174a868c56845b08b433d96c7043d08b6b6397710ce2078611381b303c1069634081a50cfe2ed41d58c56844f1fc41bc41e18fe216020d2c5a3087a1a0401d8cad0aea2ed41d683ab07d624f40d287bf079d06ce002868103c206cc3118e9483670bfc37b81b283c3007c012977083431174bf740c9819202ec4f240eb989a03ac0d08b7f18c207841c88c4d187e09cc61c978d176a045a0f0cc6116fe0c245818c4d07a6570c63441a1989a238c63840eb995a2f8204bc6a501b63d1413681a1012e2cb423f80eb208a5e0c00040eb8a422ec47d24097844e025c29080ea835b3f04989801f00fe2774077805f096903ae8a2807b00f203ac3e084c3086a273a0d0cf4501b618240d084d5035a2cb403d822700f207846838d0f119223b467c41e18e4a05d45f9854b139d06b60d084d50d161a94b7480d71a1e1edc46441a19e8a036c5ea8bc3165a343c4648cf90ae2341a08fc67713cd044e38a86e681f3004400d825f13dd0226b7f811f066e03e4b1581132a46109c1fa81a101ca007c13a95f9011208b414e867f00b20174bcc8bdf06fe10f42df8fc10cca0ab443a87451675047e07c962b034208b407280f90226548c1fa82752bf2472c02c94510b1a0c0c08f40f981f2044e29e842681f3109c1fa81a101ca09d4afc80f92dfe0a7402e950d0112054408f964302260b0c3408bbd066a0cac0f0901f0b1a0e044af8664823f068421380e52bf2472c14e805d2a1a2aac1fa85332bce09fc1fa80e502965e0a044c1a1084e36bc07295f923960a7402e950d1b0e215440a80b915560fd419d80891772567cbc1814b2bcd02260d084271b5e0394afc829d00ba54346c38853113e215440a8aab0b720f941618bbd035a24141c980891cf5044e71a815081f3068413a80e52bf20c3402e950d017236bc213826d047a2154456811f0b72096400f807f01f20b0c0898e35183a149219dc1a118310c3614e8426824b257c380411f85aa109c0d080e5003e57e48e58fc101325434166829d05925bfc338867f04b2174436594db07fe047c3f78abb2e32220208fcaab1b5e0f4442a88ad109a047c97283f501ca1994c0680912f9e2ee434480d9076e0e7c43e8f49009a09e41e081130322394c7a9812506760c321ffc427034257e40728fc10132536cb7f8daf04ea543455582d504da0fd42778b3f177211d45d59639109a4b9443e83ff01225f3c5a784618d121f8ca8543ff81ca2cfcafc84271f8202645d5826d2a1a2aac6d7963910aa22b40d082cd003e19c414e82590592044c60e43f5976a09d4151c3d30a4909ee29e8002834357e4072879882270c947f6929a81f3191419a8c110655039606396f92c6657e4001807900f609b407c827504f6066c23a83f51222089cae8946d26b6039415184470ac615bc2ca89bd034255ec14e8113092209ac9b0839f033d0686113829d2afa06843dd860b073e285a0d0c5212b7e0ffc0d084ec854703e4afc800304da09ec0cd847507ea2444ae880e528da58cc03c8297087a2174a018e3f0f7e11844db8e4b137a0a8c502813d1d2a0cc21fad5f90006472c13a95231bd2505c3e187c900de285cb6e8db5092109ee22482cd014a08b4afc80031c961124227807b04ea38cc052827b0a520fd223acdaf17562ee4b468c1888c30fd421395f900f609d4ae88e4b01ca376c2904427800657e21ffc7c10f8e1f34392843909210fd6292827487e316e46fc43e987d211f423f8bca87d32b8c23d8ae087b71dac3b785ca87b3579484a43b58ef21d8a1d1cb47163d0e5e525800328b90e1e30082fe835317fc17f40678352019a0f8c1f127ad0e0e77580150f950de64fa875286bf203ca6a82e086af1c3c24642698f2215d20d1cbb5149609a20b8c39f062216346e181710092068c5ab89ce86430d6400343078cbe4952167c7fd28710a8e53e82a2857b1cb489a429f86b61bba13bc67104ed098627f849284a7004481a423b8bc24cb2073c7df17b9026600880e68027004c04c40b78b86) (q (ReplayFast.packedGroup 6 0x943ca800300f202fcb7c963305160224194839f064a2584a6c860d052204fc2a08c0d20110a2e03d8bf084f7103488041ff826242320f7c4db26c505cec1f8cd5273d0216140808481c317d404440819b7e12b426290b6806f09ec145803728aa19ec0408297003e041c07080130f8a61d4165861f07c228e427840e181c200dc19a40e1806e19ec16981730cf651540708013269e0204535803703de24a449288571256048c88d91350efe1bcc1de83ed225507be01b867b0d4a1c74331815b087e171a0b9c67b010251540708a6b002644cc94e84252d3212b41f6928881c30124a2a867b010203849488a1907f22a0493140e181c210fc02486a502e61c744948857024659d4a2a867b01022a041be4173a8aa19ec040927908260fe47fc8a8124ad038602480e128aa19ec040928d08260fe47ff8a8124bd03860f781730a9200dc33d808101c2056c3d783c718c5038601b817301c21524a2a867b0102004cc3a8df71d46033c34941ef81c2152401b94550cf6020414b801f00922eec0f780130bd60004c3a82cb136a11146fb85f91d46194c1e49489019e2984add95650d6d07be0708049006e033c7cb417384f60a2a070c67b05a600dea2a867b0d4a05cc01b827b052a0384899912f1f1e44d45b6859681c3038401bc037000205cc33d808103de4a5c0ff8003200507fea2a867b050a104c2129291097e004c94e41ef806e010c00082c102e65154352827b03de07fc7d78285082629fc8cc8013234107fe02194550d4a18fc74281ff05de12cc80280131ff907be7ff81ef233508ee8cc83f9232500de16081730cf60204899912f21d618fc001867b226651543528f8f006e0bbc245967483df18fc0ff417386120004160830704f6179c11d81ef109a21449729327087e179c33d80810d4a05ccb4c8a1d02bd08ee183804306120b0413d867b0d4a08ea184c0e1060f19ec183830f2fba19d2183c67b226609ec160843f21d619ec04086a5224e218c16a902f2ce20ef211dd0030d8e3eba0adc15b060d05ce998823b2329038613d830f01c2515400282950af659c403540e18a7a51540b9830f04f601acb3886e90cf61a94b4996991a7a398c1848289022e1bb4070430f8cf64faca2a867b0ffa157c2fc4309873a19ec35290031f1e40147768e632d1218f425684bf1eee3fe47fd8d9b1ffd05ce33d93eb000a05cc03586250cf661d40d142958cf60b4c16680130bf25f720d7c75d0b0d066ea7e801882375364306870d1f420dac2744119862a09aa074c01306610396109847b04bd01ee03d943f01d20a0406395d112221a8421c82d9025d01ee0638a1701ca0a040638495023201e4187829700f6054408d808880f701ec07280c72df2125408c830f0112066c14a843508660a741aa86d11cc9066ec23844880f7031c24a811900f201ecb19830f03361e540d78e4b284a197426340e5818e125408c807b061e392c18483ad0f2a06bc07284350cba39921d6c309018e1dea184c0c7092a01bc14a81af818e046418783ac81f703ec0d78308891b37cc2eb448b802644d223ac5a71ea103062d380c088db5a9c24e80c4880b10141fe843685035eac24182812f5510ee6e8912c850300940638089142e000c03c87951c960a04870860d284e505c21d82cd18220a4221dc0c70336346c22784311bb90a0672580c7142e022487094d90c1a509ca0b843b06460a4498f819b0b7209ac2f7844f0502207c4c087970ae910ee04494d909922eac21d880b084a229489a905b1ba2235c52b90ad12c244aa21dd0e103c234e44b085250f861f942548c8b0ae910de92d84ad24c910a64b58c02884f53f46fc43ff8c2a186408b41f180e607c20adc78302b505de30181770c5d072639e86f70fa6234c0e443f58cf6603a18fd49f063d04969b08124811b0234a69962c87df005c55343e585360f462e49650879317d4b3883c8875b02248708794842f3c14a8493568017035c17c800a8403085c1004397990640c4672437980020ddcaf3402b80561e040bc8436861b36b400f83b103c505ee5b9881315a1030e0bd85da80270de40618005154206cc186801f0e8e17ac2ec869505be5cfc298860308520e5ca91844f088a004c21d89d1040607ec2d08542872f030c002874710ce030c002839708521d1c34a81b314665574adc4397817a030c0d98005061a007c298844e86f317ac3a38e550db20ee40618005154206cc186801f072e0eb422780bd0596194c1bc8524875b030c002830d003e14c21cbc0c3000a06cc186801f0a6211121c9cbd705ea2bb21bfc8f900010de615587e9167610ea186c297004a147a172c2e51f990c0e2a7827c85cb102c1fb80070bba3f2a147c00700c63f2a09bc71b25d101460838137051e014412a8ca31a7e0ad455b85b70605014614781370772399433682d305961a5402895b6851f0b9409b82990772254433682d305961a54adb828f0a490b96083813704aa328c17282df06070ee479b42e5900604de083854f12d619f41dc8335065a04c41f59439002e274a053c137014d041e14b801f020d0a7e98c931a84c715ec26286bc84bf2ed46854213976e0b94131825101d634345a580710606097c6b283791ac60c346078d5d04261ba414f430384be35941bc8d6304a203ac1868c0f04c62d2c6698bb71a1a) (ReplayFast.packedGroup 6 0xc176827d0b0a0a9c045410380060b3415397e30e2205045da8085020609f40454103859a0accbf1801502060facc604123860e0bd45c440858cf62ed41504079806e19ec23987fd25ea309a02bc2eb25b233fc3e681e88073000c0068013006e09b414c81b32b8a00e402b872700f2443482d912d2266437c883817d09760ce49b18361111e229a03cc079001a00dc01c801300ae1d0c311873d03660214b2886370762192c1f081e3088a075c1ed8268810b09b4091884d25ca179c03c800d006e00e4009800100ae1d0c14c80c50c461cf4ae281b30bd61ba431b86f71472192c4b4823b089211140af81d705161b1c02285490d4e1ab45da839f04ee15c413f83970a861224389854c80f300e419540578bd600fcb9f85ff1d2a0aa41954039801a0a6413680390bd60c940098037007e5cfc30085ff06fa3b34212812310a63a5444f877709a60e541f483650d224aca01cc6db0366163c51c8325059500360068a6b04da0a640008039084a048c040884d10aa055442c88ad00f206fc0e080570bf639d4042812a8383499426290a6837f5a9c2368520825741c498891a0810b15dc0404079a2f213148354039801a29ac14c826d187a571489a905b21be178c98888a5115e22ac42c88271256021488f80391c760cdc8178577225601e41ad8b9e810b4c4445288d702aa11746a9912a801b07847318c3d226a44b425c85e30e5e13bcae28f0107ba22bc4498857025602140be800c810b398c82d400d8bc657141ee88a525ce13340068e630d9616bc1be965108a210ac89384330b1e0212095c0370c6a09b4120905b02fa0d8a08ed131057a4432053c11d092901261e180d7081100be00b89d3004607a2002c00514d601ac01787410e92070413280490c0600140e381bf014e04ac49a8a2b03d1099600283eb059d070601786250e921d040028a6b00d6112432585830d8a0f544d8402f800a29ac03580130a4214940e0802f00923e5c0e99482805f1fcc3018695000a07043fe802f04ca099cb7a8ac28383180c191931f318259f46c981c107d505de136801304fa0b343e9817689830b9c4e843e9a1721304946401f803e1caa03dc07b07d10dfe03d837e833701ec0cd466180f63d5a32fc01f18b105ee03d817a872701ec1c9439780f60e5a1bcc07b06f106b603d81ac822301ec088413980f604e204fc01f013d101e00f8406836301ec0d843db803e0f6a32ec07b0ebd056600f815880b301ec02c465380f62caa0b8c01f02e1006603d80188ca301eca90464f80f636f2326c07b1c71022e03d808a82a7007c0a944bd803e12f2324c01f20d90ea603d83a88b03007c2c0464780f61992156c07b0559190e03d901e89e3007c278423780f608da0efc01f03bd15e600f857888bf01ec22f463d80f6221a1c2c07b0709184e03d861288df01ec2374637803e3072026c07b00990f2e03d83ca83bb007c0ee431d80f60c72319c07b143d18be03d8cc4856f01ec15b4009803e002211ac07b046918b603d874e84ff01ec13f405580f60152313c07b1385188603d8798849b01ec126461f80f62aa230cc07b1a8d183e03d8c2281ef01ec07b460b803e40820dac07b0369182603d8fc08beb01ec31b45dd803e35122ecc01f1f6d175e00f8a148ba301ec6a745cd80f630ba2e5c07b17f903be00f80ee8b9301ec3b445c780f6269a2e1c07b126116fe03d86788b7b007c53145b980f629122dbc07b1acd16ce03d87288a7701ec29d41cf80f6073a2d6c01f1519169600f8aae8497007c12543b1803e0ec22d1c07b2ff1168603d8d6a8b3f01ec65e459b80f635222cbc07b11c9164e00f8a0a8b1f007c5014587803e27d22c2c01f13e5160e00f89ec8aff01ec4a5457d80f623e22b8c07b28a1159e03d97828abf01ecc06454d80f65ff22a5c07b2bcd151e03d97f48a87007cb87453f803e277229bc07b29a114c603d93888a5b01ecb76452980f64c4a291c07b2c05147e03d8b428a1b007c2c1422b80f608aa281c07b15b913fe03d8ae289fb01ec585407f80f601fa016c01f005913de03d8af489eb01ec57444f380f62bea276c07b165113ae03d8b2489d301ec57c44e780f62b5a26fc01f0ba1136e03d8aea899301ec58444c780f62c62261c07b161912d603d8b12895701ec5a244a980f62b6a253c07b15cd129603d8b5c893701ec596449780f62d6a24ac07b1669124e03d8b00892301ec568448f80f62c82245c07b162110e603d8ad2885b01ec58b43f980f62b821f6c07b15a90f2603d8ae4878f01ec58343c580f62bb21d6c07b15e50e7603d8ace86ab01ec5b0434b80f62c8a187c07b16c50c2603d8b14860f01ec56c42ef80f62cca14fc07b166d0a5e03d8b38852b01ec56f401f80f6007a145c29f1e150a0637684e683df30cc6298bd918ba264c62a4025804a1aca0e4c45d29b20a720cec05f027f0094a86408f811e37540d5863d114a22a49739327085a4bc429393048087010c3be84bf03dd031e0638f8a826f04dc30181c8826f04dc6d540c79f925fc47ee80c71fce004c5e840c786965fc421284b9097e12b42628ab91fc23f8c7ef80630789014e111819d0ace0edc02940bf888a29dc227407b804a5eaa03cd0152bc644aa012c0250f2a000c1368079050201ec4a291cb12c2103488091e30f9e47da03cc0c7142e))) (q (ReplayFast.packedGroup 6 0x18445e38b7880f3255475680dd0c06027a017c0650042001417a82f901d619ec16589b500461a5415f4005804201940118005022e01e49af8bbb079e6344656802f0b9606c407587c10f7e13d42e8826f0a2618b440d82010c1d01e627980058116008c14f807900ca0c1c2dc80050a2a001a002c59f0cf6004c0028334811701e40328023177618d203cc065004601e408b85b317760a7a03cc0790eee0084032808b28aa13cc075935f079e32b41e685cb0f821efc27a85d103f2138413789070c5a225440d83510c1e171c1829560811701e43ec802100ca0bdc045935f177632b424b83ad0b7e000c2d184ff09c20a344858391052613b4139834a811751542cf407980ca00bc03c859f023e0a5a03ccbbb31a216da017c3c711c613ca010c02f00ca00845dd84c2805f000c017806b004100be03c807500ca00840458d810b76041c319867b018e00bc5f484e51fae0b943bf8fd8805f019404585bb018e01e4011802125d2360408386330a2e00bc1c88c832dea06d419e8b8881175154010402f80ca022c9af80210cf600ba045c02100ca2eec22f402180f201942be935f00423d5425a402180ca15f49af80230a7601e404582fb171e01c4058823518fa11dc5278ca100421872058c0790afa02c40328003011601e417d8b8f00e2031c2be8273195a321c1c88cfa811715f465680790afa022c058c8e30b6d022e26d84390436008c29d851300f20d7418486170fc215f4270855b1216241c30c8293112a1ed438484c9091609cc98f84fd060a06441c8837080f301e461484f700ca008c08b8c25177603ac24085d12216241c44a80851842238c13983cf195a0f342e6860f0f822f4c0fc875d03220e44a728370810b442c48589491112144c3f0835b02ca0d04058896f0b5501e627b806526be01e42be406580ca021427b83ab0afa022c61480798fe601e2045c065010a0eac1dc8c510afe27c406480b70046022c08b4085875602dc0648085077218ca064c06507560edc5eb40b7875601941cf8c3a810b0eac042802300ca045c17c80eb0cf627dc5bc868d08be34242378036810b01941d584f280cb0eac011859f0afe19ec1db839f07720194042851717d218cc64180b708be00be684802f191902de509808b8a1e3b2a042c4c300cb0edc1c9839f05ea13ac0c883b90c661d74011829f071e048c2cd80578fb20a0202ac75d0786225416e82db290900be2398036804702140118bb50af9008e045800300ae008c02a80652c5e00ba032c6f70dfa0c942a080c5016e201c229402f810a015438d80570dee1bf408080f9005e01944af8023182a28b45da82330b2e288c001948f0746170c2798c4b0192141caff405580ca015c37b86fd0202257c5da80231446022c3748085122e03442f9802712d20d9c14387d70fde0a9c0788055076e0774a82408b80ca015c045873f0e8a257c0cc869b049503466b787531b2a0ad42c3408b8046000c0428bb50b2e08cc285902680cb015c01187c900ca0ccc04580fd0495022e042806529fa008c01387c905e2080c9b581fb15ee0f7c3df93390b2e0bb4104895b01d6000c74e8c4309e61364aed87e32a125a6a032c7c900ca0ac41cf819f199e033416440658116015c01180650dfa1b5c9b587c90eea049471e82b525b203b40788d9313ca0334166408b80ae008c3b7824b0c1a0222032c02330f101562e1805518761a4c9628bd680af015c01187512dba022c1968335002a04c41798f1f199e274c15880651bfa27243f7810a81170214011874b00ae2ed42cb8a2300aa5b74564838f073e0edc61d8bd7009a064406892d9054e022ca4240d1810a03c407a8a350fde3da426e8c4a80af02145da85970046288c02a87512dba2b242f9802705da0bc414380eb054e034410480f11876173c1df875d00560e3c1db8bd7009a07d42468165186a146461b402b865a0fbc19a4023810a008c015801502620c8c02b8ccf30220b2a02bc02300560c8c193808505660ac41f7825308023cda015c023176a021402b80e3056a0ac4160833500261f4c12582330d22000c2cb86010055038e01180e30bd61d0c37b8325020225a4165852f055d038e0018d3f0af60ef4b4486bc80af02145da8057066a0ee402a838f12ea1c4401183050b2e03ec301980f059a0a9c071810319ca1d741b7889b107a30040c886b50425040e04282fb078a13acb1a81910115038e5da80e317ad03ee02b8975176a000c0428335077201541c78711004609f45eb80e3054e0b34c2f82ec81c72ed40428c3b03221d742cb830506de022e44d883d0d6a08ca02bc71100462ed404285eb00261bdc37d832502020b4c164854f000607642e183a30b2d008e5da80850256008c198832b0bd6004c3a186f7026e0e3c1cf83b702020d9c4b48333018a038c10480f1054e0b0416183c1000601342cb87570b7a05dc6748c3b011630d427980fb17ad008e0958bb5010a005408180230bd61bdc1948137027625a412780c5019e0a9c0018154804704ac081832d05824fb41db8003002a2ed4042815f00460074096813313ca015c11998c108b20bb407587cd0d061f0c3e485fd167a28bc32a87ab0bba07bc2389693080a29a20afc01502b904ae37d850882071c445da80850256040a0aac141003a1164045412b828217a4c2f854f0796) (q (ReplayFast.packedGroup 6 0x3c6b4b8180805f0e7c01740ed872206ba019c033045100de01b837e811716d4045401b8036094a04cc01d0131039601185a081c719ec54a406f80de001206ec67b30e90346007812e8193011c327408b8b8a12f203cc08b00f102c60bd8b7c814f1274c0c40a381460c3c2398d4a814711fc23884aa80670f4c007c0330a4a003a019c67b0066008c33f80030002172401dc67b06061e32019c00f0cf600ec00c86710cfe00cc14e8649054a016400080a3087a0394058983e81474bb439d988b08ca27847324091a682028a019c67b007619c42c786cb0366188c33f801904da1c9c007934101220b1c0798033053601641989723273e028e76f8bda806719ec01d8019001e024416193ed058e19fc33885bb0066028c12d89e5086a197a051cfa12f2102460d986710b1e261c3a48335065a005c02c831506361b7c14d80a301de30340348f8108cd00ee5da803a811710dc1fe8a6880f3398c1de403b801e14740458079001e1d043a48a070b1e19ecac18091014e548c0a8803b002e413c299815c80771d043a48a070b1e06cc30884ef066225d436f86e50d06020401d40a78122003c03c87410e92281c2c786810cf606cc27785470bea19ec32b8987072e22dc06e827e8123003c03c87410e92281c2c781b30bd20b0c04889e1066a261c02c8c0d053502463a481b30bd215840ac408b80f2003c3a08749140e163c34084ef01162ed404881a109ae350c05386a107a2438414d40a78cf6195c2a385f50c0a09fc54c88b7072d024603c808b176a1f24341800f082e1d043a48a070b1e06cc0d084d70226024405382c501920f446f740c98cf6613430284630192111c0e18334819308acc2a820e814f0b2469f80cd019e110c31e957b14a5024630f86110d02003c277867b0cae0e3c1618d3f0a8e17d42a5863d034a190418c8cf481172ed403c800f0e821d24503858f0dbe02b40d9808b012201e41ef83e50d02003c03c867b0c2213bc2a39861014e162c48588b9083e01b414d40a78cf6151c2fa85570acd024603c867b02a20244a7e854708f6029a048c00f0e821d24503858f0dbe02b40d9808b85220b0c0ac40798ce20a7403c96dd0c0e092a03cc089053a003c4b094d90c1a01a449c98c70b26363408c829d00d21ac469f83ef150d00ee33d865704a25ad412f403380763cc2007c07901160244019829b0066003c8708950801f003c064803300f2022c04881b3167a19ec068837906ee4bb4a91843d0a362322068c01712a2536403480d0819300cc03c808b012206cc59e85e90cf605444a886710b0e0324a6c806902360b0c19a801701a3175c0998d72819300cc03c808b05360242019c0c9011617a433d8121001e034401980e302a211f4a7e854681c7022c2f48079012206cc33d86710b021f5c0078529024201b40648b3d0072050400b81df0ba60ed42a685710a8e152c0b58a0e81a3022c33d800f00f202442f48121019206cc136800701a248a425c88d481a3054403d94fd0a22151a064c67b0002003c15640b5a7ce12da048c5e90cf6008c2a78003000209f42e4408b80f2022c01180010cf61d2c2e4408b81225b4c03c8751011609d2048c079053a1d4404490e11cca03d40b640798cfe003c05a8091053a091c03c867b0cae2f340038b4f18125f3c2af87e3043e21bc02e8529027e037c12c80c91f420b0c57e832b00561be4ae940c9aa462e6a048c00f2f92003c30f82ff0c06184403c867b0cae001c0198b4f18125f3c40996b901be1a24a7e8090816b01e433d8635000602d40078359064246e420e8fb2816b19ec03c800f046e0c82051c6a12f3101e633f80a300f20222051c0790b520a74b69825d1c86138c338836a81170a7412e8e430db2164a03cc67b0bd20bfc31a81a9070e1a5430196071db6038c104806100726252030c0a302a100ce2f4861100f219ec32b808b00660f241aa86350352003c320855f0d16079c21640338bd219ec019854f0006003c13e84f280670344064803303662cf43118611176a02d414d826b00c211ac07640b581a2032401981b3167a1844304852901da11ac10181fb0a1a02d2019c6230366399414d852900be003c2c9813f044a16b4019849a819306cc59e86b101e234fc1e882c3019103c6308952301db19ec0a880790cae003c30f84950ca61a2429196b881a303b40d980d1167a14d2076c5e90cf6008c52e854f080200642e78209080d034638d85e90c46581c07680ad01a20fca076c1b307ae1c6cb03867b01c602d400c81510a9600e43ac40b5967a119421e80b50935038e09f8950803f1a7c00f408b8e4e003c33d863503660bfc3018695035217a42af829b13c2581c09f8aef093501e6177800f01161294076807901c60bbc078848f054a016407c82a50b1a0eac31785292b9d03e625296d3091e03c61ad83f881db038c03c867b092e022c25286150cfe1a04136867b043e445402c85db084a5a246f38e55247d038e045867b0bd2004c03c821f00b2289c1774079811619ec31a807881bb033c29940d1a61219c4b9140c9853602de12b802a81630a7449c808881172ed417740798e62124a032c9b507dd00be5b5877109bd00860118634800b008400282f905ea03ac33d86c30046008400282f5022e019417c80eb177600bc33d8f2f00f230c40838c510fb2) (ReplayFast.packedGroup 6 0x924217409380a634bc14f81210052349c007856b1a1e155c04982170842388a049c0291a4e014c6978d0f0aae15ac0078d030862033cbe3852520a24aac89d88c52501014e21480291a4e0a7c0908053133a50b42108d03042e15646874053805215a45d4818b0242349c3f1829f0902003c68797c90ab2052c4b380a9089a108421884611a0500a60fa8ce7053e0484af785631a062ea410c802900a607ac0c581910a8a300c2108f05119620b406781db028203ec687405380a60a7c5d4821903ea339c0fc8d2f0eba04843ed95ef1a061a2406c8479077e024c7828f53119a059c1fd8d190e0605d20ffc1ff1a5d024e014829f175207e469795ef1a0607d4673852714de04842108c9f18063a1c68780d908f21a2410c875d0fb615740a5891d2e061ad476786590cb61bac41a883b0126389c463893305f2212435c405380520a7c5d4821903ea339c0fc8d2f024257bc681868901b211e41df8ccd02ca343c0298f530846108441a8c9f03ff300c74386b480a707d4673819100a500a614f95ef1a0603645d481f519ce07fc66680730432343c285802900a7014c60140298322052c01441ff8f8e2ea40fc8d2f2bde340c0ff8d1902eb0a7c5d48219024234bc3ed868901b215cc08b8175053e0364090847906a64114123815519323b5c3b641ff8f921f1c14f821902421f6c34480d90ae6098408b94dd02a907e634083b9055507d60d387730ac6151421095b3053e048415382b119324d7443988cf1e0a57bc68141e983d20eac4da41f3881a379a04bc09703b907a60f492bc83df0224009837c8217042c01c862082ef19240bb41b1836219420f4c7c10a7d038ec018e470002103c00980431f8a3dbc26280e283cf068c000406b87fe03aa030c06b00c1078e035849882df01ac0b7419b80d6066a0efc06b072d0776035821281d701ac07541d980d61972078c06b01e10426035810883af01ac32341d380d60ab20e8c06b0709071e0358590838701ac13f41c180d608ba0dfc06b10cd06d603582de836301ac12641af80d6106a0d4c06b1811069603585f4834701ac2e4419f80d613ea0ccc06b0465061e03597ce830301ac2e9417d80d6061a072c06b01c905ee035859682ef01acb21416b80d615c20b1c06b0acd057e035854a82bb01ac2a3415b80d65daa0acc06b2f7d0556035853082a301ac0a8415380d6147a09dc06b0c6104de03587f8825f01ac27f412d80d6325a095c06b171d04960358494824701ac600412180d634aa08fc06b1a3d046e0358cb4823301ac184411380d6321a088c06b195d04160358bec820701ac63e40f780d6286a05bc06b174d02960358d16814701ac696407b80d632da03cc06b0145019e035863480c7019c016405180d601ea00cc06b0031011e2ef932b26c5010e00980630086011c201404380c600540108043089e11241a682cd014a0a6c16982cd075637e417381028087004c031802104da02dc160805100860054225829b03fe0a42021c3bd0af6010c7ce840f07ee3fc2021d6912d32010c8058ffe80a302dc1d5806b00c6004c709802104da005405b832305820a6c14883bd047e214443c857b00a210fc0e8981b039e01e406380f70cba18a408240c784da0b543d880c7022204360358d00818f11c42398300816f02dc0e9801500263e5a05bc10d016e00860358020816f033c035801300c61ebc05b85f502b6031c797830b02e2261c2c78646816f018c05b829a818f01ac3d7815b0c86103c06340b7802626d405b410d8e720d3a082c2b90266054a031c06b0026018c086857b077a17942f4816f0e921d0450380230c46137c365826d002a003c39383d31f1a08fc49e83eb0706214c4288079075224ac43c82d50de20444180810514d1044623f82fc821b5e44031c06b0bd2003cc3581a102de135c4cd40478002018c0238111008e113c085c609209d018e20783f71f8a06748e64047808e000473184ad2f22600c20780631f75011e73184bf02163efa012c10d23f2042c7e18041008e004c012410d82163f0c020800304da440c0888425097e47c2023d1ed02163f0c020811323f2043425084b323ca47c436c8133008e583449e410d80d646ec08991f92206042c7e1810d0bd6046413887ff22c104662129102822746ec0899161097207cc881411382163f0c2088003053247d2085c40f000101060208fc3021647b420c8000821746ec0208fc31d0247d4009982522060a242124041a106000c02091ed04da042c881410d882247d2085c4bb0849010608588af10ae420c8818041002647e42418a828083440c841804123ea120c121410ba1064c448fc801323ea1034000410780260cd203bc4f300ee0c1a04fc6010d2a027a06ec0d5021901ae29e800301ba1fb469880dd020e189429e87c90d2e068c03541078b3a0372071ce631f0d037608398170a7a01ac07180dd109608b2083c53d000a51542fc85250a7a52f4002410383aa073c5b4410182063e247e681011fb2398cb4484b920463a641fb828f0bb5040e7c481011fb23f4c25f8e6282030b947ea840d1f9903f631187170ea503ee285856481f3035c0c8818d06bd01262ad9357121224fc41b8907112a244c24087dd077e2344b1a8191048a1d7444580ab0f121b3c0b180490846035404640f5877203ce4b586fb02d1)))) (q (q (ReplayFast.packedGroup 6 0x1bc5c8812b170e2e141c4870b060a143c30a802d0dd20cd40a08043037a259c3bf81ed03d606340c7913f2d3a05841a2406f80e20eac1e681fb257a1f042c4800f136a00cc066853f015201bc10e8511018625c408180731b9e5a741ef80d908d631da061c07107564af43e08589001e26d401980cd0a7e31fc0b280730f16135205bc11b085a2fbc6448cb9043a02b624080be8157087410d805080e3001403840a58086176a04cca390595023e16a948880b305fc061404380862ed4151404380b2008c02182a480ef0afca4f97cb0cce1a5203ac29100d2183405684c104d500f64578817007a023a02cc0c900b234ea035d675084a33bc2098ab4805b143c339401b86460e7c16380cd017a01ac189802d0036010411e983f04b60012020c00902c618ac0208db100ea1df46884075ad1243fa035c2c1064637f452980db1e0e058c0cc806b013214da035c1630332026414d82a5026a00b201bc58900d500c6007844e804700c4011803703a60002018c03703a6000c0d780670062400201bc037006300c403a8076806f028c01b40718006038a01bc0a500e20a7c23f81af00ce00da052c003014a00c41ae8100814b06bc033807100a211fc80040a38006008c071407183ba01c405b80030156047c2b18125006201d400480a30a16403c2ae81231aee019c0d7901080e302ac08f95ef021a002403880a50a3206ba052c125000602ac08f95ef021a034c0188075001201c428c8067200101c605b8125014a01c4011826081a7049423995ef021902ae0ee8125006201d400480a30aa2000c05b850b015604840cf8067035e1f643769017030a052c2b78122815702dc00480a30eb6049401880750fde02ac052819327aa048a055c023016e142c0018125006201d40554071824a028c090810903ba1bb40188125033e02dc05180a500e21402018c4f301d611fc0188727035e019c330803780064002018c11700623e346228c4b0062035c0d580eb006e31443ed84f316f2086407289f709a22434968866103e20f8c08780dd029a05140698800806313cc075847f09e62de40188c3b006e31445eb986303220394622814b0d6a20e441d882d25a2086431d80fa809306443ed84810ab6012201bc0f5022d00c607584f308fe00dc6798b7901ca13cc0758c49188a035462587e30a0e039c6288661036e3d3c24380311885039e06a800f0e6e045a06ac0d51e322f5a06bc4f308fe03aa06acc49188a2de40048c510eb6045c07286610006142c0c98c47015714647de4031988e03ac01884f301ca03ac24087e316f2198400181f102820ddc26b8ffb095e3112018c4f309021f8c01880e516f20f8c06b80aa806313cc2878031102602aea918c2480631c9c0184095812a3622049c8610fa9023644086f7026d021e218815080a731ec2e0811080a30c1c02883d307f1014602882950a06238c253812f011a16fc04384e7297209cc21c83ed07861a2c5da83c90a0a014a043c8e3094e014414a875b011a0e742df83ab0722021c39c83c880a3024c0288093025e57bc23884a8812702ac18380930a0502fea488909127e20dc48388950ab61d741c896350a564da418281410dd20eac1974093976a02fc253808d073a52444868933121224fc2c4800f012610e409783c901ce03b424884e707560b2c0d38b6b05a605a454d86210471024e04984a7017f1d9c2b4881d060d024e04980ab87f20f4c18340938b12014404685bf073a33cc26e84e6811b32b4183406b801e34ea029c70b142101260248143117901269ab8909106e087402481490a55013e1d980f28063186c03540098d0203d4a1b81fb104215b40fc87e913fa0ee437c86ff0f5a52bc00480bf110a1482014c7071ae20cc2005c00b1a42013c0148d0f0062349c4ea814b175100c669780310ada493a018c00b1a42154c68740298356002c690819506ca1ddc014895d0062014a014c00b1a421554027829f042a1d841b282d514de0484670936925fa00a432c86e9011a23f441f889d0a5611a4491404f853e08540058d210ec20d9416a8a6f02420ee46978555009e014c670936925fa196404688fd107e22741228923071a511a046c5550ec20efcb8a94450d9a1bc449d92e511ae1a142d8887d290a3b3c44b812706ae0f9a029c121053e002c6908555042a1d840ca83bf05aa25744a988a1119e2254b8a94451246511c210887d25da21ac68188df01b21a2422d84552b29013e0058d211a5e06ac0ca836500522574018c83d03fe2ea2014c00b1a4215543b0819506ca0b5414f8a6f0242338441992fd006212c40148bc129c6557a018c00b1a42048441986eb0ec2155497e829f042a0b5408a852b106a231c47a9445084221b497686871a0610bc06c85f708b500a63758555042a1d840ca83bf028e053c2588bc111fa228441f889d048a511cb1692f3011a21a434380d511060d0c204833f2b81002e14f81210a4e00a4693848100a634bc0498c030ab6002c16a803119ce222c1538e27042e5452018ccf30017014c697829f024200a469384810126300ca4889072692055464c868b01ae0b841538cc90242326434580531a5e0a7c0148d270902024c6019491120e4d242ad800b14de0554a8e80310156243449987e32a22035c170863f01f2196c171804f1a1e52ac44a8ce71d0e) (q (ReplayFast.packedGroup 6 0x112401680870ae900de1988089010236140f0402d889e112421283690101009e2418003005a0cd401382990c1206d401b8657001e0024bff82c307a625d443a8d8305da5a9c027815502be06940e181df0fb224740b140378072120c001802d004e06d434a85290c120cd41c78299144e25d443a8d8307720134b53803702a201e40a9820d0fb202a402280490a7e0064381804f02be070c0ef805503221d7441a805703761524020404f82e6109201bd4fd041606b2016c02d0bd6009c2418003053200e402796a708ba00dc18e808b1db608240304037806e00e2027c039002600b402780270906000c0d48037806e0542027c4830252109201bc1b30c1200fc0ac86010bb20eac322402d804e00240df40278906000c31180270fde00b439e8013049606cc01c86390c960c34b288a7b044e081a016c4830006009c22081c906621fbc3148039005a1604761808b03a100b624180030662009c220849d07a63e34026803903920c1419a87ef001214a430486230e4e0a643a0802d05860e7c2c982c70d961b8c36f80b91b0e214443c8037009e53f40af863d0386069467581de809f16941758203136e10f4063403782e60242016c0270fde120c00185290c1218a43118299006e00b4199820d009301145498920805b0cd41cf8331038201140c0802d10e900de24180030662009c220849d039214a4304829929fa022c2c783150632127c10582cd057210fc5298e62804f120c00185290c120a640078037066a00e40a894fd176a34ec1cf822b004e01dc16680450a6e03bc02f97a50909009e0a8800f167a009c21980870416018c2ec40378906000c30486230e7a004c3a1824b0c9600e4013c00f02a2112455283b1019a175a011c0270007008c1e9804f0006008c024803701d614b40d181e7000a52e402880730c9a0f1c24980bf09d10146010800f0d5603aa027ccad004501264718022806f008c0758051006e2df424080ab134a01240278b8300a62d94a4880bf16ee52e41cd83a50031014e01198b50093008c01b97fb01e201246568b648093008c0758037016252e45bb8b7d00a2120405580bf11c62e0a01bc3d3000605ec071402d82b6272200cc01907a613540168019001204b42618053006e3264b808049192226ec4a688311712086403996fc809304b401b8c990032130c0388049019e2e242e08c752d4e0edc12d80b6809300dc2618be9042a04b464c8019001200b464d8b890b8231d4b7a931f1e7e030a01bc0370032012464887190a321aec00b8a248093130c0298b89043200643f7812d08fe00b400480491935014e2858b88806f04b4261847f005a0064004803719325c0430a82d7037e42f201bc12d098611fc01680190012326c3f78b890432142c01b8519192201260b380fb105223d40248c8d2bde4f5464993fb17d1012606c87b8806f42e4016cb8909aa050400c814b09462fa200cc053003200b41cf8036805b0124029401980a600b400c873900de033c029802d0eee00dc00c807100de0e9c63a84c3025a12040548be90ab652444848837171208ac0b284d5298a1e2c0c5806c80df003c169402d80a600b40248c9a805b1ce4029802d00dd014e64a80a507361ce40378b8d096a09cc029406f996201bc03d40858fde03f419d802f03ee61c2036c06d159901261dc8084806f029464d80c3006e012408c80f70191012605280c3015a284c5f4839100922e22056c0a52f9a030c26d847b09b9029606180cb015901ee03d80a4815b03545c980ad01a65e22056c12b00a20f4c99d98b5171a08440568b6681ab00245c6804f01a5032e06580d511c60f4c65940d5976a034e016806f0149032e65683d30272032c5f58bb50031032e1e98bb5003232c428a801907a6030c0658cb1072206443ed875d00e2003c1d580330596033415381e906e631ec4b888988197046407b8111195a032611881048187320c0618c89019201ec1e98c848193030c004806f1909030e5da8c82816f088c2b780cb032d029600c8cb8810b03cc037c08500de00b45c4851312d6001c5f484d502960292037c06f0012003c4b588e3025a2fa45c480df2f9262a416c81cd121202a46418837032202dc2ac84d4816f531426a408591c6326203dc02d0032326a016c01911c62e4c038806f0032238c03d84810b12003c9d48c81005a01c2037c019098e238c2614019803210b426180510fba00dc26d80710156162400784e10a26242c95e83ab006625c44da87c1019a14fc2644019803232b464c80b7025a02dc5c48513010a1ddc03740b7995a0062042c019195a04b405b890b1292185404240b78a1e62a2042c50f00321f743bb8589195a07640388cad001e1ccc381870b0af205aa00cc7dd00322fbc0828be90a1e1854aac80b7010a2d9a05bc6ed09a9021648589490fba162400780710e6a2f9c016c033019a07a200cc019025a006401687771932143c037c6152e0262aa00cc02d0eee006405b806f09020002037c0f702561a34089401980e216241398399001e4af416580330f7e1f0c66381f703f60e2418b801908d639946b0829a805b00b410e847d00e205542ad8589001e115c0ef839f05a605c40b5808502bd00b623e807107560f340fb92bd0f82162400789b50066033429f80a90f7e156c10e87dd0eee071c22b890b1112) (ReplayFast.packedGroup 6 0x724073400780c2104400340ab8156030446440038e96000a05fc0d9000101260708313017d008e14e8022805f0b5401740198092006203bc2d500ed011616a8044800b00149e540e7800a07ba049c2d50125039629a801881c3130400c40df800a047206ec5f100310366002827a803f007c00c40c1800a030206bc005087503560cd801881a70f4400c40cf85aa077a065c16d003103263588018813b0b5404e40c7800a07f2061c2d5038502fe16a8ba2817700144fd40b9800a40ba05bc2d5159902d669f801881670b540d240b19ad20062057c005303102b6002837c8157001452140a7ada60062052c2d506f50286002892e81370ccc00c409585aa082a046d4fd0031022ea918018810f0b54ae7408185aa058a03dc2d502bd01e616a815c80e70b540aa4071ae4e0062037c0052bf901b6002967480d700140574065800a0ef2031c2ed00310186002911480b3095c00c405784b2006202ac2e70031014e15a801880a3001489e404f800a4152026c00521fd00fe00290f0807700148824037800a439a01ac005205500b600290d88053001487a4021800a418a00ac00521ed004600280a70661002600281dd01b6060a002c005006e00b4001400580220024152829b0c06001400a832d059628f401f401580120a6c002801505820a4401a82a4802b0054008c0110076013a00ac00905360144008803b000a0134196833100a6113c0ea800506620054014826d00120082029c02904da002405a4051802200d601a803b800a010c0744029807600a4008804f80a6003c26780090536180c2c9403b800a00a400881b300860cc201ac00912a100a6014803500120014196829b0022180c0f182cb141a28e42784029800a002401a802905820a6c1488950805300d4014832904da002414d8017059a00ec17483af0266103c035403b805200d416682a700120a6c1cf80052912113401d8da3302900ee2a483b9073e0edc1d58141034a070c0ef82b71d9d00d6021802980120014198829b005200d40048095009a062201ac0050662002414d80290076013c2f0803504da00440f1804d0e4e17543c0404f80b205e4003404d800a536498f80090cd2078a01dc029081e104c85c40298012001429c83308043109449e8cee800b0084002802904da00243c6801d005a09f430183f5136a0b2c01d87d3281500ee004802b00d26052014c003009a001401080090536096401486db0bd606cc6ba84de8053013401083350262008400e800500120a6c12b801700ca0ebc00f8052803b010c083401180120a92002c00500220024001878d16620fd469d4011800a00440218009054a34ec0078d7700a5004600482a500420cd40d985eb0536180c00281570022013c05082ca80230d241a3853f0c1602ec15d40058042002400880050052000c19a827d008659c4c0a401180120144152829b0c061b6c2f584df0366008401d826b0372004400e8f2f038900ee0048051064e0a6c36d803a80a3008419a8009054a0a6c301805107d609aa017c0a1005e127a028c021066a002414d82a5062a132c12d805100ca014e004816e80a3010c00482a5004202cc59e858f2ac6003c04d83ee809f09ac017801d310100ee12e8311004200242c98f3100a202f4bed82d080430c8c192802080530024001878d166217ac09d4021804200a400482c1007609b4102802d04fa16647cf403b8012109423a85a7081e42b2010c029058e0082016c00900590086004803b04da1e3401080e28077013401b8021009e002401d842501022584131403b8012038c01482c10d460fdc207805300763eb47fa86af0d8d014e00480e3075600a405e8f3100a23e840b1952303a101461a4853e809f002414d800280773614806402d850a0a0c0804029805a00a4004803a805300a4016800f0012000c152829b02de180c2678592805300240168029007709b43c685e9007500a6016800f0012398c014840f082a0204383849d0ac614640b783ba8053003c731800900524034bfb816e809b00241528002806f0024071402d9cc60024227844906d23904040402980121094806813d07b2135c408968918cd00260148009027e010c4a183ea8053002409f800f1a760faa013d5cf2da66202004c02d09460022005c04d066100260168009004e120c027800b066a0cac36d8ebd0c420b4a005c483004e00b402783d300120e3c1cf805100021094070803701120a7437483251d2a017c87081c9052257bc2a082a705860b04304826b089e00a42a49091030e304c7a482790fb63b4c0054051873e120c013802d009e000c30487950c42014433882c30cfe0224a6c89e11f4101461e982cd089e1124a4485632da600a473181d703e5013e041800303920222026d6dd0fde03fc4e4402d804e1884016404582ba05540d281c303be143c2ad8200805b003c169839f2fc60b6401982cd004e120c00186090a521e54523802d026e0104046804504aa130440c8bcd1cc6304c13c8b4f1e92155c1004045801e0b3429483f080830b3452385ef06620dd436f880706920c7a016c00f059a0b4c1cf8529004e1e54523848300060b640198d7d005a1d4404684c107e100b6013800f1afa0b34169839f0a521e54523805d0906000c16c8033005a02346da84c1174500b600784832fc60b64198800f089e))) (q (ReplayFast.packedGroup 5 0x3e1668529084e38d40a8400d8072002c0be8335073e1a54027802d007e00ec98888a510b200341c380291522075a006c2cd089214a40478427041a0352002c03b004a60fc0268005001d0026198800b000e1a540da80b101260d1c04e4007854a001c06b840b081a0142003c007053a039c0e4800d0c420022006c00b039617b462b95d305860a42004c033053a02fc073896100160b4c03585410012061c05d4007801a030405f8a270016001c0638073014e036a007c07d0b5e011a006ca27017e0cd41988621001a003c16180a10042131404480810169003e19a800d0586289c05f840d001601bc06f80730169003619a83b9053a0174513800b0a52003409b8595089d0036166829d017e002c1c585ef066a0e7c19880410dbe0122005c0a3176a0034005801d0026007c072800f00220a6c00b8950801f004c005800d003a007c0648623001e074c1658023147a0a6c02c802a8027002c006801d0c52188c00984cf09be00bc013801d0c4618a426784df005e14a404280350a6e021a017c7ef0e36211c04c95628027002c006801d0026074c0118027853639444a84023801e042c1694013801e00c4169400d8016004c006801105360374032801787420682008c7ef001618a431180d30532022c04d858f04961604038844109de010c00881dd0936330c683971119f100361db822b001a0a6c06e80171f42019200bc29b076e0b0402a8023002e2da2011c0530536188c02580b10c6d003631180d30532023404d8151049602b4021800c8027002c01180130536009c7288064804f004c01381a100c9009e2a08440802718a4311826d0c1214a414c8027006a04fc29b802f0366164c2208013099d00be1668e05005e28e419840358c1209b402d805f16ea02b4009c7270086004c43a80110d9602041108090804f0e7c311871b018a00c419283152ac6164c03b82cc80470edc1cf80f5071e08ac013829b004602a416080311f4202dcbc88951031601e405980c309de0792011c00f00460b32018c0bd019a1f2a013c00f073e002c14c81d301720b04011c08f0891002e0058023054a1824294805d0c42189c09f861305a61bf437b832b004e003c57e83810fde13e2005c38f00460e7c1db82a50a520174310813f00fe002c00782cd054e05dc018805300aa039406580570c6e074c2d68751060a02bc2778d0b03ba2fe41b68cdc8063003c16681771afa0a941db839f01ea025405285c5006209d43a8832500e900c600782cd011e13bc4af8031089a01e405980cf018615241004031801e00940278035002a00ec988803d0061002e152802300ba04fc30480830016) (q (ReplayFast.packedGroup 3 0x67414d40018016001c0008159013e039a000ca27000e001406080ab0002020406980ac800300e419a83b912ea002c01f803b0002025c06881b0800b0024513800715260004002829b00ca258405a80af0101001619a83b9073e25d4198800b02fa00340228005003500363048018800b002c02280810ac61c1c0574001866a0b1c7098a93009e088401d8001000a00dc26283dd114a4b9c071843f002a39bc1fb84512ca200a2004ca27000e09b40058335073e00340b7804b05360b343018009039e113a006c33507720e7c4ba800b0d2a05f401c800d001e195cbff82c300c601cc06780b301861f6403d891d0101) (ReplayFast.packedGroup 1 0x10016019c00140018002001402180ac800b00140348001008604fc03640058002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38173 : (runProg 6 (evenMask 217) (s38173,get4 s38173 0) p38173).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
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
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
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
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h32 h34 h36 h76 h82 h86 h88 h90 h92 h98 h100 h102 h104 h106
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s38173 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3321,(R Z6866 u104 104),(R u1 Z3 1)⟩,⟨(R u79 Z747 79),Z4238,(R Z7617 u104 104),(R u79 Z747 79)⟩,⟨(R u36 Z1824 36),(R Z5145 u32 32),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2623 113),Z6110,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3557,(R Z7091 u88 88),(R Z190 u100 100)⟩,⟨Z980,Z4630,Z7808,Z980⟩,⟨Z2050,Z5442,Z2050,Z2050⟩,⟨(R u102 (R u86 Z2799 86) 102),Z6334,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩⟩,⟨⟨Z366,Z3745,(R (R Z7212 u82 82) u88 88),Z366⟩,⟨(R Z1205 u22 22),Z4780,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2252,(R Z5729 u32 32),Z2252,Z2252⟩,⟨(R Z3012 u106 106),Z6592,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z587,(R Z4006 u32 32),(R (R Z7399 u88 88) u92 92),Z587⟩,⟨Z1491,(R Z4935 u76 76),Z1491,Z1491⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5869,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3196,Z6746,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3412,(R Z6884 u82 82),(R u65 Z27 65)⟩,⟨(R u79 Z787 79),Z4366,(R (R Z7667 u92 92) u104 104),(R u79 Z787 79)⟩,⟨Z1871,Z5209,Z1871,Z1871⟩,⟨Z2680,Z6162,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z237 65),Z3613,Z7124,(R u65 Z237 65)⟩,⟨(R (R Z1020 u82 82) u92 92),(R Z4668 u106 106),Z7836,(R (R Z1020 u82 82) u92 92)⟩,⟨(R u34 Z2138 34),Z5485,(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨(R u127 Z2852 127),(R Z6379 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z406,Z3811,(R Z7260 u82 82),Z406⟩,⟨Z1287,Z4834,Z1287,Z1287⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),(R Z5745 u32 32),(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨(R u127 Z3061 127),(R Z6642 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4048,(R Z7473 u104 104),(R u79 Z657 79)⟩,⟨(R u90 Z1532 90),(R (R Z5006 u32 32) u76 76),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R Z2504 u104 104),(R Z5963 u82 82),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3219,Z6768,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3460,(R (R Z6975 u92 92) u104 104),(R u34 (R u1 Z44 1) 34)⟩,⟨(R Z887 u22 22),Z4484,(R Z7687 u92 92),(R Z887 u22 22)⟩,⟨(R u102 Z1960 102),Z5256,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u49 Z2719 49),(R Z6211 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u102 Z286 102),Z3666,Z7158,(R u102 Z286 102)⟩,⟨(R u86 Z1110 86),Z4712,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u34 Z2154 34),(R Z5600 u32 32),(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R Z2907 u88 88),Z6438,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z459,Z3848,(R Z7286 u82 82),Z459⟩,⟨Z1364,Z4880,Z1364,Z1364⟩,⟨Z2343,Z5831,Z2343,Z2343⟩,⟨Z3105,Z6675,Z3105,Z3105⟩⟩,⟨⟨Z703,(R Z4112 u76 76),(R Z7517 u88 88),Z703⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5045 u76 76),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2532 113),Z6016,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3249 127),(R Z6803 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3510,(R Z7049 u82 82),(R u65 Z126 65)⟩,⟨Z961,(R Z4532 u32 32),(R Z7779 u104 104),Z961⟩,⟨Z2019,(R Z5295 u106 106),Z2019,Z2019⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6267 u104 104),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u15 Z318 15),Z3706,(R Z7183 u82 82),(R u15 Z318 15)⟩,⟨Z1153,(R Z4747 u76 76),Z1153,Z1153⟩,⟨Z2229,(R Z5658 u32 32),Z2229,Z2229⟩,⟨(R u113 Z2955 113),(R Z6490 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z513 15),Z3880,(R Z7318 u88 88),(R u15 Z513 15)⟩,⟨(R Z1418 u26 26),Z4901,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R Z2370 u38 38),(R Z5849 u106 106),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3140 63),(R Z6714 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z722,Z4170,(R Z7553 u88 88),Z722⟩,⟨(R u36 Z1770 36),Z5070,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2548 49),Z6067,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3270 63),Z6834,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3325,Z6870,(R u1 Z8 1)⟩,⟨(R u79 Z751 79),Z4245,(R Z7639 u92 92),(R u79 Z751 79)⟩,⟨(R u36 Z1828 36),Z5168,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2634 113),Z6127,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z194,Z3575,(R Z7109 u92 92),Z194⟩,⟨Z984,Z4640,(R Z7821 u104 104),Z984⟩,⟨(R Z2104 u33 33),Z5452,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u63 Z2814 63),Z6346,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z375,Z3759,(R (R Z7227 u82 82) u92 92),Z375⟩,⟨(R Z1256 u26 26),Z4800,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u36 Z2256 36),(R (R Z5733 u32 32) u106 106),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u63 Z3024 63),Z6610,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z591,(R Z4022 u106 106),Z7419,Z591⟩,⟨Z1496,(R (R Z4955 u32 32) u76 76),Z1496,Z1496⟩,⟨Z2454,Z5883,Z2454,Z2454⟩,⟨Z3200,(R (R Z6752 u82 82) u92 92),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3432,Z6900,(R u65 Z31 65)⟩,⟨(R u79 Z794 79),(R Z4426 u32 32),(R (R Z7672 u92 92) u104 104),(R u79 Z794 79)⟩,⟨(R (R Z1893 u33 33) u38 38),Z5218,(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨Z2688,(R Z6174 u82 82),Z2688,Z2688⟩⟩,⟨⟨Z247,Z3635,Z7140,Z247⟩,⟨Z1037,Z4682,Z7843,Z1037⟩,⟨Z2142,(R Z5491 u106 106),Z2142,Z2142⟩,⟨Z2871,(R Z6387 u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u1 Z420 1),Z3817,(R Z7267 u82 82),(R u1 Z420 1)⟩,⟨(R u90 Z1333 90),Z4846,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2300,(R Z5749 u32 32),Z2300,Z2300⟩,⟨Z3075,(R Z6651 u104 104),Z3075,Z3075⟩⟩,⟨⟨Z669,(R Z4072 u76 76),(R Z7496 u88 88),Z669⟩,⟨Z1536,(R (R Z5010 u32 32) u76 76),Z1536,Z1536⟩,⟨(R u49 Z2511 49),Z5986,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3224,(R Z6779 u88 88),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3465,Z7006,(R u65 Z66 65)⟩,⟨Z922,Z4496,(R Z7705 u104 104),Z922⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u104 104),(R Z5263 u32 32),(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R u102 (R Z1973 u98 98) 102) u104 104)⟩,⟨(R u113 Z2733 113),(R Z6222 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u86 Z290 86),Z3682,Z7162,(R u86 Z290 86)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z4724,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2189,(R Z5604 u32 32),Z2189,Z2189⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z6450 u92 92),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨Z470,Z3860,(R Z7292 u82 82),Z470⟩,⟨Z1382,(R Z4885 u106 106),Z1382,Z1382⟩,⟨Z2348,Z5835,Z2348,Z2348⟩,⟨Z3114,Z6683,Z3114,Z3114⟩⟩,⟨⟨Z709,Z4122,(R Z7534 u88 88),Z709⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5050 u76 76),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2536 113),Z6023,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3254 127),(R Z6818 u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3522,Z7057,(R u65 Z130 65)⟩,⟨Z967,(R Z4540 u32 32),Z7783,Z967⟩,⟨(R Z2027 u104 104),Z5307,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2781,Z6278,Z2781,Z2781⟩⟩,⟨⟨(R u79 Z334 79),Z3718,(R Z7191 u82 82),(R u79 Z334 79)⟩,⟨Z1168,Z4751,Z1168,Z1168⟩,⟨Z2238,(R Z5662 u32 32),Z2238,Z2238⟩,⟨Z2965,Z6514,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z524 15),Z3885,Z7344,(R u15 Z524 15)⟩,⟨Z1464,(R (R Z4910 u32 32) u76 76),Z1464,Z1464⟩,⟨(R u102 Z2382 102),Z5854,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3154 127),Z6728,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4180,(R Z7557 u88 88),(R u15 Z730 15)⟩,⟨Z1808,(R Z5091 u32 32),Z1808,Z1808⟩,⟨(R u113 Z2568 113),Z6079,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3293 127),Z6848,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3372,Z6875,(R u65 Z19 65)⟩,⟨Z758,Z4322,(R (R Z7653 u92 92) u104 104),Z758⟩,⟨(R u36 (R u34 Z1832 34) 36),(R Z5177 u106 106),(R u36 (R u34 Z1832 34) 36),(R u36 (R u34 Z1832 34) 36)⟩,⟨Z2647,Z6146,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z207 1),Z3585,(R Z7114 u92 92),(R u1 Z207 1)⟩,⟨Z988,Z4648,(R Z7825 u104 104),Z988⟩,⟨(R Z2109 u33 33),(R Z5458 u32 32),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u127 Z2834 127),(R Z6358 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z380,Z3763,(R (R Z7233 u82 82) u92 92),Z380⟩,⟨(R u90 Z1262 90),Z4807,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u36 Z2260 36),(R (R Z5737 u32 32) u106 106),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R u63 Z3036 63),Z6627,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4030,Z7440,(R u15 Z621 15)⟩,⟨Z1510,(R Z4964 u76 76),Z1510,Z1510⟩,⟨Z2478,Z5931,Z2478,Z2478⟩,⟨Z3209,(R Z6758 u82 82),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3437,(R Z6911 u82 82),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4442 u106 106),(R Z7677 u92 92),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1899 102),(R Z5236 u32 32),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2696 u100 100),(R Z6190 u82 82),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3642,Z7144,(R (R Z272 u22 22) u38 38)⟩,⟨(R u86 Z1051 86),Z4690,Z7850,(R u86 Z1051 86)⟩,⟨Z2146,Z5504,Z2146,Z2146⟩,⟨Z2878,(R Z6399 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z440 65),Z3828,(R (R Z7275 u82 82) u104 104),(R u65 Z440 65)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),(R Z4854 u32 32),(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨Z2327,(R Z5818 u106 106),Z2327,Z2327⟩,⟨Z3091,Z6659,Z3091,Z3091⟩⟩,⟨⟨Z690,(R (R Z4080 u32 32) u76 76),(R (R (R Z7505 u88 88) u92 92) u104 104),Z690⟩,⟨(R u86 Z1540 86),(R (R Z5036 u76 76) u106 106),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 (R Z2524 u33 33) 49),(R Z6002 u104 104),(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨Z3229,(R Z6793 u88 88),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3491,Z7027,(R u1 Z92 1)⟩,⟨Z940,Z4504,(R Z7715 u104 104),Z940⟩,⟨Z1977,(R Z5267 u32 32),Z1977,Z1977⟩,⟨(R u113 Z2744 113),(R Z6231 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z300,Z3688,Z7168,Z300⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z4734 u76 76),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2211,(R Z5633 u106 106),Z2211,Z2211⟩,⟨(R u49 Z2927 49),(R Z6470 u92 92),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z482 u26 26),Z3868,(R Z7307 u88 88),(R Z482 u26 26)⟩,⟨(R Z1390 u92 92),Z4889,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2354,(R Z5840 u106 106),Z2354,Z2354⟩,⟨(R Z3121 u92 92),Z6691,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z714,Z4140,(R Z7541 u88 88),Z714⟩,⟨(R Z1656 u88 88),(R Z5054 u76 76),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2540 113),(R Z6034 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3260 127),(R Z6824 u92 92),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z158,Z3540,(R Z7075 u104 104),Z158⟩,⟨Z972,(R Z4546 u32 32),Z7790,Z972⟩,⟨(R u36 Z2036 36),Z5311,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u102 (R u86 Z2789 86) 102),Z6291,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩⟩,⟨⟨(R u79 Z343 79),Z3726,(R (R (R Z7203 u82 82) u88 88) u92 92),(R u79 Z343 79)⟩,⟨(R Z1180 u88 88),Z4764,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2243,(R Z5690 u106 106),Z2243,Z2243⟩,⟨(R Z2989 u26 26),(R Z6576 u104 104),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z555 79),Z3980,Z7375,(R u79 Z555 79)⟩,⟨Z1470,(R Z4920 u76 76),Z1470,Z1470⟩,⟨Z2390,Z5858,Z2390,Z2390⟩,⟨(R u127 Z3165 127),(R Z6736 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4193,(R Z7562 u88 88),(R u15 Z735 15)⟩,⟨(R Z1814 u100 100),(R Z5116 u32 32),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2597 49),Z6090,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3297 127),Z6852,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3392,Z6879,(R u65 Z23 65)⟩,⟨(R u15 Z763 15),Z4354,(R Z7658 u92 92),(R u15 Z763 15)⟩,⟨(R u36 Z1836 36),Z5185,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u36 Z2666 36),Z6154,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u65 Z226 65),Z3593,Z7120,(R u65 Z226 65)⟩,⟨Z1006,(R Z4658 u106 106),(R Z7829 u104 104),Z1006⟩,⟨(R Z2130 u106 106),(R Z5462 u32 32),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z2846 127),(R Z6371 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3773,(R (R Z7237 u82 82) u92 92),(R (R Z402 u88 88) u104 104)⟩,⟨(R u90 Z1268 90),Z4812,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2274,(R Z5741 u32 32),Z2274,Z2274⟩,⟨(R u127 Z3050 127),(R Z6635 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4038,(R Z7469 u104 104),(R u79 Z646 79)⟩,⟨(R u90 Z1527 90),(R (R Z4991 u32 32) u76 76),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2496,Z5951,Z2496,Z2496⟩,⟨Z3214,(R Z6762 u82 82),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3454,(R (R Z6952 u88 88) u104 104),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4468,(R Z7681 u92 92),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1906 102),Z5244,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2700,(R Z6203 u82 82),Z2700,Z2700⟩⟩,⟨⟨(R u102 Z277 102),Z3654,(R Z7153 u104 104),(R u102 Z277 102)⟩,⟨(R u86 Z1058 86),Z4698,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u34 Z2150 34),Z5508,(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨Z2884,Z6426,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z449 65),Z3832,(R Z7282 u82 82),(R u65 Z449 65)⟩,⟨Z1343,(R Z4858 u32 32),Z1343,Z1343⟩,⟨Z2331,Z5823,Z2331,Z2331⟩,⟨Z3096,Z6667,Z3096,Z3096⟩⟩,⟨⟨Z694,(R Z4098 u76 76),(R (R Z7509 u88 88) u92 92),Z694⟩,⟨(R u90 (R u86 Z1544 86) 90),(R (R Z5040 u76 76) u106 106),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u113 Z2528 113),Z6011,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3241 63),(R (R Z6799 u88 88) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3498,(R Z7042 u82 82),(R u65 Z115 65)⟩,⟨Z950,(R Z4524 u32 32),Z7770,Z950⟩,⟨Z2001,Z5289,Z2001,Z2001⟩,⟨Z2755,(R Z6246 u92 92),Z2755,Z2755⟩⟩,⟨⟨(R u15 Z309 15),Z3699,(R (R Z7174 u82 82) u88 88),(R u15 Z309 15)⟩,⟨Z1132,(R (R Z4740 u32 32) u76 76),Z1132,Z1132⟩,⟨Z2218,Z5647,Z2218,Z2218⟩,⟨(R u113 Z2946 113),(R Z6477 u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u90 Z491 90),Z3876,(R Z7314 u88 88),(R u90 Z491 90)⟩,⟨Z1403,Z4897,Z1403,Z1403⟩,⟨Z2361,(R Z5845 u106 106),Z2361,Z2361⟩,⟨(R u63 Z3126 63),Z6706,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z718,Z4160,(R (R Z7549 u88 88) u104 104),Z718⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5065,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 (R u34 Z2544 34) 49),(R Z6046 u88 88),(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨(R u63 Z3265 63),(R Z6828 u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z173,Z3547,(R Z7086 u88 88),Z173⟩,⟨Z976,(R Z4622 u106 106),(R Z7798 u104 104),Z976⟩,⟨Z2040,(R Z5436 u106 106),Z2040,Z2040⟩,⟨(R u86 Z2794 86),(R Z6323 u104 104),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨Z353,Z3738,(R (R (R Z7208 u82 82) u88 88) u104 104),Z353⟩,⟨Z1192,Z4772,Z1192,Z1192⟩,⟨Z2248,(R (R Z5725 u32 32) u106 106),Z2248,Z2248⟩,⟨(R u90 Z2998 90),Z6587,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z579,Z3998,(R Z7382 u104 104),Z579⟩,⟨Z1480,(R (R Z4926 u32 32) u76 76),Z1480,Z1480⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5865,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3182,Z6742,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z743 79),(R Z4210 u32 32),(R Z7566 u88 88),(R u79 Z743 79)⟩,⟨(R u36 (R u34 Z1820 34) 36),(R (R Z5141 u32 32) u106 106),(R u36 (R u34 Z1820 34) 36),(R u36 (R u34 Z1820 34) 36)⟩,⟨(R u49 Z2609 49),(R Z6102 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3316,(R Z6856 u104 104),Z3316,Z3316⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3322,(R Z6867 u104 104),(R u1 Z4 1)⟩,⟨(R u79 Z748 79),Z4240,Z7631,(R u79 Z748 79)⟩,⟨(R u36 Z1825 36),(R Z5146 u32 32),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2624 113),(R Z6114 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3559,(R Z7093 u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨Z981,Z4634,Z7811,Z981⟩,⟨(R Z2054 u38 38),(R Z5443 u32 32),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2806,Z6338,Z2806,Z2806⟩⟩,⟨⟨Z369,Z3746,(R (R Z7213 u82 82) u88 88),Z369⟩,⟨(R (R Z1208 u22 22) u32 32),Z4781,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R u36 Z2253 36),(R Z5730 u32 32),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3018,Z6595,Z3018,Z3018⟩⟩,⟨⟨Z588,(R Z4008 u32 32),(R (R Z7404 u88 88) u104 104),Z588⟩,⟨Z1493,(R Z4936 u76 76),Z1493,Z1493⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5870,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3197,Z6747,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3417,(R Z6889 u92 92),(R u65 Z28 65)⟩,⟨(R u79 Z788 79),Z4422,(R (R Z7668 u92 92) u104 104),(R u79 Z788 79)⟩,⟨Z1885,Z5210,Z1885,Z1885⟩,⟨Z2682,Z6166,Z2682,Z2682⟩⟩,⟨⟨(R u65 Z238 65),Z3620,Z7125,(R u65 Z238 65)⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z4672 u106 106),Z7838,(R (R Z1021 u88 88) u92 92)⟩,⟨Z2139,Z5486,Z2139,Z2139⟩,⟨Z2855,(R Z6382 u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z408 1),Z3813,(R Z7262 u82 82),(R u1 Z408 1)⟩,⟨(R u90 Z1320 90),Z4835,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z5746 u32 32),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R u127 Z3062 127),(R Z6643 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4052 u76 76),Z7485,(R u79 Z658 79)⟩,⟨(R u90 Z1533 90),(R (R Z5007 u32 32) u76 76),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2505 u104 104),Z5966,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3220,Z6770,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3462,(R Z6977 u92 92),(R u34 (R u1 Z45 1) 34)⟩,⟨(R Z888 u26 26),(R Z4486 u106 106),(R Z7698 u104 104),(R Z888 u26 26)⟩,⟨(R u102 Z1970 102),(R Z5260 u32 32),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2727 113),(R Z6214 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u86 Z287 86),Z3668,Z7159,(R u86 Z287 86)⟩,⟨(R u86 Z1111 86),Z4714,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2155,(R (R Z5601 u32 32) u106 106),Z2155,Z2155⟩,⟨(R (R Z2908 u88 88) u104 104),Z6439,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z460,Z3849,(R Z7289 u82 82),Z460⟩,⟨Z1366,Z4881,Z1366,Z1366⟩,⟨Z2344,Z5832,Z2344,Z2344⟩,⟨Z3108,Z6679,Z3108,Z3108⟩⟩,⟨⟨Z704,(R Z4114 u76 76),(R Z7518 u88 88),Z704⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5047 u76 76),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2533 113),Z6018,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3250 127),(R Z6804 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3517,(R Z7050 u82 82),(R u65 Z127 65)⟩,⟨Z964,(R Z4534 u32 32),(R Z7780 u104 104),Z964⟩,⟨Z2022,(R Z5297 u106 106),Z2022,Z2022⟩,⟨(R (R Z2777 u22 22) u38 38),Z6270,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u15 Z320 15),Z3707,(R Z7185 u82 82),(R u15 Z320 15)⟩,⟨Z1154,(R Z4748 u76 76),Z1154,Z1154⟩,⟨Z2230,(R Z5659 u32 32),Z2230,Z2230⟩,⟨(R u113 Z2956 113),(R Z6491 u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z517 15),Z3881,(R (R Z7336 u92 92) u104 104),(R u15 Z517 15)⟩,⟨(R (R Z1420 u26 26) u32 32),Z4902,(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R u102 Z2376 102),(R Z5850 u106 106),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3151 127),(R Z6719 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z723,Z4172,(R Z7554 u88 88),Z723⟩,⟨(R u36 Z1771 36),Z5071,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u49 (R u34 Z2549 34) 49),Z6070,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨(R u63 Z3272 63),Z6835,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3326,Z6871,(R u1 Z9 1)⟩,⟨(R u79 Z752 79),Z4250,(R Z7640 u92 92),(R u79 Z752 79)⟩,⟨(R u36 (R u34 Z1829 34) 36),(R Z5173 u106 106),(R u36 (R u34 Z1829 34) 36),(R u36 (R u34 Z1829 34) 36)⟩,⟨(R u113 Z2635 113),Z6135,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3578,(R (R Z7111 u92 92) u104 104),(R u1 Z195 1)⟩,⟨Z985,Z4642,(R Z7822 u104 104),Z985⟩,⟨(R Z2105 u33 33),Z5453,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u63 Z2815 63),Z6347,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z377,Z3760,(R (R Z7229 u82 82) u92 92),Z377⟩,⟨(R Z1257 u26 26),Z4801,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u36 Z2257 36),(R (R Z5734 u32 32) u106 106),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R u63 Z3025 63),Z6611,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z618,(R Z4024 u106 106),(R Z7425 u92 92),Z618⟩,⟨Z1497,(R (R Z4959 u76 76) u106 106),Z1497,Z1497⟩,⟨Z2475,Z5891,Z2475,Z2475⟩,⟨Z3201,(R Z6753 u82 82),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3433,(R (R Z6903 u82 82) u88 88),(R u65 Z32 65)⟩,⟨(R Z810 u76 76),(R Z4428 u32 32),(R Z7673 u92 92),(R Z810 u76 76)⟩,⟨(R (R Z1894 u33 33) u38 38),Z5219,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨Z2691,(R (R Z6178 u82 82) u88 88),Z2691,Z2691⟩⟩,⟨⟨Z249,Z3637,Z7141,Z249⟩,⟨Z1038,Z4684,Z7844,Z1038⟩,⟨Z2143,(R Z5492 u106 106),Z2143,Z2143⟩,⟨Z2872,(R Z6390 u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u1 Z426 1),Z3823,(R (R Z7272 u82 82) u104 104),(R u1 Z426 1)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),(R Z4851 u32 32),(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨Z2318,(R Z5750 u32 32),Z2318,Z2318⟩,⟨Z3085,Z6654,Z3085,Z3085⟩⟩,⟨⟨Z671,(R Z4076 u76 76),(R (R Z7501 u88 88) u92 92),Z671⟩,⟨(R u90 (R u86 Z1537 86) 90),(R (R Z5011 u32 32) u76 76),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u49 Z2514 49),Z5994,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3225,(R Z6781 u92 92),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3467,(R Z7017 u104 104),(R (R Z87 u82 82) u98 98)⟩,⟨Z935,Z4498,Z7707,Z935⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z5264 u32 32),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u113 Z2738 113),(R Z6226 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3683,Z7163,(R u102 Z291 102)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),Z4726,(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2203,(R Z5605 u32 32),Z2203,Z2203⟩,⟨Z2912,(R Z6459 u92 92),Z2912,Z2912⟩⟩,⟨⟨Z472,Z3861,(R Z7293 u88 88),Z472⟩,⟨Z1387,(R Z4886 u106 106),Z1387,Z1387⟩,⟨Z2349,Z5836,Z2349,Z2349⟩,⟨Z3118,Z6686,Z3118,Z3118⟩⟩,⟨⟨Z710,Z4124,(R Z7536 u88 88),Z710⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5051 u76 76),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2537 113),Z6027,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3256 127),(R Z6820 u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨Z139,Z3524,(R Z7061 u104 104),Z139⟩,⟨Z969,(R Z4542 u32 32),Z7787,Z969⟩,⟨(R Z2028 u104 104),Z5308,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u102 Z2782 102),Z6282,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u79 Z335 79),Z3719,(R (R Z7195 u82 82) u104 104),(R u79 Z335 79)⟩,⟨(R Z1176 u88 88),Z4753,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2240,Z5683,Z2240,Z2240⟩,⟨Z2971,Z6571,Z2971,Z2971⟩⟩,⟨⟨(R u15 Z531 15),Z3886,Z7345,(R u15 Z531 15)⟩,⟨Z1465,(R (R Z4914 u76 76) u106 106),Z1465,Z1465⟩,⟨(R u102 Z2383 102),Z5855,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3162 127),Z6730,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4184,(R Z7558 u88 88),(R u15 Z731 15)⟩,⟨Z1809,Z5098,Z1809,Z1809⟩,⟨(R u113 Z2569 113),Z6082,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3294 127),(R Z6849 u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3375,Z6876,(R u65 Z20 65)⟩,⟨(R u15 Z759 15),(R Z4325 u32 32),(R Z7655 u92 92),(R u15 Z759 15)⟩,⟨(R u36 (R u34 Z1833 34) 36),Z5178,(R u36 (R u34 Z1833 34) 36),(R u36 (R u34 Z1833 34) 36)⟩,⟨Z2658,Z6147,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z213 1),Z3587,(R Z7115 u92 92),(R u1 Z213 1)⟩,⟨Z989,(R Z4650 u106 106),(R Z7826 u104 104),Z989⟩,⟨Z2121,(R Z5459 u32 32),Z2121,Z2121⟩,⟨(R u127 Z2837 127),(R Z6366 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z390,Z3764,(R (R Z7234 u82 82) u92 92),Z390⟩,⟨(R u90 Z1264 90),Z4809,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2261,(R Z5738 u32 32),Z2261,Z2261⟩,⟨(R u63 Z3037 63),(R Z6630 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4032,(R Z7454 u104 104),(R u15 Z622 15)⟩,⟨(R (R (R Z1521 u22 22) u26 26) u32 32),(R Z4965 u76 76),(R (R (R Z1521 u22 22) u26 26) u32 32),(R (R (R Z1521 u22 22) u26 26) u32 32)⟩,⟨Z2479,Z5935,Z2479,Z2479⟩,⟨Z3210,(R Z6759 u82 82),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3439,(R Z6912 u82 82),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4456,(R Z7678 u92 92),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1900 102),Z5239,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2697 u100 100),(R Z6198 u82 82),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3644,Z7147,(R (R Z273 u22 22) u38 38)⟩,⟨(R u86 Z1052 86),Z4692,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u34 Z2147 34),Z5505,(R u34 Z2147 34),(R u34 Z2147 34)⟩,⟨Z2880,(R Z6402 u92 92),Z2880,Z2880⟩⟩,⟨⟨(R u65 Z441 65),Z3829,(R (R Z7276 u82 82) u104 104),(R u65 Z441 65)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z4855 u32 32),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2328,(R Z5819 u106 106),Z2328,Z2328⟩,⟨Z3092,Z6662,Z3092,Z3092⟩⟩,⟨⟨Z691,(R Z4092 u76 76),(R (R Z7506 u88 88) u92 92),Z691⟩,⟨(R u86 Z1541 86),(R (R Z5037 u76 76) u106 106),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2525 113),(R Z6003 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3235 63),(R (R Z6794 u88 88) u92 92),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3493,Z7033,(R u1 Z100 1)⟩,⟨Z941,Z4510,(R Z7716 u104 104),Z941⟩,⟨Z1978,Z5286,Z1978,Z1978⟩,⟨(R u113 Z2745 113),Z6234,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3690,Z7169,(R u15 Z302 15)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),(R Z4736 u76 76),(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2212,(R Z5635 u106 106),Z2212,Z2212⟩,⟨(R u49 Z2932 49),(R Z6471 u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z483 u26 26),Z3873,(R (R Z7308 u88 88) u92 92),(R Z483 u26 26)⟩,⟨(R Z1392 u92 92),Z4890,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2355,(R Z5841 u106 106),Z2355,Z2355⟩,⟨(R Z3122 u92 92),Z6698,(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨Z715,Z4142,(R (R Z7546 u88 88) u104 104),Z715⟩,⟨(R (R Z1657 u88 88) u92 92),Z5058,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨Z2541,(R Z6035 u82 82),Z2541,Z2541⟩,⟨(R u127 Z3261 127),(R Z6825 u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3542,Z7081,(R u36 Z159 36)⟩,⟨Z973,(R Z4548 u32 32),Z7792,Z973⟩,⟨(R u36 Z2037 36),Z5312,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u102 Z2791 102),(R Z6294 u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u79 Z344 79),Z3729,(R (R Z7204 u82 82) u88 88),(R u79 Z344 79)⟩,⟨Z1181,Z4765,Z1181,Z1181⟩,⟨(R u36 Z2244 36),Z5694,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R Z2990 u26 26),Z6579,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z556 79),Z3982,(R Z7378 u104 104),(R u79 Z556 79)⟩,⟨Z1471,(R Z4922 u76 76),Z1471,Z1471⟩,⟨(R u102 Z2394 102),Z5859,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3166 127),Z6737,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4206,(R Z7563 u88 88),(R u15 Z737 15)⟩,⟨(R Z1815 u100 100),Z5122,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2598 49),Z6091,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3298 127),Z6853,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3394,Z6880,(R u65 Z24 65)⟩,⟨(R u15 Z765 15),Z4357,(R Z7659 u92 92),(R u15 Z765 15)⟩,⟨(R u36 Z1837 36),Z5186,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u36 Z2667 36),Z6155,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u65 Z227 65),Z3595,(R Z7121 u104 104),(R u65 Z227 65)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),(R Z4660 u106 106),(R Z7831 u104 104),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨(R Z2131 u106 106),(R Z5463 u32 32),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z2847 127),(R (R Z6374 u88 88) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3774,(R (R Z7241 u82 82) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 Z1271 90),(R Z4827 u32 32),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R (R Z2289 u100 100) u106 106),(R Z5742 u32 32),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R u127 Z3051 127),(R Z6636 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4040,(R Z7470 u104 104),(R u79 Z647 79)⟩,⟨(R u86 Z1528 86),(R (R Z4995 u76 76) u106 106),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2499,Z5954,Z2499,Z2499⟩,⟨Z3215,(R Z6763 u82 82),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3455,(R Z6954 u88 88),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4470 u32 32),(R Z7683 u92 92),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1923,(R Z5247 u32 32),Z1923,Z1923⟩,⟨(R u49 Z2705 49),(R (R Z6206 u82 82) u104 104),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u86 Z281 86),Z3656,(R Z7154 u104 104),(R u86 Z281 86)⟩,⟨(R u86 Z1059 86),Z4706,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u34 Z2151 34),(R Z5587 u32 32),(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨Z2886,Z6430,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z450 65),Z3842,(R Z7283 u82 82),(R u65 Z450 65)⟩,⟨Z1344,(R Z4876 u106 106),Z1344,Z1344⟩,⟨Z2338,Z5824,Z2338,Z2338⟩,⟨Z3097,Z6670,Z3097,Z3097⟩⟩,⟨⟨Z695,(R Z4100 u76 76),(R (R Z7510 u88 88) u92 92),Z695⟩,⟨(R u86 Z1546 86),(R (R Z5041 u76 76) u106 106),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2529 113),Z6012,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3242 63),(R Z6800 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3500,(R (R Z7046 u82 82) u104 104),(R u65 Z116 65)⟩,⟨Z951,(R (R Z4526 u32 32) u106 106),(R Z7776 u104 104),Z951⟩,⟨Z2002,Z5290,Z2002,Z2002⟩,⟨Z2764,Z6250,Z2764,Z2764⟩⟩,⟨⟨(R u15 Z314 15),Z3701,(R (R Z7176 u82 82) u92 92),(R u15 Z314 15)⟩,⟨Z1133,(R Z4743 u76 76),Z1133,Z1133⟩,⟨Z2219,(R Z5655 u32 32),Z2219,Z2219⟩,⟨(R u113 Z2947 113),(R Z6479 u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u90 Z502 90),Z3877,(R Z7315 u88 88),(R u90 Z502 90)⟩,⟨Z1404,Z4898,Z1404,Z1404⟩,⟨Z2364,(R Z5846 u106 106),Z2364,Z2364⟩,⟨(R u63 Z3127 63),Z6707,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z719,(R Z4162 u106 106),(R (R Z7550 u88 88) u104 104),Z719⟩,⟨(R u36 (R u34 Z1726 34) 36),(R Z5066 u106 106),(R u36 (R u34 Z1726 34) 36),(R u36 (R u34 Z1726 34) 36)⟩,⟨(R u49 Z2545 49),Z6050,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3266 63),Z6830,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z179,Z3550,(R (R Z7088 u88 88) u104 104),Z179⟩,⟨Z977,(R Z4624 u106 106),(R Z7801 u104 104),Z977⟩,⟨(R u36 Z2047 36),Z5439,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u102 (R u86 Z2795 86) 102),Z6326,(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩⟩,⟨⟨Z356,Z3739,(R (R Z7209 u82 82) u88 88),Z356⟩,⟨Z1201,(R Z4773 u32 32),Z1201,Z1201⟩,⟨Z2249,(R Z5726 u32 32),Z2249,Z2249⟩,⟨(R u90 Z3004 90),Z6588,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z580,Z4000,Z7387,Z580⟩,⟨Z1482,(R (R Z4930 u76 76) u106 106),Z1482,Z1482⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5866,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3188,Z6743,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z744 79),(R Z4212 u32 32),(R Z7598 u104 104),(R u79 Z744 79)⟩,⟨(R u36 (R u34 Z1821 34) 36),(R Z5142 u32 32),(R u36 (R u34 Z1821 34) 36),(R u36 (R u34 Z1821 34) 36)⟩,⟨(R u49 Z2610 49),(R Z6103 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3317,(R Z6863 u104 104),Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3323,(R Z6868 u104 104),(R u1 Z5 1)⟩,⟨(R u79 Z749 79),Z4242,(R Z7634 u92 92),(R u79 Z749 79)⟩,⟨(R u36 Z1826 36),(R Z5147 u32 32),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2632 113),Z6118,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3561,(R Z7094 u88 88),(R (R Z192 u76 76) u100 100)⟩,⟨Z982,Z4636,(R Z7818 u104 104),Z982⟩,⟨Z2083,Z5450,Z2083,Z2083⟩,⟨(R u63 Z2808 63),Z6339,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z372,Z3756,(R (R Z7214 u82 82) u88 88),Z372⟩,⟨Z1235,Z4782,Z1235,Z1235⟩,⟨Z2254,(R Z5731 u32 32),Z2254,Z2254⟩,⟨(R u63 Z3019 63),Z6599,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z589,Z4018,(R Z7406 u88 88),Z589⟩,⟨Z1494,(R Z4953 u76 76),Z1494,Z1494⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5872,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3198,(R Z6748 u82 82),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3418,Z6890,(R u65 Z29 65)⟩,⟨(R u79 Z792 79),Z4424,(R (R Z7670 u92 92) u104 104),(R u79 Z792 79)⟩,⟨Z1886,(R Z5211 u32 32),Z1886,Z1886⟩,⟨Z2684,Z6167,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z239 65),Z3632,Z7126,(R u65 Z239 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),Z4678,Z7839,(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨Z2140,(R Z5488 u106 106),Z2140,Z2140⟩,⟨Z2859,(R Z6383 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z414 1),Z3814,(R Z7264 u82 82),(R u1 Z414 1)⟩,⟨(R u90 Z1321 90),(R Z4838 u32 32),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u106 106),(R Z5747 u32 32),(R (R (R Z2294 u76 76) u100 100) u106 106),(R (R (R Z2294 u76 76) u100 100) u106 106)⟩,⟨(R u127 Z3063 127),(R Z6647 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4053 u76 76),(R (R Z7494 u88 88) u104 104),(R u79 Z659 79)⟩,⟨(R u86 Z1534 86),(R (R Z5008 u32 32) u76 76),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2509 49),(R Z5974 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3221,(R Z6772 u104 104),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3463,(R Z7002 u104 104),(R u65 Z62 65)⟩,⟨(R (R Z889 u22 22) u26 26),Z4490,Z7700,(R (R Z889 u22 22) u26 26)⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u104 104),(R (R Z5261 u32 32) u106 106),(R (R u102 (R Z1971 u98 98) 102) u104 104),(R (R u102 (R Z1971 u98 98) 102) u104 104)⟩,⟨(R u113 Z2731 113),(R Z6215 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u102 Z288 102),Z3670,Z7160,(R u102 Z288 102)⟩,⟨(R u86 Z1112 86),Z4718,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u34 Z2156 34),(R Z5602 u32 32),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R (R Z2909 u88 88) u104 104),Z6442,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z463,Z3854,(R Z7290 u82 82),Z463⟩,⟨Z1367,Z4882,Z1367,Z1367⟩,⟨Z2345,Z5833,Z2345,Z2345⟩,⟨Z3109,Z6680,Z3109,Z3109⟩⟩,⟨⟨Z707,(R Z4116 u76 76),(R (R Z7532 u88 88) u104 104),Z707⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5048 u76 76),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2534 113),Z6019,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3252 127),(R Z6805 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3519,(R Z7052 u82 82),(R u65 Z128 65)⟩,⟨Z965,(R Z4536 u32 32),(R Z7781 u104 104),Z965⟩,⟨(R Z2024 u104 104),Z5303,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6274,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z328 79),Z3715,(R Z7186 u82 82),(R u79 Z328 79)⟩,⟨Z1155,(R Z4749 u76 76),Z1155,Z1155⟩,⟨Z2236,(R Z5660 u32 32),Z2236,Z2236⟩,⟨(R u113 Z2958 113),(R Z6507 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z518 15),Z3882,(R Z7338 u92 92),(R u15 Z518 15)⟩,⟨Z1447,(R Z4904 u76 76),Z1447,Z1447⟩,⟨Z2377,(R Z5851 u106 106),Z2377,Z2377⟩,⟨(R u127 Z3152 127),Z6722,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4174,(R Z7555 u88 88),(R u15 Z726 15)⟩,⟨(R u36 Z1772 36),Z5072,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u49 Z2550 49),(R Z6075 u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3291 127),Z6836,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3327,Z6873,(R u1 Z12 1)⟩,⟨(R u79 Z754 79),Z4252,(R Z7641 u92 92),(R u79 Z754 79)⟩,⟨(R u36 (R u34 Z1830 34) 36),(R Z5174 u106 106),(R u36 (R u34 Z1830 34) 36),(R u36 (R u34 Z1830 34) 36)⟩,⟨(R u113 Z2636 113),(R Z6142 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3579,(R Z7112 u92 92),(R u1 Z200 1)⟩,⟨Z986,Z4644,(R Z7823 u104 104),Z986⟩,⟨(R Z2107 u33 33),(R Z5456 u32 32),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u63 Z2824 63),(R Z6350 u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z378,Z3761,(R (R (R Z7231 u82 82) u92 92) u104 104),Z378⟩,⟨(R Z1259 u26 26),(R Z4802 u32 32),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2258,(R (R Z5735 u32 32) u106 106),Z2258,Z2258⟩,⟨(R u63 Z3031 63),Z6618,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4026,(R Z7429 u92 92),(R u15 Z619 15)⟩,⟨Z1499,(R Z4962 u76 76),Z1499,Z1499⟩,⟨Z2476,Z5903,Z2476,Z2476⟩,⟨Z3203,(R Z6755 u82 82),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3434,(R Z6908 u82 82),(R u65 Z34 65)⟩,⟨Z811,Z4438,(R Z7674 u92 92),Z811⟩,⟨(R (R Z1896 u33 33) u38 38),Z5220,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R Z2694 u100 100),(R Z6182 u82 82),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3639,Z7142,(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1046 u22 22),Z4686,Z7845,(R Z1046 u22 22)⟩,⟨(R u34 Z2144 34),Z5499,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z2874,(R Z6395 u88 88),Z2874,Z2874⟩⟩,⟨⟨(R u65 Z434 65),Z3826,(R (R Z7273 u82 82) u104 104),(R u65 Z434 65)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R Z4852 u32 32) u106 106),(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨Z2319,(R Z5751 u32 32),Z2319,Z2319⟩,⟨Z3086,Z6655,Z3086,Z3086⟩⟩,⟨⟨Z688,(R (R Z4077 u32 32) u76 76),(R (R Z7503 u88 88) u92 92),Z688⟩,⟨(R u90 Z1538 90),(R Z5031 u76 76),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2515 49),Z5995,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3227,Z6784,Z3227,Z3227⟩⟩⟩,⟨⟨⟨Z88,Z3488,(R Z7019 u104 104),Z88⟩,⟨Z938,Z4500,(R Z7713 u104 104),Z938⟩,⟨(R u102 (R Z1975 u98 98) 102),(R Z5265 u32 32),(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨(R u113 Z2739 113),(R Z6227 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3684,Z7166,(R u102 (R u86 Z292 86) 102)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z4728,(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2204,(R Z5606 u32 32),Z2204,Z2204⟩,⟨(R u49 Z2920 49),(R (R Z6466 u92 92) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z474,Z3863,Z7303,Z474⟩,⟨(R Z1388 u92 92),(R Z4887 u106 106),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2351,(R Z5838 u106 106),Z2351,Z2351⟩,⟨(R Z3119 u92 92),Z6687,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z711,Z4130,(R Z7538 u88 88),Z711⟩,⟨(R (R Z1653 u88 88) u92 92),(R Z5052 u76 76),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u113 Z2538 113),Z6030,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3257 127),(R (R Z6822 u92 92) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z141,Z3525,Z7062,Z141⟩,⟨Z970,(R Z4544 u32 32),Z7788,Z970⟩,⟨Z2029,Z5309,Z2029,Z2029⟩,⟨(R u86 Z2783 86),Z6286,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u79 Z340 79),Z3721,(R Z7198 u82 82),(R u79 Z340 79)⟩,⟨(R Z1177 u88 88),(R Z4757 u32 32),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2241,(R Z5688 u106 106),Z2241,Z2241⟩,⟨Z2977,(R Z6574 u104 104),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z550 79),(R Z3930 u32 32),(R Z7346 u104 104),(R u79 Z550 79)⟩,⟨Z1468,(R Z4916 u76 76),Z1468,Z1468⟩,⟨(R u102 Z2388 102),Z5856,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3163 127),(R Z6731 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4186,(R Z7559 u88 88),(R u15 Z732 15)⟩,⟨(R Z1812 u100 100),Z5099,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2572 113),Z6083,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3295 127),Z6850,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3378,Z6877,(R u65 Z21 65)⟩,⟨(R u15 Z760 15),(R Z4326 u32 32),(R Z7656 u92 92),(R u15 Z760 15)⟩,⟨(R u36 (R u34 Z1834 34) 36),Z5179,(R u36 (R u34 Z1834 34) 36),(R u36 (R u34 Z1834 34) 36)⟩,⟨(R u36 Z2664 36),Z6150,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u65 Z221 65),Z3589,(R Z7117 u92 92),(R u65 Z221 65)⟩,⟨Z990,(R Z4652 u106 106),(R Z7827 u104 104),Z990⟩,⟨Z2122,(R Z5460 u32 32),Z2122,Z2122⟩,⟨(R u127 Z2840 127),(R Z6367 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z400 u88 88),Z3765,(R (R Z7235 u82 82) u92 92),(R Z400 u88 88)⟩,⟨(R u90 Z1265 90),Z4810,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u36 Z2262 36),(R Z5739 u32 32),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R u127 Z3045 127),(R Z6631 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4034,(R Z7461 u104 104),(R u15 Z634 15)⟩,⟨(R (R (R Z1522 u22 22) u26 26) u32 32),(R (R Z4980 u32 32) u76 76),(R (R (R Z1522 u22 22) u26 26) u32 32),(R (R (R Z1522 u22 22) u26 26) u32 32)⟩,⟨Z2492,Z5939,Z2492,Z2492⟩,⟨Z3211,(R Z6760 u82 82),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3451,(R Z6916 u82 82),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4458,(R Z7679 u92 92),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1901 102),Z5241,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2698 u100 100),(R Z6199 u82 82),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨Z275,Z3645,Z7151,Z275⟩,⟨(R u86 Z1053 86),Z4694,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2148,Z5506,Z2148,Z2148⟩,⟨Z2881,Z6406,Z2881,Z2881⟩⟩,⟨⟨(R u65 Z446 65),Z3830,(R (R Z7277 u82 82) u104 104),(R u65 Z446 65)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),(R Z4856 u32 32),(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨Z2329,(R Z5820 u106 106),Z2329,Z2329⟩,⟨Z3093,Z6663,Z3093,Z3093⟩⟩,⟨⟨Z692,(R (R Z4093 u76 76) u106 106),(R (R Z7507 u88 88) u92 92),Z692⟩,⟨Z1542,(R (R Z5038 u76 76) u106 106),Z1542,Z1542⟩,⟨(R u113 Z2526 113),(R Z6004 u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3237 63),(R Z6795 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3495,(R (R Z7039 u82 82) u88 88),(R u1 Z102 1)⟩,⟨Z948,Z4512,(R Z7717 u104 104),Z948⟩,⟨Z1989,Z5287,Z1989,Z1989⟩,⟨Z2750,(R Z6238 u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u15 Z305 15),Z3694,Z7171,(R u15 Z305 15)⟩,⟨Z1129,(R Z4738 u76 76),Z1129,Z1129⟩,⟨Z2214,Z5643,Z2214,Z2214⟩,⟨(R u113 Z2940 113),(R Z6474 u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z484 u26 26),Z3874,(R Z7309 u88 88),(R Z484 u26 26)⟩,⟨Z1393,Z4894,Z1393,Z1393⟩,⟨Z2358,(R Z5843 u106 106),Z2358,Z2358⟩,⟨(R Z3123 u92 92),Z6699,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨Z716,(R Z4146 u32 32),(R (R Z7547 u88 88) u104 104),Z716⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5061,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2542 49),Z6038,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3263 127),(R Z6826 u92 92),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3545,(R (R Z7083 u88 88) u92 92),(R u36 Z160 36)⟩,⟨Z974,(R Z4550 u32 32),Z7793,Z974⟩,⟨Z2038,(R Z5432 u32 32),Z2038,Z2038⟩,⟨(R u86 Z2792 86),Z6298,(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u79 Z346 79),Z3733,(R (R Z7206 u82 82) u88 88),(R u79 Z346 79)⟩,⟨Z1188,Z4769,Z1188,Z1188⟩,⟨Z2245,Z5699,Z2245,Z2245⟩,⟨Z2992,Z6583,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z557 79),Z3984,(R Z7380 u104 104),(R u79 Z557 79)⟩,⟨Z1478,(R Z4924 u76 76),Z1478,Z1478⟩,⟨(R Z2397 u106 106),Z5863,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3175,Z6739,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z741 15),Z4208,(R Z7564 u88 88),(R u15 Z741 15)⟩,⟨Z1817,(R Z5127 u32 32),Z1817,Z1817⟩,⟨(R u49 Z2607 49),Z6098,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨(R u127 Z3299 127),Z6854,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3395,Z6881,(R u65 Z25 65)⟩,⟨(R u15 Z767 15),Z4358,(R Z7662 u92 92),(R u15 Z767 15)⟩,⟨(R u36 Z1838 36),Z5187,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2669,Z6158,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z232 65),Z3596,Z7122,(R u65 Z232 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),(R Z4661 u106 106),(R Z7832 u104 104),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨(R Z2133 u106 106),(R Z5481 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z2849 127),(R (R Z6375 u88 88) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3794,(R Z7244 u82 82),(R (R Z404 u88 88) u104 104)⟩,⟨Z1277,(R Z4831 u106 106),Z1277,Z1277⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),(R Z5743 u32 32),(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,⟨(R u127 Z3056 127),(R Z6639 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4044,(R Z7471 u104 104),(R u79 Z648 79)⟩,⟨Z1529,(R (R Z5004 u32 32) u76 76),Z1529,Z1529⟩,⟨(R Z2501 u104 104),Z5958,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3216,(R Z6765 u88 88),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3456,(R Z6956 u88 88),(R u34 (R u1 Z42 1) 34)⟩,⟨(R (R Z885 u22 22) u26 26),(R Z4472 u32 32),(R Z7684 u92 92),(R (R Z885 u22 22) u26 26)⟩,⟨(R u102 Z1958 102),Z5253,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u49 Z2706 49),(R (R Z6207 u82 82) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3661,(R Z7155 u104 104),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1063,Z4708,Z1063,Z1063⟩,⟨Z2152,Z5595,Z2152,Z2152⟩,⟨Z2896,Z6431,Z2896,Z2896⟩⟩,⟨⟨(R u65 Z452 65),Z3845,(R Z7284 u82 82),(R u65 Z452 65)⟩,⟨Z1356,Z4878,Z1356,Z1356⟩,⟨Z2340,Z5828,Z2340,Z2340⟩,⟨Z3099,Z6671,Z3099,Z3099⟩⟩,⟨⟨Z697,(R Z4106 u76 76),(R (R Z7511 u88 88) u92 92),Z697⟩,⟨Z1553,(R Z5042 u76 76),Z1553,Z1553⟩,⟨(R u113 Z2530 113),Z6014,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3247 63),(R Z6801 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3501,(R Z7047 u82 82),(R u65 Z117 65)⟩,⟨Z952,(R (R Z4528 u32 32) u106 106),(R Z7777 u104 104),Z952⟩,⟨Z2015,Z5291,Z2015,Z2015⟩,⟨(R Z2774 u38 38),Z6262,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u15 Z315 15),Z3703,(R Z7177 u82 82),(R u15 Z315 15)⟩,⟨Z1141,(R (R Z4744 u76 76) u106 106),Z1141,Z1141⟩,⟨Z2223,(R (R Z5656 u32 32) u106 106),Z2223,Z2223⟩,⟨(R u113 Z2952 113),(R Z6482 u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z3878,(R Z7316 u88 88),(R (R Z507 u76 76) u106 106)⟩,⟨Z1414,Z4899,Z1414,Z1414⟩,⟨Z2367,(R Z5847 u106 106),Z2367,Z2367⟩,⟨(R u63 Z3128 63),Z6711,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z720,(R Z4164 u106 106),(R (R Z7551 u88 88) u104 104),Z720⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z5068,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨(R u49 Z2546 49),(R Z6054 u92 92),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3267 63),(R Z6832 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3553,(R Z7089 u88 88),(R Z188 u76 76)⟩,⟨Z978,Z4626,(R Z7802 u104 104),Z978⟩,⟨(R u36 Z2048 36),Z5440,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u86 Z2797 86),Z6330,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨Z357,Z3741,(R (R Z7210 u82 82) u88 88),Z357⟩,⟨(R (R Z1203 u22 22) u32 32),Z4776,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u36 Z2250 36),(R Z5727 u32 32),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u90 Z3006 90),Z6590,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z581,Z4002,Z7389,Z581⟩,⟨Z1483,(R Z4933 u76 76),Z1483,Z1483⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5867,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3194,Z6744,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z745 79),Z4224,Z7604,(R u79 Z745 79)⟩,⟨(R u36 (R u34 Z1822 34) 36),(R Z5143 u32 32),(R u36 (R u34 Z1822 34) 36),(R u36 (R u34 Z1822 34) 36)⟩,⟨(R u113 Z2621 113),Z6106,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3318,(R Z6864 u104 104),Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3324,Z6869,(R u1 Z6 1)⟩,⟨(R u79 Z750 79),Z4244,(R Z7638 u92 92),(R u79 Z750 79)⟩,⟨(R u36 Z1827 36),Z5167,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2633 113),(R Z6122 u92 92),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3572,(R Z7107 u92 92),(R (R Z193 u76 76) u100 100)⟩,⟨Z983,Z4638,(R Z7819 u104 104),Z983⟩,⟨Z2084,Z5451,Z2084,Z2084⟩,⟨(R u63 Z2811 63),Z6342,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z374,Z3758,(R (R Z7220 u82 82) u104 104),Z374⟩,⟨Z1248,Z4783,Z1248,Z1248⟩,⟨Z2255,(R (R Z5732 u32 32) u106 106),Z2255,Z2255⟩,⟨(R u63 Z3023 63),(R Z6603 u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z590,Z4020,(R Z7408 u88 88),Z590⟩,⟨Z1495,(R Z4954 u76 76),Z1495,Z1495⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5879,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3199,(R (R Z6750 u82 82) u88 88),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3420,Z6896,(R u65 Z30 65)⟩,⟨(R u79 Z793 79),(R Z4425 u32 32),(R (R Z7671 u92 92) u104 104),(R u79 Z793 79)⟩,⟨(R (R Z1892 u33 33) u38 38),Z5214,(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨Z2686,(R Z6170 u82 82),Z2686,Z2686⟩⟩,⟨⟨Z244,Z3633,(R Z7138 u104 104),Z244⟩,⟨Z1023,Z4680,Z7841,Z1023⟩,⟨(R u34 Z2141 34),(R Z5490 u106 106),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z2863,(R Z6386 u88 88),Z2863,Z2863⟩⟩,⟨⟨(R u1 Z415 1),Z3816,(R (R Z7265 u82 82) u104 104),(R u1 Z415 1)⟩,⟨(R u90 Z1324 90),Z4845,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2295,(R Z5748 u32 32),Z2295,Z2295⟩,⟨Z3071,(R Z6650 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z660 79),(R Z4062 u76 76),(R Z7495 u88 88),(R u79 Z660 79)⟩,⟨(R u86 Z1535 86),(R (R Z5009 u32 32) u76 76),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2510 49),(R Z5982 u92 92),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3222,Z6776,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3464,Z7004,(R u65 Z63 65)⟩,⟨Z917,Z4494,Z7702,Z917⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u104 104),(R Z5262 u32 32),(R (R u102 (R Z1972 u98 98) 102) u104 104),(R (R u102 (R Z1972 u98 98) 102) u104 104)⟩,⟨(R u113 Z2732 113),(R Z6218 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3680,Z7161,(R u102 (R u86 Z289 86) 102)⟩,⟨(R u86 Z1122 86),Z4720,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2159,(R Z5603 u32 32),Z2159,Z2159⟩,⟨(R (R Z2910 u88 88) u104 104),Z6447,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z466,Z3858,(R Z7291 u82 82),Z466⟩,⟨Z1381,(R Z4884 u106 106),Z1381,Z1381⟩,⟨Z2347,Z5834,Z2347,Z2347⟩,⟨Z3111,Z6682,Z3111,Z3111⟩⟩,⟨⟨Z708,(R Z4120 u76 76),(R Z7533 u88 88),Z708⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5049 u76 76),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2535 113),Z6020,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3253 127),Z6817,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3521,(R Z7054 u88 88),(R u65 Z129 65)⟩,⟨Z966,(R Z4538 u32 32),Z7782,Z966⟩,⟨(R Z2025 u104 104),Z5305,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6275,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z331 79),Z3716,(R (R Z7188 u82 82) u88 88),(R u79 Z331 79)⟩,⟨Z1167,(R Z4750 u76 76),Z1167,Z1167⟩,⟨Z2237,(R Z5661 u32 32),Z2237,Z2237⟩,⟨Z2961,Z6511,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z519 15),Z3884,(R Z7340 u92 92),(R u15 Z519 15)⟩,⟨Z1452,(R Z4906 u76 76),Z1452,Z1452⟩,⟨Z2378,Z5853,Z2378,Z2378⟩,⟨(R u127 Z3153 127),Z6726,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4176,(R Z7556 u88 88),(R u15 Z727 15)⟩,⟨(R Z1791 u33 33),Z5089,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u49 (R u34 Z2551 34) 49),Z6078,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨(R u127 Z3292 127),Z6838,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3328,Z6874,(R (R u1 Z18 1) u33 33)⟩,⟨(R u79 Z757 79),Z4318,(R Z7642 u92 92),(R u79 Z757 79)⟩,⟨(R u36 (R u34 Z1831 34) 36),(R Z5175 u106 106),(R u36 (R u34 Z1831 34) 36),(R u36 (R u34 Z1831 34) 36)⟩,⟨Z2645,(R Z6143 u104 104),Z2645,Z2645⟩⟩,⟨⟨(R u1 Z201 1),Z3582,(R Z7113 u92 92),(R u1 Z201 1)⟩,⟨Z987,Z4646,(R Z7824 u104 104),Z987⟩,⟨(R Z2108 u33 33),(R (R Z5457 u32 32) u106 106),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u63 Z2826 63),(R (R Z6354 u88 88) u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z379,Z3762,(R (R Z7232 u82 82) u92 92),Z379⟩,⟨(R Z1260 u26 26),(R Z4806 u106 106),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u36 Z2259 36),(R (R Z5736 u32 32) u106 106),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u63 Z3035 63),Z6619,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4028,(R Z7430 u92 92),(R u15 Z620 15)⟩,⟨Z1500,(R Z4963 u76 76),Z1500,Z1500⟩,⟨Z2477,(R Z5907 u92 92),Z2477,Z2477⟩,⟨Z3208,(R (R Z6757 u82 82) u104 104),Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z35,Z3436,(R (R Z6910 u82 82) u104 104),Z35⟩,⟨(R u49 (R u1 Z821 1) 49),Z4440,(R Z7675 u92 92),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1897 u33 33),Z5221,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2695,(R (R Z6186 u82 82) u92 92),Z2695,Z2695⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3641,Z7143,(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1048 u22 22),Z4688,Z7846,(R Z1048 u22 22)⟩,⟨(R u34 Z2145 34),Z5503,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z2875,(R Z6398 u88 88),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z437 65),Z3827,(R (R Z7274 u82 82) u104 104),(R u65 Z437 65)⟩,⟨(R (R u90 Z1337 90) u92 92),(R Z4853 u32 32),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2326,(R Z5752 u32 32),Z2326,Z2326⟩,⟨Z3087,Z6658,Z3087,Z3087⟩⟩,⟨⟨Z689,(R (R Z4078 u32 32) u76 76),(R (R Z7504 u88 88) u92 92),Z689⟩,⟨(R u90 Z1539 90),(R Z5032 u76 76),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2518 49),Z5996,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3228,(R Z6786 u104 104),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3489,Z7023,(R u1 Z91 1)⟩,⟨Z939,Z4502,(R Z7714 u104 104),Z939⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u104 104),(R Z5266 u32 32),(R (R u102 (R Z1976 u98 98) 102) u104 104),(R (R u102 (R Z1976 u98 98) 102) u104 104)⟩,⟨(R u113 Z2743 113),(R Z6230 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3686,Z7167,(R u102 (R u86 Z293 86) 102)⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z4733 u76 76),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2209,(R Z5607 u32 32),Z2209,Z2209⟩,⟨(R u49 Z2921 49),(R (R Z6467 u92 92) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z477,Z3866,Z7305,Z477⟩,⟨(R Z1389 u92 92),(R Z4888 u106 106),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2352,(R Z5839 u106 106),Z2352,Z2352⟩,⟨(R Z3120 u92 92),Z6690,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z713,Z4138,(R (R Z7539 u88 88) u104 104),Z713⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z5053 u76 76),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2539 113),Z6031,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3259 127),(R Z6823 u92 92),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3536,Z7067,(R u36 Z154 36)⟩,⟨Z971,(R Z4545 u32 32),Z7789,Z971⟩,⟨(R u36 Z2035 36),Z5310,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u86 Z2788 86),Z6290,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u79 Z341 79),Z3724,(R (R Z7202 u82 82) u88 88),(R u79 Z341 79)⟩,⟨(R Z1179 u88 88),Z4763,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2242,(R Z5689 u106 106),Z2242,Z2242⟩,⟨(R Z2987 u26 26),(R Z6575 u104 104),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z551 79),(R Z3976 u76 76),Z7349,(R u79 Z551 79)⟩,⟨Z1469,(R Z4917 u76 76),Z1469,Z1469⟩,⟨(R u102 Z2389 102),Z5857,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3164 127),(R Z6734 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4188,(R Z7560 u88 88),(R u15 Z734 15)⟩,⟨(R Z1813 u100 100),Z5100,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2593 u82 82) u98 98),Z6086,(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,⟨(R u127 Z3296 127),Z6851,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3380,Z6878,(R u65 Z22 65)⟩,⟨(R u15 Z762 15),(R Z4328 u32 32),(R Z7657 u92 92),(R u15 Z762 15)⟩,⟨(R u36 Z1835 36),Z5183,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2665,Z6151,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z225 65),Z3591,Z7119,(R u65 Z225 65)⟩,⟨Z993,(R Z4654 u106 106),(R Z7828 u104 104),Z993⟩,⟨Z2125,(R Z5461 u32 32),Z2125,Z2125⟩,⟨(R u127 Z2841 127),(R Z6370 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z401 u104 104),Z3769,(R (R Z7236 u82 82) u92 92),(R Z401 u104 104)⟩,⟨(R u90 Z1267 90),Z4811,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2265,(R Z5740 u32 32),Z2265,Z2265⟩,⟨(R u127 Z3049 127),(R Z6634 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4036,Z7463,(R u79 Z645 79)⟩,⟨(R (R (R Z1526 u22 22) u26 26) u32 32),(R (R Z4984 u76 76) u106 106),(R (R (R Z1526 u22 22) u26 26) u32 32),(R (R (R Z1526 u22 22) u26 26) u32 32)⟩,⟨Z2493,Z5943,Z2493,Z2493⟩,⟨Z3213,(R Z6761 u82 82),Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3452,(R (R Z6947 u88 88) u92 92),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4466,(R Z7680 u92 92),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1905 102),Z5243,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2699 u100 100),(R Z6202 u82 82),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u86 Z276 86),Z3652,(R Z7152 u104 104),(R u86 Z276 86)⟩,⟨(R u86 Z1057 86),Z4696,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2149,Z5507,Z2149,Z2149⟩,⟨Z2883,(R Z6423 u104 104),Z2883,Z2883⟩⟩,⟨⟨(R u65 Z447 65),Z3831,(R Z7279 u82 82),(R u65 Z447 65)⟩,⟨Z1341,(R Z4857 u32 32),Z1341,Z1341⟩,⟨Z2330,(R Z5821 u106 106),Z2330,Z2330⟩,⟨Z3094,Z6666,Z3094,Z3094⟩⟩,⟨⟨Z693,(R (R Z4096 u76 76) u106 106),(R (R Z7508 u88 88) u92 92),Z693⟩,⟨(R u90 (R u86 Z1543 86) 90),(R (R Z5039 u76 76) u106 106),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u113 Z2527 113),Z6007,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3239 63),(R Z6797 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3496,(R (R Z7041 u82 82) u92 92),(R u1 Z104 1)⟩,⟨Z949,(R Z4522 u32 32),(R Z7769 u104 104),Z949⟩,⟨Z1990,Z5288,Z1990,Z1990⟩,⟨Z2753,Z6242,Z2753,Z2753⟩⟩,⟨⟨(R u15 Z308 15),Z3697,Z7172,(R u15 Z308 15)⟩,⟨Z1130,(R Z4739 u76 76),Z1130,Z1130⟩,⟨Z2217,Z5644,Z2217,Z2217⟩,⟨(R u113 Z2943 113),(R Z6476 u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z485 u26 26),Z3875,(R (R Z7313 u88 88) u104 104),(R Z485 u26 26)⟩,⟨Z1402,Z4896,Z1402,Z1402⟩,⟨Z2360,(R Z5844 u106 106),Z2360,Z2360⟩,⟨Z3124,Z6703,Z3124,Z3124⟩⟩,⟨⟨Z717,(R Z4148 u32 32),(R (R Z7548 u88 88) u104 104),Z717⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5062 u32 32),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2543 49),Z6042,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3264,(R Z6827 u92 92),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3546,(R Z7084 u88 88),(R u36 Z161 36)⟩,⟨Z975,(R Z4552 u32 32),Z7795,Z975⟩,⟨Z2039,Z5435,Z2039,Z2039⟩,⟨(R u102 Z2793 102),(R Z6302 u92 92),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z349,Z3735,(R (R Z7207 u82 82) u88 88),Z349⟩,⟨Z1189,Z4771,Z1189,Z1189⟩,⟨Z2246,Z5702,Z2246,Z2246⟩,⟨(R u90 Z2995 90),Z6584,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R Z562 u76 76),Z3990,(R Z7381 u104 104),(R Z562 u76 76)⟩,⟨Z1479,(R Z4925 u76 76),Z1479,Z1479⟩,⟨Z2401,Z5864,Z2401,Z2401⟩,⟨Z3177,(R Z6741 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z742 79),(R Z4209 u32 32),(R Z7565 u88 88),(R u79 Z742 79)⟩,⟨(R u36 (R u34 Z1819 34) 36),(R Z5140 u32 32),(R u36 (R u34 Z1819 34) 36),(R u36 (R u34 Z1819 34) 36)⟩,⟨(R u49 Z2608 49),Z6099,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u127 Z3300 127),Z6855,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3399,Z6882,(R u65 Z26 65)⟩,⟨(R u79 Z786 79),Z4362,(R Z7663 u92 92),(R u79 Z786 79)⟩,⟨(R u36 Z1843 36),Z5189,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨Z2678,Z6159,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z233 65),Z3602,Z7123,(R u65 Z233 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4662 u106 106),Z7833,(R (R Z1019 u82 82) u88 88)⟩,⟨(R Z2134 u106 106),Z5484,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z2850 127),(R Z6378 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3810,(R (R Z7258 u82 82) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1280,Z4833,Z1280,Z1280⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z5744 u32 32),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u127 Z3057 127),(R Z6640 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4046,(R Z7472 u104 104),(R u79 Z656 79)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R (R (R Z5005 u32 32) u76 76) u106 106),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R Z2502 u104 104),(R Z5962 u82 82),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3217,(R Z6767 u92 92),Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3458,(R Z6973 u92 92),(R u1 Z43 1)⟩,⟨(R (R Z886 u22 22) u26 26),Z4482,(R Z7686 u92 92),(R (R Z886 u22 22) u26 26)⟩,⟨(R u102 Z1959 102),Z5255,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u49 Z2707 49),(R Z6210 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u86 Z285 86),Z3665,(R Z7157 u104 104),(R u86 Z285 86)⟩,⟨Z1075,Z4710,Z1075,Z1075⟩,⟨(R u34 Z2153 34),Z5597,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R Z2906 u104 104),Z6434,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z455,Z3847,(R Z7285 u82 82),Z455⟩,⟨Z1357,Z4879,Z1357,Z1357⟩,⟨Z2342,Z5830,Z2342,Z2342⟩,⟨Z3100,Z6674,Z3100,Z3100⟩⟩,⟨⟨Z702,(R Z4108 u76 76),(R (R Z7515 u88 88) u104 104),Z702⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5043 u76 76),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2531 113),Z6015,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3248 127),(R Z6802 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3506,(R Z7048 u82 82),(R u65 Z118 65)⟩,⟨Z960,(R Z4530 u32 32),(R Z7778 u104 104),Z960⟩,⟨Z2016,(R Z5294 u106 106),Z2016,Z2016⟩,⟨(R Z2775 u22 22),(R Z6266 u104 104),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u15 Z317 15),Z3704,(R (R Z7181 u82 82) u104 104),(R u15 Z317 15)⟩,⟨Z1142,(R Z4746 u76 76),Z1142,Z1142⟩,⟨Z2224,(R Z5657 u32 32),Z2224,Z2224⟩,⟨(R u113 Z2953 113),(R Z6486 u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z512,Z3879,(R Z7317 u88 88),Z512⟩,⟨(R (R Z1416 u26 26) u32 32),Z4900,(R (R Z1416 u26 26) u32 32),(R (R Z1416 u26 26) u32 32)⟩,⟨(R Z2369 u38 38),(R Z5848 u106 106),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3136 63),Z6713,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z721,Z4166,(R Z7552 u88 88),Z721⟩,⟨Z1765,Z5069,Z1765,Z1765⟩,⟨(R u49 (R u34 Z2547 34) 49),Z6066,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨(R u63 Z3269 63),Z6833,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3555,(R Z7090 u88 88),(R (R Z189 u76 76) u100 100)⟩,⟨Z979,Z4628,Z7803,Z979⟩,⟨(R u36 Z2049 36),Z5441,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u102 (R u86 Z2798 86) 102),Z6331,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩⟩,⟨⟨Z365,Z3743,(R (R Z7211 u82 82) u88 88),Z365⟩,⟨(R (R Z1204 u22 22) u32 32),(R Z4777 u106 106),(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨(R u36 Z2251 36),(R Z5728 u32 32),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R u90 Z3009 90),Z6591,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z585,Z4004,Z7393,Z585⟩,⟨Z1490,(R Z4934 u76 76),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5868,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3195,Z6745,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z746 79),Z4234,(R Z7615 u104 104),(R u79 Z746 79)⟩,⟨(R u36 Z1823 36),(R Z5144 u32 32),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u113 Z2622 113),Z6107,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3320,(R Z6865 u104 104),Z3320,Z3320⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38173 ok38173)
