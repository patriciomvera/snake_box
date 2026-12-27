import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s34145 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277107) (lf 801734195918815274) (lf 57349)) (node (lf 15101075617) (lf 8043708236831480463376) (lf 15101075617) (lf 15101075617)) (node (lf 48933166948361) (lf 860264503768612872) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693637) (lf 129751499767816) (lf 7315693637) (lf 7315693637))) (node (node (lf 13490004103) (lf 3391835) (lf 13153894456) (lf 13490004103)) (node (lf 8781505959233624260750) (lf 7379508373079091216430) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1062970472097415308) (lf 122606955348004) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175194343) (lf 882782499758440460) (lf 16175194343) (lf 16175194343))) (node (node (lf 10805715085) (lf 9663963152) (lf 8707836088069808390212) (lf 10805715085)) (node (lf 65424633258023) (lf 7379535399074901999670) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804250415315) (lf 122608700391480) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577880247) (lf 972885277557686292) (lf 16577880247) (lf 16577880247))) (node (node (lf 51129237069845) (lf 123158389325908) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564855) (lf 7896125307828606435400) (lf 1564855) (lf 1564855)) (node (lf 53332555767885) (lf 16376389748) (lf 53332555767885) (lf 53332555767885)) (node (lf 8657969249) (lf 134148203675684) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1335431) (lf 3440961) (lf 107763548586026) (lf 1335431)) (node (lf 15503581351) (lf 7379481341585722294300) (lf 15503581351) (lf 15503581351)) (node (lf 50033081294923) (lf 105012488110088) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911015) (lf 1062926485121302540) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476885643) (lf 3228003) (lf 1098993765584617528) (lf 11476885643)) (node (lf 92487031301390908245950482) (lf 981880382318870574) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 50033618231379) (lf 1826852) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194349) (lf 8707854071681992327180) (lf 16175194349) (lf 16175194349))) (node (node (lf 46731190509573) (lf 12080144436) (lf 1062958370959196230) (lf 46731190509573)) (node (lf 1405158271937331252) (lf 8265105215404137693238) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 66526426882133) (lf 1062954528037240892) (lf 66526426882133) (lf 66526426882133)) (node (lf 113643749955258445950812216) (lf 15838576660) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 103914654638221) (lf 15033720928) (lf 103914654638221) (lf 103914654638221)) (node (lf 1614019) (lf 8265123239698251857992) (lf 1614019) (lf 1614019)) (node (lf 123160135041180) (lf 7453115184498247565320) (lf 123160135041180) (lf 123160135041180)) (node (lf 3318163) (lf 909835981346619428) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483200005) (lf 3342663) (lf 1062942977796407338) (lf 2483200005)) (node (lf 1053944579064422562) (lf 9150449837458353291292) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8634058124478226456770) (lf 909832137485139980) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040960235) (lf 8707610877302113878028) (lf 16040960235) (lf 16040960235))) (node (node (lf 7526974222789667537028) (lf 3482023) (lf 118759872987196) (lf 7526974222789667537028)) (node (lf 1482805) (lf 102266661453876) (lf 1482805) (lf 1482805)) (node (lf 1089990970752647314) (lf 122606955462698) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880243) (lf 11140382740) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282159251) (lf 1116994973108994106) (lf 134154915053656) (lf 12282159251)) (node (lf 138001260044443) (lf 136351925076026) (lf 138001260044443) (lf 138001260044443)) (node (lf 136904298930377) (lf 13288333382) (lf 136904298930377) (lf 136904298930377)) (node (lf 16846315707) (lf 765703198936973348) (lf 16846315707) (lf 16846315707))) (node (node (lf 188431) (lf 7084360451406527102992) (lf 188431) (lf 188431)) (node (lf 8412634141899923931268) (lf 136353133035596) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 141302345474209) (lf 9127100424) (lf 141302345474209) (lf 141302345474209)) (node (lf 3277077) (lf 1062964968028782628) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208302727) (lf 3162451) (lf 115460666966066) (lf 11208302727)) (node (lf 1351139264657915916) (lf 7896134290838605381660) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 12249124504285601153036) (lf 105015306240020) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 13429734148749317144652) (lf 9395699724) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 13892706443) (lf 3187075) (lf 7748524331441874059332) (lf 13892706443)) (node (lf 33538661720085) (lf 109963242962996) (lf 33538661720085) (lf 33538661720085)) (node (lf 48933972254741) (lf 122607492333618) (lf 48933972254741) (lf 48933972254741)) (node (lf 136355885498596) (lf 990889780730806292) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 6107144219) (lf 927851487487967304) (lf 9003002018643323879512) (lf 6107144219)) (node (lf 4094074909) (lf 963875879145603136) (lf 4094074909) (lf 4094074909)) (node (lf 121510733373595) (lf 14094426194) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105583) (lf 882803388063301668) (lf 2105583) (lf 2105583))) (node (node (lf 8191210140627507527822) (lf 7600923328666862616592) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127008023109831) (lf 14630469716) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876131) (lf 7748479262460251439112) (lf 1876131) (lf 1876131)) (node (lf 3326245) (lf 7969840207837843128358) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 155655) (lf 3522871) (lf 882798990016839722) (lf 155655)) (node (lf 352291) (lf 1008885487811330064) (lf 352291) (lf 352291)) (node (lf 12101532535098123517960) (lf 860285394489851912) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 6778560549) (lf 9002956938666584981512) (lf 6778560549) (lf 6778560549))) (node (node (lf 1187977) (lf 3244381) (lf 1098986069003108408) (lf 1187977)) (node (lf 16174817455) (lf 9150404811357684154414) (lf 16174817455) (lf 16174817455)) (node (lf 12322920488879339945998) (lf 14965735460) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040943791) (lf 7969885229540465754124) (lf 16040943791) (lf 16040943791))) (node (node (lf 3422724115) (lf 1008895937198424092) (lf 1062957271447568452) (lf 3422724115)) (node (lf 100617327796375) (lf 7600923349557583544374) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415255) (lf 778296) (lf 135804250415255) (lf 135804250415255)) (node (lf 9150697582724241866934) (lf 1098986069003108372) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 51129237020685) (lf 1335380) (lf 51129237020685) (lf 51129237020685)) (node (lf 11806492703664705601592) (lf 112163608428616) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 12839366271999406669900) (lf 1062972121699680338) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 17249018081) (lf 990895278289027108) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1597579) (lf 3547567) (lf 108863060230186) (lf 1597579)) (node (lf 8486322024707295297670) (lf 7600869292068403839004) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99739700883462732043010058) (lf 1099000913752653832) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1108016365720617126) (lf 76969572335628) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1155085) (lf 3178857) (lf 134148204068920) (lf 1155085)) (node (lf 133602945179827) (lf 123156980039726) (lf 133602945179827) (lf 133602945179827)) (node (lf 63227623530515) (lf 12818645028) (lf 63227623530515) (lf 63227623530515)) (node (lf 8255348851) (lf 93461307228180) (lf 8255348851) (lf 8255348851))) (node (node (lf 10182981059645553156114) (lf 900819991971561526) (lf 13556842570) (lf 10182981059645553156114)) (node (lf 33539064487979) (lf 136351656640566) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332287332425) (lf 13154902084) (lf 53332287332425) (lf 53332287332425)) (node (lf 136905775554777) (lf 115455700910100) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 846764701413228684) (lf 16107462768) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1613893) (lf 123158724870216) (lf 1613893) (lf 1613893)) (node (lf 778319) (lf 74769206771720) (lf 778319) (lf 778319)) (node (lf 3211529) (lf 1098987168514752548) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221568645) (lf 3195211) (lf 1062947375842525234) (lf 13221568645)) (node (lf 4093992997) (lf 900805693018800156) (lf 4093992997) (lf 4093992997)) (node (lf 8634058124478159274122) (lf 945860934504169484) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943819) (lf 93467883945996) (lf 16040943819) (lf 16040943819))) (node (node (lf 918820095555379332) (lf 3178869) (lf 134153036005436) (lf 918820095555379332)) (node (lf 64325255864371) (lf 864790090139303988) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327403610195) (lf 909832139498405930) (lf 64327403610195) (lf 64327403610195)) (node (lf 2007157) (lf 93462246801428) (lf 2007157) (lf 2007157))) (node (node (lf 14429905047) (lf 900825489529700416) (lf 15838576744) (lf 14429905047)) (node (lf 9224227824150619963546) (lf 7896107289032050409536) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1117015867454570696) (lf 108864469794886) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1130536563082215610) (lf 801734195516096548) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 1319063) (lf 8043591143241168617488) (lf 1319063) (lf 1319063)) (node (lf 47834058006599) (lf 1080977167783460942) (lf 47834058006599) (lf 47834058006599)) (node (lf 1153045214564941984) (lf 74773770305544) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3473693) (lf 1098997064119549988) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208417415) (lf 3293523) (lf 134152364916786) (lf 11208417415)) (node (lf 11142328850567594852390) (lf 1008892084881096732) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 112713566560397) (lf 107764957872148) (lf 112713566560397) (lf 112713566560397)) (node (lf 131957302051044) (lf 1062926485121597452) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 7600842263877932630150) (lf 3383707) (lf 118760409858116) (lf 7600842263877932630150)) (node (lf 134702859460787) (lf 8043708256622689763380) (lf 134702859460787) (lf 134702859460787)) (node (lf 64327672045589) (lf 1004411580500721714) (lf 64327672045589) (lf 64327672045589)) (node (lf 134706416615604) (lf 107756703383572) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 6107389979) (lf 1080973872671359048) (lf 6107389979) (lf 6107389979)) (node (lf 106115557138589) (lf 8265105220901695832128) (lf 106115557138589) (lf 106115557138589)) (node (lf 9224371956933029675210) (lf 14967046232) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056431) (lf 972875381952888868) (lf 2056431) (lf 2056431))) (node (node (lf 4362346513) (lf 9150449830861283524624) (lf 4362346513) (lf 4362346513)) (node (lf 7896134315035445444742) (lf 16107044948) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1990891) (lf 107761266884616) (lf 1990891) (lf 1990891)) (node (lf 3326247) (lf 9002893904764476096550) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326265) (lf 1098971775351849002) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 9150548910053085855760) (lf 1466531) (lf 1466531)) (node (lf 119310502109321) (lf 891817738707189768) (lf 119310502109321) (lf 119310502109321)) (node (lf 134156258156740) (lf 9003074032256896827400) (lf 134156258156740) (lf 134156258156740))) (node (node (lf 5033271307) (lf 3375457) (lf 1062960569982206008) (lf 5033271307)) (node (lf 1974417) (lf 9150449847353957941294) (lf 1974417) (lf 1974417)) (node (lf 131405532717199) (lf 122608700391460) (lf 131405532717199) (lf 131405532717199)) (node (lf 8855513644349823500462) (lf 118756651761676) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12013723795) (lf 927848737299611694) (lf 115462009143366) (lf 12013723795)) (node (lf 1107989974220161190) (lf 8855301946572114755638) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9076798002144061571270) (lf 12818645048) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528440295513) (lf 108858631045140) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 85837127537679366701088780) (lf 1117010368419266646) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12953559201) (lf 981894675970031688) (lf 12953559201) (lf 12953559201)) (node (lf 123709890977949) (lf 129755190755432) (lf 123709890977949) (lf 123709890977949)) (node (lf 17248821441) (lf 909834881834975268) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1089541) (lf 3260741) (lf 120957688315946) (lf 1089541)) (node (lf 3959808043) (lf 8855247889082935050268) (lf 3959808043) (lf 3959808043)) (node (lf 120410416455883) (lf 860280996711710732) (lf 120410416455883) (lf 120410416455883)) (node (lf 13282160193960349040712) (lf 972854491231846412) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 86321394720907) (lf 3342697) (lf 7748515319844572790844) (lf 86321394720907)) (node (lf 102816619585683) (lf 7084369478396991160372) (lf 102816619585683) (lf 102816619585683)) (node (lf 102158438002440724053245970) (lf 134155384815652) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8255332403) (lf 294932) (lf 8255332403) (lf 8255332403))) (node (node (lf 1237015) (lf 1080963977066709046) (lf 118761349382226) (lf 1237015)) (node (lf 103916399648939) (lf 105565599039546) (lf 103916399648939) (lf 103916399648939)) (node (lf 103972048137830297584173128) (lf 1004418178778546244) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 1153058410315284696) (lf 118754235842580) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 990895282651873420) (lf 6641530507245635469328) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 97926681115941660810297348) (lf 963882476215369804) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1827023) (lf 990866690986377224) (lf 1827023) (lf 1827023)) (node (lf 3408145) (lf 14093533220) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1006706695) (lf 3342667) (lf 8117414167024857743410) (lf 1006706695)) (node (lf 7315365931) (lf 9150485866255372320796) (lf 7315365931) (lf 7315365931)) (node (lf 42336231399437) (lf 105012756545548) (lf 42336231399437) (lf 42336231399437)) (node (lf 15772246187) (lf 9002776796880513089548) (lf 15772246187) (lf 15772246187))) (node (node (lf 3154255887) (lf 3342709) (lf 972880880585080892) (lf 3154255887)) (node (lf 64324987412517) (lf 105565196386356) (lf 64324987412517) (lf 64324987412517)) (node (lf 51132995624981) (lf 945860936517435434) (lf 51132995624981) (lf 51132995624981)) (node (lf 13724918087124272316500) (lf 990885382684229652) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 118757994446984) (lf 1008911880586788928) (lf 8707836095766389784658) (lf 118757994446984)) (node (lf 4362575931) (lf 9150485886046581620800) (lf 4362575931) (lf 4362575931)) (node (lf 51133398212635) (lf 13556768842) (lf 51133398212635) (lf 51133398212635)) (node (lf 1056863) (lf 11408850980) (lf 1056863) (lf 1056863))) (node (node (lf 1269911) (lf 7379517363785671557136) (lf 1269911) (lf 1269911)) (node (lf 98531217785703672605851654) (lf 8855419053356566134862) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 876647) (lf 6936741458422261956616) (lf 876647) (lf 876647)) (node (lf 3408159) (lf 129749620686884) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1122313) (lf 3424599) (lf 882808885621522488) (lf 1122313)) (node (lf 11745452175) (lf 8265105201110486532124) (lf 11745452175) (lf 11745452175)) (node (lf 130306960629957) (lf 778260) (lf 130306960629957) (lf 130306960629957)) (node (lf 131957302001868) (lf 8117414146134136815628) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 1224988445433233416) (lf 1335363) (lf 134153572876356) (lf 1224988445433233416)) (node (lf 16376045746) (lf 12080283700) (lf 16376045746) (lf 16376045746)) (node (lf 48934106587207) (lf 945860937054306354) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147447) (lf 129749620293652) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698127515) (lf 13691543628) (lf 14698127515) (lf 14698127515)) (node (lf 103916332548252) (lf 8855419045659984740416) (lf 103916332548252) (lf 103916332548252)) (node (lf 9224371956382669815962) (lf 852063) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023647) (lf 1098976173398310948) (lf 2023647) (lf 2023647))) (node (node (lf 10805813393) (lf 900799095949033488) (lf 10805813393) (lf 10805813393)) (node (lf 1646665) (lf 123159664394326) (lf 1646665) (lf 1646665)) (node (lf 1990819) (lf 9002893888271801679880) (lf 1990819) (lf 1990819)) (node (lf 3391789) (lf 115459861659686) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1335429) (lf 3522875) (lf 8117414162626811232298) (lf 1335429)) (node (lf 10847144907794593103878) (lf 123154966773776) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 972888033719779464) (lf 14966390792) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7047274535) (lf 846753699786293260) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476770955) (lf 3490145) (lf 852024) (lf 11476770955)) (node (lf 32439284441139) (lf 7896107279136445759534) (lf 32439284441139) (lf 32439284441139)) (node (lf 1071978770998050958) (lf 122609103093796) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1657386792662171752) (lf 134149814779916) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 14161436819) (lf 13087653934) (lf 129755660517446) (lf 14161436819)) (node (lf 35737953558581) (lf 9150485880549023481910) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798001593970114710) (lf 134155384815672) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528305946681) (lf 14093533204) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 85837127663781805736230924) (lf 14631067738) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 565315) (lf 13422461000) (lf 565315) (lf 565315)) (node (lf 1008927827197264028) (lf 630578717038575624) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3195139) (lf 990899676335603748) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630585349) (lf 3211591) (lf 7969939289228668715050) (lf 4630585349)) (node (lf 129205167055019) (lf 9150422815860589019164) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410282221707) (lf 860290892316508172) (lf 120410282221707) (lf 120410282221707)) (node (lf 1925227) (lf 6272640659568023879692) (lf 1925227) (lf 1925227))) (node (node (lf 112709673787525) (lf 3285391) (lf 8707746011679214305340) (lf 112709673787525)) (node (lf 8929061901273753084066) (lf 8855256909476329340980) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 133605361344659) (lf 11140849702) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846332147) (lf 6979616788) (lf 16846332147) (lf 16846332147))) (node (node (lf 1237139) (lf 927843788759089210) (lf 134154512400466) (lf 1237139)) (node (lf 138001394393259) (lf 12482936890) (lf 138001394393259) (lf 138001394393259)) (node (lf 15101272279) (lf 1062972120760156228) (lf 15101272279) (lf 15101272279)) (node (lf 2056315) (lf 1062970465587003412) (lf 2056315) (lf 2056315))) (node (node (lf 270351) (lf 85771570872336) (lf 270351) (lf 270351)) (node (lf 125907571875973) (lf 9150548943038434689100) (lf 125907571875973) (lf 125907571875973)) (node (lf 12987084341976450695200) (lf 846751500763168776) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3522833) (lf 15838576676) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2617368583) (lf 3440975) (lf 8707746006181656166450) (lf 2617368583)) (node (lf 7315169293) (lf 8043699236229295472668) (lf 7315169293) (lf 7315169293)) (node (lf 59929625468997) (lf 12818087956) (lf 59929625468997) (lf 59929625468997)) (node (lf 7584194667) (lf 9002812825677532119052) (lf 7584194667) (lf 7584194667))) (node (node (lf 5301723143) (lf 3424633) (lf 9003002003250161090620) (lf 5301723143)) (node (lf 64325524332597) (lf 7896107282434980642868) (lf 64325524332597) (lf 64325524332597)) (node (lf 51133264076869) (lf 1062954526829281322) (lf 51133264076869) (lf 51133264076869)) (node (lf 13724904574675183108148) (lf 882803388063301652) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 14496825480) (lf 1116999922857476160) (lf 9003002015344788996178) (lf 14496825480)) (node (lf 4094124061) (lf 7896134310629814681664) (lf 4094124061) (lf 4094124061)) (node (lf 121510733439179) (lf 1062960575552520266) (lf 121510733439179) (lf 121510733439179)) (node (lf 909407) (lf 93465468026916) (lf 909407) (lf 909407))) (node (node (lf 1237135) (lf 100065222246416) (lf 1237135) (lf 1237135)) (node (lf 127007486189767) (lf 136353267253326) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892581) (lf 9127264264) (lf 1892581) (lf 1892581)) (node (lf 3195173) (lf 765703199876530214) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1188989885118226438) (lf 3178841) (lf 103361072824376) (lf 1188989885118226438)) (node (lf 16040452239) (lf 131951865233436) (lf 16040452239) (lf 16040452239)) (node (lf 1062970472097464516) (lf 134153237331988) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7584211023) (lf 7305793435686459179020) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731956877) (lf 963877532305375248) (lf 8707809066472044118084) (lf 9731956877)) (node (lf 31339772796967) (lf 8855446060660679245876) (lf 31339772796967) (lf 31339772796967)) (node (lf 103366625961301253300994070) (lf 1099000916571226162) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16712130791) (lf 990895278289027092) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698111115) (lf 1117005968225271886) (lf 14698111115) (lf 14698111115)) (node (lf 516151) (lf 9150666030031676768320) (lf 516151) (lf 516151)) (node (lf 53332555816989) (lf 15838576735) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445859000902036996286) (lf 118753161838628) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1581217) (lf 109960827043856) (lf 1581217) (lf 1581217)) (node (lf 57730333745223) (lf 136354072559706) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852597349) (lf 115457848393736) (lf 7852597349) (lf 7852597349)) (node (lf 3506479) (lf 129753513033766) (lf 3506479) (lf 3506479)))))) (node (node (node (node (node (lf 155653) (lf 3326259) (lf 6936777505910978658346) (lf 155653)) (node (lf 1335331) (lf 8265069165716397735952) (lf 1335331) (lf 1335331)) (node (lf 57729259970569) (lf 105012487421960) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693605) (lf 134149546344456) (lf 7315693605) (lf 7315693605))) (node (node (lf 1122437) (lf 3440987) (lf 945863679390810168) (lf 1122437)) (node (lf 1581231) (lf 98967723868206) (lf 1581231) (lf 1581231)) (node (lf 1695823) (lf 105015306240036) (lf 1695823) (lf 1695823)) (node (lf 16175194319) (lf 8707745985290935238668) (lf 16175194319) (lf 16175194319))) (node (node (lf 10805715081) (lf 10939924496) (lf 9002983993249698086980) (lf 10805715081)) (node (lf 65424633258007) (lf 837769591886659638) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311441748119) (lf 108864469516344) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781975) (lf 990899676335603732) (lf 16577781975) (lf 16577781975))) (node (node (lf 51129237069837) (lf 131952334995540) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564847) (lf 8043699260418551283784) (lf 1564847) (lf 1564847)) (node (lf 53332555767837) (lf 1004421478253002834) (lf 53332555767837) (lf 53332555767837)) (node (lf 8657969217) (lf 882808885621522468) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1597575) (lf 3473729) (lf 7969876238833885413418) (lf 1597575)) (node (lf 12282290311) (lf 95667980976156) (lf 12282290311) (lf 12282290311)) (node (lf 58829979639883) (lf 74773770788872) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577781959) (lf 747674506507878412) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624369291) (lf 3260771) (lf 1062970465587003448) (lf 13624369291)) (node (lf 92487031319405306755432466) (lf 11677630510) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 63227757764691) (lf 115461539381284) (lf 63227757764691) (lf 63227757764691)) (node (lf 17248952557) (lf 9003001976861882023948) (lf 17248952557) (lf 17248952557))) (node (node (lf 46732801187861) (lf 13087703092) (lf 115462277578826) (lf 46732801187861)) (node (lf 1405189058262908980) (lf 9150593966940080570422) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 53332287348809) (lf 891820491177246788) (lf 53332287348809) (lf 53332287348809)) (node (lf 113643491687329514818043960) (lf 16375513108) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 121506840682637) (lf 15033983072) (lf 121506840682637) (lf 121506840682637)) (node (lf 1630403) (lf 9150566955237920948296) (lf 1630403) (lf 1630403)) (node (lf 794719) (lf 76974940848136) (lf 794719) (lf 794719)) (node (lf 3326211) (lf 13288128548) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630683653) (lf 3424585) (lf 846774590507515954) (lf 4630683653)) (node (lf 1053937981793255562) (lf 105563585773596) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8043708269824413548682) (lf 12818939916) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16846266603) (lf 765688906225369100) (lf 16846266603) (lf 16846266603))) (node (node (lf 918813498284261508) (lf 3506545) (lf 120958896275516) (lf 918813498284261508)) (node (lf 33538930286643) (lf 7379562419573154644020) (lf 33538930286643) (lf 33538930286643)) (node (lf 8929206034056095482002) (lf 860290894329774122) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315731) (lf 945847186716147732) (lf 16846315731) (lf 16846315731))) (node (node (lf 14429642899) (lf 1116999922454822970) (lf 14764802140) (lf 14429642899)) (node (lf 7010609527555859234970) (lf 7527172407557188288576) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15101272265) (lf 14966898758) (lf 15101272265) (lf 15101272265)) (node (lf 16846250203) (lf 882796790993436708) (lf 16846250203) (lf 16846250203))) (node (node (lf 778255) (lf 7379508356586416799760) (lf 778255) (lf 778255)) (node (lf 1026930679425286276) (lf 963883575726997582) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1153045214564942040) (lf 945830694041714696) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3293461) (lf 1098993765584617508) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355786375) (lf 3195219) (lf 120958225186866) (lf 13355786375)) (node (lf 1351139265865924620) (lf 8043708243428550230044) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 12249124504285601103884) (lf 12818251796) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 132507057873101) (lf 972854491232010252) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 11745222791) (lf 3219847) (lf 8117459212916736180292) (lf 11745222791)) (node (lf 64325524299813) (lf 8265060178308352278580) (lf 64325524299813) (lf 64325524299813)) (node (lf 64327403610133) (lf 860290894866645042) (lf 64327403610133) (lf 64327403610133)) (node (lf 1117027414004498612) (lf 97863514603540) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 3959644179) (lf 109964249694280) (lf 1062968266563846232) (lf 3959644179)) (node (lf 106115557187765) (lf 1080969471202066496) (lf 106115557187765) (lf 106115557187765)) (node (lf 138003407855819) (lf 14093639762) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105567) (lf 891810587452260388) (lf 2105567) (lf 2105567))) (node (node (lf 2214830097) (lf 864770298930003984) (lf 2214830097) (lf 2214830097)) (node (lf 118211393151111) (lf 1080987063388209236) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925351) (lf 846751503716155400) (lf 1925351) (lf 1925351)) (node (lf 3162407) (lf 8117414160427787976742) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 286727) (lf 3178809) (lf 11408965674) (lf 286727)) (node (lf 417827) (lf 1080943082922999824) (lf 417827) (lf 417827)) (node (lf 119310502125765) (lf 105012487716872) (lf 119310502125765) (lf 119310502125765)) (node (lf 16443613413) (lf 990866691792273416) (lf 16443613413) (lf 16443613413))) (node (node (lf 13490069641) (lf 3277149) (lf 13288128568) (lf 13490069641)) (node (lf 16174669969) (lf 100067235512366) (lf 16174669969) (lf 16174669969)) (node (lf 12322920488879339913230) (lf 105015977410596) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040911055) (lf 891789699013197836) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570207763) (lf 10940022812) (lf 1098986069003403332) (lf 5570207763)) (node (lf 135801968418983) (lf 864791189650931766) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164807) (lf 1826872) (lf 135804116164807) (lf 135804116164807)) (node (lf 2039929) (lf 13288128532) (lf 2039929) (lf 2039929))) (node (node (lf 51131384569877) (lf 1597524) (lf 51131384569877) (lf 51131384569877)) (node (lf 96718788228421268288241696) (lf 9150512912042392404040) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 105180088500219139439820828) (lf 1099000918718709842) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 17249018049) (lf 103361072824356) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1335443) (lf 3178821) (lf 111062083518506) (lf 1335443)) (node (lf 1368201) (lf 810733700471226396) (lf 1368201) (lf 1368201)) (node (lf 99740291179273090748661770) (lf 105012755857420) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66527500755017) (lf 846753699786424332) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1946296333) (lf 3211625) (lf 1099008059235991608) (lf 1946296333)) (node (lf 102816485367955) (lf 131953073193006) (lf 102816485367955) (lf 102816485367955)) (node (lf 63228026183699) (lf 129755190755364) (lf 63228026183699) (lf 63228026183699)) (node (lf 7852679251) (lf 3758391316) (lf 7852679251) (lf 7852679251))) (node (node (lf 10182981059645083369476) (lf 927848737836482614) (lf 129755928952906) (lf 10182981059645083369476)) (node (lf 94902964506261946789871642) (lf 7379562422871689527354) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 66526963769429) (lf 13154115652) (lf 66526963769429) (lf 66526963769429)) (node (lf 141303956283609) (lf 1062964968028782612) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 990879889489084556) (lf 16107724912) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 46734412161093) (lf 9150666034429723279432) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843423) (lf 882780298318872584) (lf 1843423) (lf 1843423)) (node (lf 3293449) (lf 13556596772) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221601413) (lf 3244363) (lf 1098976173398360114) (lf 13221601413)) (node (lf 2885984269) (lf 7896107269240841109532) (lf 2885984269) (lf 2885984269)) (node (lf 1679437) (lf 1004418175020449804) (lf 1679437) (lf 1679437)) (node (lf 16040943787) (lf 7969759128750899150860) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171471) (lf 3195253) (lf 8117513251714218213436) (lf 1171471)) (node (lf 33538661834789) (lf 7896071253637961613364) (lf 33538661834789) (lf 33538661834789)) (node (lf 48933972369429) (lf 1004413778987139114) (lf 48933972369429) (lf 48933972369429)) (node (lf 66528306159701) (lf 882798990016725012) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 14563860617) (lf 900827140743299136) (lf 16375513192) (lf 14563860617)) (node (lf 9224227823600260169882) (lf 8043681241621995257920) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1794139) (lf 1098987173548294214) (lf 1794139) (lf 1794139)) (node (lf 1056891) (lf 93462246801444) (lf 1056891) (lf 1056891))) (node (node (lf 1319055) (lf 8855247882485865283600) (lf 1319055) (lf 1319055)) (node (lf 56630687948871) (lf 1117005965339295822) (lf 56630687948871) (lf 56630687948871)) (node (lf 1153045214564909216) (lf 1062924286098178056) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3490077) (lf 120953259130916) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355901063) (lf 3342675) (lf 8117513246216660074546) (lf 13355901063)) (node (lf 11142328850567594852366) (lf 1080949679992766492) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130306960629963) (lf 108864469516308) (lf 130306960629963) (lf 130306960629963)) (node (lf 1080994218402152652) (lf 1098955282677432332) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1187857) (lf 3408255) (lf 120959433146436) (lf 1187857)) (node (lf 12617949362) (lf 113261777895476) (lf 12617949362) (lf 12617949362)) (node (lf 64327135043605) (lf 12819251250) (lf 64327135043605) (lf 64327135043605)) (node (lf 136355885383860) (lf 458772) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 10537361555) (lf 1080973874818842696) (lf 10537361555) (lf 10537361555)) (node (lf 864795044787683484) (lf 8855401031261475225664) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 8191345281055680184474) (lf 14764728412) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056415) (lf 990889780730806308) (lf 2056415) (lf 2056415))) (node (node (lf 6509830161) (lf 105562780467216) (lf 6509830161) (lf 6509830161)) (node (lf 8486430125394151096454) (lf 16643981396) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925315) (lf 7748515291257270468616) (lf 1925315) (lf 1925315)) (node (lf 3162411) (lf 108862791794726) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 7231970447087142141994) (lf 1106053)) (node (lf 10773348927598900822020) (lf 117657408552976) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 118760746303684) (lf 909832137216704520) (lf 118760746303684) (lf 118760746303684)) (node (lf 1892455) (lf 76968230027276) (lf 1892455) (lf 1892455))) (node (node (lf 5033517067) (lf 3408225) (lf 14093533240) (lf 5033517067)) (node (lf 16174817425) (lf 105564793733166) (lf 16174817425) (lf 16174817425)) (node (lf 131405532684431) (lf 108864469516324) (lf 131405532684431) (lf 131405532684431)) (node (lf 1974385) (lf 120955675049996) (lf 1974385) (lf 1974385))) (node (node (lf 14161207443) (lf 11677319203) (lf 118760544075846) (lf 14161207443)) (node (lf 1107989974220161174) (lf 9150449851752004452406) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8191327264458147414166) (lf 129755190755384) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 70926621122617) (lf 1062958370958917652) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 85837127663781805736280084) (lf 14362894422) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 17248559293) (lf 1008916274136907848) (lf 17248559293) (lf 17248559293)) (node (lf 121510733389981) (lf 1099008064269221996) (lf 121510733389981) (lf 121510733389981)) (node (lf 1157561459784024256) (lf 13153894436) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 872488965) (lf 3293509) (lf 11409358890) (lf 872488965)) (node (lf 32438747488267) (lf 98966515908636) (lf 32438747488267) (lf 32438747488267)) (node (lf 129206509478091) (lf 860285394758287372) (lf 129206509478091) (lf 129206509478091)) (node (lf 13282196222757368004680) (lf 990868890009763852) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 112709673787531) (lf 3178861) (lf 7969876248729490063420) (lf 112709673787531)) (node (lf 133603213631667) (lf 7379517383576880857140) (lf 133603213631667) (lf 133603213631667)) (node (lf 102158438020455122562727954) (lf 122606687027238) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7718199347) (lf 115454224138260) (lf 7718199347) (lf 7718199347))) (node (node (lf 3691175955) (lf 1116992774085738550) (lf 120960372670546) (lf 3691175955)) (node (lf 103916399648923) (lf 900822185693216826) (lf 103916399648923) (lf 103916399648923)) (node (lf 12691792317210438565960) (lf 972885284470063172) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 136905708437720) (lf 1062968266563715092) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 990895282853224588) (lf 7379400270195359711248) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 97926681115943859833552900) (lf 981896874993287244) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1843297) (lf 1062924286098046984) (lf 1843297) (lf 1843297)) (node (lf 3440913) (lf 14496235556) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1543577607) (lf 3391821) (lf 9002857882564526833714) (lf 1543577607)) (node (lf 7315218445) (lf 109961632350236) (lf 7315218445) (lf 7315218445)) (node (lf 59929625469003) (lf 1062954524816015372) (lf 59929625469003) (lf 59929625469003)) (node (lf 9224444023324234301610) (lf 6936777489418304241676) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5301739535) (lf 3252619) (lf 8707836083671761879100) (lf 5301739535)) (node (lf 64324987412501) (lf 7527172400960118521908) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135158341) (lf 1004418177033715754) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724918087124272316468) (lf 1062942977795899412) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 14496825494) (lf 1080969474624847936) (lf 9002984000946279481426) (lf 14496825494)) (node (lf 35738222026781) (lf 109964048269376) (lf 35738222026781) (lf 35738222026781)) (node (lf 67626072694859) (lf 14966931530) (lf 67626072694859) (lf 67626072694859)) (node (lf 1007735) (lf 945849385739436068) (lf 1007735) (lf 1007735))) (node (node (lf 1269903) (lf 7896026197850478526480) (lf 1269903) (lf 1269903)) (node (lf 98531217821732469624815622) (lf 8855446074954330406990) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 942183) (lf 93467615510536) (lf 942183) (lf 942183)) (node (lf 3473695) (lf 134148204068900) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1188959098322862084) (lf 3473751) (lf 12616958008) (lf 1188959098322862084)) (node (lf 16040452267) (lf 8265123215508996046876) (lf 16040452267) (lf 16040452267)) (node (lf 121509793800333) (lf 1826836) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 846753702739410956) (lf 1957999) (lf 1957999))) (node (node (lf 1224996691971784716) (lf 878307490117713936) (lf 7969939303522319876164) (lf 1224996691971784716)) (node (lf 134153036538034) (lf 8265105214304626065460) (lf 134153036538034) (lf 134153036538034)) (node (lf 65426915254343) (lf 1004418177570586674) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986667575) (lf 134148203675668) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550627475) (lf 13691805772) (lf 12550627475) (lf 12550627475)) (node (lf 105565801316508) (lf 9150566950839874437184) (lf 105565801316508) (lf 105565801316508)) (node (lf 1810525) (lf 1826920) (lf 1810525) (lf 1810525)) (node (lf 2023615) (lf 103358120001572) (lf 2023615) (lf 2023615))) (node (node (lf 12953329821) (lf 7896107262643771342864) (lf 12953329821) (lf 12953329821)) (node (lf 48933166964805) (lf 9150666042126304673878) (lf 48933166964805) (lf 48933166964805)) (node (lf 8929278100447367282850) (lf 108860778528776) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457325) (lf 118758396592166) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 846770195413827626) (lf 1597573)) (node (lf 10847144912192639614982) (lf 9150666003643397701648) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 118760746303624) (lf 945860934235734024) (lf 118760746303624) (lf 118760746303624)) (node (lf 7986798631) (lf 882782497342128140) (lf 7986798631) (lf 7986798631))) (node (node (lf 13624254603) (lf 3514795) (lf 15838576696) (lf 13624254603)) (node (lf 32439284424723) (lf 8265042160611307880494) (lf 32439284424723) (lf 32439284424723)) (node (lf 1071978770998018190) (lf 516132) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1657395039200723052) (lf 972854492306014220) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 945853788618670227) (lf 927840490224205876) (lf 134153707094086) (lf 945853788618670227)) (node (lf 66524279136309) (lf 109963377180726) (lf 66524279136309) (lf 66524279136309)) (node (lf 1777753) (lf 882810542942093372) (lf 1777753) (lf 1777753)) (node (lf 70926621024313) (lf 14496235540) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 103914386186381) (lf 14631329882) (lf 103914386186381) (lf 103914386186381)) (node (lf 581699) (lf 8265105225299742343240) (lf 581699) (lf 581699)) (node (lf 123160135155868) (lf 6936606350433440595976) (lf 123160135155868) (lf 123160135155868)) (node (lf 3219847) (lf 107759119400996) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409392645) (lf 3227975) (lf 8707836073776157229098) (lf 1409392645)) (node (lf 129204361715851) (lf 102265050841116) (lf 129204361715851) (lf 129204361715851)) (node (lf 129207314800843) (lf 882810539720867852) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315742795) (lf 6936723446222775697420) (lf 7315742795) (lf 7315742795))) (node (node (lf 112710479126669) (lf 3375473) (lf 9002893916859104002108) (lf 112710479126669)) (node (lf 8929043885775664726162) (lf 100067638165556) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1089990970954113218) (lf 14966636582) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16443662547) (lf 129749620129812) (lf 16443662547) (lf 16443662547))) (node (node (lf 1237127) (lf 927848738104918074) (lf 120960775323736) (lf 1237127)) (node (lf 102816351084699) (lf 8855446063959214129210) (lf 102816351084699) (lf 102816351084699)) (node (lf 136903762043081) (lf 1098986074036666436) (lf 136903762043081) (lf 136903762043081)) (node (lf 8255332411) (lf 1098999263142838292) (lf 8255332411) (lf 8255332411))) (node (node (lf 778273) (lf 7379481334988652527632) (lf 778273) (lf 778273)) (node (lf 125907840311429) (lf 119860458373196) (lf 125907840311429) (lf 125907840311429)) (node (lf 12987084341976450662432) (lf 882780298319003656) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3522835) (lf 16375513124) (lf 3522835) (lf 3522835)))) (node (node (node (lf 4765048839) (lf 3457359) (lf 9002893911361545863218) (lf 4765048839)) (node (lf 7315365901) (lf 8265060165114212745244) (lf 7315365901) (lf 7315365901)) (node (lf 51132458639373) (lf 14965571604) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315742797) (lf 846753699786588172) (lf 7315742797) (lf 7315742797))) (node (node (lf 5301985295) (lf 3449251) (lf 1062952873401057340) (lf 5301985295)) (node (lf 31339638464533) (lf 8043681235024925491252) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327672078421) (lf 1098983323848310826) (lf 64327672078421) (lf 64327672078421)) (node (lf 13724918087123332661300) (lf 891810587452260372) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 1269787) (lf 12886237248) (lf 1062964968028962898) (lf 1269787)) (node (lf 4362575925) (lf 8855365002464456196160) (lf 4362575925) (lf 4362575925)) (node (lf 138003542139091) (lf 1098989372571549770) (lf 138003542139091) (lf 138003542139091)) (node (lf 115457138689183988937637950) (lf 1098971775351734308) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1564823) (lf 7379535378184181071888) (lf 1564823) (lf 1564823)) (node (lf 113812943986823) (lf 1008923970718318676) (lf 113812943986823) (lf 113812943986823)) (node (lf 1925349) (lf 7231970428395444469768) (lf 1925349) (lf 1925349)) (node (lf 3227941) (lf 6936741474914936373286) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1188989885118226436) (lf 3211609) (lf 1062952873400696888) (lf 1188989885118226436)) (node (lf 96218744414351) (lf 136349911810076) (lf 96218744414351) (lf 96218744414351)) (node (lf 990904631520952460) (lf 134155384815636) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584210991) (lf 107761535320076) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956873) (lf 1008895936393117712) (lf 9002956971651933814852) (lf 9731956873)) (node (lf 31339772796951) (lf 123157382692916) (lf 31339772796951) (lf 31339772796951)) (node (lf 103367511432038939215151126) (lf 105015977410616) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130775) (lf 891820483057057812) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698373275) (lf 13825761358) (lf 14698373275) (lf 14698373275)) (node (lf 516143) (lf 131954281152576) (lf 516143) (lf 516143)) (node (lf 51133398294605) (lf 15839518828) (lf 51133398294605) (lf 51133398294605)) (node (lf 8658034801) (lf 120952453529636) (lf 8658034801) (lf 8658034801))) (node (node (lf 1843361) (lf 918813494458548240) (lf 1843361) (lf 1843361)) (node (lf 48933166964745) (lf 131956428636256) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047258181) (lf 118756383326216) (lf 7047258181) (lf 7047258181)) (node (lf 3522863) (lf 134151559610406) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 286725) (lf 3359031) (lf 9002812842170206535722) (lf 286725)) (node (lf 303139) (lf 9150512881256066826256) (lf 303139) (lf 303139)) (node (lf 57730333745161) (lf 105012487553032) (lf 57730333745161) (lf 57730333745161)) (node (lf 7852564549) (lf 8117513223126915891208) (lf 7852564549) (lf 7852564549))) (node (node (lf 13490004101) (lf 3490139) (lf 990899676335603768) (lf 13490004101)) (node (lf 1433745) (lf 7084369475098456277038) (lf 1433745) (lf 1433745)) (node (lf 61028197556295) (lf 122607492284452) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194287) (lf 9002893890470824935436) (lf 16175194287) (lf 16175194287))) (node (node (lf 720655664502898824) (lf 9664225296) (lf 990899677141106756) (lf 720655664502898824)) (node (lf 65424633159703) (lf 8855274924974350483510) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415303) (lf 122608834625592) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781943) (lf 107759119400980) (lf 16577781943) (lf 16577781943))) (node (node (lf 51129505521685) (lf 131954482479188) (lf 51129505521685) (lf 51129505521685)) (node (lf 1581121) (lf 8265060189303468556360) (lf 1581121) (lf 1581121)) (node (lf 53332555702301) (lf 115461539561554) (lf 53332555702301) (lf 53332555702301)) (node (lf 8657838145) (lf 12616957988) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1204363) (lf 3506497) (lf 882798992432857130) (lf 1204363)) (node (lf 15503646887) (lf 6715425576528734748700) (lf 15503646887) (lf 15503646887)) (node (lf 58829174300683) (lf 1062954524547579912) (lf 58829174300683) (lf 58829174300683)) (node (lf 16577781927) (lf 765688905285795852) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624500363) (lf 3309923) (lf 1098999263142838328) (lf 13624500363)) (node (lf 102816619602099) (lf 117659421818926) (lf 102816619602099) (lf 102816619602099)) (node (lf 63228026200147) (lf 122609640030244) (lf 63228026200147) (lf 63228026200147)) (node (lf 140753663541484) (lf 1062926485121990668) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10182836931262867980292) (lf 837769597188259894) (lf 118760812511306) (lf 10182836931262867980292)) (node (lf 1405189058732695604) (lf 123157516910646) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 66526963769431) (lf 1004411581708681284) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643749955258445145505848) (lf 972892974139195412) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 121508719763613) (lf 1117024659922944112) (lf 121508719763613) (lf 121508719763613)) (node (lf 1663171) (lf 119860189937736) (lf 1663171) (lf 1663171)) (node (lf 778331) (lf 8117197971152999383048) (lf 778331) (lf 778331)) (node (lf 3350935) (lf 990900775847247908) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3490121) (lf 11945836594) (lf 4630814725)) (node (lf 1053944578863022218) (lf 7527172387765978988572) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8634004080183119200394) (lf 9396019212) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726091) (lf 6936741460621285212172) (lf 15906726091) (lf 15906726091))) (node (node (lf 918820095555379338) (lf 3539313) (lf 12617318460) (lf 918820095555379338)) (node (lf 31339638579237) (lf 7527136372163099492404) (lf 31339638579237) (lf 31339638579237)) (node (lf 51133264076883) (lf 882810541734133802) (lf 51133264076883) (lf 51133264076883)) (node (lf 16846315699) (lf 91266444738580) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282159239) (lf 12483584058) (lf 129757136912476) (lf 12282159239)) (node (lf 9224227824150620029098) (lf 7600959383852160712768) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16711950553) (lf 945864786217418822) (lf 16711950553) (lf 16711950553)) (node (lf 16846250171) (lf 11140382756) (lf 16846250171) (lf 16846250171))) (node (node (lf 86441664369572614215221262) (lf 7527082309176361648144) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1026932878448541828) (lf 981897974504915022) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1013431976714764448) (lf 972852292208590856) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3326229) (lf 118754235842596) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11208351879) (lf 3227987) (lf 11946229810) (lf 11208351879)) (node (lf 1433647) (lf 8265069172313467502620) (lf 1433647) (lf 1433647)) (node (lf 121509793849541) (lf 14965735444) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507057823949) (lf 990868890009927692) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13892706439) (lf 3416479) (lf 111063828348996) (lf 13892706439)) (node (lf 64325524299797) (lf 112162266251316) (lf 64325524299797) (lf 64325524299797)) (node (lf 64327672045637) (lf 882810542271004722) (lf 64327672045637) (lf 64327672045637)) (node (lf 136355885498548) (lf 1062947375842476052) (lf 136355885498548) (lf 136355885498548))) (node (node (lf 6107127827) (lf 963880284506996808) (lf 9003074076237361938520) (lf 6107127827)) (node (lf 106115557187741) (lf 1116998268757901376) (lf 106115557187741) (lf 106115557187741)) (node (lf 138003407855771) (lf 14966997074) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105535) (lf 909824986230177828) (lf 2105535) (lf 2105535))) (node (node (lf 4362346525) (lf 7896071233846752313360) (lf 4362346525) (lf 4362346525)) (node (lf 127007486173319) (lf 1117015860944044116) (lf 127007486173319) (lf 127007486173319)) (node (lf 1990887) (lf 8707709954294892953608) (lf 1990887) (lf 1990887)) (node (lf 3211559) (lf 107763280150566) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548871) (lf 3211577) (lf 990885382684344362) (lf 548871)) (node (lf 1368227) (lf 1116971880478834704) (lf 1368227) (lf 1368227)) (node (lf 110514274869385) (lf 882810539452432392) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676933) (lf 9003001974662858768392) (lf 15906676933) (lf 15906676933))) (node (node (lf 1646729) (lf 3293533) (lf 13556596792) (lf 1646729)) (node (lf 1581201) (lf 102266258800686) (lf 1581201) (lf 1581201)) (node (lf 131405532717255) (lf 122608163455012) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040911023) (lf 111060070252556) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570453523) (lf 13087506460) (lf 9003074065242245660740) (lf 5570453523)) (node (lf 135801968320663) (lf 7896071254737473241142) (lf 135801968320663) (lf 135801968320663)) (node (lf 118211661586583) (lf 122609640030264) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528440393833) (lf 945864778902454292) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 51131384569869) (lf 981902379597906006) (lf 51131384569869) (lf 51131384569869)) (node (lf 11806492703664705601568) (lf 113263120072776) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 12839352759550854397980) (lf 1099000919121363032) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 17248952545) (lf 1062952873400696868) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1597587) (lf 3195205) (lf 115460130095146) (lf 1597587)) (node (lf 1360008) (lf 8043591149838238384156) (lf 1360008) (lf 1360008)) (node (lf 99740291233316286277107722) (lf 105012755988492) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 66528037642313) (lf 882782497342259212) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5167521805) (lf 3260777) (lf 7305793462074738245692) (lf 5167521805)) (node (lf 133603213615283) (lf 136351119769646) (lf 133603213615283) (lf 133603213615283)) (node (lf 102158438020456222141603906) (lf 129757338239012) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7852679219) (lf 107756703219732) (lf 7852679219) (lf 7852679219))) (node (node (lf 83418980840616371454885892) (lf 100066497560630) (lf 134153975529546) (lf 83418980840616371454885892)) (node (lf 94905178124558541550665754) (lf 7600923351756606799930) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526426865737) (lf 14966882372) (lf 66526426865737) (lf 66526426865737)) (node (lf 1153058410315284696) (lf 1098993765584617492) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 990895282853224602) (lf 16644333688) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 97926681115943860034904130) (lf 131954818023496) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1827035) (lf 9126969352) (lf 1827035) (lf 1827035)) (node (lf 3326217) (lf 990902974870536228) (lf 3326217) (lf 3326217)))) (node (node (node (lf 107761535877253) (lf 3260747) (lf 103366038880306) (lf 107761535877253)) (node (lf 7315218469) (lf 8043681221830785957916) (lf 7315218469) (lf 7315218469)) (node (lf 51132458688581) (lf 972882532268441612) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846250187) (lf 8117333081340843999244) (lf 16846250187) (lf 16846250187))) (node (node (lf 1140973579) (lf 3277173) (lf 945859282820808764) (lf 1140973579)) (node (lf 64325524299827) (lf 8265006135112823734324) (lf 64325524299827) (lf 64325524299827)) (node (lf 51132995625029) (lf 12819185706) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528306045013) (lf 891806189405683732) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 14563942537) (lf 927848738507571264) (lf 134156257230956) (lf 14563942537)) (node (lf 1548349) (lf 8265042170506912530496) (lf 1548349) (lf 1548349)) (node (lf 51133398278219) (lf 1099000917913403462) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056887) (lf 846770192460890148) (lf 1056887) (lf 1056887))) (node (node (lf 1564833) (lf 98965710602256) (lf 1564833) (lf 1564833)) (node (lf 98531217821735768226848834) (lf 13825114190) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 843877) (lf 91268592222216) (lf 843877) (lf 843877)) (node (lf 3522845) (lf 1062970465587003428) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13356032135) (lf 3490133) (lf 8707836078174203740210) (lf 13356032135)) (node (lf 11142328850567594819598) (lf 10469670940) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 121509793849485) (lf 122608834625556) (lf 121509793849485) (lf 121509793849485)) (node (lf 131957302051020) (lf 103363488743436) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 10035172900632860393480) (lf 3506559) (lf 13154189380) (lf 10035172900632860393480)) (node (lf 134153036538034) (lf 981883680853753908) (lf 134153036538034) (lf 134153036538034)) (node (lf 102762974726248130400632900) (lf 11946156082) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023543) (lf 115454224302100) (lf 2023543) (lf 2023543))) (node (node (lf 10537361547) (lf 1117002671837872200) (lf 10537361547) (lf 10537361547)) (node (lf 105565801365684) (lf 9150548936441364922432) (lf 105565801365684) (lf 105565801365684)) (node (lf 9224371956933029675162) (lf 14967079004) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056383) (lf 97863514603556) (lf 2056383) (lf 2056383))) (node (node (lf 6510092321) (lf 7527172381168909221904) (lf 6510092321) (lf 6510092321)) (node (lf 8486466154191170060422) (lf 8265123247394833252438) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925283) (lf 8117450172732132589576) (lf 1925283) (lf 1925283)) (node (lf 3326251) (lf 9002902911963730853926) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 103365502009386) (lf 1138821)) (node (lf 1368103) (lf 9150566924451595370512) (lf 1368103) (lf 1368103)) (node (lf 972888033719779464) (lf 12818907144) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7986815079) (lf 765688905285664780) (lf 7986815079) (lf 7986815079))) (node (node (lf 9597722763) (lf 3440993) (lf 14496235576) (lf 9597722763)) (node (lf 131954281660560) (lf 7600959373956556062766) (lf 131954281660560) (lf 131954281660560)) (node (lf 1071978770998051014) (lf 122608834625572) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 70926084186217) (lf 9396092940) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 12013756563) (lf 11678277678) (lf 120959567364166) (lf 12013756563)) (node (lf 1107989974220062870) (lf 105565330604086) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9076798002144061571222) (lf 129757338239032) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528306077785) (lf 1098987168514752532) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 85837127663781805736280076) (lf 1008926174237950042) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1153027620231151776) (lf 1080973869248577608) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 123709890863261) (lf 1099008066416705644) (lf 123709890863261) (lf 123709890863261)) (node (lf 3162371) (lf 945863679390810148) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409359877) (lf 3342661) (lf 129753781469226) (lf 1409359877)) (node (lf 90068884532267569981440010) (lf 7084387479601361141788) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 113813212455051) (lf 105012756152332) (lf 113813212455051) (lf 113813212455051)) (node (lf 13282196226605860044872) (lf 76972793561100) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 112710479093899) (lf 3195245) (lf 8117450201319434911804) (lf 112710479093899)) (node (lf 133603213598867) (lf 819754093865517108) (lf 133603213598867) (lf 133603213598867)) (node (lf 120410953375891) (lf 1004410480183771174) (lf 120410953375891) (lf 120410953375891)) (node (lf 111830139851395719213236274) (lf 118753161674772) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 5838659603) (lf 12215148598) (lf 14093713490) (lf 5838659603)) (node (lf 138001394393267) (lf 9150485882748046737466) (lf 138001394393267) (lf 138001394393267)) (node (lf 123709622509769) (lf 107764958167108) (lf 123709622509769) (lf 123709622509769)) (node (lf 140754200477912) (lf 1098997064119549972) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 270363) (lf 702640712344371216) (lf 270363) (lf 270363)) (node (lf 125907840344261) (lf 13690896460) (lf 125907840344261) (lf 125907840344261)) (node (lf 12987084341976450695256) (lf 1098953083653881864) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3457297) (lf 14764703780) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2617319431) (lf 3359055) (lf 107764085456946) (lf 2617319431)) (node (lf 4093943821) (lf 918820091528314908) (lf 4093943821) (lf 4093943821)) (node (lf 51132458688525) (lf 1062972117002059788) (lf 51132458688525) (lf 51132458688525)) (node (lf 1941613) (lf 97865930522636) (lf 1941613) (lf 1941613))) (node (node (lf 3154239499) (lf 3277175) (lf 9002983988851651575868) (lf 3154239499)) (node (lf 33538930286629) (lf 7600959377255090946100) (lf 33538930286629) (lf 33538930286629)) (node (lf 46734814781461) (lf 990896932791222314) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724918087124272185396) (lf 1098971775351734292) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 14496743560) (lf 1080971125838446656) (lf 990907373722501202) (lf 14496743560)) (node (lf 4094124085) (lf 112163071557696) (lf 4094124085) (lf 4094124085)) (node (lf 104576584825608357357961242) (lf 1004418179181199434) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007727) (lf 972870983906312228) (lf 1007727) (lf 1007727))) (node (node (lf 1564827) (lf 8855256889685120040976) (lf 1564827) (lf 1564827)) (node (lf 98531217821735768159698950) (lf 9150666037728258162766) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 942187) (lf 8707628889501600137224) (lf 942187) (lf 942187)) (node (lf 3490079) (lf 1099008059235991588) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9740205138888510980100) (lf 3490135) (lf 972880879511109688) (lf 9740205138888510980100)) (node (lf 11745419407) (lf 119857237147676) (lf 11745419407) (lf 11745419407)) (node (lf 130305886822541) (lf 12818645012) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584211051) (lf 8707709956493916209164) (lf 7584211051) (lf 7584211051))) (node (node (lf 1224996691971784712) (lf 900827137522073616) (lf 8117513256112264724548) (lf 1224996691971784712)) (node (lf 16376103093) (lf 117659824472116) (lf 16376103093) (lf 16376103093)) (node (lf 48934106488855) (lf 990896933328093234) (lf 48934106488855) (lf 48934106488855)) (node (lf 113038991888536552793096246) (lf 12616957972) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 14698111123) (lf 1008919577168183374) (lf 14698111123) (lf 14698111123)) (node (lf 532543) (lf 9150593972437638709312) (lf 532543) (lf 532543)) (node (lf 53332555817045) (lf 15838576703) (lf 53332555817045) (lf 53332555817045)) (node (lf 1958111) (lf 107756703383588) (lf 1958111) (lf 1958111))) (node (node (lf 15100813469) (lf 8265042144118633463824) (lf 15100813469) (lf 15100813469)) (node (lf 57729259987013) (lf 123159932829786) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876069) (lf 8117459179931387346952) (lf 1876069) (lf 1876069)) (node (lf 3359023) (lf 120957419880486) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138823) (lf 3375425) (lf 8707709972986590625834) (lf 1138823)) (node (lf 12282355879) (lf 131951059927056) (lf 12282355879) (lf 12282355879)) (node (lf 118760746287240) (lf 1004418174752014344) (lf 118760746287240) (lf 118760746287240)) (node (lf 6912794663) (lf 9395404812) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476787339) (lf 3539297) (lf 16375513144) (lf 11476787339)) (node (lf 63225878437907) (lf 9150485876150976970798) (lf 63225878437907) (lf 63225878437907)) (node (lf 8781650092016033906830) (lf 1564708) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657395039200723048) (lf 8707836057283482812428) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 46731190509587) (lf 12080021539) (lf 8117513257211776352326) (lf 46731190509587)) (node (lf 66524816023607) (lf 1116992771199762486) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332287348821) (lf 12819333180) (lf 53332287348821) (lf 53332287348821)) (node (lf 66527500640313) (lf 14764703764) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 121506572230797) (lf 1080987066810892384) (lf 121506572230797) (lf 121506572230797)) (node (lf 614467) (lf 9150548940839411433544) (lf 614467) (lf 614467)) (node (lf 1008927827197264028) (lf 7231754255613330292744) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3285391) (lf 1062957271447273508) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483134469) (lf 3260743) (lf 8707854088174666743850) (lf 2483134469)) (node (lf 129205167022219) (lf 7379562406379015110684) (lf 129205167022219) (lf 129205167022219)) (node (lf 120410416439435) (lf 1004410478438940684) (lf 120410416439435) (lf 120410416439435)) (node (lf 7315742763) (lf 91268860657676) (lf 7315742763) (lf 7315742763))) (node (node (lf 112710479093893) (lf 3441009) (lf 108864268189756) (lf 112710479093893)) (node (lf 8929061900174174208146) (lf 7379535397975390371892) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 981902380672499858) (lf 1099000915765919782) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16443662515) (lf 134148203511828) (lf 16443662515) (lf 16443662515))) (node (node (lf 1499287) (lf 1008908582051905594) (lf 14496366680) (lf 1499287)) (node (lf 138001260109995) (lf 123157785346106) (lf 138001260109995) (lf 138001260109995)) (node (lf 14564384969) (lf 1099000917779185732) (lf 14564384969) (lf 14564384969)) (node (lf 8255135803) (lf 129749620686868) (lf 8255135803) (lf 8255135803))) (node (node (lf 221207) (lf 95667175669776) (lf 221207) (lf 221207)) (node (lf 1026932878649893058) (lf 9150593979034708475980) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 141302345474265) (lf 891787497707962376) (lf 141302345474265) (lf 141302345474265)) (node (lf 3178773) (lf 990907372917112868) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9597689991) (lf 3490127) (lf 108863597101106) (lf 9597689991)) (node (lf 1351112876378849292) (lf 112160655638556) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 59928551661581) (lf 122606686879764) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584194661) (lf 882782497342423052) (lf 7584194661) (lf 7584194661))) (node (node (lf 13892722831) (lf 3506553) (lf 1098981670956892220) (lf 13892722831)) (node (lf 64325255864357) (lf 8265042163909842763828) (lf 64325255864357) (lf 64325255864357)) (node (lf 51133264076821) (lf 1099000916034355242) (lf 51133264076821) (lf 51133264076821)) (node (lf 136905641320629) (lf 11945787412) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1946378251) (lf 13087801408) (lf 1098993765584797778) (lf 1946378251)) (node (lf 35738221977629) (lf 9150512907644345892928) (lf 35738221977629) (lf 35738221977629)) (node (lf 121510733439131) (lf 1099000918181838922) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105595) (lf 97860293378084) (lf 2105595) (lf 2105595))) (node (node (lf 1826967) (lf 102264245534736) (lf 1826967) (lf 1826967)) (node (lf 127008023060679) (lf 1117010363385823316) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990885) (lf 7305757404690416893960) (lf 1990885) (lf 1990885)) (node (lf 3260709) (lf 8707628905994274553894) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1122439) (lf 3277145) (lf 1098981670956531768) (lf 1122439)) (node (lf 131403384971431) (lf 6715425586424339398702) (lf 131403384971431) (lf 131403384971431)) (node (lf 1062962225558880396) (lf 122606686879780) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7449731119) (lf 7969876222341210996748) (lf 7449731119) (lf 7449731119))) (node (node (lf 88520417976457) (lf 1116982327450206224) (lf 8117540277710028996676) (lf 88520417976457)) (node (lf 31339772698647) (lf 131953475846196) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215052822) (lf 122608163455032) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130743) (lf 13153894420) (lf 16712130743) (lf 16712130743))) (node (node (lf 8043618171440365453450) (lf 13826023502) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581247) (lf 136352327729216) (lf 1581247) (lf 1581247)) (node (lf 51133398294557) (lf 16376127604) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658034785) (lf 6979780644) (lf 8658034785) (lf 8658034785))) (node (node (lf 12953329809) (lf 9150503874056812068880) (lf 12953329809) (lf 12953329809)) (node (lf 57729259986953) (lf 136354475212896) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258149) (lf 120955406614536) (lf 7047258149) (lf 7047258149)) (node (lf 3162419) (lf 9002956955159259398182) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 90119) (lf 3424567) (lf 846770192461004842) (lf 90119)) (node (lf 319523) (lf 113259361976336) (lf 319523) (lf 319523)) (node (lf 12101532535098123534344) (lf 860280996443275272) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7852564517) (lf 8707809033486695284744) (lf 7852564517) (lf 7852564517))) (node (node (lf 13490004101) (lf 3178845) (lf 1062957271447273528) (lf 13490004101)) (node (lf 1974447) (lf 819750795330633774) (lf 1974447) (lf 1974447)) (node (lf 12322848423038629232654) (lf 12818251812) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16040943823) (lf 108861046964236) (lf 16040943823) (lf 16040943823))) (node (node (lf 1204243) (lf 13087408144) (lf 9003002007648207601732) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 7379562420672666271798) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441649815) (lf 1564728) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577650871) (lf 1062957271447273492) (lf 16577650871) (lf 16577650871))) (node (node (lf 33537050976269) (lf 136352529055828) (lf 33537050976269) (lf 33537050976269)) (node (lf 11806208975238779568160) (lf 9150503904843137646664) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 51132995575837) (lf 1062964973599031378) (lf 51132995575837) (lf 51132995575837)) (node (lf 17249018097) (lf 972880879511109668) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1335435) (lf 3522881) (lf 8707746001783609655338) (lf 1335435)) (node (lf 15503515783) (lf 7379508363183486566428) (lf 15503515783) (lf 15503515783)) (node (lf 99740291233317385855918146) (lf 1098983321566609416) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 15503777959) (lf 801717702841630732) (lf 15503777959) (lf 15503777959))) (node (node (lf 7453250302387237781643) (lf 3342691) (lf 129749620686904) (lf 7453250302387237781643)) (node (lf 100617462112403) (lf 9150593962542034059310) (lf 100617462112403) (lf 100617462112403)) (node (lf 50033483997203) (lf 122610311200804) (lf 50033483997203) (lf 50033483997203)) (node (lf 1990771) (lf 1098955282677825548) (lf 1990771) (lf 1990771))) (node (node (lf 10182981046450943836164) (lf 864791194952532022) (lf 120959835799626) (lf 10182981046450943836164)) (node (lf 1531963) (lf 9150666024534118629430) (lf 1531963) (lf 1531963)) (node (lf 66526426882121) (lf 13153894463) (lf 66526426882121) (lf 66526426882121)) (node (lf 113643749955257345633878072) (lf 990907372917112852) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 121508719730829) (lf 1117024662070427760) (lf 121508719730829) (lf 121508719730829)) (node (lf 1728707) (lf 9150593976835685220424) (lf 1728707) (lf 1728707)) (node (lf 778327) (lf 8707493781512778776584) (lf 778327) (lf 778327)) (node (lf 3178761) (lf 1062958370958917668) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9463472261) (lf 3162443) (lf 990889780730855474) (lf 9463472261)) (node (lf 8633913991695749628042) (lf 7600959364060951412764) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8634058123378647646346) (lf 14966423564) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15906726059) (lf 7231889365801174908940) (lf 15906726059) (lf 15906726059))) (node (node (lf 918820095354028164) (lf 3424627) (lf 129754989428796) (lf 918820095354028164)) (node (lf 31339638579221) (lf 7600923348458071916596) (lf 31339638579221) (lf 31339638579221)) (node (lf 48933972369477) (lf 891817740988891178) (lf 48933972369477) (lf 48933972369477)) (node (lf 16309182643) (lf 1098969576328445972) (lf 16309182643) (lf 16309182643))) (node (node (lf 14429642887) (lf 13087752250) (lf 134155183489116) (lf 14429642887)) (node (lf 9224227824150620029082) (lf 900825484228100160) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16711885001) (lf 1004418178912763974) (lf 16711885001) (lf 16711885001)) (node (lf 16846119099) (lf 1062940778772611108) (lf 16846119099) (lf 16846119099))) (node (node (lf 1319067) (lf 810727103401459728) (lf 1319067) (lf 1319067)) (node (lf 1630279) (lf 1008919572671791182) (lf 1630279) (lf 1630279)) (node (lf 9445746397716005191840) (lf 990866690986508296) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3391773) (lf 1062968266563715108) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355835527) (lf 3277139) (lf 129754318340146) (lf 13355835527)) (node (lf 11142112669538808283150) (lf 963856087936303132) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130305886871749) (lf 122608163454996) (lf 130305886871749) (lf 130305886871749)) (node (lf 1080994218402152652) (lf 76972793724940) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 13892968591) (lf 3359103) (lf 115461874925636) (lf 13892968591)) (node (lf 64324987297813) (lf 927840484922605620) (lf 64324987297813) (lf 64324987297813)) (node (lf 51132995510293) (lf 891817741525762098) (lf 51132995510293) (lf 51132995510293)) (node (lf 1117027414004498612) (lf 103358120001556) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 3959644171) (lf 1008916280780783688) (lf 1099008059235991656) (lf 3959644171)) (node (lf 103916399665309) (lf 12885590080) (lf 103916399665309) (lf 103916399665309)) (node (lf 138003407790235) (lf 14496292952) (lf 138003407790235) (lf 138003407790235)) (node (lf 2056439) (lf 11945787428) (lf 2056439) (lf 2056439))) (node (node (lf 6509830173) (lf 8855301925681393827856) (lf 6509830173) (lf 6509830173)) (node (lf 8486466157489772093634) (lf 15033172052) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1892515) (lf 7305793433487435923464) (lf 1892515) (lf 1892515)) (node (lf 3309863) (lf 7748515307749944885286) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 155659) (lf 3277113) (lf 1062942977796014122) (lf 155659)) (node (lf 1400995) (lf 9664364560) (lf 1400995) (lf 1400995)) (node (lf 119310502125705) (lf 1004410478170505224) (lf 119310502125705) (lf 119310502125705)) (node (lf 16443547845) (lf 1062924286098735112) (lf 16443547845) (lf 16443547845))) (node (node (lf 1138699) (lf 3318163) (lf 990902974870536248) (lf 1138699)) (node (lf 1974465) (lf 7379562416274619760686) (lf 1974465) (lf 1974465)) (node (lf 113813078204559) (lf 107764957872164) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040714415) (lf 115458116829196) (lf 16040714415) (lf 16040714415))) (node (node (lf 82814444134824463330082835) (lf 900827139535339566) (lf 111063962566726) (lf 82814444134824463330082835)) (node (lf 855784546461073558) (lf 8265006136212335362102) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 135804116066455) (lf 120959097602104) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528440393785) (lf 972886377069330452) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 85835946946058649289785356) (lf 1008923977362178134) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 11806492703664705568800) (lf 963880277192114248) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 123709890977997) (lf 120959097700444) (lf 123709890977997) (lf 123709890977997)) (node (lf 17248952513) (lf 1098981670956531748) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 7158066364012550996100) (lf 3227973) (lf 118758665027626) (lf 7158066364012550996100)) (node (lf 1400875) (lf 8264952078723155656732) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385788735498) (lf 122604942032908) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13282196226605860044900) (lf 9395535884) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 5167620109) (lf 3309929) (lf 107764756545596) (lf 5167620109)) (node (lf 133602810945683) (lf 6863008549512073887796) (lf 133602810945683) (lf 133602810945683)) (node (lf 102157552558725185994768402) (lf 134153237332004) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7986896947) (lf 108856349065236) (lf 7986896947) (lf 7986896947))) (node (node (lf 10182981059645553156100) (lf 963870386754863158) (lf 1062960569982451786) (lf 10182981059645553156100)) (node (lf 94905178124558541550600218) (lf 9150449853951027707962) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66526963769417) (lf 945863686705791044) (lf 66526963769417) (lf 66526963769417)) (node (lf 140754200477940) (lf 990910671452045332) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 8117414157133615939724) (lf 16644595832) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 97926681079912863791333380) (lf 136352864600136) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1827031) (lf 945830694041583624) (lf 1827031) (lf 1827031)) (node (lf 3375377) (lf 1062960569982205988) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1105927) (lf 3293515) (lf 7969840214434912895026) (lf 1105927)) (node (lf 4093992973) (lf 8265042150715703230492) (lf 4093992973) (lf 4093992973)) (node (lf 59928551710789) (lf 990896930777956364) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846250155) (lf 765688909446594572) (lf 16846250155) (lf 16846250155))) (node (node (lf 1140973575) (lf 3309941) (lf 8117540273311982485564) (lf 1140973575)) (node (lf 29140480991253) (lf 8855301945472603127860) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327672045651) (lf 11409285162) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528305913909) (lf 11408850964) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10738647176) (lf 963877535526600768) (lf 8117540285406610391122) (lf 10738647176)) (node (lf 35738222026805) (lf 8855337980866691924032) (lf 35738222026805) (lf 35738222026805)) (node (lf 67626206978123) (lf 13557555274) (lf 67626206978123) (lf 67626206978123)) (node (lf 1056879) (lf 882798990016725028) (lf 1056879) (lf 1056879))) (node (node (lf 1826977) (lf 7084369458605781860368) (lf 1826977) (lf 1826977)) (node (lf 98530627489893313900199942) (lf 8265123242996786741326) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 942181) (lf 765686707202113544) (lf 942181) (lf 942181)) (node (lf 3359007) (lf 1098999263142838308) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7305658333200028598407) (lf 3408215) (lf 1098976173398753330) (lf 7305658333200028598407)) (node (lf 11745452199) (lf 8043744272225569259548) (lf 11745452199) (lf 11745452199)) (node (lf 130305886871693) (lf 1564692) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307833233612) (lf 7969840193544191967244) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 10035172900632860393480) (lf 3539327) (lf 129755526299716) (lf 10035172900632860393480)) (node (lf 134153036538034) (lf 1080962874132299828) (lf 134153036538034) (lf 134153036538034)) (node (lf 1761367) (lf 14966734898) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 120952453529620) (lf 8121147479) (lf 8121147479))) (node (node (lf 12550643867) (lf 13423370312) (lf 12550643867) (lf 12550643867)) (node (lf 105565801365660) (lf 117660629778496) (lf 105565801365660) (lf 105565801365660)) (node (lf 9224371956933029609626) (lf 1564776) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023663) (lf 1062947375842476068) (lf 2023663) (lf 2023663))) (node (node (lf 1319069) (lf 7600959357463881646096) (lf 1319069) (lf 1319069)) (node (lf 8486466157489704943750) (lf 9150593984532266614870) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990851) (lf 8707745983091911983112) (lf 1990851) (lf 1990851)) (node (lf 3375405) (lf 111061815083046) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204357) (lf 3506491) (lf 7969840210036866383914) (lf 1204357)) (node (lf 10847144912193109418018) (lf 119856431841296) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 110514207752328) (lf 9127583752) (lf 110514207752328) (lf 110514207752328)) (node (lf 7047274567) (lf 76969572204556) (lf 7047274567) (lf 7047274567))) (node (node (lf 10403029131) (lf 3473761) (lf 14764703800) (lf 10403029131)) (node (lf 1466419) (lf 900815588623450158) (lf 1466419) (lf 1466419)) (node (lf 999912930287337614) (lf 111063492804644) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13577380161132323242088) (lf 129751768203276) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 14161240211) (lf 11677491246) (lf 13288407110) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 8855337975369133785142) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061472918) (lf 134153237332024) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528306077753) (lf 13556596756) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 85837127663780156267462668) (lf 1117012565295038554) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1597507) (lf 1117002666804412488) (lf 1597507) (lf 1597507)) (node (lf 123160135155916) (lf 630578715964833800) (lf 123160135155916) (lf 123160135155916)) (node (lf 3187075) (lf 972885277557686308) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483101701) (lf 3162439) (lf 134151828045866) (lf 2483101701)) (node (lf 102816082649227) (lf 7379535384781250838556) (lf 102816082649227) (lf 102816082649227)) (node (lf 129207314784459) (lf 122604942196748) (lf 129207314784459) (lf 129207314784459)) (node (lf 13282196226605860028488) (lf 1098955282677268492) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 86321394720901) (lf 3244397) (lf 882808888037507132) (lf 86321394720901)) (node (lf 6863008549520194945170) (lf 8264961099116549947444) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 133605092909203) (lf 12819152934) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577896691) (lf 120952453365780) (lf 16577896691) (lf 16577896691))) (node (node (lf 5838921751) (lf 13087719478) (lf 129756465823826) (lf 5838921751)) (node (lf 103916399583387) (lf 109963645616186) (lf 103916399583387) (lf 103916399583387)) (node (lf 136904298930391) (lf 1062957277017636932) (lf 136904298930391) (lf 136904298930391)) (node (lf 140754200461528) (lf 120953259130900) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 270359) (lf 9150287701274697891856) (lf 270359) (lf 270359)) (node (lf 112713432342661) (lf 8265105227498765598796) (lf 112713432342661) (lf 112713432342661)) (node (lf 106390194929471084095537184) (lf 765686706262540296) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3490065) (lf 852004) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4764803079) (lf 3408207) (lf 7748515314347014651954) (lf 4764803079)) (node (lf 7315365925) (lf 7896125283639350624284) (lf 7315365925) (lf 7315365925)) (node (lf 59928551710733) (lf 1098983321835044876) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129722712141) (lf 7969795157547918180364) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 5301723147) (lf 3375481) (lf 990895279094595644) (lf 5301723147)) (node (lf 33538930286613) (lf 900818887158333492) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327135158293) (lf 105014769811498) (lf 64327135158293) (lf 64327135158293)) (node (lf 112434528969722038816768052) (lf 97860293378068) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 118757994446984) (lf 1116998271643877440) (lf 8707854110164899299410) (lf 118757994446984)) (node (lf 33539064504349) (lf 927847081992372288) (lf 33539064504349) (lf 33539064504349)) (node (lf 104576584825608357357895706) (lf 111063493050442) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 974959) (lf 990885382684229668) (lf 974959) (lf 974959))) (node (node (lf 1826971) (lf 9150404794865009737744) (lf 1826971) (lf 1826971)) (node (lf 118211393167559) (lf 131955220676686) (lf 118211393167559) (lf 118211393167559)) (node (lf 106994141370981130044981282) (lf 97865662087176) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178789) (lf 6567806593440074252326) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1188989884648439812) (lf 3539287) (lf 990895278289027128) (lf 1188989884648439812)) (node (lf 16040452263) (lf 123155772080156) (lf 16040452263) (lf 16040452263)) (node (lf 130306960629901) (lf 129755190755348) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584211047) (lf 9002857861673805905932) (lf 7584211047) (lf 7584211047))) (node (node (lf 1224996691971768328) (lf 927848735286345744) (lf 945863680867319876) (lf 1224996691971768328)) (node (lf 1499191) (lf 119858847760436) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151174) (lf 1062954527366152242) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130803) (lf 945859281344233492) (lf 16712130803) (lf 16712130803))) (node (node (lf 12550627467) (lf 1080977171206242382) (lf 12550627467) (lf 12550627467)) (node (lf 516155) (lf 123158187999296) (lf 516155) (lf 516155)) (node (lf 53332555817037) (lf 15839256684) (lf 53332555817037) (lf 53332555817037)) (node (lf 1958079) (lf 458788) (lf 1958079) (lf 1958079))) (node (node (lf 1319057) (lf 9150485859658302554128) (lf 1319057) (lf 1319057)) (node (lf 40136939708425) (lf 9150666044325327929434) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315726437) (lf 111059801817096) (lf 7315726437) (lf 7315726437)) (node (lf 3408175) (lf 11140923430) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1204359) (lf 3408193) (lf 9002857878166480322602) (lf 1204359)) (node (lf 11745419399) (lf 136349106503696) (lf 11745419399) (lf 11745419399)) (node (lf 1663051) (lf 972882532000006152) (lf 1663051) (lf 1663051)) (node (lf 16040911047) (lf 972854491231715340) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624270987) (lf 3162467) (lf 990907372917112888) (lf 13624270987)) (node (lf 92484965266054652776169490) (lf 109962840309806) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1728595) (lf 778276) (lf 1728595) (lf 1728595)) (node (lf 1657395039200706664) (lf 9002983962463372509196) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 46732801122323) (lf 12080930868) (lf 990900776652734534) (lf 46732801122323)) (node (lf 66524816023605) (lf 12214501430) (lf 66524816023605) (lf 66524816023605)) (node (lf 48934106603593) (lf 12617244732) (lf 48934106603593) (lf 48934106603593)) (node (lf 113643749955258445950943320) (lf 851988) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 121508719730843) (lf 1117015865977405536) (lf 121508719730843) (lf 121508719730843)) (node (lf 680003) (lf 117661166649416) (lf 680003) (lf 680003)) (node (lf 121510666272924) (lf 7305541231908302716936) (lf 121510666272924) (lf 121510666272924)) (node (lf 3293443) (lf 1098986069003108388) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630618117) (lf 3293511) (lf 9003001993354556440618) (lf 4630618117)) (node (lf 837765199679471754) (lf 864776895999770652) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 129206509461643) (lf 891817738975625228) (lf 129206509461643) (lf 129206509461643)) (node (lf 7181262891) (lf 7969741114352389636108) (lf 7181262891) (lf 7181262891))) (node (node (lf 702640716170477700) (lf 3457393) (lf 891816087292264508) (lf 702640716170477700)) (node (lf 8929061901273685835922) (lf 837768492375031860) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1089988771729391762) (lf 860285396771553322) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880275) (lf 882796790993436692) (lf 16577880275) (lf 16577880275))) (node (node (lf 1761431) (lf 1080966176089964602) (lf 129756868477016) (lf 1761431)) (node (lf 138001260109979) (lf 9150666026733141884986) (lf 138001260109979) (lf 138001260109979)) (node (lf 16711885015) (lf 13289119814) (lf 16711885015) (lf 16711885015)) (node (lf 16846315739) (lf 134148204068884) (lf 16846315739) (lf 16846315739))) (node (node (lf 221199) (lf 6715425569931664982032) (lf 221199) (lf 221199)) (node (lf 918844288368394372) (lf 123158993305676) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123709890961569) (lf 909801896485879816) (lf 123709890961569) (lf 123709890961569)) (node (lf 3195157) (lf 115455700910116) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10134560903) (lf 3539279) (lf 9002902918560800620594) (lf 10134560903)) (node (lf 1351139265865924644) (lf 927827290783072284) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 59929625468941) (lf 105014769303572) (lf 59929625468941) (lf 59929625468941)) (node (lf 7584194637) (lf 909804095509299212) (lf 7584194637) (lf 7584194637))) (node (node (lf 11745222795) (lf 3539321) (lf 108864805060676) (lf 11745222795)) (node (lf 64325255864341) (lf 8855337974269622157364) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327403610181) (lf 105015306289202) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905641205941) (lf 945853783786012692) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 3959660571) (lf 918844286085726280) (lf 9003074072938827055186) (lf 3959660571)) (node (lf 4362575901) (lf 113262583201856) (lf 4362575901) (lf 4362575901)) (node (lf 138003542139083) (lf 14093533247) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105591) (lf 846774590507466788) (lf 2105591) (lf 2105591))) (node (node (lf 1564815) (lf 7379562399781945344016) (lf 1564815) (lf 1564815)) (node (lf 118210990497927) (lf 1008926169741606996) (lf 118210990497927) (lf 118210990497927)) (node (lf 1876163) (lf 103363220307976) (lf 1876163) (lf 1876163)) (node (lf 3309861) (lf 11140530214) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13490004103) (lf 3359067) (lf 909834881834975288) (lf 13490004103)) (node (lf 131403384971407) (lf 7084360467899201519662) (lf 131403384971407) (lf 131403384971407)) (node (lf 1062970472097464460) (lf 105014769303588) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175194347) (lf 8117450174931155845132) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731940489) (lf 1116999919636250640) (lf 972885278631592004) (lf 9731940489)) (node (lf 30239992635415) (lf 136351522422836) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441748167) (lf 107764957872184) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880279) (lf 945863679390810132) (lf 16577880279) (lf 16577880279))) (node (node (lf 1286173) (lf 117660831105108) (lf 1286173) (lf 1286173)) (node (lf 1564859) (lf 918844280784126024) (lf 1564859) (lf 1564859)) (node (lf 51133398229021) (lf 16375513183) (lf 51133398229021) (lf 51133398229021)) (node (lf 8658034753) (lf 129749620293668) (lf 8658034753) (lf 8658034753))) (node (node (lf 15100813457) (lf 112159850332176) (lf 15100813457) (lf 15100813457)) (node (lf 57730333745221) (lf 136355548954736) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852630117) (lf 9127657480) (lf 7852630117) (lf 7852630117)) (node (lf 3195187) (lf 8707836071577133973542) (lf 3195187) (lf 3195187)))))))
set_option maxRecDepth 524288 in
private def p34145 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15ae2d6856a8adf16b42b742d9874a0b622e2c5ab0b89170e2d585c28b9316ac2e452538746494a915c3a724554876107921ca34716bc8d141b3842206ca8d6c38123591f463e881c4a4c3010c1d84e0d9c1a0ec292fc5e50dc521d644d8874900f236c403525d80ca078292dc16f03513b1e0848a409d873b0c763525984e2027412152578f86233a92ac6250e5d22ae30688aaa4a701b431383eea4a3038c06f802e87630e641d8524f87021bf409e8312a49b168c3c285b69fcf49043524f259e4a132427184df1dfd3c9679284d709a63c02792cf2509d643ca25fc3a7097d3b0e9268ec309d63f9a926c4d709a63afa925c35f0b0648e2924c4d721e943de27584d721ed1f363be85a7248e128443f888111d22394448886f240206dc27d41938efa14ac2c1923b03ce22740c988290f9948e60f69238a48f05a439e84a10aa949160fb814e832302ac8ed8190a447488c7ca8ead09a23e622ddc5a30b750f0e02483c2a48716bc2d58548a4831a0433f85f2a47f0e0409e830ea47b225446cc8db11b148ee2d181e70b0616da5b8cb6316d612845b8522584de09027fecf092206132c87d4fe99e76441c26a915894830e64021812b1c1a0ec225fc6c7097d28e69128a4106a228e2763cec71ffa13547f44d8b98f6362c26a8d3c897f046425f52398b461e142db91cd071948de1d286510be50f1602583c4868f0dfc1a35235838e07440a747ed90361fb2919c1cf03ba053a918d227245f07bc0e881aca45b0afc017823702ee0d22915c5ad0b5e12ea914c6250c421de2150c20b0541489e0f7814ea44b0d641af8b2ea447488c75984cd1d6d488e27384d51f7948861d384bea43f185c02b8633231b01dc3fac8af0f57223c3d547a5a31a1fd230dc0d104d90c0630d86af0602175c10d87a5114d0d261bf8348a43b19440528244a43717ec3194a458d1a1a242f945cb8f1a172a4f6c9ed0156291290cc4030bf60ec290bc7670eba1cd290ac13f0a29484e01f92118c020eca419c88f1065483e0e381d102ad48368cf812a8f87223c3e1520b8c161b8a706c8350f8b206c3e24e059c0a38342698deca413482427484d11c11482670284d71c19481e2f185e50e9148162ed85dd0e911dae3b4876b07ae1252901c1230325480629585b6a3ff0df43c88201072921ce2d3885510b623a446087af10e603cc0db84fca3fb1e442e451fb8cf60dec068826aa3f3168c3c085b8a3eb1e448fa47fd91c21ff28fbc65f177d47d62d582010b9505660ac90ef0c0a45320acc5ff0c0243c20aac155039205628f9c11909850c1e1bc8306a3e31ea441651cb86ea472a8f7c039075d47b604d8442978b12d45e251eb8b5e051c017816b03c147a647487f4a3cf224c3e3c8e50f8d47960fc91e3827e055a064d18d10a9031606280150191478604d8444a3b3477c87791d921c9477e8ef8451089e3a5a8efd12b08ba3a328eece01089e37da8edc1bf01e5476622b844f1cf512662d880e70931475e04d8446a3ab37a4700845d1b45474e8e990ef08b63a5a8e9c45908be39ea8e8ce93228a117487551cf8b4607b48e585b9239b209444cc89b1131472e0f6838ea39304f40fc8156a38f1cf40b4832ca38b0dfc3a2867f0ef1470e2d6837f0e8e1de20d9c6c702320aea0d8c1b1038e06ca8e0c5fd042546fe30e805b07a546f63ec87a991c61ea28ddc05700ed1cde10287d7105622a410983b10d9e18ca399c7370ebe1cca8dcc797105546de27486d8a36b011c07f80c2a36705fc09651b183de054a8d7c82f116f234c45b40fd834203f405f479d8f3a233436c51ad8e0e05241894847908e238441551ab805200541e151a98c0a010c27583b2a34f17bc2ee83c588e60f128d2c4d7021604b28d1c707029214528d0c39f0d56042c259519f8fba1f0645c87c0a33b012c1e0519b900a23a446b5199813202fa8cbc5ab0b9546561d28651014a11128c3c7fd11c223223f1c619000a18cc8c387e289331a3c24c51939ea209447c243bf87420efa8c8c13d029d1fa62d884988f4b1e943f4483f911e20fa8c7c75b0d3a239c8c6c8e91175462e4708846906f0e841e247978f2e20da002c0050002186410c5189906e461e47088a8a30b11d47dc5183806e00d4758484f8742213a3f5c8e10fd5460641c8848a2ff04fc0f048118f4a2042405c80b0645219e3ce8866a2fb185c1e848ab88e20f123cdc79b11551b4631985d30da120063ce880090731e6c41c517b87420f0a3f2c7e511c61ffa8bcc8e30fc9213e30783c48f431e84427517791c21f8a8bac6190c6545ce07b87b5912e19c646087b4828f050c0a3802e8cdb19c42ed866ca2e305140a0802ea0a704ec09c802ea09b034407a50438b5a10c424c438d86ea0e32375c0ab01d91b9637585dd0dc93dc6106827b047d3d767ae908508a2423a7aec45508b641fa16cc16d02e2111a0d7c1cb03a606ba166c2cd05b23d727afd1711ebe0b0c16a8f669ebf41341628f8485b33d7c7c782c520a50b3616682d905860b547b84f5f85920b747af4f5da0860b368b982cd05c63d728b9cf810596412a821cf7320860b4483e5171a08a3ddc1659072a2df019403481e0a2d7012c8b5516d898e13647934d97a2da365c01980371c25365e8b68da9007a365a8b6c035007601046cc516b88d20f128b4c1ed0715) (ReplayFast.packedGroup 6 0x1bfc3bc530188424bfe33e8488a5fb1d041a386c18d821de297dc67d04d54be6129869aa5ef18cc97ac79b0fb14bce35687d4a5e3209444c85baa5df1e843e752ed8e8a0d22975c0d10cf64742974c0d101e54b9e18a876f05014b963c685c8a5c7191c12052e18756439296fc60f22f545fe2d7917ea5bb07a40569280a5b708c419752d990e213f296bc53923c54a3e0b8928ea5ab07b493d526ba4d61a6a969c1fb0b914b4620f8488a59f02ac96252cd80960efa965c21325931f8441a52c78f6a16ea962c0d1046203cc8fd92c3a3d21eba960c1d9029d4afe39e84210aad4af68b88314a577036c24552b98e8e15c293ec1e7015647e493e8897037e19c407952b78b4215ba95ac6f3026e13f2959c13d062549e633c9278a563034c24583fd0d394abe0689281871a4a0407942b58e8205cc15a834aa55b06cc1a552ab82f615ba954c0a904b2092c23f921d20694a9e12c8e48a54b05a439e832ea547392c12c903a8f9306543e480f2a54304f418a529f886215aa8edd1db03294a7634286a4a53718341de5299a5020e3294bc1f50b2a172294ac1710add4a4e31383eca523074c082528f886215ba946c1ff0b9149f60f3927ca51710c424c528988624a1e0bd87470add1a7e1eb84968d331a7c3a78698a50b0794941c78307194a063db8824a4ff1e141c6527da3f2479e8f38194a4f71e141c691cd0b7149e60698488a4ef22e434e52758136031a939c67924e30f24245526f904e2312936c1fb0a86465a935d2670b75101e1e48406a4d316e4933c8991185499642a87aea48f19f4136522da39e1a723e4c6710f9148964338830a43f11447c95219a3f2484e3da80f4a42320cc3e75201890211f4218859aa3fb027405287e8a2e707ac05691730b71017e02e805f03c147be3cf87cea3a745cc8fc51d181e61a6c8e7c7b911894706341849aa36f229c2eb517d8d061a928b4c3d70a2d3ff606980f491df206444e48ed82321b1c15e425f8fe2097a475c21124591cde30287368323078c0c846d18bf21b423e6c6ef0f990c06103830091d30ff490f48e79e4a3ff2472c77d2401238e2ff91b686eb0dd48e748e1a3a64742375c1e30dd5236e2d2924691ab117490948d380724862466c20d2449186e1bd861a918f16ac8fe48c18732484245fc39923dd226e1cd917c911f08148e040fd808e03f214fc20b053d0e3e1ba838e84d70dec1354235841208d2217c39d085d22160f4904c8b73168c2dc43cd87360f321e9c39b07a5086e103821a842f081c10b4219840e0862136c37b04d9099e1bd826688570e74215426986f609a2109c20504250a8e10582a290530dd48b4438b86ea0e2a1c4c37507110e1e1ba8386875f0e641d743ad87320eb21d9c399076512c61cf84b0879f0e6c1e743d187360f421eac39b07a912b61cf84ac895f0e7c25745578b4a155a244c5a90911043e414810e904f20a4413481990522062404c82910111fee41487fa8f7320a43dc41c591360712436c89b10d91f2e44d87ca90bb226c42e4845913622123dbc89b0f6d206e44d88448023206c00847e190361f823d6c81b0f59200e40d88028f3f223c3cf488d911e2232434c88f10d122e646088be90b7230442d47f391821fca35ac8db0d6921c646d88709087236c421488191ca2202429c8e510a5205647288148fe323943f848a191d222823d1c8e90f4521fe474887e90ab23a442a481391d2204a402c8e910091bd645c86f4914f22e4466488b9172222a43ec8b910f9203e45c880e9113234c444484b91a6212a43dc8e310f52036471880c8fab23843ea479591c21e52430c8e110c11d6e477875a914b23ac3ad48a391da1d6a450c8e70eb51bd646a86f48d6b231c35a45d79146175a44fc8a10bad1f5644f85d68fa7229c2eb47cf914a175a0e2c7d503891eee3e981c48f471f3c0e2410f8f76043a008c7a300211e7e3cf80108f331e6400847958f2a0042195c37706550cb61bb832c865f0ddc19745558b4a155227bc5a709ed13ee2d384fa89f3169c27c44fd8b4e13f2243c5a9090d122e2d4848a88530e74214442d873a10b2213c39d084d12ce1cf84b28b6f168c2db45b58b4616d28b6c4e122d94966107925891570e84455524d83da49321e1c3a10785172e2d585ca878b0e841e252158b5e485291bc20f246d47e60f591f8a3971e148e551ed874a47b28f9c6c723e5475e1d291d6a3530e648d451c786ee471a8f0c3a523c146fe1cd91bea34f012c8d3519d87424672140c383050112762d8849c847f083c11f4243841e090a120c20f048145ae1d2916a87830e841e045698b5a15a21dec3a1077911261d2844888870e942214441874a110224bc5b1092d12562d88494893716c424d431187020c4218ac38106290c5e1c0831689770e9c25d434b86fe0d2a1a2c37f06890d0e1bf8342845308341144245841e09127b8c09d1ee10ade10882b68577084415d44c3874e130a25ec3a709790fb61d183ec8a3316bc28c45178b5e145a28ac5af0a290c3e1c0830e86270e0418942bf84220afa15cc21105710af610882bc848f083c12343ef87460fba1f5c3a307d50f9e1d183e687d30e8c1f44445874a1112223c3a5088d13061d384c08a2316bc28845138b5e144a1cac37d0729171e2d585c6a4c71a0c82145718b5a15c22b6c5ad0ad9)) (q (ReplayFast.packedGroup 6 0x335a609cc1f18265072612c22b1819304e6098c1b84563092609d427183608ac6094c1b999208ac60d5427883e508aa12d40b07020e0c30986170452018460854238eda0dfc3bb83810706507c2f186530452007411f542184563042a0fc37f070609341208c078456301aa0ecc1f283708ac6024c1f983e34fea058d3e983f307c64e54198bc608a26acc0391ab1307e694941707fa307c45f5417806e185c1fe805707060df441a882d0f5a1e6c03a863101d61a4c14a4c1f806e307c6bb8d59111e0b3c1268c5e9ab30ff466cc057281d314e44782cf18ed307e60f8cc91ab211449ec8c5299930dfc1c18651014a091a60fc45d089e307c04c80a51881307e1bf8383047d2ec641a87ad00ed226e65b940b06fe0e041c18bb10bb217d42ed85dd0c1e1834114804f003a007c0308247183e505c44d8caf1b26093466d489b86fe0e0415f8383048e226c6418cbf049a33da44dcd3f1ade0e6c356820b07e20dfc1c182470c2e50643cb87d5185a226c66c84830c76111466454198fae327401b82d1111d30b630b839b1859505e65b8bb107060e042ec822900260efaa08d3b511c530b63cb87d5113618fc31e8483088a356260fcc25180a306e1268c0698074bd43184bb1996e30b4a088c1f0ee6502c0ed851b0a2e0e041c188370026005c0248229180630442f29221183613c42658bb0983f32dca088c1f03b607341de8411029d505631f842a983f08ac60f5413802e20daa08c07127b530b66168cb698a317e41698c50a5ef17f497b888ea81f46f403b540d8b52036c0e253cb847e32fa678c241197d325e08482cf2795314635693ee985b502c1bf877703be0e041c18837077a004c00a80170062012402582290bc617943098247185a126c2224c2d86fe0e0415f8c2d18a20e740488c6f182a34fc1f88c9d00ae0dfc1c082bf040a325c3cb879507a6042c08484ef244233c264bc7a7015a01d2628ccc90496325a616cc51185630fc6198c41180230b4618839b04160b3c08480570126223c3cf87dea8170e041c194098c4e01b4114540780820b6c9e554058bc6007411454038c8a475aa00c40d07854ffe96583b2a7fb1f8410943cd8c2e0f329fdc55923ad4fe627f93f780c60fb29fac0930c7e10b29f9c1a727e30dfc1be836ea7df1c5427186d6a7db183c1e253eb8fba229c36953e988ea20da9f3c6bb0dc14f961bf838127c7046436382bea7c3191433343c180920f029efc04b106d4f7623a83c0a7b7076c0e6814ea7b30dfc1c193cca7af0dfc1c192e2a7ab04ac92b86d6a7a71af415c53d18d761ba29e7c37f06fa0db29e6c099047d4f2e095919f111d4f26306847107794f1e1fe861700ae0f4a9e2c60f07854f0e02093b6a783467c10953bf87ea185c90d53bd8d4a0e0c1be8294a777183c9dcc41107854ede9068212a76b229c3ee53b38d5a1b5a9d8c7b527214ebe33d869aa75b1e0c9d5c1e925014ea62f283eb096f12dc28c46c18d8a1b029d3ceeb213a0b9c7bb42af855e046c35d82f0a74b183c8ce528d8f1a4a329d1c7950f7a04aa97fc0db25fd4e8604f809508f912260f580d3091216ea9cfc3ff24354e7601b860705ba4e6e03b9399a37a084a9cbc17b0e8e15b2463c201118d4e560f59314a7271834334539183d616ea9c7c60907614e368b8802f054e0c4a8f3c57d17cd2c160f381610af2479c2db4b01960218b458251f7a3ee2fea855d0ab214e1c648b350ab8e2a1c74855538b829214629c4c6ef0e414e1e0b581a8a70b045c08981e08aef16142bb8a74a70716142c08a6ca70305bc1b381a8a6ff0dfc0b781e0a6fb16442e4532981ca1a0c994537b82de0d2221bc171086e15ba9bcc21d05014cf6121868726794dde34780e709354d6609b9358a6eb026493f5349a6920eba93fc64704851fce0f6927e8fdf1cf40b48813065d098e118835104c61fbc3f991e9104609ac3a7838ca6e70c644eb53718d7a1b9a9b7c1610afa480a9b6c1d324b20d2240ac73d10294be645092f8a3b7078c3db87cb23b54dae3da80f2a6231e040f593108f771eec0795369808e02fa9b2d36502ea0ada9b2c1b326ca0ae29b3c64f04894d96362856ca6c7050418744898912216e42d8896a6c3052428b535f827e145a9aec3a7074a15aa40ac23123f62054197535b82de06b29acc6f3060d4d5e21c81790add4c2633c87af0f6e21544619308a6a710c49a952d9a5b221629aac17503c14d4e3ae876126a315bc0e987e8902b20543fb534f827e45a29a6c1d30add4bbe24584890c2e4bbc216534b82c60cb29a4c633268f1e6c416534583ea4b929a1c04b11554bf61bf92fca68301241df533f86be4c5a99ec6510fd14cee31183eca6731e3493653378f8e065299ac54323e94cce09e8152a663176c2f486e6a557090c11f865125554cbe148866ca65b07bc0d6532b90e22252994c3db09354c9e1269014a64b08bc1a4532388de19b2990c7690d494c7e0e38394a63b11dc2e4531b9102224a98cc1f50b2a4b9298bc38d032a1f2c412531581a603ca989d2c907614c4633c80d323a14c3e09f8518a61b1e9434d530b82d605b4017530989160fe434e47bb8ce21eea42bc88110ad4be645d869a8f7319ec068885f10aa1ee43fd88bb25f14c1e33d80d11122225c8f4867111724be68fd92f901e54c1642a8488a607) (q (ReplayFast.packedGroup 6 0x1dfc39088df104e0e3a6a4c8350f8a049a558c45911812abe5578351156134fe2ed8d3b8bd21b82512c37f07020df45578ab106a6289269bc54d0965341e10b85d30541340e41a8ccd8f8a04aa60acc9d1816340c60a93e518ea361468380451999341e9f28d8509aa042c0228d07276d34d600b8d29804a030a68dc01d0185345e00b80250181341e1bf838105820b6c15c86bd1a2d33361738ccc9a07305469a4ccd8426135c085920c998f01540394cb7a7fa2342657c5dd1a3532a6201807698871c5c36b4c1598de34a402293e51952223c3ef87c3182a13ac6b08c25821604aa60acc43182a4f646664c15808a223c9f28d610fbe20cc3e18399058618641bf83810216135409683b311a605fc2258c25057e005c01280c101fe3052612c6a70d7a3092654c37f07020b0417382b90d7a35f2612c3990586081c3eb87df10c21f5441984b30c7a18fc1d9854b1b26356c2259402983f11bca014c0786fe0e0c3238cd68e6f1f8444742c3993a32dc1618045006e301c61242c3996e307c65482c3193a35bc2fe8737089635dc6758ccd1a6e092c1608c43111e11d411587df1a5230544198403075d32a664e8cb7049a307c6664ca387fa46ea161cc9d196e307c1618c4318a7092c66642c3993a0b0c65b8c1f0e6e11d46bb824d1999306e3fa8630980f327439b8cb7180e32a423a84692846306a603ccb7183e32741258c0698231c7431942c3996e08ac6518d29196e32746b785fd0e6e112ca058c11075e305441a87e1196e307c6518c9d1ade17f4a059417111e331c161824d18a532a665b822b1801328e65b822b193a00dc60a47658eee1d949de4c938c2e18c2647c6bb2441321e10992c9075d316616e8212976300e45d84c1187ea100c6084c218bc619ba60fc37f07020e0c44dc241280a08fa39bc89b0e6e302e60585fd0bf6323a605cd350c1232a239bcd6f196e226c62c87370586502c3b283810ee60e0c605870b0e5e182c60f8d231a92328c1fe85e3181a01841144c1f808a084c60487d90f36307c2018d3f0c6d307ea05838107065094608862f00c21a4c6494c0b996e226c62c87370586308460f804504261f643cd8c0b0806502c1c08383190e184c30b82291a06013c9ce4c878806486c38b8d0698171cdc1618c59008a084c3ec879b28160e041c194251816018411485d90bc6321c349866a990f18bc318871707ea340a605c6c9281630446058c08983f32dc44d8c1f195e084a60fccb72816226c69186170fb21e6c6438c1f0c5d321e3ec879b196e502c44d8d230c2e0e041c18693183e18cc1fe8c0d00c2321c1144ca3a816348c30b8d3b0cce1f64349879b0c5d308665b889b281630846514d49996e502c44d8d230c2e34ec3ec879b0c6234fe349866c9a770e041c18213006e303433780612831328e65b889b18b21cdc1618ca311621f841098045008231a2651ccb71136502c6518d230c2e18c465b889b0e6e34ec3498cf18c161b842f48666995f00dc6124ca3996e226c39b940b194634fc6a54c878bb2321a651ccb711361cdc1618c59008a084c3ef87ab237608ac60a47a5a75e1e9430d4c938452321e2f1866698b31cdc6478cf119523164a058c93190e34fc6578717277d3166a058c9319520fd44578833194631626a2c64523c134fe30586e11a3717a43374ca380860ec426a84eb194632bc35d8d118c161b82678c70b2816324c6548cf1283533ee0bf85a099e300e44744ce78ab212ea671c7650ee61cba613c4eb1d8d30260228c090425302e61387171815337e38b8afe990701049cd4c7f87fa31ae02b939a85870b0469b8c6b1906321c160837f06fa0b0c1b68c8a98d70b0463582cb058a4f3c67d4c6b9a6e0dfc1be93d7197e09241b68ce298271c2c372473798261cdc64e82c11a6e0b4416e8cde8e6f304ca0587371a4634d46478617045630341fe803704261f643cd8633183f1c5c67f4c05a5ea18ba39bcc13180a34fc60f87371956011468982130e2e30263ec879b277d1cde60f8737193930166098d6f281630146498ce7008a4f946a286ab09a6084c3ce87dc980b0fd460493e5180a32ac6c3804509a630b69898212980b4f941fa861707320dfc1c083830e6e328c35584d3180a08a42f185e5057e00941238c5918fe010c104863d24220ec2602c3f507320dfc1c08383009e007400f8061057e30142f488d3048e20ac63f820918591cde022820507ea185c1cc82130e6e1f7c3ec88330f360ec41d793bf0c621b2c32b87d49827502c1bf8381182635bc6888cf105823024635801f00c20afc35e8d3b1a96309c65780391ab2084a635ccf10582302468d93e50582502c6c88d49192635146ab8c6a9b2332ac6c38c771aaf011444784d5262535261bf8381070608a42f282bf020e178c9f282c11a92328c62c8a4189aa29026a4c045111e3564a0f4c09a81633946738c83008a30244474cf186fe0e0c69b8c8319ee35242f1824d19e130266ac822b181135261bf8381070608a400e824d279534de1bf838107060ae415b85e5003e08a268dc37f070234ec6478d3719ca095c35e82b905d2346a688d40b1843308469183fd18493086a0583f508065082609cc131a6a307e6548d9104563084a058d4907ee011460f8d57089e22fc41a87e104260b146884cd78132091a60fccc9049a) (ReplayFast.packedGroup 6 0x4f729e7c5ad0b62026c22453cb809645ea9e0c5ad0b6211a48f651d383d6474a5d8cbb1117d4ef615d834aa7474d1c90d539f87fe4e7c9a383aea7371b3c5f4538b8d561b5a98bc60b1af94c4e20188bea5f7186431852cb8c8e091264ac40307ea0ffc6a18c191a9a35a263ec6190c2e31f49298c9498db0fd41d844ab8f2a12ac3ea4c5d8b5e16c430c861718ba494c63652c78ec61dc46adc72f248535362d785b11ab5349606981eb258e03d265ac5af0b62186430b8cb524a6349265ec5af0b6232f49298d4ca527191c3345291a4ce1a6a940c5470dc92abe2a68aaea4ef16ac2d684770b390f4602d861d07a1361e3558d87234948f6025860d27d1484691e8724a41b18ec229854d084d44be2d785b1225d1e763ce883098431764610512f80c610341f4512188a20eca7d3c01709793e862f282ba9d8f16ac2d68a6d17c215e45f34e0f8b5a16c46d2c0a50ca211226d0c6bd0579367e23280d89b3b007405f40d98b5a16c42218441002a176c41b40d781ae03643ca4d9386620db26c8c5af0b5a34726c7c45b0765361e92b86d89b0b07ac06992809afb1af43744d7781b64bea6b7c4550312295a6adc40f19ed353e299887b105934ce933869c9a5f49dc4114d298f5a46ea691c6bb245534761d391f29a270b9c1094d0f8b5a16c4683c645088133fe2d585ad0b2d33de03183e899eb1d1c0bd834899d701b49494ce58f0e1cd266ad3470c6133369c29220997f071c9484ca38bf24fba63cc327048931d602d821898bf191c62f4c698bd20912631c2591b8131863b786a498bf0cc41224c578a9a2eca619c6470cdd1cde32284448777194422343b980960124307860d07760ee439b8c3318ae135c74c4c579866135c7dd8c3309ae09648a64c4f8b7e1682624c59702e21682620c5970b4230ee0b885709857002403b473798561cdc619cc331c3930d630c8055043130ce79082591d6121ae1688edc8f7b024431d8c328e6f176c2fa85d90062005c00a8013186a1ef46e086ab02160e7c10282e71876369c39b84b1096613bc2a583ed088e367c6d086170c7615342eb8da50f8246940bf859e8e6f0b9c39b886a9877096470047bd821617d461d8c491882176c2ec8f6705a61ef2626c61707fa015c1e847bd984a1ef44308c4c989317d462485dd189e0b0417282df057a3dfc7b9825306623d2a627c5d90bea312408585db182a3136355810b096212cc277854b07da111c09587bf0f5231346518fa6989b31341fe8fa2989b2dfc8dd84571f4131260858c4185ce4eda61dc10b18764edc61d8c410d56234436b87171c51310661d810b199930ee17382df1c5130d661a8c3a987f185c1fe86329877042c71b94071cd530d68a682591f7530ce22b842a98573c7c6158c31a2ce3f4c12c8ea69857176c2fa85d9006230ac7e88e0f1d4a0b9c61986ab021600c400a8013096212cc277854b07da111c890912f00ae02446184c2b98563a52619d3fd10d530c6173820502160e7c9d14c2b84b23eda60acccd10d5303609f8512981711741d74c018e0e4e2a581c3e707de018c20e4a87807a00dc6ce42cb8c12091e02282128467327460a823319ca30ec6348041059e04241238d3305962a1c3eb8c0b04252a1e16181df07060df48bb87fd0542174c35386b3043634bc027805500b63034691804701fe103c27f8295097648841f492631a511f9654387d70426173c2e682a10fca085a543d1770ffa341a165cc1519ca0b0c17c8cfe848f146c0ed81cd02a508ce1658c9d182a0b0c0ed81cd008a18245438c3318560b3c0848233186230d417c82130fae45dc3fe82a10ba61a9c359821b1892013c02a805b180230fc0a9837f0706103c27f83ed2442178c012824684670b3c1198c78853f1e8c40e423382120b3c304804509aa139c27084eb1892313c6268c570d7630d416182f904261f5c8bb87fd23160a8414f85d50ba6085c10d8233009e015402d8c01187e103c27f83e90976120c2a58559085e3102543c37f06fa2a1c62f8c6109ce2c0c67a4c5f950e317c6318cbf09ce31d265fca8718be318c9f98d8e98c732fc16186190c12011463182f9058a084c3eb91770ffa085c10d800904620a7a65fc609008a0b3c08482130fbe1f0c9f8817f024931be0f2931698bf4f641bf837d18be139c66a8b03834e0dba543d3d9150e317c9ec8d1d197d2a1e6758a8718de2c0c63cc609008a344a63bc609008a4b2a581c2d1059e31e2543cc77160631841618a8705f2318a581c609008a0b0c1bf837d19ee0b3c0848a8705f20dbc0bf81a7025a343c3e0844d10620eca543c37f07020e0c5818231150d33de304804506fe0df41b6836f0582069c67a844d27fd31de6a7824d180e31dc67b8d1d8c1201141678d13842604249064cdba78204b2557c10d0d6612ca165c2cb1a39289630586e88597327460a81cd03aa2abc61981a905960bac1618a2505f230d2662c10902492abe64e8c15155e09246624cd185f20c8a662d3d919892abe1758aae980f182c2378abf8c8a19ba557c37f155e301c63082cb157e0ca46ad4c0786fe0df41708abf06a22b22557cceb05860dfc1c0837d059609246ad84d509d6301c17c8aae980f301c12b8d12980f301c66d8cd11ac3182c9e84d5ba7b2317a6acc82711bd355e23693fa90070a8c40187d29a97)))) (q (q (ReplayFast.packedGroup 6 0x473441452f18f0a4bc441451658e2e4592a1cc025017d484629792110b7550de10e8314a86b08749504fad8de21c927c8cfad1f32114c7c84fad889e11647d6543382de0d1aa18c46d23c150be46c88bc84fb09f4348542d8132030aa15c111057550a602380c2a84f018c1f554258d5a04241514cd599aa0ebaa11c109194d50860b5811aa73f17ec9cf4ccd9a463332621c5f9188534162688d04985b17ec6164c978082325a3d2c67b0f4930262fd8c0899070b6c64152af83d24aba3e6c5250f9935360f58d4ca83f03fc9b44c9980823262a0ec60b0cd1448601f9120986f134461b4c4b8bf6312a6c7c03f1b1d50361bd940ca3cf15e48f3530181b64c0295fc169257d506e0f492e8a4f707ac93d48e58b462392111c609283505160a28222950f011454344b78dfe12da9bec1f526f910de2c98436a5af07ec96b528f8b264a3a46ac39911a9234e1cc88d290531e14414541b808a0ebaa0cc6170c323faaa0bc95b128a0d4c48554138422083ca02c36d06e605bc1a553138bf64c4a93ac04b08d249d2660c4d71981500e20084e107614ffe2ac8446848f17ec12353618e0e4d82668c2c519a14ede3788306a75316449a2538982e215b29aac1f50b894cfe03583e8a56307440e481aaa4ef007c0a193a8a48719242244de78c3e0faa6cfc06703c1088e11183149b2f379c6cb8d9f07fa43b26cbcd971bd1379e9218d971bcd490e6cf90dea3e70fd47d1505fa2360fd48a54c639b46318c7004f1582122aba435c86b059e0b9c834486b90d63c8a76dcedb05a20b3c78a4edb9db60b9c82f4ee3a3e641bc1738ee2a3e70b441678f3e9b3f100c1fb91169b2f37fc1fa8df29b1b1b0415e4d8b8b6203740f04cdd8a4a33726c3c67901a6209441187b710ba22e495880f49b071a1c2f94d5d8b1e10c49a985c9038e072c2b787690fd13536068936b23f134de0f38785267d0dd63c283749a2b034c33c848a9a1b1af43704561814615842234d018132091267ec5ad26a933e60f9839499c3414c0a74cdd8efa4e2266dc4bd0bba504a660c04105ce361a65dcd5d1c1e3372251c4110945329e35682a098970fd49304c37821634da60cc10b021233ca08fc11f045632ea08fc11f1a992abe0208cda823f2abc696924318320ff4639811f1942356c6854c19a7763062557cc73186e312c557924307ea17ec08f804302160ec441a87c50fc2326409385ab0b5a05fc2cd8c2f0312329a61bcaaf24860fd42fd8c5d1912011461b8c73023e0ec4416879b04b2092c3188d1519821a4c635c60b2525312e5578d2318963434639803b24860fd42fd811f076220d43f0803b19c12abe92183f50bf6348c5578c73023e010c1d888350fc231ac670cca519330b6c1094c6b955e303e6918d0c955f31cc5578c0f0086490c1fa85fb023e0ec4416879b18ba18cc318870b0d2630a46354c7f85b60b8467e4c6ba4860fd42fd8043023e0ec441a87e1195a084c16d8d149853182c90585e90cd12abe607924307ea17ec2d682c118e6047c021810b076220ac41a88610f8a1f84096821302fe32b460f92771932329c6148aaf05d23212614cca703163232607d24307ea17ec65d8c0f18e6010c1d888350fc2328410982e105b60b3c1268ce1198233f41988c1d813209bc11f4c0f823e31ca436c33106e1128e2d785ad245612f42ee8425802e45ea08fc11f0946109443682db1a02348c26a8d0c90db109425180410bfa047c921886d183a31fc6074c1d9a4601042fe84d507ea31ac60e486d884a348c25185fd248616ac2d7886d09c213546c18c090e1613b2436c11f1a5913b60468548884b128c08f85af0b5a109469e82e709ae34c41d391f31a7a1d8c3b882f10e5e337c6804425894601042fe811f248631742d585af0b5a16c427584e11b1636341d391f3097a48ac67c8107004a1a9c2f482cf08923574604870b0a9210940468c28884b17f4102839b00ae084c3eb87970f2a1f542128c4c8947047c2518c9109d632c2251c4a31a463292251c11f09aa32421e2c70b11d1047e08f85dd2456183c6b284d71b01047e08f93b91ad2138c2658d651a46360208fd243276e0f1460c8d971b3e0ea4650805707fa15cc1cd8c5d040a17f48dd88e90f4e1eb43d4870b0f2e22c43ec8c4d07a618c410985210dde1dec16082e705b6047c390879511ba21b427684a30faa10943728d5ca76f4ffc9db8d6ca7ff348c6b693fd89d236029fdcc4d107e1f7a9dbc4d11ac934161728d04a48716c42d78cbb24a6350a6adc5fd05b6501c0048c829a27300c1094cb38082344a095c10b099604aa63ec4d70dad31e63fe820b0faa0a8c31c8c7898bb31cc30c861718ba31f416d8cb29a9b07740e781569a8f007c15d4d058316361a3dfc7a90f7d33a6020810b276d32f641788b7916e198265ac08d02ad30b602283ff185931760ee81cf02a648cc6748d910c2e35346a38c5d197a341408585cd02561f044188d5b196a32541d84d5b88221d8c3b893bb1ab532f630b861909aa135c65a93bb197933a662e8ce91a0b010463e4ce998ba1dc430b876324663534674808d18fa325c921872f1a464eec6a384d5196932ce2d785b11a0a494c65953f3808a30b263ec5af0b6231f29f8c09904854fbe929822ca7d31eb44204c57899a113462b53e5811a105a9eec60d0096) (ReplayFast.packedGroup 6 0x92c807555384a6096c7a652a3a5463d541298e30aaa3094c12c8f50aa2b40ec74e824b1f8d49be941926f2a2950560499414aa9f132c26e9158aa9b138c26d84c91e4d552e7378f870496405aaa4c4e5099a3822aa3d053248955163028fd29ddb3ba477984d31dd929060858a40aa8718042fd8fd0aa8317f43018609221142867dc844f1f5536d66da84eb09aa42826dad08909ae420a6d5d5411b5636bc2698db4aa83550427584d51c1155066f884d71bd554fe26a8fc2aa7b1ab436c553b8d561b62a9ccf951d5a135c7cf4b9b8a422e6a987d30f0a9154961a99524aa6f42046ec840321314fa69f48dd2aa6b377c8628403215d54ce1259040a547093495150b99f3a409c12490b882af414c0ab51f1917e00e48f855318492434aa97c3ed00d6055a369c6ab0da54dce3639372aa5b01046d5552b8c06084aa94c5fd19054a16804824d1ee928de51b8a3d06b22caa697c7831a5e4a12a93c579176528de1af8351146d54960af8c6e96c32d848295523829e055409f8548a03b429c12c8f7c9f1b39cc12c8f8a9ceb39d480e824b1f19548674b90c7049e40d2a8fd3850979547600c8027018d546ea3c862d1a655466316869caa2f3c9c2698f02871f1e0c1c755158f061a6aa89d47724cf499c34c4269846209a2a88c20d045950be17c832aa4d71e049354697a85e1a5aa87c1ed2a1b1e142dd91cd0fe5542e30c92f6aa1349bc9414105839207640824c2d89be30b2a83c175256d5416228908caa074d644e8449f82b6127aa80c05b04350d5e1ab8a42a9ff164494a4b778efe2ddaa7ec53902a553ee1708f22a9f3426438a909ca9ef42548a08717227953d6568831b162949760f685ba8eeb1ddc3ba94c524ba08a2077c0ef0b714d3e29e934ea6e704642604a89a1e2446c1fb8e0294fb0c7c18e8a7c93830c6454449bf937e27044f449bfa6e60c7c18e89bea6e74dcc57f54c1854a53041a34d598de20c746ac54f38d9e283aa78c77f0ef6279aa77c1f5232d274e3928fad0dde274a892d0e9227e113c89254ed87ea324aa75ceb5007a387aa35c7770eea0444a3554e98efe0e2aa73c6bd0575539606e84969ab31dfc6ac54e38c06320aa62c069298937ee6fd911307fa44f2a70c5790b062e42a6fcdfb21d2100c89e54dd8c3e0f9aa6dcf171e42113c77e434f869e0d7451d4b19863e2c6262bd12521d244c462b913a953314bc2928a98a9b314bc2928b4896c317c49104b47968e2d84585848b16ad2c4e5a88b6d16ba122c58954c58eee1da43ba87612989535e3248444a9ab447c1fb9104a9a7025c04a81e0a9a3012c05f54cf8026005407454cd80ce0faaa39c6ef079251cc27e54cb8c96090aa64c417083a14f41f754c781420782a62d2290451530e0f79231035a020c03e816b02da00bc10882eaa983074418954bf8026007406352ad82620c5a955d39725564ab2391d42f0e4552f63258240a977197c57248ef83ce057ca3c88ef065550ce1b382ad286552e65818412a96f2174412402180420faaa5ac5e50bd21a42a59c5a9257e1cf4452520382be0d5c90154b18c8219a2a57c20d04220c42a56c64b27e1229644088a49b071a2c6c14f2b9e56131c78354ab803600a406354a9a886509c96b406f843e01ba393c62d0e4d529e10883a70d8e17caa52c19d018d1c9e18e8fac85530aa495947238e4e1d3439154a382e21302908c1710355235e07481e0900b1bc47d682992422235c0db8805276d5286198886a893f127c2b84f318a2e3cc4288549f813a090aa4ed2210ae1526e5d78b990d9e2b82a4ccbc10d9e2b92980d13d21d20fd48894857a57e215c980549781b6122e09b83c90de6122aa4ad09921160fd4840549382e2164c2b754918efa16eaa47c025003e03a2a46c5350b954fa6819840320414b6609b84fa9f531d843b7872e9dc73b8c7d492d91fa521ae4358fbb1d620b4c7b34075a7d201d2a45c36329130afc17854879d2a1c5c74c54859b463a542018e7aa5b30b4c1738f6c89174b642455483a9023eda798c14309813c3e7808f0f07ea3cc2814d02907ea408282fd05f21e152068f98f92a8ff074418b547d80ea1e663d48798a8f715bc2b48175244151e63c085baa8ef1e042da4fa99dc63ae276dcedb1f5151d69298416a8e7070424553999b823e4c2018fb680e74e6403954718c2e4bdaa37c04507655196a328e00a8db0bc4155836e962f2c5c5a7831d175551ae08a81e099c317842ef8ce0a8d3052418a481b9036230aa33ce0122920ff488c5465a1de0fdc88c40ef8f6a03ba63ac61d18e9518e8408dd907ee422aa30d02120520fdc6e9544987f6445a0dac1152891066619882f0832f065c0da8198a8bf15c42cd49cf86620dba4e0c9cf06362702a2ecfd11b96100c7ce545b88e60efa7d4cfa91d5e0b4c7b15445812e5112a2cc1a708f1515e6808365233151560b6817706e1514e3be9210a8a3197c5c4544f9f663e4c2008dc09f5f05ec1a54f919f223ebc7ce844d1f9947c68f8807a9ab335641c554419b8251047c94d599ab21c92a26c17b02e20dc2a25c06b0a0e0fb2a24c333057936760098d9ca88f0b247b35445833602fa41fc44f117d1f9e3f3883f237d36fe2278dbea88714e49af544187ee3e8aa1fc0351b7550f619b8244a5e307b429792f0a877069c062524da49a)) (q (ReplayFast.packedGroup 6 0x23f424393ad0196034c140868f12f1122e0029319017655f42a28543052a14e4054859513ee2d440f4848725062094422848b01964eb2245cb9d172e0e0c0fa85ab03c24dfc0cd817102d62cd45d184bd2b16236c25090b109ce3bda157c00503ea4c6405e80b52afa15142a185ab01760a541c185390a3602a42ca82af13d22d945b6848b03c24dfc0cd817102d62cbca618b73097a00bcac58aff094201f41aa87fe89172db4065827501ce2d7433c957916261bb418a42af800a07d498c957d0a8a150c2d580bb052a0e0c29c851b0b2a1e0c24382af14221f040cd81e1019609d40738a050cf20f24939848b10b2217c4eb8871104e0c541c686ed036e13f23e0d57d0a72151405d8a11141a07d405e80b50a8616540d681d302de05c40b58a15097a1f0401747ffa16243342018de0890f0d341ad94c315fd0abe0f48383015207d42d59283275a209406587b703c24dfc07b819b02d601c4ac59534800b07d498c80bd016a55f42a285430b5602ec14a8539015216541578005175626945f98b791436269c829848703a6066c0b7817102d62cfc5fb84bd005e0d443e0c4a100fa43346f084032b1642c2243c383035a07841a680e710aa2f52002c2af090e001238dd51120a5121e98c80bb052a55f42a185390a8a02a42ca83a108d212645bd8bad143a121c1a6835b29862bf2243c85517ad0abe98c80bb052a55f42a185390a8a02d405e80a90b2a07d42d58985172a260c5058b6320a60abc42a8bc901ce1a3c24c849b26fe48746758280855f2614ac140058b564c6405e80b5017655f42a28543052a14e42ca81f50896001415784872ade1b945d6905f27362bf2315d5631e3d121e1c185ab1aba039ca8f42af96c212fc1d3829507060994054817f0582530c913834d033601f411581e1055e0bc491f80cb04e2039c91086e11a7655bc08385f5090e18ac4f38f07049a3b2a315cf751f363d847a1871b05f22c449d589d4890f121c2738043024a1f043ee883104260ebc7d283f51f95121e2438eaf1d563ae41fa8b16890f321c02282130fae45dc24383f51d9a093478944879e2231d47624005a63202d405d82950b2a21cc00281d103a6066c0b7816b246a530c11585eb0bde0bac12292e7057d001643982c10b564c6405e80b5017655f42a28543052a14e428d80a90b2a07d40bf844b035a121c00283990ffe200426984d51fd23cdc1748d3b0bf6488c7708f39190e091c359810d049a18ac3eb8c791da120061608f2722aa13ac0218fe905d2488c8358247021225523ffc4e7099a3c62002c2c116b6001477f908309d243ec1748d3b2446415caa0804112aa3262002c2c104ca133c2688f091e0a3ba41748d3b063a488c76c8f072a821acc086824d05423b2c3ff880104de45e43ee8ebf000a084a5adc2c11e0643d408584d71fd234ec911954113cf01041098955a33e0492439d57d0a8a1654439895510e6279c77f84e90dca43ea4f3c4cf09a21b9478449559e0643d426b895490e7165443989e709a625524f3c8730b2a3c9c27589558dca3fa2439c4e509ce13343728f2c890f0e0c5a78b6b13ce254c4aa86ef20a6078406580e72ade2d6c1e48873090e107c2b58b711e1a447427390e0ab1702d405e859503ea45ec2ed85e10b9209140178761043e0a02ac4c275045955e60699578a9e327844ef89e713ca27a433c86ef29e218b438f88dd10ea561e42e9472855f17c4157802e9a77182c69d8668ab0b0e941d085eb0bbe19a423c556d8bb249c6ab6849490ab034c0f493ab01e61d3c3bf87af17e621549385583869a0d6ca618aeeab031edc0765579879255e2abfcf3f221555f62ca93548043179c010557b95c20d6c5a9557990e649caabbc67924dd4a6694c80f6aaeb4eac4fc496b91ea252c9d6896aaae717642f18668aae309447c54b6182720e9c5b0556fa9ba33ac1f3933f07d2178c033937f048a0a02ab6c3ed00ce1fa2220c64d088155ae3218668aad30da467c551b8ef6546aab3c22b029d047e08f8d72aacb07ec2a28ce98f12465a097c60909aa33a2094c12f000604a282bc10b0212415aab1cefd07ea3c2aaa9d08107fe4262a01c035280533063038cc0998f00d466347cd8aea1f3213ec64b04f9550e304954296ef1df45bb52bb8cfa4aea93bc6ff24ed51a601b888e85531c0415454338e8250ca5c9c70728d112de0a184b6886f1d0c21b44ab873e12aa401c20b10052e3e5c78b93174e14745ce52a7a136398422e9080a35f09647a543ad8cc246bc1d64e759cc2402c1258f769737389473a4b93971e14ac5cd4b8f97262e5c2928b8e9c8f4a9ca3b8e9704963ee2722ce4504b2094c7a74e459c8e09347164e259c4a3912a99cfd12a663a92712c25b04a2095c7124e45aaa638ac1268e44aaa70964aa95561aac2437c1fc90ec9bcf018c6f3556187e60ffc88b555f91ce3c9427084c71e5955767c58e730496406aaadd21d08f554fe30683c2905f2224417515d889a3a322bfc57f0b0a2f7a80ac24b2029321e3048045190d3cfe8ae84d51e7d3ace759953f1d793ace26984eb1d65545602180451d614a8e9519514aaaf555caaa5559a26a44441fe8df8a8ef4a9c81a52918f024a44a3b52698f0249a434d427d8c4209f2aabcf4b04a638a2953d557049a4a9aaabce2f04a63d42aaacf7f1cd2) (q (ReplayFast.packedGroup 6 0xd1a75cc1f907292e8e5d184129d5f17842f886e09d13183c1de4b71874a182c5b848558ec21d7c42a4ba3974620da73ec175005d37860e9848f0ae1172e0fd85ca9ab307ec8cb4519892a125c3b781d90a3134160e9857098f31d9c3ae872e9887125424b876926992fde0bd92b897e71cfc3a185f297af1a0c3f44bd581ba126a5e5c4ff0ab24ffc2f484ba9793041c9e14ba38092106a5d0c88b0b152e7632186450ad12dce38a8bca96e319142f94b6b807e10a442383ae96c71a843bc486990d2233a5b0c40f27f118fe2d485a5012618fc2174b5d8b5216942d385a317da0f5c5e74b5b85be310a4ebc9f313ae16225acc68316af1e1c3524b478df61cb259fc09b23692cbe3ef87ab00012cb624794cc962f10341df4b138b4a168c2c9859517412c362378b098136030a565c2e728d110a62d485a5085116262d285a30b1112b62d285a70d5612b2563c09b005d286e04c802e942b007c9104a118b4e168c2658533095e218443c4a0b90fa20f2502c09501361fa24f9c5a90b4a18ec21343cd8b52169c1e649e990fa14ca214c0910851279691284ae93c706242c544af8b4a169c08584ae93c310a44ebd18b110d27563c6917c879f015c1e742a18d660a824e9c71d080a18da4e8c63b085913f6a3c932b09f9269e34191fd24fd26161c086fd0ef10eee05283ba929b01b44a6498383f617124bcc6fb0e5d25ae3c686830b92072c24d49598032009c0614955a2de08a24a1c94305ce0b4476c494f9cfa3a241fa8e9a929b189c1f5494b86724d9a4a1cead05a63d8249dc6c1057124ae4c589af0d9e248a48dc6c30d7e1de247fc4cf1f2923f62698fbc91f31ae435b877891ef07a41a8838c91eb0d1c08d87470e8212ea479c0db248d065e26d84e3032d22f637c86f70be521ce3238d0090bf1e2cab448598cf21a6a42ac3d722d2076424d416b852a039c347816a90871e049c8481b87ae4dda403c7570d3912e6286806b07d901ee37d851680f312e42b8400180f6000403c480186ce4dea2a0c7890a82170a3ffc3a300c6020c8f547c187ce53743d9c6230ef11c8e23f847b0b8f18348bd42af8a4e0aba243c7890a8a171a037c20d0501001624382830b2a07d42e487612afa150c29c8545090e001498c85ab2b0a06ac958806f03a605bcab3816b89324874140406f836206ac95881d302de05b40b5836d2ade489c0378083005e178410885f10dc20bc2037c07d00dd1c7e2ec917a8e37019c1f4448b8cf60c1a243c0050b2a07d420481ab011232fa204c5952632231c14a440783d20e321c4c1e90f06361c1c643078ef65462002c595118e0012157c6790ef618b434e88bd118621c4ac34005aafa150c29c85450a3602ec05a8595263207d42d58295000a0abc3d9956f060e0e244f189df13ca278431683c929e23c44274911e87130c1c0fa9319017a02d4abe85450a8616ac05d829508121ffc3d982af000a0e0c0548595090e0e249bf80cb0dca101c5a28b57158e18b4367914a880f101c038848a871316ac0fa85952afa146c29c8543263202ec14a8383000a0abc20487b3017a02d43ff8307090e0e24a1a875f252d121e05494c3244e066c03881e101962d7c203c77b0cf203c43db88c30d3a18b45a9438981520e2438d840706362c1c2438b0c8e372c2418d8ac687131dec1c48b4516b22cb45848ac70c5a0a647d6919b26b10e26054867901a62d1c1c484079586121c56543898ef61b3c5a9862d0e461a72183c1f5263202f405a957d0a8a150c2d580bb052a10243ff87c10f661c6c29c82af000a0e0c28d80a90b2a122c03885c90ebe50d420389dd06a20c1ca61819b03c2032c3bd83892ae9101e05480d30e3e4eb4a61835106b62b021c4c6790ef618b434e88bd1086101c50943078ef626fc1c48821100e23644e9862d13e627444e189db0dde04dc14c83068fff052c24547c18b564c6405d957d0a8a150c14a81f50b2a05bc0d68367069a0abc00283830a72146c05481e1019609c49d692970ef61d7c3ae9435069626fc14b83891042201c46c89d30c5a540c4f947b388124c6405d82952afa150c29c80b5017a07d42d580e70d1e12649bb8ceb0502083c90e905326fd1c6e05d8a0708120abc00285ab263202f405a80bb2afa0a541c1859503ea122c038814b00fa1c6c18f871f035a530c0b5891b005d1c7e0f480a9069a066c94181e1104a032cac0471b83d202a41c788250f6e03da245c71b029d1026157800503ea4c64abe854301760a5429c851b015216541d284990812122c38f88f712c207a431687b31ab2464449547b3869a0d440d6816f12751c7e38f88f501a625ac1a692308e3f19e43bd862d0d3a22f446188710f6e2174a3988f903d24c52245c48b129510261d083a70ef601c4204894b12c6258447a92230cf2034c0f4896b04ae4742204c3a70ef618b4245840911ee23e433c840710361a72245c94f11e62534243c6ef2af11026316877b03d203dc3d986710f6e210c46c8823118610241c6869d0d321d5c32e82570e3e3ae47e58fbf00863412157c00503ea55f42a28543017602a42ca82af12b223fc4b6878303d2121c03880f70ce2208c1c6834d06a206b40b78942890f0e841d18d96855f55f405a80bd055e052c38d42af800a4c6405d82952afa1514054859509160abc107820d12ae) (ReplayFast.packedGroup 6 0xddc33c88a310ba034cae8899324e6106620c896ea6bb0e941d385730afa160c4cd89a326ba15a40e3875d0b910f2605f95de875757444c983a10746574c99c897d12de0eac1e490de8bd725cc0bf85eaa51b135c94647998f3201da452c8a511b557a628487089beb39ec6fa8e8ea96719e4a5955e789424b628c4d189187d57964b185b4abc7578c946c3a1074e439c275913880374a3400d55e3874e3c62705c3c9222137d62698e989bdb37b46fa83f51c1526461d183a70dde2642af0c28f13560e14ae6891912c647fc14689a3120e466e0f5919aab0b07ac909556992fa56fc48c54ab8f1e55a29adc36726b526362d385a51319303694695848bd7112c2ef85eb07420e9433794aa933f1df44b183a3074e1c8466e89918de257824c7c4cb21e9261e2628efe9303034c9d5496d83de06a44b3c1d102a52596339849492c7258c28d83a107462594209896d12cd25964b285230a3a57924bfc7830d3925b64cf898092c7146caf1896512c6147c293898692c7258c290956512d9259628d8c0d2bce263c4bf851b2bc6259429695651321579e4bf851b0a52578c4b255e5abca258a4c3d565130d579628d95e387420e8c20948d79f0240441258e6a85270a4c46b4c0d87460e9c60655df8cd211f2637c0ab18dd57760eb8778ab9309647c355018dfa0c42a0dd5c910854e8e08589e69e6b0044428842e92c3185c9d1483f8c0220fa30ec61d2a0124461d083a71e4a440c487cf3509aa454a203c1eb0f0a16ec44e8827112e19c444891e92bba01c4aef95d30f0a00a42f583a107460a1c1218407121e24444b0941b049e5182487c3a107464e546cb890f049e35daaf0c9371802264aaefc1eb07460e8420b80712bbb2214ae982871ffa2442aedc28f12b953961d183a529c9557e28d955eabb307ac07955d78f0e1cba9b5c1eb26d616e2934c1eb24d157562ca95b2aba304fcae854aba9564762ae9c3a3074a56d2ae8c3a3074e14e428955cf889e449aae6c28312b9572e7e78f6b05923dea935c67924d5572644b86712729571e12d939480374c6401483a100360e9405f847a88330e841d1808d0a861062ae2c5912b75546e297951aab8707ec24355c18b2656eaadfc68f07460e94073849cab7b453c87e84d322c1267e1d385290a5a147c4cf9519131d56ee0b8935cab7315ec4cd55b787fa438aadac683092956ce98c9584ab630a1c1215157a1ea4a6c8ab55af8d8612eaad6d2cd035506660cc82f4ab5707bc9bf521183de4842ad4c72b0f25569e09f853f02a556963bc856327c1568e23587e8ab431b7c399559f827a0c54311870727ed5676874914109d63c6aacdcf2309aa44e2accc6230df64fdaacbc4830855416e3418de69287250c82d55958c82190c3bc5593a9a6235aac8c2e90e65563e3c494eeab1b0b6c27093f2ab171aec26055878ede1d8439a443f81c210faaa0d5412a863e742fb8f9a9f933f1438b8fc8a2cb45948b155838f164732ac0cf0909b63c0aabcc0a508f955d631186fb07dd286e10780630746011c50d5151a2a23a52ab7d5070b3935162378d449a1b3434175556380860ebaaa2c5fb0c3233527becf7d0e2a3e0221fc43f0fd14fce30493f2aa6b23b48d643b9877e0ee41de5519827e1bec29f851490b7034c291927310b6210aa82c1e70af216e2a81c65f0b0a49a2a48c1eb292138367068128a747100c9d19312a0b7416c7cf54f183f24642402c62d1009531e3a2834aa933186460854978c4e46b411454738e5215229fcc64d0abe111a328c0a50ca2090a9f0c91b09814f5630786e8a7371aec9b3c55909814d362a38e82996b07ec09e8cb4a6571bf4950529983d20d7c0559298a6371e2c75c4a358bb617a4374435787e20ef21a7ca33069e0d5c51a531595820d445685303820e1302968c4e51b1d22e6412885d0cf2034c96880d3104a208c3db88b901e62164054865508fd4b9e2d79302a59f1b0415f52b98d56042c9ea43338a1e0fba0dcc333057d03de20693c481e303c40dc80f6900f1dec410882311b222e44038724900b14bc3c08804a507034c9d645578b724c6c2ab52678bb217943745247a4ce47e290fc78b19f147f611f809d298d473637e87349a6719ec3c08d331085466e3c093071085465e0f192ce9ddb156c25d4db59b6a3bb28aad1551d3145e6a4c8bb4a2df10449a042a1821a0a828b4d21f1f554556878845d22994546876845d2291447e3228446a23b17b42f0866ea1c33984a8290809d5f3abc17650cd84b638a282dc94320b60b3c78450b18bf65512835c45d1f71415e32f8be8a04f197c5ff406f841e01ba7dec6fd06253e96153830e9f2b4c2c0d44e83811a0552722ce45204e3e741258e829e573cac799910109aa4542795cf2b09c2132c87c4f618cfa525a64acc951ae532de3038cb72a753d0e08584d709671aac2594f398c1a4f82060c4690096030279bc1fb02a53c9e42191cd071d220637d85108e9b1d343a584a109f61554437c88110dd3c4e1c1868d0ef13c361b491fe8b8b183c2e285c3038e1e249f3856d0eba170a73ec1791cf92b1e0238ac69def08ac20b4415811a1052770c13f03de0542768ced10d4920be417858a9db32fcc5b8856e9da31e1c3704ecd88163a22333c60b0ccd3afe0bd8bf7097e3afa765c83723b13b160bd8ebf8e8e))))) (q (q (q (ReplayFast.packedGroup 6 0x24543b0828103a60d2c3c8836e87932454488926d079101be108820f06860d140e9876900dd0f260fd88db252e0a1c2f080270bda00642e4858f22f611242f080270bda00641e449198bda009c22285e11231248e0f49576923300647654911922a0a1448a8959050e17842f6820f121f19ac72348db81ce1a3c037486f90de236a486d11d1c8d241e148866a91cf405473648d98be2178437448a584223b5c1688eaa883305ec20c48838d120a021a3c7670ebe0d8c98f834690b70d9467a485785620d2a422c01b197e02dc985480d8d1e535a401c4ff19d51f361a383430c9e4fc23a6c01b0f0e3f9a39cc7290e561de2366c5d1197917be27384d5213d16de02185b68bd71be431445df8086042c2dbcd49076116d679288e72abe243a1bacadd06ea2b0a2a9c4df099243d2262c4db09b2131487d44858afa160c5fa44239cda430c0c48ef48833084410787470695101e2d0856a879707640a943ab8756376c1fe90b687570fdc1fa8de2874f361c1c743a58c0a0ec21d1c1eb25d50e863c3872c805b1bccaf3401b8746006c1d58963074a0e9c4d181ed074207dca868947069a0d7c5fb890d02de4cb40d480bb0b2d006e1e583a3005a006c4b183a72a32268c48389931356216c8cd956887970a441d183ab12c6268c20389068757257414683cb0756241a1e5d5db13550eaeae683a312c6268c8cd89188747559400d402d805a25ba1d0c3512a190e5e8c59414871720343ec43538f161e1c14a429386ca33e2016c3a107464f9200dc3a7074a006c4a38bf71336262c1498993094200b44d183530746382c20c4293805a57444d1412382463c8a145c08d045904d615292b2805b04d42d9898b0bde177c370801b135e258c1d183a5074e251c5fb899b0aea0a4c44a88d9133e00b4491831b063e24dc4ae8c012bc2264c1b284a10b364562016c135135e258c4c583a7074a006c4a38bf7133615d4149889511b2267c2f785df0dc20e8c1458937180200b44c9428b863a25741b195e0826b26bc3be83530b52262c00d896307420e8c1d283a70d9e1b34365892b128e26445fb899b0aea0a4c44a889910e20a2c2118135126e0de41c584d30aa6437c24288a28717262c2f785df0dc2578a09ac3a7074a251c5fb899b12c60e5c1d18c01054a264c250911109f641841e5813510050d4e1a9896312fa268cadf94e52ba62464483919b13550d4e20c898b0bde177c37083a10746417c946862a85271df42da428b87420e941d390e509a6448a016c4a1227100a67ae8e6480470234913401b803626bc1d183a7131624340118c01132600a44b995d513461f34ae0899a80530e8c1d380231802264c2d3801b121a00a44d7899113160ddc1d2802d0516266c3e688db134621141d589ab0ef60d4c451896512f90a2e4c5801b121a00b41d183a7004630044c985a7005226bc4c8837712c60e94ae28c3b0526268c3b3897d0efa16d444888a10cfa50d448c402d8ae656ecadc4023803624344c5802d1346571414589732b72006c486802d134657144cd89af06ee262c0148937004625f41458973084207d44c8896307420e9495f888310e2579c4c9835313565234970896e86a70ddc3bd94b28517006c486802d000a268a011c5a51322258c1d183a5074e56fcae989191356008c3bd88a310ea579c28c8992805b0a2c00d890d005226bc4c8898b06ee0e8c1d285a30efa0e2c4cd8575005a2244450867306a612544be438b935e1df42d1828b00362434014899106ee258cadd82930ae625f42da889111420d4e33e891906a25732145c9370036243401489af13220ddc4b1828b2b8a56ec4d185730b461df4149897d0b6a224444e88a1104e19f41a989188527006c48683a5074e30ec3b483a309290a2e49b801b121a262c4d7899b0526268c14585730af656cc4b9428b93360a2c3bd877f1356573498c95d3123225cc42b897c85170a2c48c802302d21694014899106ee1d6c40c92da851726441bb95bf2b9a25f418e85b7103a0e2c0f48907051600144d594b312e516de2d2802906ee21fc45092bf0cf225cc98c89aa8527266c2d289370036243401489af1322262c1bb877d0aea00b4448889d11420a4c4138353ab9a0c74414429380462462016c77d2bc900a61d283a70e721cf461d899a803717bc2ef86e1064e26bc4b1802d13164d7400d89a30efa079c2db88930f8e480c4919489005225744c5801b12c60e8c1d38c010bde177c370891109da53c2014c9af0036268c0f389630efa262c9ae85b71122227441380290e720e941d3873d133615c40e881c707460d4c414831d126e054c91a8c0109d900a60f3877d0b4626441bb88a100462464ae683530719008e33e867b12fa574c4d5401b935e17ac4c5935d02be05fc193802d005216ac4c688a50ef61dfc4d595cd12ba574c00d82010b1e05f44cd95df06fa258c01180290e9a04c4149498d874a0e9c39c873d1336163c2b448a5935e0ddc2f5898b26ba26441d183a5074e30344be95bf2ba6357448c89ab0a3226344cd867b114a264a606c9af0bd6262c9ae899102be30344d5801b0b1e266c93989192b9a0a2c1a98c6f120d49ce2d483770cfa228c42295ea981b16a44d783770bd6262c9ae89910cf2228c4229273120e30342c7899b2bd7236caefd5d1132549ce2d489af1322) (ReplayFast.packedGroup 6 0x1e043dc418382ca240c4bd92791a2a060c2a58409120607ac0b287810b4601bc2f8802b041e466c98385b90a9e15442a68301060a0964129893c860b146c1e3806f0cf60dec108820d0f4a1a6c97c88c30dda13cca068131060a0c5c28b892e860307ac03780d10f02168c33d837b272a1eec3d7930909ea47a4450826d060a18720c1c90302ca25ec68a9279081207ac03780d10f0219ec0c187f9118647ec13693af0d3a18642fb8301068a4fd4426884923364c1c445879b07f216e42c6852b0c650d1622984571a990c0603780d10cf61fe41368d1500b647ec93c80930f02230c9d7839d02fe01bc33d878111861a742fb863d0ff209b42d1837b0422009c10180190c6a094c12680bf25de389c35883011145060e037897b03d603443db80f301ea1e0444c85b91086168c1bd92791a2a024422a83fb0dc613d428e81c503061634443918b13a24fd41a246e381a219ec37188bb23d247ec13693f5230246fa371c67b275e1a744e89181278d102637189a102ca102434985e10bda242c3348e3b12b224644b846e380de059434986e28813240c204816503c602ac720440982ca240c0f1806f01a2106414f834d01564ba49d687b10f8e256c4cc8363123e4dbc4c4416582ca0a3c4d441658812240c4ad89a112f601bc14f834d0f0a4abc3f988250f6e2214019881d23d2217496a950f0cfa4bfc95d8d7711e6115404881650a9e34a20b2c3fb00ae0e7414f834d0fe6209c3c281eb0b4601bc068837b04061d6c27991bf108220ec008884b27ea05942ba8915127224b2694d2ff257635dc1fd93f51a522142204c9a91206102414f802700320a3c05f836f0832256c4bd89991d1605844854e8b8b52242c0f4806f01a20a7c1a6837b042208340558e230f76395471e877f05fe26b449b89349cfb0fcc745490d851e0dca204c20f08122564486440980de09942044e5392060a7c1b28e4103d600144d04e4180de4b144a24e3b8f224a5a6cfc06b1b3d38e62a38ce49c4702ac9d54e0b9a9206aa6f1c75d2641108606981e9015a4b7421080f30e9e4c143d74ddb81ca00ba483c35f25a902de05880b717e91bfe0f592188a2314449b086ff057521be04d804b08d2030c3068645120d1f9e022940f059518de9cb943117ed18d60f395028c3b1f9c30e45cd8c6e173431a47b3806a01da30fc61f0f6500b6437802c8037006c76c4ac780362b1a5f9c01b17e5361e00d8e7c9b07006c7ca4d4980364c2a45ec01b117934de00d92bc82af006c0ab4cf98036551a666c01b298532fe00d8d82997b006c9c64a458036291265ac01b248123ae00d88ea981b006c8f54c01803645c25fac01b20a5051e00d8146805f006c01745f3803617ca42ac85524d9249e108820d247e249a5cdc24d04b238e25b5ce2304a63d024d7c5791a6d26ae7ee824b1c81268e1079556933f00fc719499d83aa57722a9c4db0aa525fe33d897e933701b4a4b499388a22daa0f6c1ed1e4d26462fe8c58931b148c7b0498ba8260a7a42bc17310ad25f63c2925c8667188c19949778d863bb24bac543196906e608a81b892e71814968496f8c1242c24b2c5fd1931030604d80c092c705047d2495f88ce3ce24aec477287501e60ba807892a702644a5443f8d0e10fa4a8c01b04ca01bc92840ef83d603ba393c77f0e4d251e35d8ccc8aff161c2bf494189c6553a3bac6210ee920560b48814927b13047a940dd81ba1fa21d1c781074524562d1806f06f6084410687850fe6209440e81c5122a228246dc06f0dc7099414a43458cf61e0498691fa853f0a7c481820d011208b214fc211068a24d449b8eaf00de236c107895b053e25141a88231068a24d449b8f4d0422400c2f885e10dc6247c168901e868b01bc46d820f12b60a7c4a2835104620844801820d1fb60be4803429f91b6256c0f4806f01a203ac1bd8211004e0834107801908320d0c1a2816f1332056c49a80bf121616941af80ab1c76394c17c82ff053e0e1a492c925126e250249cc81d23d220941bd80d103d2186c18281c4890f07d42ca8486926f08441069500922b1bb4956434584220834107834506861d9ca3f48dba63617c410885e111b61b8c166891e91f707241ca48db84223aba45cc211041a48fa1e4c7810cf248b49ca41af9d760b1c7b7406f922a01bc142890280df01bc48a828312b501be0d7891500de0f2447d81eb0f0a236c45c48fb86a201ba1e4c327070a24dc14383c901a61e142f085ed041e4eac054893880df06bc48a88fb127a0d340378287127d24f648a81af11f624dc0698785275602a414385e10bda083c49cc6691c8d24de46d828712ed23ee3c281eb11b623ec45cd2d50fe6543428d897b104a21743db857325060e24abb88b91ffa345422f8071078e106c4af48fb91b60d340378939041e23ec988825104ae3d4247dc20f049e09547a841af835e245446d8975050e2674141828512a223ec49b834d06a201bc49e493783d219e410792832aa249ba495d1451f6a093481849119ece3ddc1638eb0835f245414281ae874f07a43c183a6871f07a41c741af922200140d743c992a60d4449f41af835e009c00c80be835f24ac10883c90eba083c10689150ec20a040e9834b0f22244414381af282e17842f6820f0cd22e6a0d7c595035d24ae488800504220f243ae820f041a)) (q (ReplayFast.packedGroup 6 0x48cc8978d43073607746c884a318e610246778d69041635cc62e91b719451b8e05d8cff1ad91ac60d3941e8d372b742928ad88833148c5ee411f9a5a348c91993bb1aca35a4919912f1a8648cc05d8d6d27da0124307917b188e31cc01d811f07e2077420c88410f8a04aa335c00913cd18f6a0794688be331cc0ee8a411aca348c6c88d8119de18142f845ad8d5a0be4a11918716b507760ee8d0a8aa30a0c11f42c7804a09120eec63d023e1dc40ee8215062a154405d8d6d0c7a0b042d585ad0b3631cc0d382db058e30bc64286bd144a0ae4656833104a6320231ec63d19620b7c62d463d85b60b7463d45f185a6309a2d8c109025915462a88c7f18ca0b5463345519912316c16b8c8c83af182416d81d689eb010c706441989e246fa1fdc9d1001e12ca1d0c60705a254f20ebcc7728dd073e2fd8043076504b68d480431a0503661658609259251ba05dc0bb1d8e16ac2d6848501b215d453b40d98b5a16ac2428a74817710646a980bb09ea106463980d90ae6075c0e781ab02fe112c2d88e0f1a8a4f3c9e085e924560e84650812d0216334c1268d88825b010c304946f106a1f1409682e7197609346ca43a19a7a34c46608c9081771064639857303ae073c0d58d23017613442738d55278234c205dc57303ae073c0d5841901b202ec2378d52817715cc0eb81cf03560e8420c8c7307f6036405d80bd015216c42a88ca10be235ec1268a3516ce4f3ca2b8cca8aa316ac5f34419994231cc20c84d107f616ac31e8afb05b6154231ec4190aea31cc26884e907f616b431e8af68aa3303c27a4419883231cc1fd80d90ae6075c0e781ab017602a41d0834d0b5616c42a6854f0aa22f9c2f8866b06ca2bc45e68a0f16720b3c19688170f6e4e52335cac905ce18f616d8c0f1a3117c61a687850be22b9c6c289c68be30d3416d8829104a1edc5e69395141d10662d68be087f70e841fd82e91a460b040bf8d7318e6047c20c85f10c3b17f44f345f183ba1dc41898c85194a322426882f9163d144e02092f687f731cc1fd85130be2010c30e45f18a2636041fd84f502fe17c430ecd2d082248ca2f8c3f1058218147064513a58e0fea288c72f0a9113d69fe8c728963149c5ed44198b5e16b408384bd1831102635386ab0d5a48ac67943fb839e07740a943a18ae6073c0eb81ac81b303642d585ad177e2ed42ba8bba870f2efc1bdc37b0b06549a1bdca590aea295217fc5e90bba19aa06cc0d91aa6113469682ff01b2354c22a923d188d036668780d88623004c68d42ff81b235ec2298d5281b316b42d891ed01b20bfc69c845f18790bfe22c845b18a90bf6295923a84cf1bcc96c4263868e5304189875d11f5097e3518b6284bb198c33285f284071b7c36e85f2838b06848cc4195a3124f1a0c1c2df2571059e08584d50961059630284e508b21e744604163857e0aec1748cf482b714440a18512826311b4a1d40ed83662fda00cc9030306247c14f801903d2078c4ad83691215006614f8019128a10641b3890b00de034407686eb00e25442076c99912160584055829f069a1ec43e381950afa262200cc18300de03440b2829f046204c40ad815f02ce05a40b1890b13320da44ad88db00321ebc33891e9104609ac3a788f680330a7c1b4895b00de08c447880d1069a080c9d489a10fe6207440f91e90fe2099c00c826301da097401b805504bd00662f8802b003202a4056897108624a3c2c983110e4504c6037823101a2083c1c38ccf00de0dec108820d038a04c417e830f12690bf6106820f05fa0bec17f8fd8870f01bc118829f069a1fe440b832b84d61d5496d42fd853e0d34037837b04220834107832b1fae205c0e282fd20010c462b5876b2441097e3cf87df2a55060e12f818304220834188828f070e0e84493831f247e24ca1d0c2f706361ac21c3c2110bc2083400c89372bae08b404695991db63b8c8bd894307ea252418c89288623097c16083110f1e0fea188c25f051e097c0b2917d12060c4412f82c1053e44744c5836d26321d9c20c89a112b626640f5829f069a0e1c412889904be060c20492390a360e844d688e5131110262ba898887f71d744c5431185820a7c486825f87f610244818165053e0d340378211004e0834107801909ea0bdca808311061e26943b381d10696249440a825f132e256494780be89eb060c0378211041e18f430e8931053208c427a82dd1e91187631e83270d35097e4818183053e0d3403782310c3a47ec27a86550fee0b7412f469b80de099414a82c1053e17842f6869b06e11ac6499831912ad18f60378265053e17842f68295072618f4149893f0d3719a430e80a91ca6256231ec5e1004e17b400c80bf0cd21876108820f0c3a0b741648e271e92094c7b7461d830613d430e824b0c6b094c7ea461d8306084430e8e58881308441fd840905ba511a204c3fb0636060c45c8931063608341168409011a18b4494461d83060b1c1628ebc89eb08441079005058a3d6a204c21120de0b147e943fb830608441fd904b1f020b3c77943fb80de060c14f8265052a0fec11883930bc2009c2f68019081213d405f8669134513d6149894488130b9c45243fb8422083c8008f4b05a240421a2c29305290c5e18d8804860b3cbc8b68f028603034437f4183858223620b2c06f02ca1024481818303d6) (q (ReplayFast.packedGroup 6 0x3d62505c0bb14160782371cc7912f21b8a793c0150889390eaaa8e4304a646ba721ce29049a390a792cb8525aa2d0a789c13f0e110d3e784834e86830d044ce4a3b86a228ea784c35f06b22cc277fcb5306a22cda1b0c35b06c2290a778c6430cdd306e61082288003306c0004c1998323bb64ab82dd1e453b8e32287e89dbb346c1894edb9a364aca76cc6430e913b5e050943c9d970cc415c85e91a0104b6275812c8e8b028412247258ef61c9205cc77d17f502ce05c80b319f11d061a587410e893b1e6948f3a9d7b0a941b74eaf85ba321a6bbc76f0ec21cc2278c4f11aed3aae3a0834a99ab33543b84e9fa1021c5c87841679dd6424c84e9081235248940b34e9d8c163a2e3d286689d0b495439786fd045139ce3278e729d031d1c7d74e7d8e2e3d6a73cc6eb241517b62f685e10cd139ce19c82409cc71bb49104e59886a1fa2729d53523453906287848f03c1389e74d87171d3d383e0558a309c1b1e2c4024ddd8f1649526cfc0bb07d9351e6a383ea9b2b14443604d91a8f612ea0a8c53d02a1363619891ac9a0b3dfc6828ef09b131a14132806f07061e1c45e84c882b706cc0ad4d8589ce22826c0c8a109d63fa26bdc6431aef1d042f94b75a5ce1c0c2f9498993122dd26b9cd731cf20fe47404d7387fe39f26b6ca170aea283a15ac2b506961d163a285f29ad30ad41a58747097535968a687172291355685591649aa715646d24d439d0a1c5c7404d3d8aee488269cce630e2a399a698c1a7233134b627584e921f934a627084e309ba441a691c71722360ff47014d1d9bb242641fe908a9a371c1438085f2866f09940378383046e0cdc5fa81e09a332fcc2b7cd870add343e28292529a1709142f482be8c9b193426447ef8fde2242682c2cf2091340e7438e7b07ea3a5267fc6470be533ce264834b0b5e1c22677c33701424b2a66ac33703c1334e3628748960f2c1c18d8b5099971a2452294330489143e035850e997702740744c7f98fe32ec86e871921a132ee38b871d21a932ce0f781a8996300fc4e74cad8e2e42ea652d0af218a0fd485e4ca1828e4cfa64ad0292065324627f83e8991b22f43974c89815e02b44d94bbb815628f21d5c3ab177642b2642d4871cc132063f4894d1b2d31fe83e90790e2a41d263dc7a50cdd31de20b8507083931ce8ca91d88f9b02643e6823e98db025c05f49a9935239ca633c215058616bc18587a50be5319604b94a48b33101c2cc4c5d83a6072c0d64c5b96a60d7c5294c55834606740f045098a12189418685470e11311e8e18596987b2d9c1af8a6c985f174c3184c2789c2500c2db883500121eb43d94c1992ae3ac2607c2db27852f76305866e977742fc2018ddc96c713ac17393f296b707bc8bf4b4793224bd42e64b0f8c2e273a4a2c94521912bce5fa877894b3012c23a80c29417141c1f449cf8bf633524d6c14b029a07824d4c7171ced0e5e1cb88a8934b1bcc06149a399ca1ccc30588bc934338d438b8e368ea735240f044f9820203e40f044f7912a2244438887f09ee13e43a981bd0aa9266630793d0932f074c0ec811a93172fd48d8498986362c3a4c2c31d15fd25ee1b989cf05e125c66c3856c92b704243f2c2f90fc925669f182f092af0b6c16f8fba92ab181c6594949941614c24a2c2e71de9250e2d782ba8893193422445658aca267249fc341048924f65f9856e92771aac61b493591da4a1c68e43fb8bfe18ec1ce854d0d56227c2eb884b10ce0fea34dc9350d3524e612b893784aa3a7249ac52f0a4e2bca499cd870872029a498c93105b60b1476e49319dd60b3c822492f887215aa496cf571c66094c7e6492982ee05cc017450f8a1e4cea493c0a3088d2496ab09300923f0d44a87491b83964b0248cc381027a0782134c67b04d124562a287892399243667a93728e870e0c09f81ef22fe053c0418d48887710ec3a18d050939098e152836304c5242e91b864708f9240e205880291f707ec09f94fc91f30d8c8ff48f78c1251ba478c95105012396137865080d301a403281e091b717e42758c6c91b3100c9f941678d56059a460c05707fa1eca45dc03b0312469245cc5f922e9040e08181e091572e4c25f48a58c0a4982450c8a1114a3cb42728efe914b13342678f089143545c79d48858d061fa424c949e903f02840f048058dfa1cba3fcc1f302de0d940d447f7a8a22eb2221c445088619342b647c18c16289451a86b70d72097c33440bb8176367a30fc0bb0c3d097e05d825e8e7302ec39c47b9817624ea3d8c0bb2b251e9605d95948f3f02ecad2479d81764f823bcc0bb2b551dc605d91fc8ed702ec967476381763c4a3adc0bb2a3d1cb605d8d8c8de702eca6946ed8176246a375c0bb11f11b8e05d87c08d8302ec4aa45f1817626122d7c0bb0d8116ae05d937e8aef02ec9c2453781764bf202fc0bb00bd144605d922889e302ec8e244c981761de20f0c0bb03c1128e0f792b102a5102624c933c86f702ec6cf83ea83bb15dc1bd411f8f1214dc5a340bb823e325405d411f817635cc2fd85f0817748cc05d8d6d1a5a01244558d2d017635b437184650946047c6c08d7b1aa635a42ff863b081207746b244a39a5a047c91987630b5616bc3b884110a21102608f8d2d1b0248cc8978d4309e213246b9851b023e36043b185af0ee21c543968bdc83bb) (ReplayFast.packedGroup 6 0x429e93f8c38a0bb152c98150178d1e41727cacfb3227e09348174f559eaa3e5412b824d202d408e12690229eab3d547e3505d81ce0a027add2ed0be538de264861f0e1118d671b86351eb53d2e12882571e953dc62fd8601214d3bce26f84e11de53d8645593e29cd33d847bf46db8db641747348f7e91370e4c1c88e73113652f47b884c9061a33527a0ce29049e3d2a735ce5f057d05f60be80ba8db741747a090cc8dab1b6c2e786d4819321640648d149a7334e473542ff8c160bfc37352bba34a289295cc099255f09cca65516da016426c1268f769eab3d541288f86a2c71bec67250db822a0d2283dce5f057907f60fe921f0189417672d8f7304b241ea0fec1fd0f160e5253accbf0929263e74a83f51d0d261e2428a7486bb0d745a94305a2da0c1426e8986860b45b44c783049d8f3b1c6944ea584aa3a9279cd05d20aa0fd48324e9b9d363ce48b14f8d9f1a436a8d2c5e923490d761ae8a52a40f481c1f64fdb87fe3eda5d2c46b0ac124e62ba8ba4926f24dc7ed8938a55b3ec426a8eb085c70b8ca7d4945928a3e12915c6a522fa535a759ceb32a7145762fe8d138c32344a6c2cd8522ba48aa2bfc57f14d14a3e7db8e9504b24522946c5131e413f6e12d95c89cdf39bc7ed825904b63e1293bcfab08ae3ee27a6cf4d1ecd49ce3039166a4df3894a9043d18f2e0f42781c78117cd386e7818e7f0316386a781c18d030e3c0a903d2070c3d497e1dd8498a2bb116c8ae506fa0de11f292ec3d9086617ca87ac1d121e9494624c9252a49306940cf81e0a483361c2b842b582e60ad2912c1a103360782888c5d924bd3d760178e5f822244426c0c25d1a6f1a0431448a19b0222842748d3680533d740149225089a397a91dd3ff0bd24d9a91bd4e70d7a400608a811120020ae2919c64d088d46de8db82228c9b1924326522d8ab212f2915ce7b08aa4392901d0ed240644a2914c35f15a10e061c086fd0f4947b68f68650a44b3d7472e51cd808a473290cc58514a5482e8618e93030e3c72901c4511d2947f69fc84c88b6313ac2d851fb8c9e1ce265ec6fd1979242e2f185db0bd2242a6bbc2031aed47b69bb91949d7b0bd475e82f085e7193c4a582f3048947ae2c18a52a00f00fc80351cd807a010470d51c5a50e0dba8dfcf1b1d22061c86051b7a3720f426a9c47d1aa612028d7c4cd22a546962ee8668a3132dc423d5187997e126a8c0c769093538c6a75803b1c6143d60e481a8984f100461345ad85be16b22d8c2d30b61388e1af8e228307135c0c145df89aa177a856c1cb0795360e14f8d829a5b161487a4ca189c634b246dc04311b500860108ca082c71af40b1492f8d8a42b2343c04b28b502e63bd80b888771a1c21d417982f224ba8bac13d244d0bf63be82fc90ab01149c7425da2ea0972199c53510a901ae035833280f31cfc03c5175852200628b8c55908ca176c223802522d317742605165810e02040458019005d144610a85108fff07bc3ff4f35873a3cd287ec4d7257123d60b988f498df0d7c6374cbda95e32f2289c6190a253c0665a862898e7112c6394ec789b23b1a694cf011a525602780d0fd220613a47804ec789be3b1a897cc19274d447606c90e8a1f70bc40dc82f496ef2ddc5be4c01862652bc6004edd9dba08341874d85a24e3a4c22890ea9a6f13446c290fa963352bc69b4b07960e0c6458c508f889e423a888c11503c112c62588be482ef00940bb93bca1eb161c5f350dd85560d0a7f4c2b724ee0ae2179c33d05e536067f48d8124922282869d38321a51066294852f0831434e5da858314b942fe6fe90eb0806450a5bacb75099142c6a3582b6a15b0cd415c509f8ab6165a83ec5d9106d3f766a48fdc816f053c05b81048a230b0c2885079833613e283ac61f1b3d41be352917d248541862af8596a0a7119c55f4d1987fa37021efc3dd07be34627abcd870ad538ce719824f1ead412e12a82491c99412619e92e2a07707440538c00a0330d845194b15a7ae2c52422c29f108a06b2725c2a50685330e80c8e7104963e2261cd54b1872392c1248e309873093c12a8f5496df103c2f54b5f8c16400a58acc8b1872092c661498d96a62d7c58a8b6f131a2a4a81acc05111d40a615d9404a03740cc1258e94a02b39ec1259020826b0dcc09a836ea02340c41258fb4a01f269c93f9009803a0fba801c6eb0dc12e1e5c09003170d401e0218e128e071c0c3145005a2d238ba7bad0091cba092c7ba50038a4a2e12800c37f03c13f9e7f382571fce093480d4dd59baa372a039c03700e53ebe5d494e114a529d62ba8a7482a33ebc0a883ee9f5f01ac09f83ee9bab3ebc6ea4f47a00e3dcc126907a935726ac7a34c618ebe31827fec0452a89393e12682591c9d374639793bb0e6936de6e88db704a236e26e8c24d04ae37427f3d5711eb139be74b8fb904aa431a49cce31127239ba7eec92906dd3f6e71782571cd93f662ec85e50dc13f5e88c90ef07ea45227e2c5db22f5060e01a81829f5f09246f24fa585ba4fca7cad53120753e0681a8249218d0eb630084e507593d86807824920f5374e6e9824d1b813d4e5fa81529e1309647434a438c9e090251dcf091476290a7a6c6ad1f753d2632784c8926f434c49b8fc69cd309547344f4184ae096472d4f3b95ba48e45614f3984b23f12796ce3504a6)))) (q (q (ReplayFast.packedGroup 6 0x32b63c58c8c98cf332ca6543fb899e0fea550c21118cd006e305801a875b11641d647738ee63902536c1171ad1093e127866d08de11d423b853d0a86146c22583f114da0a0c0fc8395234a1d74a3d8cad05c626848388e33130e43646b6871723ce12145f38be91a662a82656c08d246129b6046824f0cda11bc23a853d1959093e127860d2526239a4c3ca6d130e29da127c24f05063d0404693029e830234a78424f8cda023422583f105c60a54116826f05ea093c57f4e779e8239da7b9d2af058d39f673e8e589e83407c1258f8e97f32fe453d4e7d87b6468a719d0f1190e3eea4d0d0eb190e3ed2127c24f190e26847ba4cc3a09638cc661458783a207642c34d1b9a3639f20c6cee7031a062c70b4d43921a191ca5349a1934209546a1424f849e3d047b949a99352396a81dd0af190e3e127c5c22105012cc6a1b81d926f10d6e10e88f086ab0d6c1aa8b3097f32ff42bc8bf89eb30aec86d82b88847108c9054ee79dce41dc0c48e5a995b4c346564e7da0760c4a656d303219e08b24d0ccad216d093e4d08e7d049e3e2c7c74e7d9cfa3d62163c2c70991497e92f9016a61b08b488fc21d0529239e986931111cd397605689b09c5339749f98e2884ff09fca4f427984f20a52843c927210e447a825d04b19854c7e10e8b92a62309541248e48a61b38bc7a8824f1f094c2e115947491731c5c45c408589a654ea03fc08500fe00ba879c75f21e5495e92b86d4a61353dca7c87190e3a452a7c5c7171f153a7e306841c9af735ec1a44e059d3e43b24a2c9451c094c16114822ca607105c3bbd4090459077e0ef87770fd14c061fe911487b30f643458494814f05b405352ff8fd2125c34583eca26344c427484cf1e3149ae8a38715228549466ed9215997e1fa28fec1b50355441e88391af8076010471751079d6200f470e4423a20e108a8d4ceb11f62135c7dd514fa26244cc26b8f1ca2633c8c89c84d1228d3e7e797916109ae453a016c9dd142627640168a169adb35b450c4f9ba2764504267913092df46a431548fd91fa25bc7cf85f91f35468e6ed849a856f0dfc15b4b0b9b0e2c2a6d2c20f1cb2369288ed11d1f6539660178ddb1cb1456677e8f1f080636b234bc6ef0d2d03b607682b8a2170274033c06701d1441e0c5818d1c39440e0f385baa1b32fac53d858317f943562de91fca19f494420b4da98072010c6d450bb9a7a31022bdcc49196616821c3cceb234650220eec1dd0af60e1a859c4ff097d42c627f92529fd3074c0e581a896eb48543b98b748e6f027c39b4fc3a9be3f0c1ff84051bd13f0e87684011bfd123624684169bb703846ed4df1a76a1b526f5c06509352fbe8a590f10806380a535c1eb24d528fe24d80e1223d1ee672f876a8c531d84314451f8a5a147c5f7470387c21c0a392c97725fe41d42ae875a89271ee47f48493216101e603c82b68d2f1dec34b87248b0f029c0a344d989b2161a19fc1e1067e41ea491ca6b147e26d44918a5e91ff0ae416648fd92de181c2fe910a8aa723f47e188fe898b13142a948ff91fe3e7a47ecfcf11fa3e624a2d5491bd6133c6f844c5898a42cc2728944a16713148d791028aff15d457b438783ba15fc1c344d9a166136426d90baa167435427290b296eb04fc28a875f16e9154eade8553220e131c8ac4587a19e436426f90b48af70e1c2bd858714e52dd63b3876f16e912c62588b8e9f8713942668fc29fb73f6c7c950f38ece1dbc3b98b74924f19144935001a0020aea258c4190961251626790f2921b24349f142e3928a0b8c7dd82e51d6143de39b8d849df33e2416d8ef8833b068c0ce87b09e530d6459b4b7daafe43dc79484d31e092c761b1931a927f028449f42c78c9e0cf4163876a96172fcc2b84ab596162ad418f831916392d96a7a8b7c96172ad4585831b16c94bfe0e981df20e94bbe9778adca5fb318495052ef974e0c7c5a6518d80aa18648c6417da40e007400f817c9d4f1c6438e8ea6959b434c5df4ab7991e15c24c4c98915fe2b3418e8ab6977b2ef42938bb6956b2bfc564831d15692c8e0fd919086f702ec0f0837b01c200ba4c4c98906320c7c5914ba58c8a2e92976cd1b25414b8602b94e2a5bb2fd491348b7960e22da40fc09d103d22de45b8afea5b7246c1404f5b849a3b3a45bcab3063a2b0a29bc5371eb51f6e45b87daa5b3005ca1c52d1a93e3352967c0bd016a2fd2644ce810ca22fda4f6cc8913d9060e38b85f90305402621f9008a593026c91552c7a26e135479052c19d1e135470e479f8a021e7a95fd46528c20934a204bbb9776277a848c7e914ea03941f64dd59d8a165a6dbcdb71ba90d761ae8ae0a11f4f647a48d00a077076481d5087813e078283fd3f31eed11069bd8cf508811b36366907f08b2423a366d0872146113484843af875e1b344e75285990e3f0426a8ebaa0e342046438f769e974a148434f47a10a321c7bd4e699cd23d2c7a34f739ee6321c838518da31a18c283fd08508a641fa80ec6ed0975295600983ec87170c941c5821293f727ec05780ad136927ee52a80ab13f5399e80e8e66a19b253486652bd9cbe0aea909c477018942260fc878f07291276287849c966b0e4c73984c8923f2cd45a8891f174d08ee11d82809de703449094ee99de63ba42719088862b346c18a50cd97260f9c99f86230629) (q (ReplayFast.packedGroup 6 0x4ff667593771bd528fe51f8d06a7d7119c94d53e1804a005411b88f0a7b7183c9e553d9a2220faa452c4eb11494f464cd8ceaa79f0b6c0974b2f965e25929e3c4dd031604a2096c2df02593166303803718b14f060bf941ea77b18349dc53b581120a528cfc95d08ee4cba3fac7f52375040e8cf812881f703ec08153af878617649fb8b612a31028e05189aca75b217c14a469f9bb61a7a905d20b0c0645228fec019002e007c69a8e0a95b72b6c69a82bc95b747f40d8442195aa2b0c4e1842115b529561de83bf0bb2295210fc21f05294e9eac48294a73f26740f0538f8c0e0b749f58212893b076424e538da7ee49ca7e9c22b202d3df67be871d0e323f4a9c2cfaf1e8d4e0e0f5904c91eb074c0b788f4a6ff0d8463f536583664e5c9b2536797460ef299ec787256b31ec3524807900e0e3a957c6fb0a7e1cd2935c72f0d4a1bdc37c825ca14f10c423d935107b20ed45f94e21a14e24da70ac2591eed384e70a8e21049a384a4bfd50912fd497e6f88954a48b43bc872845321d52e3e22c95ce8a3f1ed407844b1892a126c0ec9086883312c45c784190a3d1de61078bf5048a090c4a88778a45327dc0558a50921b527c3f448ab91562432169c2d3284937aea048deb04514476ace911c80bb01740744b7b83a6420a5aacb7b16a947860e8807a9baf375c832840320a9453e3ab9452a2633c7c8a582e71f6d4356935913a9af755cc9498d7aa1470fac29a83eea14355cc30685ed25261d0283ece0322960ff488d4f25a262453a639cc731e49415e2f491d6a04f3eec8a682591d313cb682b8bb499f3451474982591f692dee32f8b7a97ab0ff47434bc1a04e2f02562d573127926762818d3c8437186410d46bf8a16188c35f8708931b09647fc40b3a5aa2b12044c089016507de9ae822c816f17649ae40b3aa2202cc0fb80b68167022405949338b3624cc2d048f58e8a0a02059c0b302a9187e30f83ec8f9b42847c9471f8c0648a231bc2ab11e9159e05185671339167e1f483e700261c7a287c09113a1041633d810482a312fc17840b3811202ca082c1e72a3502ce0a8828d0166143c2a38545020a03e428d82851319143e31b810501324abc9ec894b0e7225ea059c1050c6e02cc28782eb05ea1af414293f10bb61b82287c0b3020a18dc0fb9235232203e414293f10f9a17a480040b3820a02cc2a1837301f20a142cf40b3820a18dc04c820f19f2012c05984170a91054609f92448167143c082863701324abc10780f903ee46440a780b321460542287c40b17a9054609f813b02724f6404c8ceb267e512c28781510812497c2f2921d24424e5c86a85a082a302649f8933d0bc605425eac1050c6e4f2c2ed828527e12c7e5b38b1f063a2faa58dcbaf16a60c7458d4637820a4784142907d0a8a150c29c810501f24dfc2cfd511016607dc0a7813b02724d9c9ed9191045a49cc79692b526ba531469e85d90bc62f5437082f1057e18dc2cf88a117314dfe83e85450a8614e408281f726ce464414683731e5a22dc73451a1a9160bd260acc1523414786148866d0bda02ca4c6c1f72322053c09f898ca0fb478483e81f72322428e1429302a0fb0414142907d045940368068f7b049a428a83ec20d009607dc9ae80b320f94dbe81b824d1f754d9e96693cb0bc202ca8f0c1f72322146c08280f9051a0a149b3853f23c2263614f80b3259a26347968c5aa3c34d9c29f81050a360d34142828d01f226360fb814f045a49cc106935d298a2f5405985e323c24b34422898ca6cf07dca91524b944e2b0c56e924b15ad041608292449af70a7c6bd5085a10a17bc77753619752543c5a94db984b636e29aec2150586464491a86c08acf159c223533b97264cac2a444458bd2111295ec2e90e81342e527950f14790cee0508e5f0676342a634c0a1067631a483d4af9959e48e457c50199cbe4af21b0c36120313cb61168ceb1b2d2c9e7968ae495730c6418f8b26930b261455c5321827e054a6dfcdbf1b953ca67948a52a57b4af4a5a82b6922324c448853119d7a0dca4c6cba92a1e2632986c2df19bd4c166758281202e5372976c7670eba3a7295ac5e5260949ce675822ca453482c7e885ff1fa5482e2fe85f90bee3f52796ca330b0a2bea403c62d100d38d612d8e349c9f54cc7968e4f2a65436e109952b24e542de7db9149049a40ca841c1d90236376a728c24d1ca1404e126901282b74d840ad504b818a068c4d25019a452406280fc3d714e9405655d92b515e923fe1b688fe9f1f38bc74c8d1385ce38724a1c8fd1a250ade15b89428887110c2b54f75a02a3e4a7a0c0ab14f5344e7598b7d1a263b0a382c7050ec53b6e26890829a1b34349764d699ad22f02288c51104513b1e08d81c702a5390630c8e338e3a4e7a314c75f0c5135a653d858517f934ce98482e315fd34365508eda8b032bec572858115e109ee13d8cba99ff22f4aeb4cf39a1a0bd24cbc281132e23c2678c10b09a22aba615c7ab1855338e115841c8ccf33c4333872b0e521e922bfcaf10afe2bea633c20f18cd0fee22983fa8883146c7634305a32a110215ac51b060900ae01582b494db12fc53647038d161c0a11dc0df047509fe325827e9997083c67f496980320a444b4415182a20faa640c37f19e521161f88c808f93078c3e446e399c61b8a0f8c1f11089) (ReplayFast.packedGroup 6 0x41a203cc1b301da2fdc03c4bd59b462f5474a4c1988ae44a2608d21917512f8e0e982d925fd2b8e44785fd0fb21e6c3188c930c323fb255dc1d3039606aa4cbd1ad15422e4a406c60b00da189c1f6850507d6502c106872b0f4a17cc35c86bd25ce1a3c4cd47738d76267238dcceb202e1c6c982473b8cca3c0412e4737880637e2342c7871d09173e1618215051510f620285d30b9e304221dc73b053a4d2a210cec5069e0d562c981b0868b2bfc55d831d15a10c162a5937284f307bc0a9815504f225b203fc1ef01120064659938700fe483a071c355262902ce0598ae2817702ec0aa808303de02ec0a993330e66485c0ec80e32b0e0c143c3808900322fd411e89a30d490c1605d8155010607bc05d815302aa4ccc399921703b2038c13c896d0ff2022419b829484f3022400c8047259e50b2071c16f10020d1205dc0e30a7e15142a3816f06fe07bc0448305017609e4210924f1baa165c1b28367034e1d1c5fb8c89087a20349bb80e70e721dcc2d589ad2bae04e460c442181120c14210937706a6038c2a2827903de0c1421085970112151c29f80bb08761cdc342885ba65608ac8c84737811200642ee86bd19191a161bf80e30a8a09e40f783050842165c3a393770112151c29f80bb17ee47b4400885b0876006480082bb0922005c39c84c9077e3234044861118920a52210c27901c615142cb83050a7e05bc0f7837f0a8e367c34585e519d64cac044854501c602ec3a38de10e7240041b382f484f302240f785470a8a14fc0718305017605bc1bf81ab26b606b48fe939706ca108413c8ceb1b3e4cac7d0427981120c440f791fd0a7e151c00c827923ae2b1c2f186492322125e9fe822c84f30c4497f84952b6a09e2210d3970842125c1dd8388892f5014a63876923ae1252210d39706fe00646758d9f0bb2178c2f291d724a2011c11640bb82de0dfc25f80bb23fa12f491087471d024a542f28d9f23d902ee25f837f213e165c2ac834b09320e246cf80bb0bc6527c97f4389892a09fc24b430581c614fc2a381ef01120c141c484bf02de06ac8fe8311097a0fa43a38e8123da4a521c4c3050712076429f84bf01c61514044816f06fe07bc84f834b103e489c138805c871314fc25f80e30a8a02242a3816f06fe07bc00c89ad14161d6c69e8ec51d0217942ee8caf069a0d948f683bd127a365c2b981a718e50c1607185450112151c0b7837f03de0e242d589ad123204e421081ad060a2fdc2cb442186fe05bc505836506ce10840d385970e8e2fdc8ca9029195e391a210c36706ca0d340b795ad272e365c5cc8f25246e2444210438981c602240b7837f03de076434281ab07122692342c68501c615140d3859717ee465439b8e468d0b0764071816f06fe07bc04481ad0352412c1c4c0471235038e0b78089003207bc07185ab259e4e0448c89970d0a09cc1c44685811200640f780e30b564b3c3fc816f06fe26b46599381132e1a1409c891917c61d7460cc22d04de40a48d28e4697c70dfc48c89ad17c64aec39c83391c8d2f8e3978c790dee40a4536c26f04591a163c3929d0d0a1f04935499782de022400c81ef01c616ac967938106fe26b40448353045a42ec9ae43898ed23ea41a2d2370695038e04480e301ce0d4c044838901c6039c1a24637a8b211f21c4c0e31236022400c87870d06039c0b7837f22fa49ac4d380830f82376c1b390dc81c705bc0f78637035602d407180891da9038e0f7816f0c6e06b41b2834d035602f429f85450a8e146c0448389132e05bc0f786370356151c9ed80e2932f3c9414a827114da25421c4cb9916ce543c5048be307122f1a071c5450a8e07bc0b78637035a0d941a6851b26c2151c04481ef02de18dc0d68365035602f40ec853f06fe05fc13c829501c609c44a883e9020e29b4a1094950c560cd439c94831142306447e8aae8c6f14fc2a3837f02fe02242c9863706ca069c8d48d891aa641bc13c829501c609d413883e9123652543158083290625444cb82db020e0cd44f3873911f941be2c98637034e0d946c48089003241bc3318665117a1e1c1b3837f0f821cba6c4c54701124f246c492558112391c13882949b131e1c94e8c61299e45ec30795d69aa756bc25d84bd14da17a42ee92551aa6362494951a98c6e0d941a691a8a0df1e1c9d0906ea35315142a3851b26c13f5e5be8ec32a1646a231bc54703de05bc0d4868708ee14fca1180e307d202f40ec89510c6e50947eb8ca504ae520aa12c5450a8e4c6c28d957b26c1508e0f7816f035202d4044805d1235495625d8a6d0bd2527a85dd26724a93b5648d828700b9312637b86f90ece0dfc29f85450a8e09742d08c490b2e07bc6cf90bb19ea14fc37c85450dee09742cb837f0ece16840f785471892367c85d8e81097e1e1c14993c90dfa51cc34985730a361c2c1a681a706ce400448d822b1daa2d9c91c8be69dab23f45be8db51bea3b0c75986190c5e00f445887e112ca26441258ed4a177191c8f6925921753d765518be717d2466c5074cd583a2075466a4cc9a0e6431438b90c8814b084466480a51eb921b6160886d05c508ee2f98a45047524ce49995790b412dbe3b48b6f242d505e2da8b9698fb1aac63e541388ee503e5ee8caf0c823444569c60b1de21ce2210c42115a5503649294271f850676188819d0189))) (q (ReplayFast.packedGroup 6 0x2ec3078361265614fc675822b0756492c3b485db21061bf413b936d028a0d841d587690112006491a8349299652b400a893309023092841d24f05664cac0448019210618847d486410c1617ca841c2a9249e0acc85c885b26364cac04490830be142e65128c78a1071e1c88f485ba10607e442d508385520db437e80bb02693f2605d836c855304f499582a903f2559a154d32b044a3f24927908326560bd43c3808900320aa436f8cb515421a9284fc1ef2acd42460e59566a1074cac837c089223d414e1ff958c9b0707340f786f31b053f2692782e91aef1bf499580892bae447a344c6891aed13c63b384f09f03546c316914e9efb02ac9ca4ad3839a339456995d69ea7073440f8f528ea707340f787529ef305540418f529cb744bc9e989109803005c1588c009c57497490a4e1989be13847914d8383de360a5c7d2bd06dd11365c7912b089a45121c4d3770ca20e22584c469161136be2728f22932f265ca044c25984a348604489ec984b386471582db1cb51d960e68dae8ccf01f40a745cf9f0210b21c1c4d718490dfe7be8fc91ef10df603e80831251076e33381cd83b607342e793c91a410b0e4b287dd114e0b6c38b84e90da9075638b8f22839b1d941c1837f0b9e076c1618215045a0f0c2ed82410092171c0e681d506fa06ac1b7926e8ecb076c2e782c3042a08b402485c701fe1d9264ec7dd114e31f2629c2e718553066046841a962b119460c423380fa020c01741db962a076c0e68383046634844868c53193934860448764991717ec9a44b159916195458a8232995702244df4b1581522c5464e4c8b846602a46458b151955322e12d825919152c5612a8b151a41412e30589a3196a1ce2814c281202e379a809c4ff191d30fe38b8c3e84a3094412b82491da5094675d82511d513d3e7a790b8a02310143d944478bd2111a5e5c4ff17953e0e2ac83ba8daf0ec4416879b1062229c36b85d324352f2e916802517953e062a584c09a7b100caa24c15821630524a0cd3d128213a42689152994334a4650844109ce4582632cc6509f2412a50bca0f137215f450b4f4f9e9e095c8094f4f9e9e09447c14f5b9f023ee26e5cf211eb63ac20efc1df1d6200d46e04db9a97a2cd2521cd991b72372a24ec6510ee2290ca5e849d09913fb630b83f90c653e869dc85d916c13e7e239943a983345c441b8015002e48ea471c05727390f563eb87dd0f2e229c1ea85d311c5022e60c9129089e022c8764f0185d23682045cf011f6e112c045913d0d0e45bc1f8840b1e3e37fc88b80571e87180c641909881173c049f6914b1f6e180c22592cd07e23c7c89884e3011637fc615c04112aa4f0c61587de81173c042258fb7259a022c12b943b21893c0689484532285056e0ad89349ddf068c4ce8c549dcf02240624ed5811250ea73bc2e70bfe1aac26b8f4310c2232436c4c1998323a5211dc027047533560e98cd48edb17eca76433f8eda0cfa732c139284112763b7849c84f7019413d4de18c8e49624b7c3a912dd0ebe2fb83ae997f32fc8484da59b4a0eea3cfc79f1cc5376e22e92c69bab11749604537853e14da59ac37d16690cfe362833e81df02a40774daf903e090a6a9c77b175d34667db8d191f45337e2678dae831b21ccaad4187831a3b9c73281871ddd243632393d725a11c968f293b48d1756848bd45e783de382a2bdc60d20a50f961a681b118790f668088e92872f4dbc8a641df806e01046d640dd81ba1df43bf8b4c81bb2e9c3c28b5081670f642ec83c30166178c2ec86690d1603743f480e1121a02cc1cb8499134e178c2ec85e719fe4da42f286e903be0ba447343e1aaca166a0efc68b092a0f840ef83d901ba1fa40e981cb01c202cc1cb85e70d460f949b4847b0e4a020c84143e5984202ca1cbc68b092a0f940598d5302fe243438587e901c2188c0ef84990c26179c2f285e30bb2120cab9869304be269c6568ef1089615ec023802f19fe041c51282c1072d32b66568fb70bf63e4a656c5fd0c1243b21cbc39713ce3c7c77e862f25ea091a1cbcfb71ea23eac1cb862e8af71a2c24a83e107ca1a8c1ec8d5303be178c2ec866f08f6164c05d92068167243434587e901c207640e5849507c20f9406e83d903be12640598153236a4ebc23c93690176164c1a9920681670f6466f868b092a24341ec80dd0bb212640ef86230fd2072c1e091d903a602cc0d5956523b22b3467c40b38bb24cf42b995650bce178c2ec857b0b420d349d69267195a44bc0594d9fa762576266fc5d9078611f2486c68b0fd2072c0ec81530d1612541ec83e1121a1522487c9c30156289a486c68b01ba12543f480e103be12644868cdf1baa188c2f185d9121e1e3495a4cdf8bb20f6434580dd092a0f0c66f87e901c237540e583e10c46077c2f1847d1aba11ec2ca86691fb21e34264817d05e20cd417a4cdf8d16037424a87e901c2375424c890d0c46077c2ec8d9f0f1a1a9463d86e5000a0a3c1b083732aba39dc83982e319bd37569b48047000a030a6cfc5e30bb21a2c24a86270fd207642f383150396074c1f0862301ba0f640ef849901060a548ff88c70f221c94264892f2105362662e84771fd1243634585e30ca224326a9c5d9280134f64a08f9e991b485cac38652961b011c07f8b0c99130bc40cc93e298e7152c4e84c49858a) (q (ReplayFast.packedGroup 6 0x150c2e4819d156a1ec40bf95410fee2e6442d8c65250a47743f380572231056600283cb0a8a14e42a185c9033a2ad430883bb0f6205fc3fb8159173233cc0d388a082b30564a4d8be322be177c88643bb800a22dc1dd8e46916f00141e585390a8617240ce8ab50f6247645bf8b811706128445b4ab58f620efc1dc929b002e12f445bc7f7226d1ec66cb867f1f4e0efa33fcd97077255620cec78d268a0f2c00281ef01121ec48be82870d4a22dc33f814b033a25be3b28e46916f07bc14387b1116d251e288822c916f1e34352868103ed1ec63d88005275207bc2e486a10962341c6108caf0796398c2a1929b050e0a3c45b822b26b922de2fa93a9079614e43c68daf268a15144a387090992481411685c90796150c2a2800503de02240a5807d1f820174041819d1b064e0419a88b720be52544358ab51c2e37d245bd49b116e42724a3d3450d2617241e58543000a05fc04482f7027a06744b747b1879614e43c68005184232bc2a281ef128e1c2409e87b103a62b8e7e091908f63001465783cb0a8a14e4610878d128e1c240f787b100be46423d8c005184232bc1e585450a721e3435089470e1204f40f7891921220bdc9d485c90962341c6d780891cc6150c94d869302fe0a1c3d888fd12df25bc7618b7d1b6a3acc30c91cd180a3c8c82f82db15c5301638b8c05132125be47e8b9920be5254a4191cd05ba084c3ef87dd0f8620cc407812906461c5c901896f1e092f8e7919159293517261e585390a8617245f181d9000a3be49134be38796150c29c8be319d626b41164be38796172429c85430b2207bc2de81d102de3654031814e8b930f2c2a18539000a07bc04485c90296018c9fb8cf70bc62f8c0d59003808e26927cdc089062117260f785c90eba0f2c2a18539000a053c48d92350276512c958933f0bc6179497f899d0ada475a659c8e11c4a36120b6c38f296e345203fccb302da01fa70bd179015a27321e5ce8303de0f2c9aa88fb02aa385c67b859103de1d6c7cd80050b9619b449290191731385e0aa80830b9607bc9aa900302a604e42c888fb011247d4a7792ff0ec2369470b849aa0331fdc7954efb9df60fe4782500381120064009801d13153f06044801901063e7603e87529f37055400293408e631bdc3984f8b808e0552626c13f236101d6626805700e911262248be108fd3cce13b829492833e6c4a0954d1e453aa6709825304b23aa275ac88f21b5387e7998e1f04b23ad26d8cdb105293dce00992fe9d93243c4e18ac315be4a0c56a4e178e360a52196c15f0659235e46b82e71d92092c70b4db18d1a3e2a66fd2091e46337c6d84cd984564a82577d469006e3362573c9c715de2b249418ae698bf32147b98c5f0e2e3ddc73a825906624b2c84d4c5fa04e3eec1258c5f206d3dce9478fb70496317c8194f4981664fdcada4ba5935a2e945eb4ef999ee4fdc2f180b30ac23bbe24789ac98cb3aec2ef8fc0839b07346324e9d839a412a24ec1cd09393a2e0e68eee9cd707347354773839a1dca051c1cd014506760e6819c903f073440f40fb839a03ea73cc1cd2825398e0e6940e9137073444d44b1839a12c230fc1cd0c3d0cee0e6833a98d307346344e5f839a40624cec1cd13392d7e0e68b5e9c6f07347b94e25839a421a249c1cd09251ee60e687b88f3f07343cf4daf839a40720bec1cd02f931560e68c54934b07344d2437b839a0dea6cac1cd240d362e0e68e369aef07347314cfd839a41ea63dc1cd2465319e0e68e5e984b07349244c0d839a3a2a5f0c1cd25d92e560e692248c9b07343264b5b839a3a72599c1cd20052a5e0e69074941707345054a35839a41e24f8c1cd1cf126b60e689ac935f07346ca4987839a2d6a034c1cd00d1251e0e68c7a89f3073427c47c1839a1f0212fc1cd04bd1ce60e687388f6307343d847a5839a1e923cec1cd0f391dc60e687708ed707343b5475b839a1d6a396c1cd0e591bce0e686f28ddb073437646eb839a1baa360c1cd0d811ffe0e687fe926707346c54915839a33f23bcc1cd22fd1d8e0e689468b5f07342d74577839a15da02fc1cd00bd192e0e68c0c8993073426441e1839a07820b0c161135d12162029448858f27c40558a48855307349cf4245839a08a436081011b39090e4c391e7090a2f82101c089013209149b489151266080c69f8a6d0485091648a8933040634fc6808099017a1de41b382ab05d5080e0e68099041e1b7c10181ef259e02ec633815323f60912101c2a9011202649b481550e561ca40e682030c963d22101c1cd0dbe1b7404c820f0486080c5228763058e254c1754933811202643728a351a02090c05d936914d9245604480c5122a1b9451a80bb1a01245604c8089018a030c0238155122a02ec39587290dbe319c8474915811202640618047018a07bc7ec8a6d03ed216e7838f9d274643e2240c4e71b5d0eae4dd80ab14410ace4f88b9516662e4440a8a96828b0acc92781450552368400b801f004a1af442d931b01c604f499580890032289451a824521221d4c86392d91c4905160a282b390b64c6c6bb4145a49e0acc15486e9028a08ac9954145828a183c84182a910b64c6c05d8361122a4cac92786fd0112447c3c38e3919ca17c48e1851b0a7e0cf42cd8ceb075639a49258faf1df1051642d931b2b0e151c48a851b0552) (ReplayFast.packedGroup 6 0x35ac9e4884087bf134430d8d5108ce12b21abc1131a56183c1ab803a87ab305c2028d70879f52c439c8d3a80eb1ce4688403b988a044c6958c71007601d46b58189079e3a246228d6b03120f3c08985a90b4a169c1ea83df14c6298429a85c487bf31146b58189022616942d383331ade295c5378d5108be17146bc8ecd12d6257a1eac1890226183c2d485a70b46296c532890914e2115422f8d511af21914879934e879f044c30785a90b4a169c2d183cf076e0f54532890914e629c421883df18850f566b581130c1e16a42d3854127ce358c2688a5f0666299a1e7c5a90b4a168c5238a4f1aba293203ac07508e2210203ac113109e14c402481548077044c638803b00ea213c29880170092359c5088d631dc2323a03ac1130c1e16a42d285a70b462c4c23285930b2a0edc4ca8bcf17da2d7434f84b7203d00ee03a82c102fe3114638803b022635ac0d882e906ce327c6768109079e0f5426d863f10a21f1409244dba55231121eac4ad0b4619b49a28bbe879f115422f8d510af635e203ac17f188a31c401d81130b52136c6b393bb182e14646b5855d1d9a35046b883cf107a01d444580ad07a9157622583d5110e462c31f884087ab044c2d285a30b1613441ea4519822614c458984650b26102c4cc85950b5216942d385a3179e14645f6453182264eec60b8c711d9a327c6b88d410bfa015c6418d0889b731c40898a1107a912b612c8d7887ab26646b143cf879a047c61141ff87fe17ec1d841bb909627ca08fc5a90b4e0f3a089cd7f0226047c2568d2a823f35fc4a48c4507aa044c0258473077e327c6b88c710b52138c6b3916f0816305c6a093fb1595044e0dd8d791afe044c6b185a509b6327a089c3d5129231142988d2b08e6012c2d485a50b4e168c58a8837077e17840898bc717be2f6c25a869e822714c469583d512923114239804b1ae20efc6bf85a90b4e044c5e18535023e2dcc6b34113a34e11cc02583bf0666111491085910aba044c0ff89328a630f546bf81bb1af217fc4a48c450b4a327c02285311ac616241d9882b231622dc6a8846d0ea116262988d630896113c6a88f83049a333a298c5a509b739dc63843d5837635e46b5897307aa34ac22c8589111620c450143d59ad625cc0dd8d791afe252462285a90b4e012c63886d1077e327c1738d7109b6359c8b7840b182e3504565805707a9136e26d85311a82103460b46d1889611a44eb8d508a631c542d385a3080a14c443e887b115a232c36849739afe13a46384949837621066bc8259193d1d462ac8bb28c3702442d485a508aa278450444db8b4e168c1fc871512920f321d2c751156906ee6bf81bb0c36136c6958c4507e218144c983a51aa1136e30d83f11afe136c208840b1ae2305c6a083cd10821f846388acb193d18fe22584670852354226dc61b07e206ec6bf85a70b4631146b3863f0896119c2388d511ad610a426d89e9109918fe6b3860d0c3635fc2bd8d5112e618fc38a8d708c7f0fc42d385a30a6221e48c5863f1866333a4b9c4e318e1186e30d8c7092bb0fd46b8461b92ba186c0dd89731afd28262d285a308aa278a500c83103122e824b9cc451aa234ac30284eb108d257630d81bb1afe31146a8895d279235aa4aec5a50b461154214884d111631c427489e28c3706ec6bf8c45074a4fac69543a59ae225746b5846b193e0e94256c4eb18e10e9601f83a51a8212b43ee861a895b169c2d1886710fa12b46b18bcb1ace1c541ff853092bb00fc4b988350fc2186c64f484788a210a442391208daf181436b445b988a35ac22d8d2a874b0fd41d28751a3720f320ddc1bb0ea235fc4ae8a010cda112c23b8ccf1ad63544272863f231620ac501c8f7193d280633684751a5525760dd93228eb30fd41e641bba47a327c6958d710ea2333c6bf80450376070c6a8863f10a21f8430dc9911a11070e1488c1f08de4ea406241bb9a561d4466782911afe168c0dd82491a3e25746b584e5141106ee0548287038606ec07987af23d234ac35186931a1201146bf8d710bf21d642d182dd0e2e301460486191a8232e430d806d1d0a2a9a3a8d375050e35fc32a80a9011228043a8809914b2191c695925908122c3460b8c7109d6327c6b882e711b11d463ac85a90376070c3a885a3140647445e94a01a6ea022405486550eb216a42d281bb03861d445bf866d08de12645aa8a0123a22f425bfc28726e92d56439874701124a1ca7f9212956b180460548b7889e27ca051c09f0145216e3b3833f06251f9e186822c8b2312ec91085911a2d09061208db90ee2178c2f4813d1e251ec68fb950f16a9177ea5d8afc8b5716ac67e45c985ea0d3a222ccdb0975022e04591488797151c39943bb98ba3f020cec16f06ca06b20accfc1246900162e483cb0a720014044819d07760f2c0ac8005029607bc044900307960564002916f0b92150c2a284450dca177c8bc905f1711177e0f78005079605640a5916f0bbe11140ce85c90a86151433686e5254e4554986862b2935177e8a88e25240511160ce800502b219b41e5814b1f823c3492a4159833a17241e58539000a02240ac83bb8b2205c49be9211118e1d74a7f856d013634d414a922126ee11120acc3cb0a7207bc0ce83bb02b2246c3ad43bb800a19b20acc00507760f2c2a281591a7e475c37282c10a72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20e60e38966906312fc5c981b2905f045c4d647e7a07e3a8c1258fce8fb707e499947d18bf2314a3ddc71500820b9c4aa92f70fba174c4538ca28f47133c9c5479d8ada499c5f947639dda3adc16f8fce8e7702f405a873a8a3f147ca4847598be2251a3a8c8810d763cc215ac2b517511cee600802e8e0b1df46cf46e99b4e366412b8d9a8dcf180c3ed89548da32e1c5de85230a5e2ee234fc4591f691a1601b952c8c7f07bca91461b88fe18063288e468bcf0bc41b3876a8b8b246c5eb456590c224ea212c4250ac9169e02085a68b534b4c2a445658f3e35dc3ce893d0a0215922d3c2e7196d169618584c88b470d849bd80e2889b11349224595861a07821eac04707a916460f5852f1de652422c5c09926d103ee07d822c8b131af417486e68ac32da4a6c8b6c84771c1411d455da26e3ee484d8f21279e43ba2a0c271047d14ce7e092268a63520c4f3862a8a331ed442145098522006465a44f584ca01bc52244db84e652f2261c10b0c390eee918922f077500ee01d92f8895f00ec8c744ad80761eea24fc03b0fa1117e01d88a288bb0124427415983de06ac95881d302b1116e09e875285a342947bd82d1208d11569338228888311046948ca109023cba214d46d06e50f36046857b0c8a30846578bdd082e1074116806d0d4610a41e6856108aa097c2af926d0b2d115611685051a1e1c2424787e703c230946274429850e1a121e6c29100321a842bd8417045a01b4351828f06f215ec322841d18422f742a3853d246a01342f3837306de25ec1788ebd066a32021bcc2910af6191420b822d0d4232bc14786a3083a2f740628c1f1a8a06840cd848f03c214248e1836d05e204f43dc4357a2ca4fda09bc03b026e0de444a889110e21e8c24f8266856b241c5a942279c4606fc6374163975247ac5cc41138226182c148801902c6339490b89a32b0e1bdc37c86fb0c8a198c0628d35044e130c1ab923d056a281465f91b508390ad6a5c940d17320ad462b435782c6339437d86f7052200644d186631a6a044c90b8645018a089c261958f1881089e0b88ab682c7044c30587870522006439487a50cde0d5c214822b02c6089c05a92dc844f058c089860b0f0e1ca43d2866f08de0d5c12e923d0522006421482271cf23a7414383cd0c4e08ac9818d970a7e4b646478f5708961ba416085451f5e26820b1c2910f0e044c30580191cf21ca43d2923d0cde11bc1ab825d1d3a0a1c1479375079a10a4313822b260656d46cb853f002e02f4a678c5b08aa116c9438163023e0bac374445b8a8a044c30587870e521e94337835704ba0a4400c8e9d1cf211bc143923d079a10a411593030c4e365c05e844b1f5e42e416089a088ab146c0e881c925ca1d8c2b58ba91f5e48e45a94429852200643c381130e521e9474e825d08de08b439d8b6f016614fc67b43cd84ba0a4400c8225172608b439d8b6f1e9233da1abc1130e52088e35c825e823f2e541b741138d42044c143878705223a149358310822731e412f86f70df20974399822d01d706ec8da403b823e35046b883570446359c2148d2b0806327c2fe8d090076044c1e68d6309fe404c25f8c71020e24445978c8713ce03ac225817f1a2d0f361e68c7088a30b6c08584d1278510a601d811300960e9620592de86af342460b82231ace35c41d2811f0226350464f840f18e225943eb886106ae358c5b084ff202633dc08b8eef01650e9608983a5182e4eec69543df880617ec16b84e7031613d21eac1bb01850f3626a89e511a50e966b382239ae231c411184e10086169c2d183ff1a9e07fa111cd2b18e200ec08985a70b464fb4307804b1ad613741e683f10a6621e441b923d22d6462c2258d7913e635420ddc095012e26b208fc1bb023e00ec0898d2b1ac60e942ed860b1af235c464f83f50eb220ec3cb884b105622dc1118d5108b2355c6b543a5837634ac4ae83a50f2e22a408f8d63037634ac6b8861724361c2c9f38112874b06ec1d28d2a837706ec1e6c1130c1e4f2c01d41bb8076012c089860f07e235c41e6923d109e45ac41d8d79089606ec6a8411f87be359c01d83d50096044c9dd92df0852305c1f888491072047a1eac3d51a550f7e1ef84cb18e10f7e1ea8d2b07be21944258429822600ec9f68d6b0c1e16a491e916b1af248346a843d587aa135463843d587aa0f7e2578c7087ab218c41c83a58eb235c21abc4d5095d00ee6388c45007600fc2d285a307aa35e422e83571ad6139c5008ab086af00ec1ea8d790c02044c1ab8d630d7631142d485a51ae20e946a083df1ace13841ff88471aa24e6c6738559178a0f5c5c843df87aa35e46b883a51a82044c1ab8d63188a00ec22e86010d760ea42d385a3202613fc08b8ce712ee354423e8993176e0fc42de85bf152d0e96622803b007e0fd41d243d59ae20d5c6b1803b075231142d285a30bf60f5422d8d6b09ce06244178d8e87ab00ec2fd81130c1631149f383d51aa2264c1f883ff07ea100c6b38d41182e1cac03184ff12ee187a1eac46b0c8a4ffc012939a86af311401d811309aa12bc43288671096222441888d51af20d5c1ea84511aa219145ee43d5839e35c21abc5a50b46112c2148d5108d6278c6b5403b988a044c01d83f11a56183c1ab8c711ae24f148bd8c1707aa327c00b83fd1ace35048098d6307be) (ReplayFast.packedGroup 6 0x489c0ac935d238204e42cb85d90bc6179441b8f272939101e521840723da28d4723440794aa14f405b8a35088a101c2cc81dd19f111166f192b7088929565218c19149b4d040aa40b7850e172c8b7822d267207ec05b83bc948b07e4a914a43948608ac1dc8154948708b40248b1687970f2c2a38a4287970f2c3078a4302aa10345d143cb8796290e521916f14860ee41de83bf0bba005c5c488670cfd290e74487328c4b1834778825f0d461a841478287045618943068ef1186620dc00982290eb20c2c5af82f1280928d633686a30d4218341478287106e4f7c0098015009249fc116866f195e30843218229154217c437082f1280a239a469c8d31e1525de0d8897694230264a6846e98dd2290c12c82551bc9252e8d5894a91e3009404c88f094133d6c8c98257264d280e84a84e11dd5280616f82dd1d7527ce05a898a83ff17ec0ff494f9ae6253a4c2c98513e527065008a7d13822bfa500ca8514fe0c6c54849f396222b3c18d8b78930b2ae44c249e99a5a29da4f2cea1049640f2402c7891009278e774909493af47344eb49e18df234da4ebd0071f2500fe01f8a871b7600cc716499f933e39fc01e8f98933f01144cf49a581ca123c05983ec93331e1c9354995a9d60104718494986c20dcc499488b8c1e1af4284486f8c2e322a3cfd1e910260caa168c88b05a10de600c894926d1070e586919f08de301c437932306f226540e184411731070e237932318420a440628b0d06f2070c596944b1729070e2379323052203143518d3503862c341bc86a10226307c8cf879f04be158c987479f8ece1e7c9c4499588de2afc2ec83f11f86365c596944b172a4cbc06249938e521cac60649778846297229dc3eb0a760fba4b9c6fd1631017e00e801301fa03fca22805e92db02f40264933811a24ca219c43314e924ce49986870092171c73749339dea4f1417182f52192259c86b907712663e224b3c4e915e124ce77a8041278a01248bd85f512661c2c86482f505c6223c16186290fae432c1158fe310620a7c8284933a78a0bd4171890b99922bfa314cc9d12a90a7e3fe917705f2329c004821a84f33e3413c8ea51fa109e612b8e34847b259c314908903f20a7c11e815304f24b3c3368f54847b07e414f823d002a3de211ed08912e608f40fc829f1266242a11ec96d047925ce3368e6e9267007403e81569217242c7e29089272639ba485c1f9053e239c492890b24b20a0c7a98651027e4bfc99f4629847a07e41ca876121120a7c3148283010601f44998e21126e30e4012866d252655cc72c860d281924ce044919921823ecc124902e8c5308f48f292731bf508f60aa897312ce425431481f9072a1d743af9089070a0224115807d1f0e24cc8688fe11072054c77a813905b6259428987dd18fe203c19082f9209e1af415f823d06920fb42c59573126d25ce0fc932092cf07e499091ff26361062314c1f9072a1d7484491ff01120a7c1418f2902aa01c41be9325153e2eb44fc8ba904d707ac33d80d1209a4b0c135423d811207e41ca875d03a20d2414f80830456162c5fa93090c5208f42f9860b1cdd25760aa829f12da2526023898a928f0ba46be493d85ba1c5ca384053a16213fca048ce7093101460288053095907fe1ff9499268e07fa499ccd92391242609e942a86831e9492c881f259609cc1a081e0920f0c2c28848d59cba2972127c089049d22deaa990949117222cae5484f90d60bc457f472d81121d022f7d0850bde3b6a361d46320e117860228da88bbf010c020943e869f0d3408a817305d60d3a2c0d2b1244d110e7548e131d76092c7694311a8222552154c4e324ae4f1a060c569271203020f8cdfd2602450a08bc117294502c602581f122de213c17a80b083e33b9c02581a1116e07649ef916f109e1774058836705e2319c15f82f1061208b20e6cf1d212e44cc6fe91430306451a080c4c9066a1cb2058cee701624f7c2ee80f9009604040e684c1004a007c0f880c2839b03e408082e303373c9457841019dce4f7c2ee80f90096066c0d088b703b20aa4792912f15e103e696680b10a86165a063c2e31e463ac465b8f1881630224058804b018e07640e640c78e8202c477381a70096213c8d3942d05ea3a2c9a18c3b05c6378c2ef8f5a81634b34063817100960ee49ef884f0bba1784058874101860c4469a92871eae025491082a90a6a06840f982e305ea038c2c090c2816305c407c810101620aa49c491810885031e025951d018a031ca5f927501f2040404b856f1eae1b0c15448d387fa3c7a45bca35034226921dcc40b2536234c45b913708160ee2469c40b09fe295245bc40b259a0ee41de85d9077e004c1f684ff1d1e09647d848a3878217649fb41879c0e36cc2d38e10805300a40c3488b85ba3122443c2e305ea4dfc57f48818cda55cc8d2918890fb023420e85cb0cda11c44c145ff8c0e17fc7e6474180962c2208fc741023d21ee96c919911e121e61b8944d0e8e4d5c95548678a7e4882431cb9b1355212620581548a830b043e044f99a760af635086a316bd06760f9819c82830cc468080991d9617a42a082bd036a33f400b814109f20712423cfc906e500fe01f8039008a36620c3c18714b90cae0af82310655127e99b849e90830234145920f242e26ba41ec619180920ee046853d02a9)) (q (ReplayFast.packedGroup 6 0x18ae84d8f7722da096404c8e608187012c061425184a23bd22f7c5ef1dd5177e2ef8eac8a4742048458f77236e3f7a135d5650a4602ec59c8283154608c45518be9141e2f9c7ae862b04d5148e43c81f90f160a0c4da8a6917d20514551919b0a36210452485232b4e299a43ccbe92aca0a0c551814502fe4c6c1a68be7141e49f48cb857321a6090c59c8b1d10f128be119814e8e971d2c3aa869c945b11bc0624a2b9f6e452c89a85a7228515d65178a2b0aea28b21f3c4ff07cd082e102820b1ecd2c4e70c959c956b43b47f28c351bd12a264948348924f186464548ab8a8621f23b2c6470ec91e5e031861e868733d449383428ab715ac121411b8272046a227c71d17f10fd69fb952e87a71e2c55a4211909627420edc7c502521f8416581db09d63eea0edc7e10596076c3e2812909aa3ec20edcb2f0fc20b2c02187c5024a041c0048b13198a323c80984ef04223db47b58f630bf64e6c1fa861707a63d943cb882b1152558c3b6844b089e1a4c0ed8f6e84232cbc3e28043024a041c35d855b151208445ae82e904562d544554b5d845620c25aac14d103e08ca597c7c5025213843f082cb1f652cb607f858a95131f8416580430f8a0494004812909c21eb45448b2d00ee3712596c3a9289d2a263f082cb00861f140928107001204a426a8b13198a1eb41d48a89165a51048098dc308063efa596c04300ee37246e38dc30bf64e6c647901309de36f430b83d30f2e20ac45495630c62112c6df869303b52a2626a84eb008641a45448f3f19523822544c043075212fc27f8a8900ee380a589c4e702512c2600280c494eb041c4f345a997264a843af86fd0b5103be2b980ee927f1e0c1af92992a1e18ae038851b02a90f269ca83c90ce21c7444b88428b9314ac5cc459996a60a0c8cd8a9e896f14e4a21875f1ab112d62ed85e90c8a29d2258c0891b2e24fc9bb8b130d06126c0e595b5071225bc00c8083234608ac59784b513aa001432284b117ba10a46528cf50b9112d65aa893f26ee2c4c4928d9704562cb41f883890a621524723893f0d06022400c8d970106468c25b8703165e5254a418b0907e2126c29889d7020e18ac0e595b50caa2dc4258905f11fa152c25a859909d613a44f38cfb22ad2d5649f9377162624946cb86830112006404191a304562cb4597949529062c24083862b2b6a25bc29887870a8a27845ab89c520be23f427589e702fe16842148e1b19492cbea4a9483161224fc34195b5011200645aa8b2f0f0e27844cc89c516ad2d564ea846b12d52cbe49f9483020e24941f8862b0a62152438184b704ba5504900817f13cd2cb66cb949529062c2449f937716261a0c04480190106468c3158cad179124fe58b8287011224946cb893f165300640a5814d010601f43b88929197626b258cc44b21ed2c5e19d8b1392de4ed219dcd970456520c49f82650a6224946cb8271292a2c2465689d704261f5c8bb8b13222e3faca0c821705ee0be479c833b13592c4e63a8ff707ea3f92588c5311a0524fea418531127d122633c8781091125bea4a83850a6225bc385862b290632b44eb82db071525be3158283051e525465683850a62275c5899483071625bc82f8e0509d61c5c588496f8a62365c492814d029634fc69d896e9627525416d9482962343b40eb844b0cda4542584c2db0c5514c6a4a8d97124a02240dd8047017e05fc00c807d005e041ca418cad0c560b6c298498f92f60bd249fcc951eea092c4c7464f8c9e24fa0a8cc8f02a118d68a6863504b239424bcc78b12f12b3e11f8d8d2811285613b9408936f28ec7258360805306c401443e787ce0fa42f28a1491ab38ac8c340af91aa02bc4db4acd87220a52565c44b018a361255cd3e50c1a257ca58849493d3434c4f48acc956f1c246064ab5917a1cd2496c92d0886139c7224875a3220a1c98144fba1ea3fa429941b790ea1edc27d81c1036e03ca077c0cb01de3fa2558c5e3201126667d489988537462c22989d082670a6c09993b693cb1af4735492d925a279412682591c992a9e349918c868b02ec0714319868a2d9418c831f16512a468558d5521292a1e3c28b7682cb0eb42ea816485931c5c7dd429f85920a7a07cc47301f1169e26785a689e31d742784a8583b24242333c13b0ccd29fe01c8d3c913717e461f46f98df21cd2326c26f1135159e326856691e3005447848a3881a228a342c0450d0929f60128c0094e7071c66a433b83a60cea4cec1d31339156e0ec855a91ff0b0447f4421869a1082538c40f27b129be3998d3294cb0fc4a06477383b21dca19dc1c7067526760e38c688ab707244ce430f854a0c3a15bc373056e0dba260c6a30d421bb4260855b1aed0ade19a82f082030adc18581008f6b52443da938294c73b5c4d642238d6e088a530c5eb0a7e0fa252dcc0312c9295e8d28be100e929568758fb5226604bc78e455b8ab6140412f4a438522006439c8cfe938b1bac5b849b781562712057c0af11a91b4605680af136d166626b8c14888b02ac93c8407a4ca4e521e5c4e9099e063c0de84fa816f0a4420380c50d2602c462680b714860f2c60c919d274a1b442fa8fb3227a444c8a08f1b212a010430b8c04880f101c51a83bf077a00542ed95b11c8d101e52a8411246a28d452a8de3016e0a1c521840703de1044116853d1236) (q (ReplayFast.packedGroup 6 0x2f523a2c04b17d24b349e592df08d217747928c791b211c4e4ac8db48e1f135c3e846b99d663bb46da464f8a0235da323cb93097e4d8c91045e98902035a2a0cfdb1f65140e74b83a923aa4764470844b0086550c1f883b1280637547488bcb082d13c601c83b0822f140c0f081170bd223d225ccc7d10d212ca24fc9ab10c62daa21ec9511a920782204c4111bbe48f4736803320e6102c85e90c507e23e1449e90c90447183437082231a750a36146826a86db1c2c35386e086a708ac7b0433d941250b473743279bfe1c5c6ec42fba51e185c78491188543239472342899c06446c7dd83fd22950186030806d083509560449198841f02247cf420d8bee3ee207dc60f128d035e03a90ef1f2603ec06b90211f260834160820f215e050482a82c52101083e7c982d52101083606b90210406083c1068255034e3e4c6f48037195a035c81090811c0a25ec1c2838a84ab3e4c87690eb1dfa095487882c32101095606b82032041083e10680d7204203fc77e858b02fe0264a14804700ea32b41078f9300be03f4698802f21d611e40838651155e09c4268857721cd083603a8f9321de095c857418da5724fc45ab8d3e81f7096473d4075a1da420407d871d21d238140c680d72042191ca0e86a10d461bac03a40fb9f2603ec857820d04aa39ea106c20d01ae40846f08089041e02649ba8a6d008e2bcc2c540fba1023e4c65684b901ae4084106833120aa03ec840828915fe0d8c8768cad0fae1f643cd82fb0d260a84309862e85f7420406b9021011243b4635829521e209bc14f8fe48513035c8108f9305aa0b14857833120a908368768f932102035c8108de10c8e21cc971921d09b64b2c46689d7050e1fa47f2820d05ba31ac878420d803a542c1f884b12ae60faa0c6c0fb2102035c8108f93041a43c470282dd15fe0b4c43980fb21da3e4c840820d1c0a035c81090f105ba2bfc16992e3050632b414485dd0bb2191c4eb888f0fb21e6c150866d0e9206342c98a3906de42ba169c33d06720bb2150c6470d2656c414385cd003a269c1f883eb09610a2614489d72ad6083c3498287180a4b8c30984f08513193c323809910e6254cad88d7a841b1da43ae8b5f01f743b47c980d7204232b4385820d01f631e45f086b90c161a4c0898ccb13ae184c31788b10fc21504109420d8d423ea430594b081f743b47c9908101ae40846f086470112083c07d835326ea49fc32884c913ae00743f488bd2aea182c86f84b1127a43c207dc0d72042083c07d90f10c161ce452440fb81ae408413782652102378432390ed1f261b2439980fb10e61d144eb89910fae45dc4d68ab481f71b2439990811f260b7487680d7204209bc7f2861904ca1c2c65693e101f643ac10689d71322542c60287d70fba12c43499177114e55cc55a87a316c2439a106d0811f260b7406b902104de3f94132870b21da378408995730cda11bc204820d1322542c3eb83f1096245dca138ab4841b035c810826f1fca099465690ed1f2600dc3f18de907e20436a1384b081f73e4c07d80411df903ee8408f9305ba43b406b902104de3f9430c82651bc232b44c8950b180a1f5c1f884b10d2645dcab9866d156a11ac204942681af42047c990ed01f61c2c06b90f105ba3bf44b287dd101e0834086908121da3e4c77e89650fba229c3eb87fd01f61c2c65680d721e20b7431490e716de42bc0d99055053e0b4c9d98fe5064e13a41b8836d21d607cc6ee819f05061b02106c2f70645043606b82f121023e4c07d870b195a43c416e8efd0c52439c08c87330d8e219a06bc71321de2dbc857860b01ae251c82a40d7a10243b47c98efd12ca1f7440782db01f61c2c1918efd02120a5c38990ef210243b47c989650fb21e6c3ef87ab0fae462c3f582db00822dbc30580fb0e1632b41028d2705f20bec7f2810d283a2f84a58866d0c72191439c844b0e1e43948748265073a024ca0a93f5181e08d412580d702d20e2c4f384dd03ca127a086c20d0d261a8435185cd0c5e1bac1f884b10c262dc44a6849927a103ee38990ef21023e4c5b790af01f6182c2c49055058a43b465693e721ce1acc0868efd12ca1f5c3ef87fd0f560a841518327274605fc1b78d3b05121c3a07dd0811f2632b48788e0505ba2bfc21e822d01f622c43f084b999323bf207dd0ed1fca43c438990ef210222e425880631c0a32b47c986190c5e1a4c1f8889b21ce0b745b790af045e4694ab993f707d612e45c99017101606e458980fb0529226e8408f9305ba32b43148efc9017415414f82f910151b4e141836e887b42048788e05045637a48768f9305ba51a43ec879b1136437c3ee88a7006e32b49c786d30ba610f4873863321d20fc44014b6f84923e4a389c24d1f251c3e17b82f91fca502411590df118237a2257c70f0e261c5c2574b6d8112484a190c2f706412da60dd93688aa315441b746db8db61c7413c4b65a2d245ea1e7cbe10c160f3a0d7c1af1efd2d7616d82c51dc92ce64a6822c965f102c1f344278a96109a577ca2b1e3d0ff61fe8aee96270bd4178836327c524fe0448ba714a227dc5a8893f1755299e399930910d62bfa524c64713464a4a43cc08906a52106288802f009208b235bd59d162643c42718efc8a2b42b4800411f834e0baa04bd3e70dc21adc28a4027804e026404b8095023d) (ReplayFast.packedGroup 6 0x21f41c38291003213642ed860b13461434220c5a108820a3c61e450d80c20a44062887d098731fc6b485a10985136621080610892228c3518c2105220314350887d07e20e1c3498c330cde19145588bd703a6072c0ec822b0a6e0e5451d91652a0e55bc0ee8cb31fc6267c85a954521ad130e26c89fb1ce110861c3829100321a843518449092a130c33189a30841131617a8a6e89871124610938c892b17649c64449870e0a448b184490cca182c24a828f09f6221a24acc4d0189112635086a3070e458c210cb3319e629ba20dccf704590e1e1c3808d070e08ac1c3953f084231343518387092a10842248b9322c6416c1478291018a0dcc1608b5f0b96168426289fb08351256210844905220064332866316e910863518387051e018c30f8cf727ee485c7a485d90bca3084586846b02b21b8415b4387850e12541168ceb08420e1a24ac41d045a018431244498a16097c35184490d020a3c6728c4d16be0ada244c8b727091126285850d045a416c351828f04be1bb43d2825d17ba42b47e082b68843142c1478c4d026a0a1ca04441b963e22dc71444098bfa40d21dbcd1105d9018603082870d461a84331866505220064046822d082e4c0c3138d0c80c30a4400c86630cca018445e8e38844704dc473826f20910186111841126720182111c6630522006443e89a3011a018611184710af64a1c030828f076e0dbc51d84088447088c1dbc47508e20562111c24304461a8c350806108e2073429e8dae80c315ec1db86650522006423a866300c208b21dfc6270d421a8c143899680c31a8c35080610836189c14385f3045216bc8d6900f1a350a264cd925283a3383c4e5417988223a0a09bc1d102f20bc409b8291146a11c423a899915fe273464280ab02b228ca0e8c66d08ea11c40ac866d0c1a05e417884752526239cab985ed06e2428401581c703a251545174179822a05e49a68d3a84d73d147fb941925ed05e608a81790a8e088a0bcc1790112006433189a3044505e614386a30d4204543069367106e10340098c21044608b41148ef10be104560bc86a10d462d7cab2821102f21a84351811516be4f249dd92df0dd608b4406857b069a4f7414780170a364d840f8923510ce05642ad421182f21a8c35086eb0522006474486631346344208ac17905d61a84351811482f318341e18be1296234ec39c815482eb2b148f0947a826f21ac16092bb05821a84351886b022b1bac51240c1a4e2125424c899a80634d3408a924f0422570c04480c10026005400b8031009601240aa891b029e48d428d853f256205d40bc8c7905e221ac939849b04d62b5c4e18ad915be2b745598ad5144e3c940f1947901a612243ad841f026d09ae14482110e1607c468c8d1d0c0e084c3ee88a70f46556443386a7271d05e69278155123648d40ba853f191e05e4939849a82f3055439c8e890c1e48d41088089003211243ce856b05d6257c4a58e4682eb14fc10880890ede1d843b48fa90c3e183c7448c8f0ada05d49218c0d08fd05d63b4876100324ddc42040c1822a084438580c125be425c8a38fb520c63c743568041271d030608a82112b8645ec1df92df0bb217747d4873318f214fc0bc80c102ea49c421884bb1cca090a0bac139003e00948bd85dd25be0efc08a82112b8602244358ce10afe2454a3d817501d211a414181ab129103060bc851b22f6177496f83bf0422570c044886710d63c942bf826b17ce2b2406084212a1d05e696f82f0822b130c33f853f097e0844ae1870b0d8a45bc63c8745022a15b412187ea822b0844ae1808900321c2c08a87eb048605e411947458cfe1b149dc85dd098614fc25f80bb0e8a074c0a28e6a8e8b31e410893890a8e14fc28d95c301121c2c4d681ab019602a479287eb0e8a2f9c6b68f031b3d1b1633f85470422022400c814f246a1b140d592cf2b591b1648d9191042219fc29f84bf246a1b143f184c30e161fae89787d08fc70844ae182428d8b15b49cb86c51cd51f4678e91471f6a44cc314c6070c51130e33f853f097e151c10895c325be183c35e93db2776251c0a79191002e4ac448482bf05824e5c1218f1d22863ed48998423098519fe399815500924d3496f4211a69a0844399860f07860552108c53f042219fc48d87d10fd6126c23283b88fa33ea474492df08ca3dca33fd3bb1f521f8a108d3c90d0e4a3c34393c9220e14fc2cf870b0cfe3ee47d18e2f0bee23a41088dc08cff17f429f859f0d0e1c2c883867f1cc2422c10888e91bb119fe34391070bfa14fc2cf870b0fa2387474382db11d251c46d193bb0cfd1f4634391070bfa14fc2cf93c90e16084412c87d084234eec10847d1a23223a4700467f8a7e3ea43e883f10fc61fac2328b15077219fa3f5c91b0fd11f8e8b793b908ca55b23e8c3f1279214fc343870b0b3e44bc88387d122de4ee423285f50422387474a8e971c5e3a1c74c8e8d12aa43f430b8205073618ec3eb8e8f0faa12fc3568e5484234ee42ee85f522de119422586872792441c897853f0b3e1c2c3f18fb71d623ee47d18fbb1f56185c87e839b012218ec7d884bf0976082c7a6854b0422227a3f1d3b90bba17d48b784650d0e4f24883912f18f214fc38582591e42426c8a690fd071644dc1c284bf09760bc4a4989488fa314fc1f8859f27921a1c68c946704b2)))) (q (q (ReplayFast.packedGroup 6 0x119c23783150962035c4eb852301da0a3c1608061160e1f044cc405d807e038c051805c81c71a0c14884c30459028e01483f1253612c202ed107007e00a4ada8683147e126c0e581d30d26028c02e870b020618343059309059a44bc14786a302262aec0d4937d0ab20f344a180e326762c7a089c29113da02bc1e682f4820700a401f8291003212d433740a3807e00a4ada8683052200643498a350d46035c07682c1225e27144f089f080bb441c01f80292b6a1a0c51f849b0396074c1488019096a1a4c02e8559014615ec5ee82cd225e1b444a181a9079a2e5a051c03f00521a0c24d80e12b6a4fe451f85590522006425a84831346290c39c8a350bea44bc06b8fd707624fcc135882b07a23e8a02ed107007e00a4ada8683147e126c0e581d30522006425a896b035601742b180a313461ce416688e7079a27b2051c2911ad21b44749405d807e00a44b595b50d0628fc24d81d3052200642b687670e7e34dc5b88ad31ad21faa01fc0290522006402e80a30c16059c4d186631746059c089805d05220064051860b149200a4081870b1346198c322803f0782275c06b8ce50dee1a4c15a8fb71f46401458742b581ae406c2e688b10fc2091c1608a2482cf0af4051c05d0e664c2408180290146104c5d740a380ba1ccc9848103146a01845d7405d807e4ef405189d700ba035c081802905221a4c35186a1051e08ac15a912f01da112c0b382cd015e27ec17a894308521302166ce611d0e3a54717893d1d31059e01f805d0d461a8411582b5225e0a3c14380a30ae6146c0818291011a052c27d800526763f041a681671e750ad60148e630dd634443948d808147017401f829108ee0f5202ec03f0522028c02e83d502b2028a02ec03f050e05641488019008e02d402e814b1f39028e01f829116d2028a111c1bb017d028e01f93bd13ae035c081802905221a4c14782230c160ad40768b1901462b2a15ac2c106e60b8a111c03f051e1a8c11193bd0a36040c55f8d85056a2972076cc8701da3eda15ac08d25a62d0c5c2835f2a1d088e01f93bd0206198c030847b01461a8cad883d925a6058a081c03f0052040c0f8d3bd0961040e01489250c1a0fc41e1803f820600fa08acded29aa100cadb410387e200a46cb93c9005209746fd83f11b2e4f745ea8d1d03e2045483e82b50206346208ac223022909762428df307f237fa111c6a30d4216bc9ee8a350446097215ac8d31b59040e16d818909d2040c4aa42238c1a00a45af89470e72088c4f0403f807e0b34030847108ea1a8c14781550a3605649698c5b1a16058c15a42cd946a00fe06b80290d2600fc225825f05821f04897425f990e37047db803901d900fe0148417052200fc08980c503bb001431f403f8052105c14380d7045a0a44349803f02e627b40f791910cce306a0b9ce871b463a543fa876c81db321c5878fa281c7035c6da907e8053038c03081dd00523084207840b045a01b4a6440e3805225341168029284e077431185e51bce0a4486680e30d460a3c143825f01da0bd487d82b7135a059ea4785e681db00a4a1381dd129a379c0318a611fb1038e0ee80ed0c1a102c9dc80e281db1f0401481dd052203b41168063081e1a84351828f050e0fac1f490cd026a1b8c2f28c2109de141c27f844b0a7201c428d814d02e621ac57f8167137e27043da898882e70aeca47833e81db00a40ee894d0a7a494a071cb390053038c11581dd01c60a44031840f0d06006435181350c8600a424a83ed1e92269433785e50146498c76c823302e626b2014c02901c60a4400c82cd01da2f5a166c1dd01c600a41488019014608ca076c0e1046500a60ee80e30e062e4c27f86830d4604d43b3828f0522103c00c8693002e041c29c853f16be171c47e8029174a123c5bd85af04ba0f542d08597188e275c0bf80ed11fe0b3458f8b7d1d663b0c4f38619180a3c8a166c713061500a60ee80e3081e005c34186a30522171c29f8b5f004a1c0c5c984ff051e018c00c88a1163e00a44d687ff069e3f74839402983ba1a0c07181350c860a4400c81d3091e2dec2b585af19a6097419a83d5005104d620784c90a0a1e5a071c22d03ba038c67585050d060a1c351828f077e097c4d394090cca182c569813522ea0ada09acceb0a0a189ca25868305220bd41718aff150a2f5c42d856703de03144db80af1351038e351822d051e01841488287134e5024166876701c6031499c813513d21684661430ba1c22ed2071c0e317ae076491340e38d06018416687671de2182c569822d050e50241e6830b05c6190c3b3828f15fe332407191c323ae13ea185c2ed0612489a166c22d050e502434189a7051e0184657932909921d6418583870c1610841e68343076e0b34071890a88432f5c0e9834b05e2501417180e3280a242a1c3c22d050e5024030866f0c8a2f5c0e5919083bb07741c38421052201843508441089201fc261ca0528511126210844103ba1124030838705223a7c20e866f0af62ac45eb8a591fd1110621080611842112422041dd889210840308c2103ba110692983ef00c608b20eec42100c23084350887d070e1a8c2208e9f083a0a3c6198ef10af62f5c0e98537256e28ec2ce81dd21851106210806105220314224887d070e228c26c92171de2182c22084c289b3108403084491146) (ReplayFast.packedGroup 6 0x3ec07980f481f738bc70e82cf05c2395407d8e6c81eb044c74b8e7b1c3a46bc0398e91111e03d43eb87df099613748c587ab278a4b7c7448e8f1d26368c00b844b08ca10143d9958b1d1a001c63941139c3a01cc7488e7b2792398474982db09ba03cc07a40f19c5e3a542fe8e7b0c1e38748d780731d220fc40788029026e0224730871d05b60e2c97b851301e60e143098e3d01ea132c88f89471a863a3a078c3f101e103ee07d8e7a81e33a5c7178e951cde17f473d860f1c3a46bc0398e91128e395408482cf01ea223c26584dd0fae1f6474787fd0f364f9c38586330b9a39842e9869507160a8ca9289e680e739ec70e811327763a546d18e2f0bfa01cc7438bd500ae320c73040739cc238740898e7b074a005c8098e8f02160ee4225840b02923a5c74a8e2f0bfa4eec6d191af05b62594228940700e61f5c3ef8e93000e01548c587ab01e238f4746894d0c76565a0a4ce1d02263a5471785fd1cf64eec6d1860f026e39844a382db01e60ff44f38e870846102c9e441139c5e3e3c74a8e990292044c70e41499c3a255473d91af0fbe1f0c17383831d1e059c0d484ff17aa05249de8e96835312fc64b8e548293059c70e89550fae39ec8d787df0f860b9c3ee88a707063a3c7438bd50736185c8b7844b04ae39b40a48e8d08ca3a4c18886d50baa18b43734149a2de112c8c58607040a18ec3ea86ad1caa4dcc2a593f5029239220b3c3f11c3a25543eb8e7b235e1f7c3e182e70c0e0e0c747820509d23a4c58a93c91d1a3a5c1ce863b02ce240c27f8e3d097e18649798e5482cf0fc470e8e7b09d23a4c9e48e9712aa1f5c8d787df0f860b9c30383831d1e2c54746863b04ae39b41ce82051d0e2f5430b87d50d5a391c72a814986620d4a089ce991cf61eec748814909ae13a47478e9302263a5c0aec471146905268d782cd1d321eec7488e7b235e223c3ef87c30bfa0e0c7478fa11856368a089ce7b235e223c3eb85fd040a13a47498b151d1a0e7431d81491d0e240c71e86190226144a0a4c88f0fae17f4102861728e2044e36587d480e7398473d80f50c1e46bc44787d70bfa01c41028c830c3a01cc1f88bd525be0ef400b90131d1e0e7c26887951d2603340ae84711d2e095c3e440f3a35e002408580f31d1e044c6d181491d2213fc74a8bd52a5239820a4cda31d2a223c8de9010822739ec9dd80f7278a3a4474383f11d2a51c4081c71d1cc103d69e185fd1d2903ce083810b191e3a3a078cb1508ca3a3c744845d09960fc46d18e9123760ee474340ef805219b2071c8d91d290376037803f276901be58d821d045a099403780e3163601bc0518061043a258c09e943503f61dbc06e8015103e0d6a06ec21d12c608cc1164061a5de00141ae8b1b263e07ec002866700c2087491f8089007e03740778b53063e2e2c18f89f7175648a494140ef81ce405c4ce891881bb0014044803f26ee3b22051c06f007e2c6c2d980dd0146087498f80f1011248fc14b80ef06ba24fc0799017045e03d4a87831f0d3503d64ef94d9169e28f45dd927d11de2c142b9858516562d2c9448b4281e73b2418f89df169e2eec1e48b4481df03c458d85b3286a1c0410e923f027a4c7c0f780ef02a616ac158851b0196247c079950f06a20c7c55e40f3811203cc4ef40f196360874a1a876f0b66038c53692da81c72c6c10e813d061e258c0778a37007e24fca1a876f247e0a14041835b10f62d5498480e305d246fc68540efa44e3f0406f823281c72c6c98f8418814716cc06e8b1b151e2a7418f8a810146543c06dc52b1545028e04489bb027a0d3405192271f82333403880ee81472a3c1af8a20807f2c6c05180db020600fc1438113151e07ac09e829112fa543c44b80e30ce201c407a80f1019614cc1d5411395322a7201fc103007e0a1c54d410381b600fc06e8b1b027a028c34989690522034407981e91c46040c038807d01064134338889710460e341a681131b0615244c5411394a2292c527852512f9040e06d803f01ba034414880a3163604f40798e23244e29445258a4f0a4a038ca8740f381ba2d445a48b4d0a4a07ac2dd88970ce203d40798071244e2eea071c13d244e316a06dc29113f100fe58d813d00520a4400289d5050e038c01f89df13ee26cc4f7877f063e07941af80db0cfa270c1c6881d23d21e7c13689db042a0c3a01fc005007e03960558a52807f001401489d5007e034407987af23d2039410a92fc81cb034413688f30e9e2d147118a4681c726ec5478a9d14422a541d5877f06be2602051cb1b1726089438380e301462d4a071c02913aa52a2051cb1b0146316c0b192d51751028e5c98149213d018667583ed0c464a8202ec60b005231acab98b8e807f078c0f48a3c8053017401f80292b6a01842bd8ef680c31a8c02e803f00521a0c24d81d926ee0a4400c84b52b6a1a4c030844b0cca119c23784b101ae275c0518deb0bca03b41608a25225d028e76e822515410186051803f005256d434186a300ba126c07293770522006425a86930cde15ec610860b01ae08ac6f58e85225e097c57080610386275c16681dd13d90186341849b01c256d403082ed27f21692030c6830936072c0e9829112d606b460880c513da3a4a02ec03f00524ddc4d38029007e1a0c24d81d90522006425a95b509061a4c02e844b0cca)) (q (ReplayFast.packedGroup 6 0xf4148801900520774116804700c606ec01780bf020e3c840bf82db0c39077601481dd080608ac70041dd835a03cc02280290d2607748a68d65168d03ce01491190c2e0ea47dc803d01522c440d4869301e5077601481ad0206103c79080291c023ee401e83a903520a4416d8c830aba19ac0e1d01302fe4b620d6c029213505ce01481a91f7205cc8a681ad2232015c641909a835b102c9ed80f082e700a4349895516c61f6406b879b192644643878903226d03e603883f128ce100c40180d7226e03e49ed91450b4e45320b3c02900e200d4349861902920fc4a33840301ae03e49ed9145229a0b9c2d38409226e1c2c59784ff13aa15220a4c035154d03c6014805304b2426c014928f00520154631805304b23c8416d80330d2606a44b283fd0fbe1f6488c87c30f36274c89f80f101564e8c66291372166419a078c05304b200a47378f2105b6015463183fd22321a4c0d489650fb21e6c4e9913f08161f7c3d582871c8e194466380f124e62534567843f110903ee0588154807b014c12c8055005245247908e01080600f407d82db213503ee79083a900a64fcc6438ddb09c2112c8ef88e1179644fa01ec02900a609648a4803d050e1a4c17d8e4701f6273a081c029051e25345ac803e81eb55147a2405580521a4c02980f507e2040c06b804904564a3c02a80f10c3206a40b3905b0d4a1e340b981490c5d05ce14882870052391c328805300aa22a4458918b0fc205e412c92771f5602dc04887bd13a2186c241854b19ee2ca4626859a82cf00a494781a900a601540b38172835317f410641738c32014c0148055220e1a4c31788a911621f840b981799f7232647904173a316186410382870052391c32883f100a6096493b8fa31f560e6c02d80910c762744008854b0956041c5b28fb082cf00a494783f102931c5c96f9026825f1e1c6e841038052014c02a80f5075212c401483f120b61a943c7878d16ae3184947822b07fe040c7d98eb12542044e0898b1e82070ea401482871c8e19448ec805304b23c8408181d6822713542a484ff1f61040e014913f0a923c8427f84d5226d03d608182870052014c723928f00aa194411580f10c3203d493b410380523184143869300a6038c94780550ca208ac07882070c3232c406b80b701ea3ee47d585f7073a18ec97d88a90faa1a9c147810316ae05e401f41038ec214246e883b5007d03d601486930bfa0964079ca5b1e4103c64c68f4481c700a472340559c2a426a029c053005239bc0718da300aa3a6402980291c5e03c41d48e951bc603cc1f884b107fe416c74887391c3a398416d812f1d1e3f645b040f380a600a474a80e31b46391c1158e3d0c323a5c34980f11c5e182410283a907323ff497d844b23be238432d88a9243a3e0c3ea83311d1e1acc72a40e380a61a4c0788e2f0c120ea44eb807101c638f474a94852319038e0718053005203c41d48e4711ca3a548ec931281c701c402980290d2603c471786090752275c4158835105a462c3d6879b1c8e3a54a42918d0b9a18c403b8e3d0e160a3c2e88613000e013c4728e611d1a476401f80618856120ca6440559c5e344c02a8da301e238bc07180551b461b2402986931c5e03c41d484df1bea3a44730822d00c2316474387d910061e6c1f88e95190a173202ace6100aa3a4471780f105ba30b474a40558d9203ca029ce6101e238bc30483a913ae015474c82dd04261f643cd87dd101e014c74a8c85185a4efc1918e911d0e0bdc3bb80f39cc238bc74a8c8501e5015602a805301e20ea44eb8e611d2a03d47238e6f0ca239cc539822b23b238f430c80891c660a547488b29072626b41c4827f026903d602a8e611d2a03c41d489d7283a1904336822b0896295c71e8e411d21015602a83cf00a6015407883a901ea022414a8e471cde08b4981864d04c64a0207dc65123bd03d607a805300aa03ec305822d0c4e4f4440686bd0b12332c47340fb80a603c41d494851d2e391c328847d0fed01567488e95020603c46d18e9108020ea420e8e9501ea014c07d80551c7a50246758145189a4b5c8f2893e81f703c42008e2f0c120ea44eb807717621eb43d4883511621f6427885cd0426131c32f82c11d1e358474b40f581e2368c71786090752275c7438e95078a044a029ce6100a63a4471780f11d2a414c70e406187ee238a029c0610e1609940788e2f0c120ea44eb80531d0e3a549df88e91152368c8bb822b18ea38f2029c06104ca03d473080f1075252141168a6d00da189c10e853b0932391c71780f10752191433485dd0c163a647d284e51bea014c749406180c2398413280f5050603c41d48e95290a08b410e8b1b1c3a368c0788e2f0c120b6c64c8d5b190e1f7c275844b10663a64731850281eb03c471786090456398474a8e3d1c3a0b6c64c8619025e1f5c747917709fe085c17c80f480c3099407883a9050603ec2588e6100de028c030411381e20ea42588e951d0e38bc30489d71b4605cc47491bb00ae0ff43d68bb1058220d4225865f10aa3a5c36782ff1d3103ee07883a927c903ce0788e990c0a011416e899118121f5c3ee8e87114e103c079880309fe38f414f80f5897e3952079ce9901e20ea47478df5271503c670e80731d2203c474c8e2f12aa3e3c27187dd114e398438c86d481e338bc70e8e9501e2) (q (ReplayFast.packedGroup 6 0x375c8ac85b117dd03fe18885d50dcd03ee830873881eb0ffc06b40f39e8a249c7db40f18582321c6e040ed9ba63802071c9391731031e07f8b68818b02244dc40c389fe26942bb40b7801e023c8d980be812300640239199151101860a58fc080ab07e4120403da212416464b8f06806713840ff4027ab36134c2758f18800300040148033000200a4013928e806745247db82572189009e0008029050e0a3c8a490b71f6e4f349f892b90c060cc45ab8f1f20ca24c408489e702fe34fc4bd400d88d2035a000c287005200347238027006602a40068001007a00a41488055018a4b642258dcb005200f4000824d01ae0114349806109c21354817902d202645b458882db01d901860eb916c80ab282406b81a71b9624ac22c84e711ee20d43f0896522d9009e019800d000200f401481a9052200649f6860f049a24ac767802702fe0154678902d0d761d349f34055805200f4000824d1d9e0b6c8b640278052282401393ed05221d046f1804b007e00a49f682431255009e30793ed00520a443c688c7268a4b9435294d103921a044458026807f00642b792951b3900ce0068001052200fc019800d000200f401482910d26035c0228a09049a0e5c02a943b08963abc8054055a06211641d74033801a00cc1488001007f00a401f8f9f1b960e5c8b682c3125500fe0148a08806744bc06b83ff0a620fc4019800101ae011401e82910032011c82d806304560b2c3ef87c3007e05fc6a48055005e041c12681251d9d01560f78095140a1de420d403f818a4da422581bb223900ce000803d049a4fa2006c00100523184148800d01324fc495c85e316ae00cc1f8803f0456024402a80d70a623f0c9c68bef2a6e01142018803159e0c9c16e8dab1bf218a40634055a7e24f3404c80191422030c02a8061033234746918afe81230034014818c807f003401492b916ae4fc469f800d279a4fc401492b916ae026403085db0ca2000401e822d033246d457f930904ae332435893b908f100ce006802901324f349f892b916ae176c31c8651000200f4148803300c202442c591b5089600fc12b893306620d9c9988a6708222b82048c001007a00a40d482910d26077ca95915d0fae1f7c3ec8fef1d82373443088330f3620fc31880d70ba6030c239844b1fea1b9c61b8ffb27ce3fc2030c2c1266252841714033801a00a404c93f125722d5c2ed8291045600cc01f804b14220a4400c92dc80ab01b439d9408807f000406b8c87058244bc9b8893080670034014809904564fc42f186510522112c06180c5089a068c9ae400d800200f412c8052801709746fd40018052378c148803f050e01546e080b700c2035c00083f11a3210147d983b9001611fc0068a730b8a167c597910b0a0e15c45058c250b7e166a006c03f01c5002e01f828700521802000c0611d62035c01f805300aa3704019803d005206a43498f77231a3d1404886310002094c45488af1ea21f0c3d588e500ee3eac005800d001202ac09282c112ae18ec3ea86a727a90246030803f00aa37043498053006600a40d48f77231a3d1406b86171f4621240814061807e01546e08053007a00a40d48693075241ac20188bf14fe094c415882d1e8a3d448c5879b192618c44728f771f4617443098fab020601b40488060816f00fc0148e6e807f3ac40788291007e035c7cf847327da02c4262403f807e03c405b8693008603d422580f281eb011c014829128760cf201fcf77005203ec06b80f5007e112c3e6878f259103ee078847301f500fe05b80291eee03c414883a901ea112c3e680c5013648ac0d1878710ea00fa07ac3a91b821a4c05b81df005206a48c68f450522558c5878bb1106a20b47d180090f36040c09685cd083a3eec38586e5058229040ed81c31f6103ce11580f481e303c406b8043007a1a7c05b803d0d260eba078cfb501e200a430780f30d76142476840f39f6a00f414887411f56114c31d80b7005206a43498fb101e6198207cc2e91b2503ce45988b510c21e6c6178c3681e302dc01e802903520a443498fbb01e6035c3a08fab0c76114c07886611f62159445940f39f76010c897816481e318ec22983ad0cc2035c45a879b19264bec2e68fa31e8a1c544818fb2816f00f401481a91bc60a4434983f101e202dc6e09399080a1d047d98fab1d620ee434393db0c76112c7da8fbb0cc222cc430893b1f6213fc9e585dd1b2102de07883f10052318482d828f19b21a945ab8f770f1a02dc06b854102263ac205bc3f101e208ac7a28619040e00a482d86a50f1a2d5c34382910e823eac7bb8063008e00f40148de300323ed42b78453016e03cc7d989f3089d03ce9dd8fa11f760fec7d840f1815200a46308291162234647d1874100e20fe4ada8eb11f6602c49dd8b691eee04bc7dd93190e2e4c345ec8a1f17fa52ac5438d24807b00a47dc80291e4200a407c8e0101e203cc01e80d70bfa05cc0a48ff881f303c4014909b01e600f406b93bb04563594897928d1ff103c6014909b01e600f406b85fd0d263c8402080f11c024eec115914d107a3fe2078c03d01ae03c40148f2101e617f407c81671ff103ce014913f0bfa1a4c0bc8e01213603cc4e94179805244fc2fe86930456426c7fc871d0c3218bc079c8b10fc205e201ec029035a00f489f83ff2b1a3c8201ec1ad01e6) (ReplayFast.packedGroup 6 0x2ce20d6cfe90fd1064e01483ce825300a433494b11dc5028605089ac81fb1244070941f08f5013e01481dc80331a3400c40438d0e1b2489793dd009e010c8a280fd0fa217fc8a1820512aa02c47d087d708d24454893839b0c2e18ec11587d500f21ab483140fd81fa138c274913a81fb013c0218041225e4f746f88eb4808744bc02780011eee3ed47dd84e91f6e04ac02186d511a2232c408879b04563d1445c85ad1ece046403c8fb307f23e8c192837914360e1404a9029276901e60588f6126e611a494340439f6e011c06b80430dae47cc2a0806309fe06ec67b89a5105e00ba027c1ad025608ac0d4912f0e16011c027914b0c0e25543ee88a701fa4c2484c914301624ee427485a9163e11a42ee8bc9074246845b2807920c903f6303912f008e035c27593f3179212c49848063037600ba027c041225e223c98487d70376013c8bb909d228e3fec09484810b52035c9de8fa11aca446c02d825720d243240d993e3283e03f49ad4129808244bc44787df10661f0c98481bb0bfa011c5e4802f00c6446c625812901ae06360bf83aa809f010444787df10661f5c8bb85fd0376011c38b90971fbe13a430c8bc9005e013c03182192116099446d80d7277a02c49dc909b16ca11a42ed824d250e335c805412b801a2bbc0d4819302650036792912f000604ac7da8fbb1f623edc2fc8c7d073e1aac08588c9119e232c25c87c310661e6c2a5854d11763eac0298c1f1f7208ac7a282070c3218bc3ea86570c72073c00691d68257000c51585fd00060104792912f111e1f7c3e181af227206340959140835f01046f8888e80073c948978f231e3a3c7c78c8eb10bf21e8c46488d110c21f8444782470006441c06b84b30e5a153478b41ad82663c7a0d4c0d51f6d064e984912f15de17f40c687172126169c84b418da272451c678817f0312031c029413383aa3baa06ac2c91eed01660c69096805b0164016813280b304cc02c88df113a083418381ff038603543be86f10e42088c15182fd050a0da40624133835a083418381ff069a04cc0e1819325e209720c9c133038607fc0d6877f00b2237c43b820d060e1bc41a681930a3614f49268721035e088c2678266832704cc0e181ff01aa083418390948267016446f820d060e07fc099825d0a8642540fd8543011a088c8f18521035d04ce0d6800103ba1c9c296822280b3083418381ff069a209c02c81ad29d220a40f281c3000a031202cc02d03862024106830703fe016414281330726064c12e853d035e088c151935919ba06a446e80c511320bf20c9c193051e07720c9cf81062e079c1368293018904ce84a80d58a56088a02cc02d03860da4062836304da057c106830703fe202409981e703f220643fd834d051e0a0c0ee826304823e04118832b04d2097402c808d0446373c0c98121052a0a44141828f04c6077406a8f8128f906a61b48365050a0a64136402d841a0c1c0ff8005051e077414182630cf647d428d85430a72088c12e81af0c5a0abc34b825f0846197c1b181a91aba0c54016442383fe097431682850dca0a8c854430783fe0c6c18e8285035a108c0ff828f03ba0da4062889d118a10940e1828304c619ec0ff8307266a0972212c2fd0445108e18d828506c609b41b480c502be0a3c0ee834d08460a0c131442390321fec118942f04d105962f086850bbd006600c8688811302240b240b7811202da048c089012110860448db0883b02245164175803205d20e8c08903a100fe044803e80bb006402e441b803210f219ec0890679104e00c8b5480cf02240334409803228ba1e9c01907a508ce00c82328803022458443f7803222021f9c089121d0b1e04482c687db022456643e9803227ca1bcc08906f10f7604486d087ab006421943d1811228421e6c089291d02be04480ae8793022443d43c5803210921e0c0891e650efe0448ae6877b006422d42b381120aca1dcc0190ea50ede00c8f78876b006446a437d80320df21d7c01912510eb60448f5c87570224a68439981124e9a10fc089043d0e3600c90a6870f022456d438380322dea1bdc0190b0d00b6044802c86bb00642b7435b803239f21a9c01924810d4600c897084f7022413d434f8112248a1a1c0191cb10cfe00c8b0a864f022496c43238032497218ac089142d0c3e00c92ce861700641bd42ff8112367217dc0191fb90bde00c8e0a85db00643a142cf811231b2098c0890261071604481c48037006400d42cd80322b1a161c0191b0d0af600c8b70856b00646a442b1811234d20b5c08902d5055e00c815685470224a79429f8112511214bc0190c95051e00c8146817f022405f40e9811203a214ac08912090a460448900850f02244e342858112273213fc089138500be00c802e84db02244ee426b803217ca131c0891379097e0448a0684bb02244fc422f811227d2112c0891369088e0448a0e843702245064217811227f210ac0891361083604489d883ff022450f41dd811228720e1c089143106be0448a12835b02244f541a9811227fa0d1c089139100660448018833b494c4a683dd214506666828b5d035d06367da82db1e3905e67878efb07e60ffc78841738112088a0b3c0011759016e17c805b0435059614a819d279905260698b8c81c7038c5d4412f8f164aba096c7931b15044e9ed80d68207))))) (q (q (q (ReplayFast.packedGroup 6 0x40c17a836f07220bc4088815309da053a096c0ef251601d409685930da504b60778029234a164c235817b025a3afc1b182ab00ba0bc2096c74702f64884120856c820703cc07180290206093c09680751572103c116957309320fb49ae412d81e6038c03a80290cda2ae4207822d0206093c1a6840b234a0fc4246832308de10c423588e5009a0d6c0968767240a0cd453e886b26060a0c2bf8134825b03cc0718075005219b455c840f08161234237804d06b608b4472846b07b60f5c8d2810d26060fb442b82f706e10436141821d0259040e079854701c503a65708afd050a201c56840e381e602e6014810d01e602e42a2802b045a01d4077802901723ea4ab980e901ce568c071860d0251038e01480b900ea03bcab980e904de039c0158fa908961fa482180d708de079c07183d881d300ac7d48029276a38344bc8496817303a4897813301de00a4079957300ea2bfc08180b923fe231c100847108ee11ac25880530932512c0e8890d0c5a40cc12581a8817300a457e8029017203cc28d86550c5a1a64461889915f64e448818214826744bc570410d8c16264c37240e9800a07bc015952280eb01d498b80e90c1a035c0869515026603bc2258c871f763ac40d48fb709d61b5a099c60d0bba176403a83f1096243346a3410d80ea4c5c89740e980ea4c5c8978029021a01d498b91a502ea0e4c60680ef089652c433480f3033611c406b81b5004e03a415d838102662bfa074c10d00ea05d41c88025003e03a463341b58232193a0cdc029021a01d40ba8393181a19a432280f30336140449a419b80ea4c5c0cd4175821a03bc079837302ea4ef423a84710b0105d603a810d262e00a407786690c8a0dcc897956b2926035c9b9802715e102be77380ae821b0434079802902ea151c1274175836a183406b8029234a55cc08682e300ea05d40d982bb004e007c1f584b115ad05d60da860d021a0b8c86684b102ea47fc402957b121506d601491a5021a01d407994b10cd255ac9498f5903a606d49ee88e683a700a412783810dfa2cc443c41b58052469403a956b25263d6408682e3219a12c413f8ad502ea2eb447380d323fe20146a980a90b464eac561410da62e01d60da81d303e2083457f800500ea231c081407580ea06d400281d3041a2bfc0f8810386c20dcc6644075805255cc0da80f30b7a01d409b80d703e2074c8ff919f01de014c225929707e60434081420d836a151407941f1836a03cc2a28029185103a614180e883a706d443595650dc906d63e081b500ea05220dac075129a21ac09b84b102eb03cc28d80290caa2eb413f8add14d62b5209ac02901de112c079851b0caa0b4457f8f4715f232ac4c4820d248d01d6079854701de112c3e083f110d62bfc0d48c87026e01d2079c7c114ce00a40798135234a0aea0b9c02923490526015822c826b044474181551e6e00aa079ce8301e635644c185c1266503ce0158029045a03068e4906e8057030401491a5009e00ac0f7815312121f04533402b818200a4ab991a5026a013c1b98371072200ac61480f3026a0304014804f2ae646941b98371005630a40b940f38a2a299a015c39100521ccc90b95830c1631ac0bb8515005608ca060c029009e03043858d3b261103060149573234a04d407780f30c1631ac174941d057a52c40a480c1202e0f549da839316b6566469d414981e6013c10880292ae601c4a138a65175a2ebc0ba8ba904ba052437f4175805255cc8d282bd17c2182c027857302ea038a079c029009e1ccc09a807101de03cc0b981b5001a15cc238846b0d6e12645f48be504360c0455141b580522c4c6448fd3276903ce0149573009e04d40779427036a05cc02790ad01e506d6399800d08e212c4a0b4173a15a1f6c09e8fc1262103ce0148b1319124ed40b9822b0cd218340794173a76a08ac4414135809e42b401481730c1652c4949804f04560a0409a4173809e131209ac23d276904ce06c81a881fb18b4a89404f832605340a5822b277a00a4ab9804f050603cc9fb94270a0a14fc80b8793068103ce077844b067601d48979515190e06a4079404f845600a49da81b505ea0bc41b180fd1ec2013a07ec029276a06d417a836305e246940a6822b267639aa027c02900e203f42b9804f175a2a7c5d4830104b9013e07e857303a600a49da9573029a020c0a5822b277a146c4b7933b27ee0c2c083804f15462fa433d8134809f4ef40418029276a06d417a836902e6275c1b182c1070a23f410b87131bea3acc1c5862d0266013c05589e6826b00a432a8be925222f9a07ec1d300524ed40da82f506d20e4c1b1834d234a08ac9de80ef11424cec8d083cd01fa4a7c15993bd1db204d425841b5829605343b28029276a4694041807d045607c4171886b036a20c499d82b9125e0d940b9824106a2090c3b188d71ef50906077846b28bd0866ac2884283e3146c01481f1175a2a0413f919b15b907c601493b52ae60534041814b00fa08ac9de80ef03e20ee46c4839306ca25bc9fb8b61284e567c2498382842f2df427f896e83e300a4ab98083277a05cc0f893f716c214fc57f8af11bea2df431681d0841b1c5c3f340af815e014a103c02920dd079ea9b939917de42fc16e85e901b1079669c8ea71c4d07561ee8a5d0156085a0e7c499276906b60d681afa84e) (ReplayFast.packedGroup 6 0x152c7b0819b032e4a1a0d6d2d3096e1d746c8412b882204ac3438e1500e504ae9dd812a833b3764078909a8337115c287419788e6014a0cac0cb0431061e2038d1482fb0e64210417b91c225da0bac1391d8d054e00093b4829f0a3c14640858c0a02120a4c14b0825050e05e83e880db01b40ce41378caa1c7a09ac8ab001504ce0149292825b00a4a58412983921dca08ac02918d504360149572820747d400540f18c1a002c9de887d078503860cb83ca81ab337c0c340c98bce0bd2060c54714c1029e0059200812f21b4435408780520fda040c2c11cb501ee0318a7080eb0d643cf406f85ce0c42027c2e5055100de29787048057110c2758634804f1a3c3468a6480470c3c62a4017aaca002a00ac87d00170054005853d002d00560058023009e005c07780290326009c23a860d08e245ec9498669026e0bd400a83d918be090c86c89790265009e00581930056146c011801701de00a432a80371b2e0f1c27f806f17d23c0c0138a69044a466c0648aa314be4a2c2cd8243217d009e015800b032600dc00b8d9709fe01bc013822280df035c5f78b7d09a61cda013c0d70016005c01580371b2e13fc0c980292ae6008c32a80ab03c6014c20e82ff07d6009c24c8be91e064bac55140378046058c0148bad0016146c0778655006e11ac23b805300de4a4433d8679153e12645c6406f949e02ac11740378046058c02782c101de112c4d0400b802e04fc7418017006e01ec28b875f0ede2d7c015800a806f005c03a80370c16025a01bc0750056008c02782c101de112c0a4894d006e18347e1808128122854ac48283251601bcad18488810300a401580c0806f00ac4a6801700521c940148669296200ac00b80ef2b120a0cad18793181a142c4a08023173a00da03ac733002e1bec015804f0dba1cd43c5822d00da2534313820704520af424c4023809e00a4011836702de35ec30582f48047013c0148023276a0da4077807508ee333203ac029009e008c9da836909f5008e07780750b2611dc238846b009e005c0118fe9005255cc8d282f50c16064c370929329621bec3a8828119c606b2011c01700524c7c03a91a5009e0694011827118d639ac178402381de01d4238846b08ee005c01181d902860dec053814f12d9008e03a8c2504ea008c0a44075802e20ec077814904ea09dc015801700ea02042fa860b12da021c24d83e3056a261a043c02b009e0b0400b84ef01de112c4a680d70676321c6e08fb71f4603540ca40818056013c160801701de112c01486690c8a211423d80d7017a02d483889a1028e321c5ca8dc11f6e3ac41ef903a80eb11d42c0404f802e01d401480e307ae2ae200bc029002e038c07980751572103c027891b0251013e00b860b020500e61b18393072205f2005d30900161ccc5d7401b8a32576200bc029234a006c01c8193002e00a42a3804f049e0d8c0fc8175123653c473540399d06006a01bc733048643545f5401b803612ec00b80ef005600dc30586e10f16217c2cd819307a6485cac18645045a0a0c288801305fe1c8a01bc02b002e0b0400d80ef089600a401c85490e161e2c42f828d163a07e42cd824302fa00c408a8087128a00dc2a940398056055200bc029276a00a4040802b00721c2c116906f14da00ac16080ef08961c6c00b80d70676321c7d18fb712c2370200bc029234a006c07784750c1a11c409b917b002e55ac15f83d91002090a043c087190e3f2c2a986d71f9d021e7cc910528e2438a040d34d007300a43c9808100724694ab9860b17c213d49498c0d0e1208744b1937904764594ac4408180521e4c16080ef089600ac0a48ceb234a55cc8378709181a183458b8b1b0d8500e601c80292ae646943c9828b261641bc3068ab6807300a4ab991a50f2603bc073868f26ee1fa421a803902d6405c11682d306ae258c6c5403981de039c3478029234a0ed430685db26ee006c671810d049e1d241b382b6803f2e5c16381e48037007c01c801b05ea007c0149573234a2f8415e947a803700a4ab991a501de01d494593b526a60e5408181c7003500e601c801f01de00a40408087081e4fbc94583ed01de00a4945957303ed021e00f803901e2105c0468038810303c420a80f119c603cc014957301021da4ab587471d3e2c0c0b59043071a0da4070941e810303c40149573025a3a7c5818087010210c41ae412d805255cca5886690c8a10dc23d935105fe0fba078c029234a257c306956b28f500e600f8029234a00e4321864528f500e60718029025a00ac334941d0c1a08b467582c1005603bc22580d712de03c464380391f463edc0d4886e825b00ac00f80ef089600a49da812d01c60b041168ceb026619a430686c30962035c03780f1190e00e43858fa310de3eda099c645086e4712096c02b003e00a48d2957301c600a49da822d14da41bc67a82f517c20af42b493e305d5007e0a98029026a04cc25f801f004a005cab981751ac234ec1168cbd05d604b41144153826a04cc25f815302eb0bc408141538056064c741414fa2ca00aa09ac029234a48840a78193026a040a027c08d009d053e0778029234a488423580f3107215c45f08135826603bc2358bf7005246942c982f105ea0afc1b783910fb646440a284ec826703bc2358bf7005255cc2c98017003e0cfc1a9860b18f2)) (q (ReplayFast.packedGroup 6 0xd479091492232431c17083fc806b00fc77a90bd25c241ca003c00f00764f6c1f8804b074a4eec0588469247a001c8958f171bee4234970910e800f00ec307894700962444007820527b60fc41d293bb247a0e740038e011bfe37cc301863b2a56185ca3887e106da1f4a003c03b0c1e251c00793db07e2012c1d280b108e648f44888007001218f401a4007a47a010488c9115222e3c2c84586032a56356c64189e70fae15f4003829a808348f402b83fd006b45247a18f1e801f00ec9ed83f100960e949dd860f016211a47588fab1b823e8c1ce8057001e251c1058f670212244401a81390f31003e01d8fb7016246142348fab0c76012c1d28fa3277637042398fb51d624f6c1f8844b1f0a062c7bb82d7118200d43d3800f0212042c8c5842d1ece0c147d8403f84ae4524700911921360b541fe403b807600fc91e80b108e6012c1cb825504de022201fc03b016211a48968f2308e648f48a68fbb04ae4324020804b225e54ac3eb87df22ee462c3e1805b011e024c05b83ab206e3c940d092b9011209c44a98577022e00fc25e405b807642747fd923d229a02c4234912d0c7611cc8a3844b085a10ac2a6848322722cbc03c911b20d2016c8a5403b816211a4239804b247a00ec4958fb5228a3c7412a8099011209c412b817f218633044a981c5172a44cc01f81470eb500ee058846908e6012c91e803b1b963c5c7588f2104aa0264044826f04e2081412b8ec11dea254c0e28b95007e051c3ad8f1907f61864577403b816211a4225804b247a13a4092920b05ce25543eb87dd2316229c07f806f225600ec8a4406f89d2092c02082e712aa1f7c3e180b7111a1f5c8c5824d00de1964353812302fe095419385cf2055048e557905d0b1903fe274804105ce25543ef87c3016e1f7445387d72316169c09191371abe18ec21680ff0daa10ac2a78679095e424a092c4e9016211a422591851f5618ec0928fb112761534432884b111210b42c68139811e0632092c0b108d211cc025923d024a0d341728a0912ce026417982ef007e4dca092c0b109d211a4239851b01520494463828304350496111824b02a62d9c24c9283179900ee1258d750daa1b641d0877b0e1a1754354906700764dcc33c842682473c5c2d39122803f007c0e740e19e7a3f448b38cc122b500d601a81250f7e46ea03bc6eb0e11007e1428afb28362baa00ac015003d014645f88350f5a06140c091f100a201da000c00115fd007604f8ba92aca0382009c013003a01f40ab40e181ca2d4c0708baf063e037457040e1813e2ea40709565175d03860728b5304ba059c1c788250f9620844388783013e2ea40028a5303c6048c0388b9925ae316c5cf80ab044e1bbc29080e11a95048e0728b5304ba059c3c1809f1752001494c8a5281cb027c5d4800514a609740b38283153e039447c9197166d039604f8ba9000a294c57080e51732526c372812281cb027cab28ba8813f059c3c0825d0b66027c529816301ca089c5a940e58b66097c04f816314a609740b3931b069a49f204fc25d03d6059c072851b28f21e0409c9307013d04e612f80e50176146c2d98eff26c1039612f825d02ce0554038813906022a7c07280bb05062d4c77f92d481cb09740aa807102ce04e407291d2827316cc0b1857302aa097c2d9800b03de46c42518143006204e409d82cd089a2e2212fcbaf0b9209740b38baf29222274413825f2396166212fc25d02ce466c54f8283014503a62588d2100a5000600080e882fb00040be408980020222018c0010061093e00095a8849700045f4424780020fb2121c001130909060008bc0847700043d8422f80020f02112c001077d087e000906e843700041d6421780020e62108c001043d08360008f2c840f000472f416b800205aa0fbc00104f907c60008b0083cf000434841dd80021e4a0e9c0011461074600081dc839f000457e41cd80022cea0e4c00114f106d60008bfa835b0004555419d80022ffa0cdcf4103fd065e7768a011fa9062650180f682831ba42028936826f3b9c5ca850724e501a613d80690b2a1442096d28717f1027e1418a9e802f038c00b80dd1ce900a629c871a8007007c07180ef021a002c01480f10af648f4238860d118e4ed4099812d093205040cb81370c1a04b400580ef08e2231c04f923d01e2043401486550e161e241e28f25039a000c1f28189069d065e096813302e6002c0fa8abb03564de487d41378016231c0b981ad16463c9458f8e74803f007c0788154803f03bc0058137003e11ac4c14141929a5334140401f8206038c077810d001600a4abe801f039e299200fc73301ba278c00f413781de002c23b89828257002c07784770326260a04fd23d00a5019e04f806681ef035c039cdd9033a01cc07880f702fe3ddc12c862b283e014a07bceeb1eee425412c8053026e03dc27184dd213a4fb484b40f781ee04ac84e40f79eee09640298eeb008242642fb80f101ee084c12b916d058224440a08932826f3ddc12c80531dd642642fb90950e164c2430793ed212e095c26e89330b1241144888f1481ef1f643cd90991fda03dc845412b8d923ddc775912f24bd01ce0958f7722de11a412c807282574eec84e8eeb277604dc0958fa122de42647bb908d211608144aa839d0c76185c3eb87d523161ab482293730456) (q (ReplayFast.packedGroup 6 0x29dc8cd81c880230a0c17f809100264fc4008822d26621d7c483834680270bfc04892350691004617f93f1045a178c99894c10451000600880050022000456891f50a8628cc57081cf050a078c008800115a2559457f8283150602ac24591cf25d100060088057039e004c3858001050a004457a804f0a860ccc575801f02d9004e0e7828500260e3c410887109de00040088af10a8614844ba9015003f0f1c60c40138e16000402780108003004402b80010e160a140e783850022007457583a7055e0c640098af480030e14008800506c200440e78285003a001451981fb0c5a1c2c0f4838512fe34bc541867301ce2bc429680010632246410e9379133a48fa009c1fb0a724b5c7298013215a020c1d789188023073c0088afb00b60a14a5d8043003e2b840f7805d00c614a45784063850a006c06583bb004613ea02ed4bb050a02a412d82530362496c2b98593158247e43f78af6803f0a1400894bb00862bec0f5878100b62bc403191f9112e4c1c3388a8303de017457593952b8e02a41aa925b003d017640d937725162bd41e38af70a3a128427b401180b600442b9805d265a05c42bf406380ba15cc02d83ba80bb0a140218b2680232bec3c08011050a07ac8fc930715ca0174541804305062b441a2927a80bb018c57d828503d61e048fc930715fe0174540828301460dd2031cafb050a47e493486790ce61d543ab81eb0f024c1c00880630f022a0c5758ae52516206c9bb80e715ee2bd41e387e909fa107c0de855680c72bec14292690cf219cc0f5878123f24c1c008805b0016146c5418aeb15ca010c07387e9228a11b403f401195f60044142405d8a5e03f2008c78103d647e49349247015a45cc44a88911126227498387570eaa19e433b867526d6204c43f87f110a606fc0e080cd019e460c2308463073a100c2fd806f00c615542178f3510a21e8402e87cf053a10ec00886b480c70e74031842f1e6a462c3d0882b0f9e12a41d8406f840a08241304063895620ac1d884a7094a47ba008c5fb08060e7403187e100ba51a4130820906520044037842f109a462c453882b010a2294087406f8aaa12ac464808480c72144468842f010a155202ec7ed0fc208d4a348260808728cc57d80ab00ba2bdc0b0857915a23534021405d80c62bec055805b086201745608bf7250e3b142b981b324fa474c1b0807129e1017657d835900ba49f2031cafb01561e0457580d326d601762c18af080b72bec1a6805b02fe073c142837124fa15cc593857915ee4a249438aeb083e111202dc1cf050a2bec3c0805d00b60e441a68a3306ca2b041418a83102a4b149838af7015216e40b885730355017657d81eb0509007e575805d003e2bda02ecafb0f0207ac44c857f0b71007e069867915f61e040f588171186216434e891d12422b0432e865906ee05a439e92a5238e117c12986af0c2a007c0c384ad0bae1c4427983030de9016e1a68afb15a21e143f9882511321edc02d836b25aa017403185752a0a068c7be8ae880c72bec56892d50ae61fcc412885d250e107c0318583050e02ac1124063842a074c93c8a2880bb0d3457d8ad100b64b542b987f3104a22641b5805d251202ba02ecafb15a21e142ba95050b062bb202dc34d15f62b443f988251132016c28d897c80b7211c57f834d15f62b44741950f189a1a6a02bd56515fd013e1c289750631010e1418a82808338343b5403f84ee079a01dc15326ee33ac0b540359d8256347f9402981ee3dc4775818924c1003e005846b118d000e09a80290016000cabe80ee800700ec305800f16da000c01a403b80520052007c00f0053000c014923d0c1a00d609988e68053002c00191ff01720b0401480ef0962112c838903b01ba121c62d4029821a038c0d7810d02e6002c00191ff02a6126415e82f48007002c0018103118e05740778e3b0b1e00a407180350a7200e201ac4b101c900a6001800b0a86040a001c00b115600ec0c980e3058203bc225803b006a054c005800301ae00a46438f772aca0372014c00b005212c201dc01509f2002c077957d01e61ccc67481c700b900d60058115006a03cc077957d131d00d60a98de114da33bc4d6400d84563d147db8f77006a3ac4a8a80331f66003403180352a2a3ac41d48cad008e06ec0a6802f020e00ec01f83b3106a1f149e08126807f112c8da403ba55a030c1f3400d837600d41d484b11d6200d41d4800d195a08ac119810700761ac4a0f8fb502fe139c2db403b9d623d147bb8f8505ae29047d886bb0232191c7b382eb05f22aca01ac1130019003e4c1800a801b003c06b872d1f6e3eec00780d700763ecc38a8eb109c617e47d5800d081a3e8c7f688a9115a21844538c51006a3d9c1078fb512761b547d882c102b5003600e8fb71f76003c06b803b1f661c54758807107e20fe4021822b1f4615cc03189830e66013c42780f7001a567c7c2930d02321b1c15f82cd06ce04b2007cfbb1f6e17e40078eb1008e0ea4a8a803f07e2520431685410376018c017814d225e43f47d88b61192215dc24780b2807f3ac47dd84eb1f6e06a4a8a912f0dad003e7dd8eb1001e035c01d8fb309c6092a01ac2e30da9003e7dd8eb109d6092a003c03b2776077c01d93bb247a003c00380351c02095c6ef4035800e003c01d93db07e2012c1d293bb247a) (ReplayFast.packedGroup 6 0x8e0078153009e011c011805180f2010c35e804700120c9c17f83c90ede1da495088ea8047003c0a980030776282419e82710045013e0018e6e801f0a0c0ff804f001e06745568bfd0f0207ac98390d90b71013e0078051033a07fc55680d117fa1e041d1804f048101460ff80a9001e06740288aad23362ff2028c4fb06d200043fc851b0fb60202027cd9f26d6146c2b981430945003e002800e809b23e4000400f833a066c007802f8022014a00bc0090459003e5568a7b1682465c0ff400980060024017826f001e054c8ff804d27a2005a026c00904de054c3c8820123fe39cc5398975135d003e004826f001e47fc0a9400f801e0cc43268d92807f1514372400f84de054c1b1864c80130134004803f04de054ca04864d0662003c3b792b2801f0134004803f04de054c3268331051250241b18001072639cc00787e90be24964998912e801300240058e6e809b002c0048e6f002e00fe005802f8012391a00bc26f071239cc5398153048e07dc1c9806916690026017803f009a005c004801107260e44326804f00a20ac47738ed51e020da403280011dd63d2c806819909ce0832028c04d001200fc1c98391009e003c31b804d002e002400880c707260e44027864d007e014431392bf00dd0146004805b002d013e005931d01dd002600b802f0326054c13782750456013400b803f001e013c7738b95001231dc86740099daa55040b280a9026e4afc495916d01ae11346e584e70011013e0a98275045608bc01f800f009e211400e404f807e0134007804f0c6e0dba027c04d007e003c31b815304de01340178275009e3a041158017007e003c23c90cf0a6a166a027c2e900ed01360288011183a00bc02880790d7a08ac01f91ff0016550400883851e9e39a4128804f089636dc02688bf106a204403f82c103b605fc1938321057d01fe0088da1064e487c372407985d63d7c000404f80a200bc1158ee703e6004448d923129e2013c4f2811e80a300bc0a9826f02562822026cdb71e9e100c7f390c520820924a2e403f800e005a017c0430456003c01f8153045e084410f8217044209bc028817f034e2e5400a811100f21d740aa8007005e03bc00a86530c22529c4508bb5041a1b347c880d501c201340cb88d8805f02f405a802e80db44048118f9680a300fc0a9826f044208bc115800f02aa001c0288173056e01b2028c36f002a0cd402882ad06e501b60a9826f044208bc007800300a3194c308826a807f08ac48d803e809b43e46f791091e0e060c886403f802a0e441c98011050600fc0f083090eea1ee201fc22b24690056178886b0001003e01f88e500a2002c237846b0af6021c4638015008608bc108822b009a01fc214834300da105c007407f83ea0bda028c22b007e0a8423480d7007e0a8423688e500a201fc273892a80ff23946e5405191ca372c01f82a108d25504225816500fe11b405488e503ae4e64004c1d7076620d43e280ed1256326c5d8800900a2049a03fc8e522d901de10f8373034248da032c36900b1005e1158154801f11bc007857b0962005a01fc0ef11ca00fc7738e46807f019411786490c4209dc01f81f305b21b04248891880cb0224115807f010a085c13a806507260da403b87670a221bf4372407780ee02140e5807f011208ac10b83930dd60d941b4838704ea01940ec831308a90216044834d045601fc472808f01361cb45ca81a1010a087c04887670eba31ec2b180930a360014077823b0ab9024e04d83b6812305f404883b7000a093a048c6eb09920edc39495e8810b02240478b951f360a0c1c980850ece0c34288408581120da41c9809b00ee01fc63d84c90ac6021490b86e4810b022403f836911ca0214372408f82b201de044822b00fe067c0d28155123600143bc891901f63f64372859706d2157c1278076811308ac03f80ef11ca36dc937809b1dce1cb40bf95411e9e09446138f55244e246c1dd800503de48d43bc813d01124fe4127822f02fa1ce403bc07709910226077926f1cd22cfc773801100b207cc175917513c9021604280ef05623b9c39680111e02217c0008059033217bc106408581de07f4937407f810a3b9c1588b3f11ca010c09881a1011208bc10f821700f201fc3ae800110020bc49f18e6b2712415a044c08500863b9c1b4806680ff026c158813100fd021607782a080ff0b0443582bb26ca111a03cc0c900020404435406f882e007202dc0c703f2464491a805a80831e2c7d4804080b3019c02780110dca053c372800100b223b40948fbd010101660d38001000e488c16d82c500b2001c06b86e5099a3b7c0a293d280cf44bc0004063891e019a02ed2c51679013e90f804e80b708b4141824480af10647ca401180ae1e2c008836300020d94097814503f20a0c018805b018e053c91a8063012e0172031c22d24ce1b0202ec32700ba0aec9108e8107c2228202ec0011d561b1c35c405b864e3e2c90b82cf04aa02fc1a5817729ce1cc202bc05b29e2015c008836505fe0d8c000886b045a0cd414183930a21016e0fc805700220d8c000836505fe0c9c046837d283e0b34063886b012a1f6c14183930ef24bfc103405780220d8c372401180220a0c0b782930eba0d249f8921f1a7e010a008d31b008600443ae8eb8809f1b94021c2e305ea000200fca230027)))) (q (q (ReplayFast.packedGroup 6 0x1bc007801103f2011c22582c105ea0da414f941f018e01ec04a8b130ef200742da8419004500ae160804300b207e4041807d050600ac225800b08fa035c64384b11fb2018ca13938d014e10d414b402b8582016417a8363001611f490e844b0016035c01580d880871c2c007404186c60102018c0490d160534018402f801208b4046802e806f0a0c00d402f8032006c06880590156078c97480370f5e01d40178042806f02ac00c801b01a2003c01b809e808701740e6401b8036054c99a801b02a6010c47c80e300020044ab2800500ca1b9404b863480cb003c00d8153008623e400086cf1545006e0a9806f00ca006c556406580ee2aa40328aac8087002403480430e16006c554407b83f2000c004923f027a4a843b8875f072a0dc4174896308121bcc0108e4300c318d47278717001d010e00180092aca080400280430042003c0d68a9f23fe48fc09e862d06e2015415384090de6393a021c009151a47d428d8021001e018413181ad1516288c54f853901561bc40af83590c5a2a945518043102e230c46e86990e963eb4196832f05f209347a2404383c61f2c8ed8043036d01deab28aa880df1c2c035c00900d30a2c00740658036098c54981ad01b607b4a87831d15160d7c511806900d5006e551852b0036288c00681ad04c601947419095151608f418d805186d2000200dc263035a14ac42188970ce2224c3e38913122e02ac2c181910036147c93e8121023a03340678071069a01443cc406b83de04f45714069819642b448d851b00e20862032c13d29e21f6c0388fc10a360652030c77b0359017e1b1805480b300640a9405187e247fc522404b99ee12c200fc01f01890036006804b09f500361b280510042003c006870b00a9014602883690002012c02bc0031c8618d416f844280a30da49408c13001d012e141804b00224f34001805922d9012e00893cd00060da4504404389a2063a013c153003200860468016803300640068283001e1c2c00e826500060024010802725463a6c31690950e2e012c07c8043247e090a021c00f00064a8c74d909500121c5c02580f900860b0470f8995021201447e387e51ffd01460018e1f132a42547d9800904b2017a025c00306fe453412c81e4808701a47b44027804200740018009045a01c401380f707fe399a013c021001208b400e8065001e1c7438c93c500ad0086006801d001200840218379004e23c2021c00d003a00847e1402381b243fc316824a8043008400b801d001e149c2978019041e0ea400682830e160024038837900e6037c04c88f120521dbc3b0935f2542170c2b0831d16410086011872d001a000c24c8f9500960064138809907a200845ca4023801a00746fd800d00060de404c8f9480330064007800d0086014402380030045010e00186db126d008e0a1833c803300740068fc3003a003400c93db000609e40018140803300340078c7f00062a4412b837e801b010c011800d018e005a006c28300320d9c011801d00120034116401980460004003800f0e160074004822d0032405c258807b225d015e0018c308047008c02b40438046000c5044023802e006613889ad038e0064138807918ce052200cc27100c20a0c1388a6304720dba007c00f0086008c4238043001e054c0118009003208b4041807d05f601bc138806b135a5642037c0090086003c116801d0006015c7ca80c701760032035c0430012003c1168083004601f417d80190582054c132800304e226b417890950d16080caa089d71c3e3ecc109805f00d21f7412c880f19a23ffa034c00320da096472b40198086054c004800f0a3600648568281003a08b439993c50406019600180f5251d017e72b895b1c7d015e0018e46809f0d8c000404380460e440078031009e003c021801d025e499c9c684b0809f005c007804300460d8c36f885f029e013c0328057000624b402f80c7059a32341e940578506008c1c8800f0f16007411f87711b72127402b806b124901960018025064e1544496404f801e217c0118363002e000c032804f004a0c9c2a88e4680cb003c00184db2b0e016e0638e46809f003c42f80432aca16842cd801700121b7c3c5807d010604bc11982c3191e10e419f85eb0df203044d289ac8087008c1c8800f0f16007463c89790e5e383437b801503722a5c2584023801e00740278017008e01e4021805b018e06ec003872b0e52487c258802302a614fc38d405b809e005c00780092b0e4c6c0a9805111e2257202bc09d0141008e00489731c6d003e004822d00b6008c0078153003a000c004808300ca2cb406383c9202e1dbc3b08de726be009c10792d300ad01960018e4700ca016c011800f003a00240378331247e01a2037c05b0046003c1b7406982a609c4041837d06620ce411b8337135a08cc0fd817502a609cc0ee84c90d7e066c4a7406580b6008c00780031c8e0dbc19893c50029016e0078153003a000c03e808303de016c0068e4700ca09c41e193c5077a1774735801480cb01f40a980030012391c0b584b104e20bb467b400d83de020c03e817f02a6000c004800d02d60194aa084b12b3e509c67b80810bc604fc680841b14ea372a032c0070286293202dc02306ce000400e800f02a6019402d9427222244ba032c4b1278a44ba02dc3670012405c19886e50029) (q (ReplayFast.packedGroup 4 0x2340118025009201c41d48073000a23ec01880f1078617642ee860f0e120bd402c88f923ea0a0c6dc800700c1001600292df002a3af4152828300f50096011802511f601648fa80050802231c77c80e8804b008c47d8029004a47fc47c800508960b048fa88c7018e163c01c84b1190e0a0c02a8f74804b008c16088fb089600946ae81fb02a600ec34793770932039c041807d06fa1c6c3ad80a502363692014d5650045009667b80d70962321a011c02326820b0401180d705961f7c4198045001601c401280eb167e46d47cd8ee70456025462692ff0096321c0148035224a536c019808a804b009427d836900b10096011802b0046014c69084b10582035c0058025008607542d088e101b214b44f48fd922762d8452a40258016005401e80590032391c012804100bd00f600a8c5f001d00ae00585a102f5008e005807100460ea4039802b000e050c1e8800f216e1c747ca402b80464f1402c802300620a0c03883a900e6002c17a836300aa0182011c44b001600ac02c80110032003c03793cd004600f47ec8047047a00340634047802200649e6806f03f2011c00582c106d20a7ca0f80c7064e02543bc841907ea05440368f2b190e09340bc84d5207100f6160807101b203dc7a7836905d2031c01e806d049a1c7481240238032) (ReplayFast.packedGroup 3 0xc004805b04590006013803700020014035870b000e01440278031005900160108001001e0014005852f0039002e013802f047a009c0288a76800b009c01b8001004e00bc11e802700a2006a000c027006e002c0fc802100de00240068017001e031c0a5801f000200c4012926f1c86018424f8023000a0be40f8823128ed0006013800d018e013c03c926f0002052200fc02704f2393c0278028800f0994003401b84ca007a00cc019003500c6132807a80570b0401f402984ca0152012c2650ee10006155800080470ba4000401585820dc2002c0051ecd001e0a980210479001600b808d008600143728067000b))) (q (ReplayFast.packedGroup 2 0x1e001800f0032001c0b381b502aa01c42c84007805e000c0078007004e0394297852714ee31345f840078006003c00c8001212a466c18d80270fb62c92001c027000200340018005a3fe0054008802b012e015a001c027001a146c00c802f00250006013800123ea009c0009565006e47fc026802900a2) (q (ReplayFast.packedGroup 1 0x60138001001e1c2c001823d0fb600b2000c007004e00340028000800f000c013800d0a36003c00c801d0386041400d40038042009c003800323e9) (ReplayFast.packedGroup 0 0x84000800303a1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34145 : (runProg 6 (evenMask 217) (s34145,get4 s34145 0) p34145).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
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
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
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
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h40 h62 h74 h76 h82 h84 h86 h88 h92 h104 h106 h116 h126
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34145 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3559,(R Z7411 u92 92),(R u1 Z3 1)⟩,⟨(R u79 Z794 79),Z4878,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1833,Z5954,Z1833,Z1833⟩,⟨(R u49 Z2547 49),(R (R Z6867 u40 40) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3735,(R (R (R Z7645 u40 40) u92 92) u104 104),(R u84 Z177 84)⟩,⟨Z1181,Z5421,Z1181,Z1181⟩,⟨(R Z1976 u104 104),(R Z6176 u82 82),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u127 Z2837 127),(R Z6998 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4045 u62 62) u126 126),Z7761,(R u88 Z393 88)⟩,⟨Z1356,Z5588,Z1356,Z1356⟩,⟨Z2218,(R Z6456 u92 92),Z2218,Z2218⟩,⟨(R u127 Z3057 127),(R Z7132 u74 74),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z678,(R Z4660 u106 106),Z678,Z678⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5755,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2359,(R (R Z6652 u40 40) u104 104),Z2359,Z2359⟩,⟨(R u63 Z3272 63),(R (R Z7237 u82 82) u92 92),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3616,(R (R Z7446 u40 40) u104 104),(R u65 Z26 65)⟩,⟨(R u84 Z950 84),Z5092,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1873,(R Z6018 u116 116),Z1873,Z1873⟩,⟨(R u113 Z2633 113),(R Z6899 u74 74),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3769,(R Z7677 u92 92),(R u65 Z237 65)⟩,⟨Z1259,(R Z5489 u106 106),Z1259,Z1259⟩,⟨Z2084,(R (R (R Z6208 u40 40) u82 82) u104 104),Z2084,Z2084⟩,⟨(R u88 Z2889 88),Z7032,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z477,(R (R Z4419 u62 62) u126 126),(R Z7794 u116 116),Z477⟩,⟨(R (R Z1415 u12 12) u20 20),Z5639,(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨Z2245,Z6526,Z2245,Z2245⟩,⟨Z3094,(R (R (R Z7156 u40 40) u74 74) u104 104),Z3094,Z3094⟩⟩,⟨⟨Z711,(R (R Z4718 u62 62) u126 126),Z711,Z711⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5779,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2400 u106 106) u126 126),Z6723,(R (R Z2400 u106 106) u126 126),(R (R Z2400 u106 106) u126 126)⟩,⟨Z3326,(R Z7257 u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3651,(R Z7486 u116 116),(R u1 Z43 1)⟩,⟨(R Z1071 u86 86),Z5146,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1918,Z6070,Z1918,Z1918⟩,⟨(R u113 Z2727 113),Z6930,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z295,Z3830,(R (R Z7713 u40 40) u104 104),Z295⟩,⟨Z1288,(R (R Z5531 u62 62) u126 126),Z1288,Z1288⟩,⟨(R Z2134 u106 106),(R Z6304 u92 92),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2953 113),(R (R (R Z7061 u40 40) u74 74) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z550 79),Z4506,(R (R Z7826 u40 40) u104 104),(R u79 Z550 79)⟩,⟨Z1493,(R (R Z5707 u62 62) u126 126),Z1493,Z1493⟩,⟨Z2285,(R (R Z6575 u40 40) u104 104),Z2285,Z2285⟩,⟨(R u127 Z3163 127),(R Z7173 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4815,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1761,(R (R Z5816 u62 62) u126 126),Z1761,Z1761⟩,⟨Z2496,(R (R (R Z6757 u40 40) u82 82) u104 104),Z2496,Z2496⟩,⟨Z3417,(R Z7281 u82 82),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3697,(R (R Z7612 u40 40) u104 104),(R u65 Z117 65)⟩,⟨(R (R u22 Z1099 22) u24 24),Z5166,(R (R u22 Z1099 22) u24 24),(R (R u22 Z1099 22) u24 24)⟩,⟨(R Z1948 u40 40),(R Z6118 u74 74),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2774 u62 62),(R (R (R Z6975 u40 40) u92 92) u104 104),(R Z2774 u62 62),(R Z2774 u62 62)⟩⟩,⟨⟨(R u79 Z341 79),Z3866,Z7735,(R u79 Z341 79)⟩,⟨Z1305,(R (R Z5550 u62 62) u126 126),Z1305,Z1305⟩,⟨Z2151,(R Z6404 u92 92),Z2151,Z2151⟩,⟨(R (R Z3012 u106 106) u126 126),(R Z7103 u74 74),(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩⟩,⟨⟨(R u15 Z622 15),Z4560,Z7845,(R u15 Z622 15)⟩,⟨(R u22 Z1517 22),(R Z5732 u106 106),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨Z2330,(R (R Z6630 u40 40) u104 104),Z2330,Z2330⟩,⟨(R u127 Z3250 127),(R Z7217 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4851,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1808,(R (R (R Z5846 u62 62) u106 106) u126 126),Z1808,Z1808⟩,⟨(R u113 Z2529 113),Z6833,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3496,Z7348,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3579,(R Z7424 u92 92),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4885 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1844 u40 40),Z5978,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u49 Z2551 49),Z6873,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z3745,(R Z7651 u92 92),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u88 Z1217 88),Z5441,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2001 u40 40),(R (R Z6188 u82 82) u92 92),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2847 127),Z7004,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4174,(R Z7766 u116 116),(R u1 Z414 1)⟩,⟨Z1381,Z5600,Z1381,Z1381⟩,⟨Z2225,(R (R (R Z6467 u40 40) u92 92) u104 104),Z2225,Z2225⟩,⟨Z3068,(R Z7136 u74 74),Z3068,Z3068⟩⟩,⟨⟨Z689,(R (R (R Z4670 u62 62) u106 106) u126 126),Z689,Z689⟩,⟨(R Z1628 u24 24),(R (R Z5760 u62 62) u126 126),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2369 u62 62),Z6668,(R Z2369 u62 62),(R Z2369 u62 62)⟩,⟨(R u127 Z3296 127),(R Z7244 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3620,(R (R Z7454 u40 40) u104 104),(R u65 Z30 65)⟩,⟨Z969,Z5107,Z969,Z969⟩,⟨Z1893,Z6028,Z1893,Z1893⟩,⟨(R Z2645 u116 116),(R (R Z6905 u82 82) u92 92),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z247,Z3793,(R (R Z7686 u92 92) u116 116),Z247⟩,⟨Z1265,(R (R Z5505 u62 62) u126 126),Z1265,Z1265⟩,⟨Z2093,(R (R Z6222 u82 82) u116 116),Z2093,Z2093⟩,⟨(R u49 Z2917 49),(R (R Z7038 u74 74) u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z482 u12 12),Z4430,(R (R (R Z7800 u40 40) u104 104) u116 116),(R Z482 u12 12)⟩,⟨Z1452,(R (R Z5652 u62 62) u126 126),Z1452,Z1452⟩,⟨Z2253,(R (R Z6542 u40 40) u104 104),Z2253,Z2253⟩,⟨Z3100,(R (R Z7160 u74 74) u116 116),Z3100,Z3100⟩⟩,⟨⟨(R Z718 u74 74),(R (R Z4726 u62 62) u126 126),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1712,(R (R Z5785 u62 62) u126 126),Z1712,Z1712⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6731 u74 74) u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3352,(R Z7264 u82 82),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3663,(R Z7576 u92 92),(R u65 Z65 65)⟩,⟨(R u22 Z1081 22),(R Z5150 u106 106),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z1923,Z6078,Z1923,Z1923⟩,⟨(R u113 Z2738 113),(R (R Z6939 u40 40) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z299 u86 86),Z3842,(R (R Z7717 u40 40) u104 104),(R Z299 u86 86)⟩,⟨Z1292,(R Z5535 u106 106),Z1292,Z1292⟩,⟨Z2139,Z6318,Z2139,Z2139⟩,⟨Z2965,(R (R Z7070 u74 74) u92 92),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z557 79),Z4514,(R (R (R Z7830 u40 40) u104 104) u116 116),(R u79 Z557 79)⟩,⟨Z1497,Z5711,Z1497,Z1497⟩,⟨(R Z2289 u106 106),(R Z6590 u116 116),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3175 u126 126),(R Z7189 u82 82),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u79 Z743 79),Z4821,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1770,(R Z5820 u106 106),Z1770,Z1770⟩,⟨(R Z2504 u104 104),(R (R Z6761 u82 82) u116 116),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3455,(R Z7286 u82 82),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3704,(R (R Z7617 u40 40) u104 104),(R u65 Z128 65)⟩,⟨(R Z1151 u24 24),(R Z5174 u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z1957,(R Z6130 u74 74),Z1957,Z1957⟩,⟨(R (R Z2801 u86 86) u126 126),(R Z6980 u92 92),(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩⟩,⟨⟨Z349,Z3881,(R (R Z7749 u40 40) u104 104),Z349⟩,⟨Z1321,Z5561,Z1321,Z1321⟩,⟨Z2155,Z6416,Z2155,Z2155⟩,⟨(R (R Z3016 u106 106) u126 126),(R (R Z7108 u74 74) u92 92),(R (R Z3016 u106 106) u126 126),(R (R Z3016 u106 106) u126 126)⟩⟩,⟨⟨(R u15 Z634 15),Z4578,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1538,Z5739,Z1538,Z1538⟩,⟨Z2342,(R (R Z6636 u40 40) u104 104),Z2342,Z2342⟩,⟨(R u127 Z3254 127),(R Z7222 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4857,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1813,(R (R (R Z5851 u62 62) u106 106) u126 126),Z1813,Z1813⟩,⟨(R u113 Z2534 113),(R (R Z6841 u40 40) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3506,Z7361,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3587,(R Z7433 u92 92),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4892,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1859,Z5994,Z1859,Z1859⟩,⟨(R (R Z2593 u82 82) u116 116),Z6883,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩⟩,⟨⟨(R u1 Z201 1),Z3758,(R Z7665 u92 92),(R u1 Z201 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5462,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2019,(R Z6196 u82 82),Z2019,Z2019⟩,⟨Z2855,(R (R Z7017 u40 40) u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z446 65),Z4340,(R (R Z7776 u40 40) u104 104),(R u65 Z446 65)⟩,⟨(R Z1389 u92 92),Z5605,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2236,(R (R Z6482 u92 92) u116 116),Z2236,Z2236⟩,⟨Z3079,(R (R Z7142 u74 74) u116 116),Z3079,Z3079⟩⟩,⟨⟨Z693,Z4688,Z693,Z693⟩,⟨(R u88 Z1646 88),(R Z5769 u106 106),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2378,(R Z6702 u116 116),Z2378,Z2378⟩,⟨(R u127 Z3300 127),(R Z7249 u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨Z35,Z3637,(R (R Z7470 u40 40) u104 104),Z35⟩,⟨(R u22 Z1025 22),Z5112,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1899,Z6042,Z1899,Z1899⟩,⟨(R Z2670 u20 20),(R Z6912 u82 82),(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨Z275,Z3800,Z7691,Z275⟩,⟨Z1273,Z5510,Z1273,Z1273⟩,⟨Z2107,(R Z6232 u82 82),Z2107,Z2107⟩,⟨(R u49 Z2930 49),(R (R (R (R Z7046 u40 40) u74 74) u82 82) u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z512,Z4458,(R (R Z7818 u40 40) u104 104),Z512⟩,⟨Z1478,(R (R Z5662 u62 62) u126 126),Z1478,Z1478⟩,⟨Z2263,Z6548,Z2263,Z2263⟩,⟨(R Z3120 u92 92),(R (R Z7164 u74 74) u116 116),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R Z722 u74 74),Z4754,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1736,(R Z5796 u106 106),Z1736,Z1736⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6744 u74 74),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3393,(R (R (R Z7272 u40 40) u82 82) u104 104),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3670,Z7584,(R u1 Z89 1)⟩,⟨(R u22 Z1085 22),Z5155,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z1931,(R Z6090 u116 116),Z1931,Z1931⟩,⟨(R u113 Z2745 113),Z6945,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3849,(R Z7724 u116 116),(R u15 Z308 15)⟩,⟨Z1297,(R (R Z5541 u62 62) u126 126),Z1297,Z1297⟩,⟨Z2143,Z6326,Z2143,Z2143⟩,⟨(R Z2986 u62 62),(R Z7078 u74 74),(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨(R u76 (R Z613 u74 74) 76),Z4538,Z7835,(R u76 (R Z613 u74 74) 76)⟩,⟨(R u22 Z1502 22),Z5715,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2304,(R (R Z6603 u40 40) u104 104),Z2304,Z2304⟩,⟨(R u63 Z3235 63),(R (R (R Z7195 u40 40) u82 82) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4828,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1788,Z5829,Z1788,Z1788⟩,⟨(R u49 Z2514 49),Z6782,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3462,(R (R Z7290 u82 82) u116 116),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z141,Z3719,(R Z7633 u92 92),Z141⟩,⟨(R u88 Z1158 88),Z5179,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1967,(R (R (R Z6143 u40 40) u74 74) u104 104),Z1967,Z1967⟩,⟨(R (R Z2805 u86 86) u126 126),Z6988,(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z3971 u62 62) u126 126),(R (R Z7753 u40 40) u104 104),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R (R Z1338 u74 74) u82 82) u92 92),(R (R (R Z5571 u62 62) u106 106) u126 126),(R (R (R Z1338 u74 74) u82 82) u92 92),(R (R (R Z1338 u74 74) u82 82) u92 92)⟩,⟨Z2191,Z6426,Z2191,Z2191⟩,⟨(R u63 Z3025 63),(R (R Z7116 u74 74) u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4618 u62 62) u126 126),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1551 u86 86) u126 126),Z5744,(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨Z2347,(R (R (R Z6643 u40 40) u104 104) u116 116),Z2347,Z2347⟩,⟨(R u127 Z3258 127),(R Z7226 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4861 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1818,(R (R Z5859 u62 62) u126 126),Z1818,Z1818⟩,⟨(R u113 Z2538 113),Z6847,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3528,(R (R Z7377 u40 40) u104 104),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3596,Z7440,(R u65 Z22 65)⟩,⟨(R Z940 u20 20),(R (R Z4900 u62 62) u126 126),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1868 u116 116),(R (R Z6004 u40 40) u104 104),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u49 Z2598 49),(R Z6890 u74 74),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3762,(R (R (R (R Z7670 u40 40) u92 92) u104 104) u116 116),(R u65 Z226 65)⟩,⟨Z1236,Z5467,Z1236,Z1236⟩,⟨(R Z2027 u104 104),(R Z6204 u82 82),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7021 u40 40) u104 104),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4368 u62 62) u126 126),(R (R Z7780 u40 40) u104 104),(R u65 Z452 65)⟩,⟨Z1395,Z5615,Z1395,Z1395⟩,⟨Z2241,(R Z6492 u92 92),Z2241,Z2241⟩,⟨Z3087,(R (R (R Z7152 u40 40) u74 74) u104 104),Z3087,Z3087⟩⟩,⟨⟨Z697,(R (R Z4706 u62 62) u126 126),Z697,Z697⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5773 u62 62) u106 106) u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2396 u106 106),(R Z6714 u82 82),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3319,(R Z7253 u82 82),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3644,Z7474,(R u1 Z39 1)⟩,⟨Z1064,Z5136,Z1064,Z1064⟩,⟨Z1906,Z6058,Z1906,Z1906⟩,⟨Z2700,Z6917,Z2700,Z2700⟩⟩,⟨⟨Z286,Z3823,Z7695,Z286⟩,⟨Z1283,Z5518,Z1283,Z1283⟩,⟨Z2128,(R (R Z6267 u40 40) u104 104),Z2128,Z2128⟩,⟨(R u113 Z2943 113),(R (R (R Z7050 u74 74) u82 82) u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4482,(R (R Z7822 u40 40) u104 104),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1482,(R (R (R Z5692 u62 62) u106 106) u126 126),Z1482,Z1482⟩,⟨(R u76 Z2275 76),Z6564,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3124,(R Z7168 u74 74),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4767 u62 62) u126 126),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1754,Z5805,Z1754,Z1754⟩,⟨(R Z2478 u40 40),(R Z6753 u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3399,(R (R (R Z7276 u40 40) u82 82) u104 104),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3683,Z7595,(R u1 Z100 1)⟩,⟨(R u22 Z1095 22),Z5160,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z1941,(R (R Z6102 u74 74) u82 82),Z1941,Z1941⟩,⟨(R u22 Z2757 22),Z6970,(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R u15 Z318 15),Z3860,Z7729,(R u15 Z318 15)⟩,⟨Z1301,Z5545,Z1301,Z1301⟩,⟨Z2147,Z6342,Z2147,Z2147⟩,⟨(R Z2990 u62 62),(R Z7097 u74 74),(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u92 92),Z4548,Z7839,(R (R u76 (R Z617 u74 74) 76) u92 92)⟩,⟨(R u22 Z1508 22),Z5726,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2326,Z6622,Z2326,Z2326⟩,⟨(R u63 Z3244 63),(R (R Z7199 u82 82) u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4837 u62 62) u126 126),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1797,(R (R Z5837 u62 62) u126 126),Z1797,Z1797⟩,⟨(R u113 Z2525 113),(R (R (R Z6822 u40 40) u92 92) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3489,(R Z7295 u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3725,(R (R Z7640 u92 92) u116 116),(R (R Z166 u12 12) u20 20)⟩,⟨(R u88 Z1165 88),(R (R Z5191 u62 62) u126 126),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z1971 u104 104),(R Z6166 u74 74),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u63 Z2814 63),Z6992,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u88 Z382 88),Z4028,Z7757,(R u88 Z382 88)⟩,⟨Z1343,Z5581,Z1343,Z1343⟩,⟨Z2211,Z6448,Z2211,Z2211⟩,⟨(R u127 Z3049 127),(R Z7124 u74 74),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4642,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5750,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2352,(R (R Z6647 u40 40) u104 104),Z2352,Z2352⟩,⟨(R u127 Z3263 127),(R (R Z7233 u82 82) u92 92),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z4867 u62 62) u126 126),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1826,(R (R Z5868 u62 62) u126 126),Z1826,Z1826⟩,⟨(R u49 Z2543 49),(R (R Z6863 u40 40) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3542,(R (R Z7381 u40 40) u104 104),Z3542,Z3542⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3561,Z7412,(R u1 Z5 1)⟩,⟨Z811,Z4879,Z811,Z811⟩,⟨Z1834,(R Z5958 u74 74),Z1834,Z1834⟩,⟨(R u49 Z2548 49),(R (R Z6868 u40 40) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3737,(R Z7646 u92 92),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z5430 u62 62) u126 126),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z1977,(R Z6182 u82 82),Z1977,Z1977⟩,⟨(R u127 Z2840 127),Z6999,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4046 u62 62) u126 126),Z7762,(R u88 Z396 88)⟩,⟨Z1357,(R Z5591 u106 106),Z1357,Z1357⟩,⟨Z2219,(R Z6458 u92 92),Z2219,Z2219⟩,⟨(R u127 Z3061 127),(R Z7133 u74 74),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z680,(R Z4662 u106 106),Z680,Z680⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5756,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2361,Z6656,Z2361,Z2361⟩,⟨(R u63 Z3273 63),(R Z7238 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3617,Z7448,(R u65 Z27 65)⟩,⟨(R u84 Z951 84),(R (R Z5101 u62 62) u126 126),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1885,(R Z6019 u116 116),Z1885,Z1885⟩,⟨(R u113 Z2634 113),(R Z6901 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3771,(R Z7683 u92 92),(R u65 Z238 65)⟩,⟨Z1260,(R (R (R Z5493 u62 62) u106 106) u126 126),Z1260,Z1260⟩,⟨Z2086,(R Z6210 u82 82),Z2086,Z2086⟩,⟨(R u88 Z2900 88),Z7033,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z478,(R (R Z4420 u62 62) u126 126),(R (R Z7797 u40 40) u104 104),Z478⟩,⟨(R (R Z1418 u12 12) u20 20),Z5648,(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨Z2247,Z6534,Z2247,Z2247⟩,⟨Z3095,(R (R (R Z7157 u40 40) u74 74) u104 104),Z3095,Z3095⟩⟩,⟨⟨Z712,(R (R Z4720 u62 62) u126 126),Z712,Z712⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5781,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6724 u40 40) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3327,(R (R (R Z7258 u40 40) u82 82) u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3654,(R Z7567 u92 92),(R u1 Z44 1)⟩,⟨(R Z1072 u86 86),(R (R Z5147 u62 62) u126 126),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1919,(R (R Z6074 u40 40) u104 104),Z1919,Z1919⟩,⟨(R u113 Z2731 113),(R Z6934 u92 92),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z296 u86 86),Z3831,(R (R Z7714 u40 40) u104 104),(R Z296 u86 86)⟩,⟨Z1289,Z5532,Z1289,Z1289⟩,⟨Z2135,Z6306,Z2135,Z2135⟩,⟨(R u113 Z2955 113),(R Z7062 u74 74),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z551 79),Z4508,(R (R (R Z7827 u40 40) u104 104) u116 116),(R u79 Z551 79)⟩,⟨Z1494,Z5708,Z1494,Z1494⟩,⟨(R u76 Z2286 76),(R (R Z6576 u40 40) u104 104),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u127 Z3164 127),(R Z7178 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4816,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1762 u106 106),(R Z5817 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2501 u104 104),(R Z6758 u82 82),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3418,(R Z7282 u82 82),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3699,(R (R Z7614 u40 40) u104 104),(R u65 Z118 65)⟩,⟨(R (R u22 Z1100 22) u24 24),Z5167,(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R Z1950 u40 40),(R (R Z6122 u74 74) u92 92),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2782,(R Z6977 u92 92),Z2782,Z2782⟩⟩,⟨⟨(R u79 Z343 79),Z3868,Z7737,(R u79 Z343 79)⟩,⟨Z1306,Z5555,Z1306,Z1306⟩,⟨Z2152,Z6406,Z2152,Z2152⟩,⟨(R Z3013 u126 126),(R (R Z7104 u74 74) u116 116),(R Z3013 u126 126),(R Z3013 u126 126)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4564 u106 106),(R Z7846 u116 116),(R u15 Z630 15)⟩,⟨Z1527,(R Z5735 u106 106),Z1527,Z1527⟩,⟨Z2338,(R (R Z6631 u40 40) u104 104),Z2338,Z2338⟩,⟨(R u127 Z3251 127),(R Z7218 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4852 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1809,(R Z5847 u106 106),Z1809,Z1809⟩,⟨(R u113 Z2530 113),(R Z6836 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3498,Z7349,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3581,(R (R (R Z7427 u40 40) u92 92) u104 104),(R u1 Z10 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4886 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1846,(R Z5982 u92 92),Z1846,Z1846⟩,⟨(R u113 Z2572 113),(R Z6878 u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3746,(R (R (R Z7653 u40 40) u92 92) u104 104),(R u84 Z186 84)⟩,⟨(R u88 Z1218 88),(R (R Z5442 u62 62) u126 126),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2002 u40 40),(R Z6190 u82 82),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2849 127),(R Z7006 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4186 u62 62) u126 126),(R Z7767 u116 116),(R u1 Z415 1)⟩,⟨Z1382,(R Z5601 u106 106),Z1382,Z1382⟩,⟨Z2229,(R (R (R Z6468 u40 40) u92 92) u104 104),Z2229,Z2229⟩,⟨Z3071,(R (R (R Z7138 u40 40) u74 74) u104 104),Z3071,Z3071⟩⟩,⟨⟨Z690,(R (R (R Z4672 u62 62) u106 106) u126 126),Z690,Z690⟩,⟨Z1629,Z5766,Z1629,Z1629⟩,⟨Z2370,Z6672,Z2370,Z2370⟩,⟨(R u127 Z3297 127),(R (R Z7245 u82 82) u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3632,(R (R Z7461 u40 40) u104 104),(R u65 Z31 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z5108 u106 106),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1894,(R Z6030 u74 74),Z1894,Z1894⟩,⟨Z2655,(R Z6906 u82 82),Z2655,Z2655⟩⟩,⟨⟨(R u22 Z261 22),Z3794,(R Z7687 u92 92),(R u22 Z261 22)⟩,⟨Z1267,(R (R Z5507 u62 62) u126 126),Z1267,Z1267⟩,⟨Z2102,(R Z6226 u82 82),Z2102,Z2102⟩,⟨(R u49 Z2920 49),(R (R (R Z7041 u74 74) u82 82) u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z483 u12 12),Z4440,(R (R Z7801 u40 40) u104 104),(R Z483 u12 12)⟩,⟨Z1468,Z5653,Z1468,Z1468⟩,⟨Z2254,(R (R Z6543 u40 40) u104 104),Z2254,Z2254⟩,⟨Z3109,(R Z7161 u74 74),Z3109,Z3109⟩⟩,⟨⟨(R Z719 u74 74),(R (R Z4728 u62 62) u126 126),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1723,Z5786,Z1723,Z1723⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6738 u74 74),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3357,(R (R (R Z7265 u40 40) u82 82) u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3665,(R Z7577 u92 92),(R u65 Z68 65)⟩,⟨(R u22 Z1082 22),Z5151,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z1924,Z6080,Z1924,Z1924⟩,⟨(R u113 Z2739 113),Z6941,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z300,Z3843,Z7719,Z300⟩,⟨Z1293,Z5536,Z1293,Z1293⟩,⟨Z2140,Z6320,Z2140,Z2140⟩,⟨Z2968,(R Z7072 u74 74),Z2968,Z2968⟩⟩,⟨⟨(R u76 Z600 76),Z4516,(R (R (R Z7831 u40 40) u104 104) u116 116),(R u76 Z600 76)⟩,⟨Z1499,Z5712,Z1499,Z1499⟩,⟨Z2295,Z6598,Z2295,Z2295⟩,⟨(R u63 Z3232 63),(R (R Z7190 u82 82) u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4823,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1782,(R Z5821 u106 106),Z1782,Z1782⟩,⟨(R Z2505 u104 104),(R Z6762 u82 82),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3456,(R (R Z7287 u82 82) u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3706,Z7619,(R u65 Z129 65)⟩,⟨(R Z1153 u24 24),(R Z5175 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1958,(R Z6134 u74 74),Z1958,Z1958⟩,⟨(R Z2802 u86 86),(R Z6981 u92 92),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨Z353,Z3882,(R (R Z7750 u40 40) u104 104),Z353⟩,⟨(R (R (R Z1335 u74 74) u82 82) u92 92),(R (R Z5565 u62 62) u126 126),(R (R (R Z1335 u74 74) u82 82) u92 92),(R (R (R Z1335 u74 74) u82 82) u92 92)⟩,⟨Z2156,(R (R Z6422 u40 40) u104 104),Z2156,Z2156⟩,⟨(R (R Z3017 u106 106) u126 126),(R (R (R (R Z7111 u40 40) u74 74) u92 92) u104 104),(R (R Z3017 u106 106) u126 126),(R (R Z3017 u106 106) u126 126)⟩⟩,⟨⟨(R u79 Z645 79),Z4580,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1547 u86 86),Z5740,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2343,(R (R Z6639 u40 40) u104 104),Z2343,Z2343⟩,⟨(R u127 Z3255 127),(R Z7223 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4858 u62 62) u126 126),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1814,(R (R (R Z5852 u62 62) u106 106) u126 126),Z1814,Z1814⟩,⟨(R u113 Z2535 113),Z6842,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3517,(R (R Z7363 u40 40) u104 104),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,Z7434,(R u65 Z19 65)⟩,⟨(R Z888 u20 20),(R (R Z4893 u62 62) u126 126),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5998,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2594,(R (R Z6884 u74 74) u82 82),Z2594,Z2594⟩⟩,⟨⟨(R u1 Z213 1),Z3759,(R (R (R Z7667 u40 40) u92 92) u104 104),(R u1 Z213 1)⟩,⟨(R u88 Z1228 88),(R (R Z5463 u62 62) u126 126),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2022,(R Z6198 u82 82),Z2022,Z2022⟩,⟨Z2859,(R (R Z7018 u40 40) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4365 u62 62) u126 126),(R (R Z7777 u40 40) u104 104),(R u65 Z447 65)⟩,⟨(R Z1390 u92 92),Z5606,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2237,(R Z6486 u92 92),Z2237,Z2237⟩,⟨Z3084,(R Z7143 u74 74),Z3084,Z3084⟩⟩,⟨⟨Z694,(R (R Z4692 u62 62) u126 126),Z694,Z694⟩,⟨(R u88 Z1647 88),(R Z5770 u106 106),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2383,Z6710,Z2383,Z2383⟩,⟨(R Z3316 u126 126),(R (R (R Z7250 u40 40) u82 82) u104 104),(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3639,(R (R (R Z7471 u40 40) u104 104) u116 116),(R u1 Z36 1)⟩,⟨Z1037,(R (R Z5114 u62 62) u126 126),Z1037,Z1037⟩,⟨Z1900,Z6050,Z1900,Z1900⟩,⟨(R Z2671 u20 20),(R Z6913 u82 82),(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨Z277,Z3810,Z7692,Z277⟩,⟨Z1274,Z5511,Z1274,Z1274⟩,⟨Z2108,(R Z6248 u92 92),Z2108,Z2108⟩,⟨(R u49 Z2932 49),(R (R Z7047 u74 74) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z524 15),Z4462,(R (R Z7819 u40 40) u104 104),(R u15 Z524 15)⟩,⟨Z1479,(R Z5665 u106 106),Z1479,Z1479⟩,⟨(R Z2264 u12 12),Z6550,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R (R Z3121 u92 92) u116 116),(R Z7165 u74 74),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R Z723 u74 74),Z4758,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1737,(R Z5797 u106 106),Z1737,Z1737⟩,⟨Z2454,(R Z6746 u74 74),Z2454,Z2454⟩,⟨Z3394,(R (R (R Z7273 u40 40) u82 82) u104 104),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3672,Z7587,(R u1 Z90 1)⟩,⟨(R u22 Z1086 22),(R (R Z5156 u62 62) u126 126),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z1932,Z6094,Z1932,Z1932⟩,⟨Z2750,Z6960,Z2750,Z2750⟩⟩,⟨⟨(R u15 Z309 15),Z3854,Z7725,(R u15 Z309 15)⟩,⟨Z1298,Z5542,Z1298,Z1298⟩,⟨Z2144,Z6328,Z2144,Z2144⟩,⟨(R Z2987 u62 62),(R Z7080 u74 74),(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u92 92),Z4542,Z7836,(R (R u76 (R Z614 u74 74) 76) u92 92)⟩,⟨Z1503,(R (R Z5716 u62 62) u126 126),Z1503,Z1503⟩,⟨Z2312,(R (R Z6604 u40 40) u104 104),Z2312,Z2312⟩,⟨(R u63 Z3237 63),(R Z7196 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4832,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1789,Z5832,Z1789,Z1789⟩,⟨(R u49 Z2515 49),(R (R Z6786 u40 40) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3464,(R (R Z7291 u82 82) u116 116),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3721,(R (R (R Z7636 u40 40) u92 92) u104 104),(R (R Z162 u12 12) u20 20)⟩,⟨(R u88 Z1159 88),Z5183,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1968,(R (R (R Z6144 u40 40) u74 74) u104 104),Z1968,Z1968⟩,⟨Z2806,(R Z6989 u116 116),Z2806,Z2806⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4008,Z7754,(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1339 u74 74) u82 82),Z5573,(R (R Z1339 u74 74) u82 82),(R (R Z1339 u74 74) u82 82)⟩,⟨Z2197,Z6428,Z2197,Z2197⟩,⟨(R u63 Z3037 63),(R (R Z7117 u74 74) u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4620 u62 62) u126 126),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1552 u86 86) u126 126),Z5745,(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨Z2348,(R (R (R Z6644 u40 40) u104 104) u116 116),Z2348,Z2348⟩,⟨(R u127 Z3259 127),(R (R Z7227 u82 82) u92 92),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4862,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1820,Z5860,Z1820,Z1820⟩,⟨(R u113 Z2540 113),(R (R Z6849 u40 40) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3531,(R (R Z7378 u40 40) u104 104),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,(R Z7441 u116 116),(R u65 Z23 65)⟩,⟨(R Z941 u20 20),Z4901,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1869 u104 104) u116 116),Z6006,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u49 Z2609 49),(R Z6891 u74 74),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3763,(R (R (R Z7671 u40 40) u92 92) u104 104),(R u65 Z227 65)⟩,⟨Z1247,Z5469,Z1247,Z1247⟩,⟨(R Z2028 u104 104),(R (R (R Z6205 u40 40) u82 82) u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7028 u116 116),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R Z455 u74 74),Z4390,(R (R Z7781 u40 40) u104 104),(R Z455 u74 74)⟩,⟨Z1398,(R (R Z5616 u62 62) u126 126),Z1398,Z1398⟩,⟨Z2242,Z6494,Z2242,Z2242⟩,⟨Z3089,(R (R (R Z7153 u40 40) u74 74) u104 104),Z3089,Z3089⟩⟩,⟨⟨Z705,(R (R Z4708 u62 62) u126 126),Z705,Z705⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5775,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2397 u106 106) u126 126),Z6720,(R (R Z2397 u106 106) u126 126),(R (R Z2397 u106 106) u126 126)⟩,⟨Z3320,(R (R Z7254 u82 82) u116 116),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3645,Z7481,(R u1 Z40 1)⟩,⟨Z1065,(R (R Z5137 u62 62) u126 126),Z1065,Z1065⟩,⟨Z1911,Z6062,Z1911,Z1911⟩,⟨(R u49 Z2706 49),Z6921,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z288,Z3826,Z7696,Z288⟩,⟨Z1285,(R (R Z5520 u62 62) u126 126),Z1285,Z1285⟩,⟨(R Z2130 u106 106),(R (R Z6268 u40 40) u104 104),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2946 113),(R (R Z7051 u74 74) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4484,(R (R Z7823 u40 40) u104 104),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1490,Z5702,Z1490,Z1490⟩,⟨Z2276,Z6566,Z2276,Z2276⟩,⟨(R u63 Z3137 63),(R Z7169 u74 74),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4803,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1757,(R (R Z5810 u62 62) u126 126),Z1757,Z1757⟩,⟨(R Z2479 u40 40),(R Z6754 u82 82),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3410,(R (R (R Z7277 u40 40) u82 82) u104 104),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3684,Z7596,(R u1 Z104 1)⟩,⟨(R u22 Z1096 22),Z5161,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1942,(R (R Z6104 u74 74) u82 82),Z1942,Z1942⟩,⟨(R u22 Z2763 22),(R Z6971 u92 92),(R u22 Z2763 22),(R u22 Z2763 22)⟩⟩,⟨⟨(R u15 Z320 15),Z3861,(R Z7730 u116 116),(R u15 Z320 15)⟩,⟨Z1302,Z5546,Z1302,Z1302⟩,⟨Z2148,Z6346,Z2148,Z2148⟩,⟨(R Z2991 u62 62),(R Z7098 u74 74),(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨Z618,(R (R Z4550 u62 62) u126 126),(R Z7840 u116 116),Z618⟩,⟨(R u22 Z1511 22),Z5729,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2327,Z6626,Z2327,Z2327⟩,⟨(R u63 Z3247 63),(R Z7201 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4839,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1798,(R Z5839 u106 106),Z1798,Z1798⟩,⟨(R u113 Z2526 113),Z6829,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3491,Z7296,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z3726,(R Z7641 u92 92),(R (R Z167 u12 12) u20 20)⟩,⟨Z1167,(R (R Z5192 u62 62) u126 126),Z1167,Z1167⟩,⟨(R Z1972 u104 104),(R Z6168 u74 74),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u63 Z2815 63),(R (R Z6994 u40 40) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u88 Z385 88),Z4034,Z7758,(R u88 Z385 88)⟩,⟨Z1344,(R (R Z5583 u62 62) u126 126),Z1344,Z1344⟩,⟨Z2212,(R Z6450 u92 92),Z2212,Z2212⟩,⟨(R u127 Z3050 127),(R Z7128 u74 74),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4646 u62 62) u126 126),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5751 u62 62) u126 126),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2353,(R (R Z6648 u40 40) u104 104),Z2353,Z2353⟩,⟨(R u63 Z3269 63),(R (R Z7234 u82 82) u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4869 u106 106),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1827,(R (R Z5870 u62 62) u126 126),Z1827,Z1827⟩,⟨(R u49 Z2544 49),(R (R Z6864 u40 40) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3543,(R (R Z7382 u40 40) u104 104),Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3572,Z7422,(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4881,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1838,(R Z5962 u82 82),Z1838,Z1838⟩,⟨(R u49 Z2549 49),Z6870,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u76 Z182 76),Z3739,(R Z7648 u92 92),(R u76 Z182 76)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5432,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z1989,(R Z6184 u82 82),Z1989,Z1989⟩,⟨(R u127 Z2841 127),Z7000,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4047 u62 62) u126 126),(R Z7763 u116 116),(R Z401 u104 104)⟩,⟨Z1361,Z5595,Z1361,Z1361⟩,⟨Z2223,(R Z6460 u92 92),Z2223,Z2223⟩,⟨(R u127 Z3062 127),(R (R Z7134 u74 74) u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z684,(R Z4664 u106 106),Z684,Z684⟩,⟨Z1606,Z5757,Z1606,Z1606⟩,⟨Z2363,(R Z6662 u116 116),Z2363,Z2363⟩,⟨(R u63 Z3274 63),(R (R (R Z7241 u40 40) u82 82) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3618,(R Z7450 u116 116),(R u65 Z28 65)⟩,⟨(R u84 Z952 84),Z5102,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1887,Z6022,Z1887,Z1887⟩,⟨(R u113 Z2635 113),(R Z6902 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3773,(R Z7684 u92 92),(R u65 Z239 65)⟩,⟨Z1262,(R (R Z5498 u62 62) u126 126),Z1262,Z1262⟩,⟨Z2089,(R Z6212 u82 82),Z2089,Z2089⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7034 u116 116),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R Z480 u12 12),Z4422,(R (R Z7798 u40 40) u104 104),(R Z480 u12 12)⟩,⟨(R (R Z1420 u12 12) u20 20),(R (R Z5649 u62 62) u126 126),(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨Z2248,Z6536,Z2248,Z2248⟩,⟨Z3096,(R Z7158 u74 74),Z3096,Z3096⟩⟩,⟨⟨Z713,Z4722,Z713,Z713⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5782 u62 62) u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6727,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3328,(R Z7261 u82 82),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3658,(R (R (R Z7571 u40 40) u92 92) u104 104),(R u1 Z45 1)⟩,⟨(R Z1074 u86 86),Z5148,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1920,(R (R Z6075 u40 40) u104 104),Z1920,Z1920⟩,⟨(R u113 Z2732 113),Z6935,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z297 u86 86),Z3832,(R (R (R Z7715 u40 40) u104 104) u116 116),(R Z297 u86 86)⟩,⟨Z1290,Z5533,Z1290,Z1290⟩,⟨Z2137,Z6310,Z2137,Z2137⟩,⟨(R u113 Z2956 113),(R (R Z7065 u74 74) u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4510 u62 62) u126 126),(R (R Z7828 u40 40) u104 104),(R u79 Z555 79)⟩,⟨Z1495,Z5709,Z1495,Z1495⟩,⟨(R u76 Z2287 76),Z6578,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u127 Z3165 127),(R (R (R Z7181 u40 40) u82 82) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4817,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1763 u106 106),(R Z5818 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2502 u104 104),(R Z6759 u82 82),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3420,(R (R Z7284 u82 82) u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3701,(R (R (R Z7615 u40 40) u104 104) u116 116),(R u65 Z126 65)⟩,⟨Z1129,Z5168,Z1129,Z1129⟩,⟨Z1955,(R (R Z6124 u74 74) u92 92),Z1955,Z1955⟩,⟨Z2791,(R Z6978 u92 92),Z2791,Z2791⟩⟩,⟨⟨(R u79 Z344 79),Z3875,(R (R Z7741 u40 40) u104 104),(R u79 Z344 79)⟩,⟨Z1307,(R (R Z5558 u62 62) u126 126),Z1307,Z1307⟩,⟨Z2153,Z6410,Z2153,Z2153⟩,⟨(R (R Z3014 u106 106) u126 126),(R Z7105 u74 74),(R (R Z3014 u106 106) u126 126),(R (R Z3014 u106 106) u126 126)⟩⟩,⟨⟨(R u15 Z631 15),Z4568,Z7848,(R u15 Z631 15)⟩,⟨Z1529,(R Z5736 u106 106),Z1529,Z1529⟩,⟨Z2340,(R (R Z6632 u40 40) u104 104),Z2340,Z2340⟩,⟨(R u127 Z3252 127),(R Z7219 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4853,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1810,(R Z5848 u106 106),Z1810,Z1810⟩,⟨(R u113 Z2531 113),Z6837,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3500,(R (R Z7355 u40 40) u104 104),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3582,(R Z7430 u92 92),(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4887 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1848,Z5990,Z1848,Z1848⟩,⟨(R u113 Z2573 113),Z6880,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3747,(R (R (R Z7660 u40 40) u92 92) u104 104),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z5453 u62 62) u126 126),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2015,(R Z6192 u82 82),Z2015,Z2015⟩,⟨(R u127 Z2850 127),(R (R Z7009 u40 40) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4188 u62 62) u126 126),Z7768,(R u1 Z426 1)⟩,⟨Z1387,Z5602,Z1387,Z1387⟩,⟨Z2230,(R Z6472 u92 92),Z2230,Z2230⟩,⟨Z3073,(R Z7139 u74 74),Z3073,Z3073⟩⟩,⟨⟨Z691,Z4676,Z691,Z691⟩,⟨(R Z1630 u24 24),(R (R Z5767 u62 62) u126 126),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2373 u62 62),Z6688,(R Z2373 u62 62),(R Z2373 u62 62)⟩,⟨(R u127 Z3298 127),(R Z7246 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3633,(R (R Z7468 u40 40) u104 104),(R u65 Z32 65)⟩,⟨(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116),Z5110,(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116),(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116)⟩,⟨Z1896,(R Z6034 u82 82),Z1896,Z1896⟩,⟨Z2664,(R Z6907 u82 82),Z2664,Z2664⟩⟩,⟨⟨(R u22 Z263 22),Z3797,Z7688,(R u22 Z263 22)⟩,⟨Z1268,(R (R Z5508 u62 62) u126 126),Z1268,Z1268⟩,⟨Z2104,(R Z6228 u82 82),Z2104,Z2104⟩,⟨(R u49 Z2921 49),(R (R Z7043 u74 74) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z484,(R Z4442 u106 106),(R (R Z7802 u40 40) u104 104),Z484⟩,⟨Z1470,Z5655,Z1470,Z1470⟩,⟨Z2256,(R (R Z6544 u40 40) u104 104),Z2256,Z2256⟩,⟨(R Z3118 u116 116),(R Z7162 u74 74),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R Z720 u74 74),(R (R Z4730 u62 62) u126 126),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1733,(R (R Z5787 u62 62) u126 126),Z1733,Z1733⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z6741 u40 40) u74 74) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3359,(R Z7268 u82 82),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3666,(R (R Z7581 u40 40) u104 104),(R (R Z87 u74 74) u82 82)⟩,⟨(R u22 Z1083 22),Z5152,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z1929,Z6082,Z1929,Z1929⟩,⟨(R u113 Z2743 113),Z6942,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3847,(R Z7720 u116 116),(R u15 Z302 15)⟩,⟨Z1295,Z5538,Z1295,Z1295⟩,⟨Z2141,(R (R Z6322 u40 40) u104 104),Z2141,Z2141⟩,⟨Z2979,(R Z7073 u74 74),Z2979,Z2979⟩⟩,⟨⟨(R u76 Z609 76),Z4524,(R (R Z7832 u40 40) u104 104),(R u76 Z609 76)⟩,⟨Z1500,Z5713,Z1500,Z1500⟩,⟨Z2300,Z6600,Z2300,Z2300⟩,⟨(R u63 Z3233 63),(R Z7191 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4825 u62 62) u126 126),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1786,(R (R (R Z5822 u62 62) u106 106) u126 126),Z1786,Z1786⟩,⟨(R u49 Z2509 49),(R (R Z6772 u40 40) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3458,(R Z7288 u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3713,Z7625,(R u65 Z130 65)⟩,⟨(R Z1154 u24 24),(R (R (R Z5177 u62 62) u106 106) u126 126),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1959,(R Z6136 u74 74),Z1959,Z1959⟩,⟨(R (R Z2803 u86 86) u126 126),(R (R Z6985 u40 40) u104 104),(R (R Z2803 u86 86) u126 126),(R (R Z2803 u86 86) u126 126)⟩⟩,⟨⟨(R Z374 u24 24),Z3885,(R (R (R Z7751 u40 40) u104 104) u116 116),(R Z374 u24 24)⟩,⟨(R (R Z1336 u82 82) u92 92),(R Z5567 u106 106),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2157,(R (R Z6423 u40 40) u104 104),Z2157,Z2157⟩,⟨Z3018,(R (R Z7112 u74 74) u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z646 79),Z4584,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1548 u86 86) u126 126),Z5741,(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨Z2344,(R (R Z6640 u40 40) u104 104),Z2344,Z2344⟩,⟨(R u127 Z3256 127),(R (R Z7224 u82 82) u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4859,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1815,Z5853,Z1815,Z1815⟩,⟨(R u113 Z2536 113),Z6844,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3525,Z7369,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,(R (R Z7437 u40 40) u104 104),(R u65 Z20 65)⟩,⟨Z917,Z4896,Z917,Z917⟩,⟨(R Z1866 u104 104),(R (R Z6002 u40 40) u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u49 Z2596 49),(R Z6886 u74 74),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3760,(R (R (R Z7668 u40 40) u92 92) u104 104),(R u65 Z221 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5465,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2024 u104 104),(R Z6200 u82 82),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2870,(R (R (R Z7019 u40 40) u104 104) u116 116),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4366 u62 62) u126 126),(R (R Z7778 u40 40) u104 104),(R u65 Z449 65)⟩,⟨(R Z1392 u92 92),(R (R Z5607 u62 62) u126 126),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2238,(R Z6488 u92 92),Z2238,Z2238⟩,⟨Z3085,(R Z7144 u74 74),Z3085,Z3085⟩⟩,⟨⟨Z695,Z4694,Z695,Z695⟩,⟨(R Z1655 u92 92),(R Z5771 u106 106),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2389,Z6712,Z2389,Z2389⟩,⟨Z3317,(R Z7251 u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3641,(R (R Z7472 u40 40) u104 104),(R u1 Z37 1)⟩,⟨Z1049,Z5127,Z1049,Z1049⟩,⟨Z1901,(R Z6054 u92 92),Z1901,Z1901⟩,⟨(R Z2672 u20 20),(R (R Z6914 u82 82) u116 116),(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨Z282,Z3811,Z7693,Z282⟩,⟨Z1280,(R Z5514 u106 106),Z1280,Z1280⟩,⟨Z2122,Z6256,Z2122,Z2122⟩,⟨Z2935,(R (R Z7048 u74 74) u82 82),Z2935,Z2935⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4466 u62 62) u126 126),(R (R (R Z7820 u40 40) u104 104) u116 116),(R u15 Z525 15)⟩,⟨Z1480,Z5670,Z1480,Z1480⟩,⟨Z2273,(R Z6558 u116 116),Z2273,Z2273⟩,⟨(R (R Z3122 u92 92) u116 116),(R Z7166 u74 74),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4761 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1750,(R (R (R Z5801 u62 62) u106 106) u126 126),Z1750,Z1750⟩,⟨(R Z2475 u40 40),(R Z6747 u74 74),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3395,(R (R (R Z7274 u40 40) u82 82) u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3680,(R (R Z7590 u40 40) u104 104),(R u1 Z91 1)⟩,⟨(R u22 Z1093 22),(R Z5158 u106 106),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z1933,Z6096,Z1933,Z1933⟩,⟨Z2753,(R (R Z6964 u40 40) u104 104),Z2753,Z2753⟩⟩,⟨⟨(R u15 Z314 15),Z3855,Z7726,(R u15 Z314 15)⟩,⟨Z1299,Z5543,Z1299,Z1299⟩,⟨Z2145,Z6334,Z2145,Z2145⟩,⟨(R Z2988 u62 62),(R Z7081 u74 74),(R Z2988 u62 62),(R Z2988 u62 62)⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u92 92),Z4544,(R Z7837 u116 116),(R (R u76 (R Z615 u74 74) 76) u92 92)⟩,⟨(R u22 Z1505 22),(R (R Z5724 u62 62) u126 126),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2318,Z6608,Z2318,Z2318⟩,⟨(R u63 Z3238 63),(R Z7197 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4835,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1791,Z5835,Z1791,Z1791⟩,⟨(R u49 Z2518 49),Z6791,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3465,(R Z7292 u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3722,(R Z7638 u92 92),(R Z164 u20 20)⟩,⟨(R u88 Z1161 88),(R (R Z5186 u62 62) u126 126),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1969,(R (R Z6158 u74 74) u116 116),Z1969,Z1969⟩,⟨(R u63 Z2808 63),Z6990,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4012,Z7755,(R (R Z378 u24 24) u40 40)⟩,⟨(R (R (R Z1340 u74 74) u82 82) u92 92),(R (R Z5576 u62 62) u126 126),(R (R (R Z1340 u74 74) u82 82) u92 92),(R (R (R Z1340 u74 74) u82 82) u92 92)⟩,⟨Z2198,Z6434,Z2198,Z2198⟩,⟨Z3042,(R (R (R Z7121 u40 40) u74 74) u104 104),Z3042,Z3042⟩⟩,⟨⟨(R u79 Z657 79),Z4634,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5748,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2349,(R (R Z6645 u40 40) u104 104),Z2349,Z2349⟩,⟨(R u127 Z3260 127),(R (R Z7228 u82 82) u92 92),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4864,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1821,(R (R Z5865 u62 62) u126 126),Z1821,Z1821⟩,⟨Z2541,Z6852,Z2541,Z2541⟩,⟨Z3536,(R (R Z7379 u40 40) u104 104),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3614,Z7442,(R u65 Z24 65)⟩,⟨(R u84 Z948 84),(R (R Z4902 u62 62) u126 126),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1870 u104 104) u116 116),Z6008,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u49 Z2610 49),(R (R (R Z6894 u40 40) u74 74) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3764,(R (R (R Z7672 u40 40) u92 92) u104 104),(R u65 Z232 65)⟩,⟨Z1254,Z5471,Z1254,Z1254⟩,⟨Z2029,(R (R (R Z6206 u40 40) u82 82) u104 104),Z2029,Z2029⟩,⟨(R (R Z2884 u24 24) u40 40),Z7029,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z466,(R (R Z4417 u62 62) u126 126),Z7783,Z466⟩,⟨Z1401,(R Z5636 u106 106),Z1401,Z1401⟩,⟨Z2243,(R (R Z6506 u40 40) u104 104),Z2243,Z2243⟩,⟨Z3091,(R (R (R Z7154 u40 40) u74 74) u104 104),Z3091,Z3091⟩⟩,⟨⟨Z706,Z4710,Z706,Z706⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5777,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2398 u126 126),Z6721,(R Z2398 u126 126),(R Z2398 u126 126)⟩,⟨Z3324,(R Z7255 u82 82),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3647,Z7484,(R u1 Z41 1)⟩,⟨Z1069,Z5138,Z1069,Z1069⟩,⟨Z1912,Z6064,Z1912,Z1912⟩,⟨(R u49 Z2707 49),(R (R Z6925 u40 40) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z291,Z3828,(R (R Z7698 u40 40) u104 104),Z291⟩,⟨Z1286,Z5522,Z1286,Z1286⟩,⟨(R Z2131 u106 106),Z6292,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2947 113),(R (R Z7052 u74 74) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4498,(R (R (R Z7824 u40 40) u104 104) u116 116),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1491,(R (R Z5704 u62 62) u126 126),Z1491,Z1491⟩,⟨(R u76 Z2277 76),Z6568,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u63 Z3140 63),(R (R Z7170 u74 74) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4812 u62 62) u126 126),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1759 u106 106),Z5812,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2492,(R Z6755 u82 82),Z2492,Z2492⟩,⟨Z3412,(R Z7279 u82 82),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3686,(R (R Z7598 u40 40) u104 104),(R u65 Z115 65)⟩,⟨(R (R u22 Z1097 22) u24 24),(R (R Z5164 u62 62) u126 126),(R (R u22 Z1097 22) u24 24),(R (R u22 Z1097 22) u24 24)⟩,⟨Z1943,(R Z6108 u74 74),Z1943,Z1943⟩,⟨(R u22 Z2766 22),(R Z6972 u92 92),(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨(R u79 Z335 79),Z3863,(R Z7731 u116 116),(R u79 Z335 79)⟩,⟨Z1303,Z5547,Z1303,Z1303⟩,⟨Z2149,Z6348,Z2149,Z2149⟩,⟨Z2995,(R (R (R Z7100 u40 40) u74 74) u104 104),Z2995,Z2995⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4552 u62 62) u126 126),(R Z7841 u116 116),(R u15 Z620 15)⟩,⟨Z1512,Z5730,Z1512,Z1512⟩,⟨Z2328,Z6628,Z2328,Z2328⟩,⟨(R u127 Z3248 127),(R (R Z7215 u82 82) u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4848 u62 62) u126 126),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1799,(R Z5841 u106 106),Z1799,Z1799⟩,⟨(R u113 Z2527 113),Z6830,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3493,Z7305,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),Z3729,(R Z7642 u92 92),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1168,Z5418,Z1168,Z1168⟩,⟨(R Z1973 u104 104),(R Z6172 u82 82),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u63 Z2826 63),Z6996,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z390,Z4042,Z7759,Z390⟩,⟨Z1349,(R (R Z5585 u62 62) u126 126),Z1349,Z1349⟩,⟨Z2214,(R Z6452 u92 92),Z2214,Z2214⟩,⟨(R u127 Z3051 127),(R (R (R Z7130 u40 40) u74 74) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z669,(R (R Z4648 u62 62) u126 126),Z669,Z669⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5752 u62 62) u126 126),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2355,(R (R Z6650 u40 40) u104 104),Z2355,Z2355⟩,⟨(R u63 Z3270 63),(R (R (R Z7235 u82 82) u92 92) u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z792 79),Z4874,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1828,(R (R Z5871 u62 62) u126 126),Z1828,Z1828⟩,⟨(R u49 Z2545 49),(R (R Z6865 u40 40) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3553,Z7387,Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3575,(R Z7423 u92 92),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4882 u62 62) u126 126),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1843 u40 40),Z5970,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u49 Z2550 49),Z6872,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3742,(R Z7650 u92 92),(R u84 Z183 84)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5436 u106 106),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R Z1999 u40 40),(R (R Z6186 u82 82) u92 92),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u127 Z2846 127),(R (R Z7002 u40 40) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z406,(R (R Z4048 u62 62) u126 126),Z7765,Z406⟩,⟨Z1364,Z5598,Z1364,Z1364⟩,⟨Z2224,(R (R (R Z6466 u40 40) u92 92) u104 104),Z2224,Z2224⟩,⟨(R u127 Z3063 127),(R Z7135 u74 74),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z688,(R Z4668 u106 106),Z688,Z688⟩,⟨(R Z1627 u24 24),Z5759,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2366,Z6666,Z2366,Z2366⟩,⟨(R u127 Z3295 127),(R Z7243 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3619,Z7451,(R u65 Z29 65)⟩,⟨(R u84 Z953 84),Z5105,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z1892,Z6026,Z1892,Z1892⟩,⟨(R u113 Z2636 113),(R Z6904 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z244,Z3774,(R (R Z7685 u92 92) u116 116),Z244⟩,⟨Z1264,Z5504,Z1264,Z1264⟩,⟨Z2090,(R Z6220 u82 82),Z2090,Z2090⟩,⟨Z2912,(R Z7035 u116 116),Z2912,Z2912⟩⟩,⟨⟨(R Z481 u12 12),Z4426,(R (R Z7799 u40 40) u104 104),(R Z481 u12 12)⟩,⟨Z1447,Z5650,Z1447,Z1447⟩,⟨Z2250,(R (R Z6541 u40 40) u104 104),Z2250,Z2250⟩,⟨Z3097,(R Z7159 u74 74),Z3097,Z3097⟩⟩,⟨⟨Z717,Z4724,Z717,Z717⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5784,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6729,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3351,(R Z7263 u82 82),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3661,(R Z7574 u92 92),(R u65 Z62 65)⟩,⟨Z1075,Z5149,Z1075,Z1075⟩,⟨Z1922,(R (R Z6076 u40 40) u104 104),Z1922,Z1922⟩,⟨(R u113 Z2733 113),Z6936,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z298 u86 86),Z3837,(R (R Z7716 u40 40) u104 104),(R Z298 u86 86)⟩,⟨Z1291,Z5534,Z1291,Z1291⟩,⟨Z2138,Z6314,Z2138,Z2138⟩,⟨(R u113 Z2958 113),(R Z7067 u74 74),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4512 u62 62) u126 126),(R (R Z7829 u40 40) u104 104),(R u79 Z556 79)⟩,⟨Z1496,(R Z5710 u106 106),Z1496,Z1496⟩,⟨(R u76 Z2288 76),Z6580,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u127 Z3166 127),(R Z7186 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4819 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1765,(R Z5819 u106 106),Z1765,Z1765⟩,⟨Z2503,(R Z6760 u82 82),Z2503,Z2503⟩,⟨Z3452,(R Z7285 u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3703,(R (R Z7616 u40 40) u104 104),(R u65 Z127 65)⟩,⟨(R Z1150 u24 24),(R Z5172 u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z1956,(R Z6128 u74 74),Z1956,Z1956⟩,⟨(R Z2800 u126 126),(R (R Z6979 u92 92) u116 116),(R Z2800 u126 126),(R Z2800 u126 126)⟩⟩,⟨⟨(R u79 Z346 79),Z3880,(R (R Z7748 u40 40) u104 104),(R u79 Z346 79)⟩,⟨Z1308,(R Z5559 u106 106),Z1308,Z1308⟩,⟨Z2154,Z6414,Z2154,Z2154⟩,⟨(R Z3015 u106 106),(R (R Z7107 u74 74) u92 92),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u15 Z632 15),Z4576,(R Z7852 u116 116),(R u15 Z632 15)⟩,⟨Z1532,(R (R (R Z5737 u62 62) u106 106) u126 126),Z1532,Z1532⟩,⟨Z2341,(R (R Z6635 u40 40) u104 104),Z2341,Z2341⟩,⟨(R u127 Z3253 127),(R (R (R Z7220 u40 40) u82 82) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4856,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1812,(R (R (R Z5849 u62 62) u106 106) u126 126),Z1812,Z1812⟩,⟨(R u113 Z2533 113),Z6839,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3505,Z7356,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3585,(R Z7432 u92 92),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z4888 u62 62) u106 106) u126 126),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1853,Z5992,Z1853,Z1853⟩,⟨(R u113 Z2575 113),(R Z6881 u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z194,Z3756,(R Z7663 u92 92),Z194⟩,⟨(R u88 (R u84 Z1226 84) 88),Z5454,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2016,(R Z6194 u82 82),Z2016,Z2016⟩,⟨(R u127 Z2852 127),(R (R Z7016 u40 40) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z429,Z4332,(R (R Z7769 u40 40) u104 104),Z429⟩,⟨(R Z1388 u92 92),Z5604,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2235,(R Z6478 u92 92),Z2235,Z2235⟩,⟨Z3075,(R Z7140 u74 74),Z3075,Z3075⟩⟩,⟨⟨Z692,Z4680,Z692,Z692⟩,⟨(R Z1631 u24 24),(R Z5768 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2376,(R Z6690 u116 116),Z2376,Z2376⟩,⟨(R u127 Z3299 127),(R Z7247 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3635,(R (R Z7469 u40 40) u104 104),(R u65 Z34 65)⟩,⟨Z1023,Z5111,Z1023,Z1023⟩,⟨Z1897,(R Z6036 u82 82),Z1897,Z1897⟩,⟨(R Z2669 u20 20),(R (R (R Z6910 u40 40) u82 82) u104 104),(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u22 Z267 22),Z3799,(R (R Z7690 u40 40) u104 104),(R u22 Z267 22)⟩,⟨Z1271,Z5509,Z1271,Z1271⟩,⟨Z2105,(R Z6230 u82 82),Z2105,Z2105⟩,⟨(R u49 Z2927 49),(R (R Z7044 u74 74) u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z485 u12 12),Z4446,(R Z7815 u116 116),(R Z485 u12 12)⟩,⟨Z1471,Z5661,Z1471,Z1471⟩,⟨Z2259,Z6546,Z2259,Z2259⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z7163 u74 74),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨Z721,(R (R Z4732 u62 62) u126 126),Z721,Z721⟩,⟨Z1735,(R (R Z5788 u62 62) u126 126),Z1735,Z1735⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6742 u74 74),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3392,(R Z7270 u82 82),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z88,Z3668,Z7583,Z88⟩,⟨(R u22 Z1084 22),Z5153,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z1930,Z6086,Z1930,Z1930⟩,⟨(R u113 Z2744 113),(R Z6943 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3848,Z7723,(R u15 Z305 15)⟩,⟨Z1296,Z5539,Z1296,Z1296⟩,⟨Z2142,(R (R Z6323 u40 40) u104 104),Z2142,Z2142⟩,⟨Z2981,(R (R (R Z7075 u40 40) u74 74) u104 104),Z2981,Z2981⟩⟩,⟨⟨(R (R u76 (R Z612 u74 74) 76) u92 92),Z4532,Z7833,(R (R u76 (R Z612 u74 74) 76) u92 92)⟩,⟨Z1501,Z5714,Z1501,Z1501⟩,⟨Z2303,(R (R Z6602 u40 40) u104 104),Z2303,Z2303⟩,⟨(R u63 Z3234 63),(R Z7192 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4827,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1787,Z5828,Z1787,Z1787⟩,⟨(R u49 Z2511 49),(R Z6781 u92 92),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3460,(R Z7289 u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z139,Z3718,(R Z7631 u116 116),Z139⟩,⟨(R u88 Z1156 88),Z5178,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1960,(R (R (R Z6142 u40 40) u74 74) u104 104),Z1960,Z1960⟩,⟨(R (R Z2804 u86 86) u126 126),Z6987,(R (R Z2804 u86 86) u126 126),(R (R Z2804 u86 86) u126 126)⟩⟩,⟨⟨(R Z375 u40 40),Z3886,(R (R Z7752 u40 40) u104 104),(R Z375 u40 40)⟩,⟨(R (R Z1337 u74 74) u92 92),(R Z5569 u106 106),(R (R Z1337 u74 74) u92 92),(R (R Z1337 u74 74) u92 92)⟩,⟨Z2189,(R (R Z6424 u40 40) u104 104),Z2189,Z2189⟩,⟨(R u63 Z3024 63),(R (R Z7114 u74 74) u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4588 u62 62) u126 126),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1550 u86 86) u126 126),(R (R Z5742 u62 62) u126 126),(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨Z2345,(R (R (R Z6642 u40 40) u104 104) u116 116),Z2345,Z2345⟩,⟨(R u127 Z3257 127),(R Z7225 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4860,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1817,Z5858,Z1817,Z1817⟩,⟨(R u113 Z2537 113),Z6846,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3527,(R (R Z7370 u40 40) u104 104),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3595,Z7439,(R u65 Z21 65)⟩,⟨(R Z939 u20 20),(R (R Z4897 u62 62) u126 126),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z6003 u40 40) u104 104),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u49 Z2597 49),(R (R Z6889 u74 74) u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3761,(R (R (R Z7669 u40 40) u92 92) u104 104),(R u65 Z225 65)⟩,⟨Z1235,(R Z5466 u106 106),Z1235,Z1235⟩,⟨(R Z2025 u104 104),(R Z6202 u82 82),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2881 u24 24),(R (R Z7020 u40 40) u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4367 u62 62) u126 126),(R (R (R Z7779 u40 40) u104 104) u116 116),(R u65 Z450 65)⟩,⟨Z1393,Z5614,Z1393,Z1393⟩,⟨Z2240,(R Z6490 u92 92),Z2240,Z2240⟩,⟨Z3086,(R (R (R Z7145 u40 40) u74 74) u104 104),Z3086,Z3086⟩⟩,⟨⟨Z696,Z4702,Z696,Z696⟩,⟨Z1659,(R Z5772 u106 106),Z1659,Z1659⟩,⟨(R (R Z2395 u106 106) u126 126),(R Z6713 u74 74),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨Z3318,(R Z7252 u82 82),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3642,(R (R Z7473 u40 40) u104 104),(R u1 Z38 1)⟩,⟨Z1063,Z5128,Z1063,Z1063⟩,⟨Z1905,(R Z6056 u92 92),Z1905,Z1905⟩,⟨(R Z2673 u20 20),(R Z6916 u82 82),(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨Z284,Z3813,(R Z7694 u116 116),Z284⟩,⟨Z1282,Z5517,Z1282,Z1282⟩,⟨Z2125,(R (R Z6266 u40 40) u104 104),Z2125,Z2125⟩,⟨(R u113 Z2940 113),(R (R Z7049 u74 74) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4468 u62 62) u126 126),(R (R Z7821 u40 40) u104 104),(R u15 Z531 15)⟩,⟨Z1481,(R (R Z5671 u62 62) u126 126),Z1481,Z1481⟩,⟨Z2274,Z6562,Z2274,Z2274⟩,⟨(R (R Z3123 u92 92) u116 116),(R (R Z7167 u74 74) u116 116),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z727 15),Z4766,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1751,Z5803,Z1751,Z1751⟩,⟨Z2477,(R Z6749 u82 82),Z2477,Z2477⟩,⟨Z3397,(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3682,Z7591,(R u1 Z92 1)⟩,⟨(R u22 Z1094 22),Z5159,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z1934,Z6098,Z1934,Z1934⟩,⟨Z2756,Z6966,Z2756,Z2756⟩⟩,⟨⟨(R u15 Z315 15),Z3858,(R Z7727 u116 116),(R u15 Z315 15)⟩,⟨Z1300,(R Z5544 u106 106),Z1300,Z1300⟩,⟨Z2146,(R Z6338 u116 116),Z2146,Z2146⟩,⟨Z2989,(R (R Z7095 u74 74) u92 92),Z2989,Z2989⟩⟩,⟨⟨(R (R u76 Z616 76) u92 92),Z4546,Z7838,(R (R u76 Z616 76) u92 92)⟩,⟨Z1506,(R Z5725 u106 106),Z1506,Z1506⟩,⟨Z2319,(R Z6618 u116 116),Z2319,Z2319⟩,⟨(R u63 Z3241 63),(R Z7198 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4836,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1796,(R (R Z5836 u62 62) u126 126),Z1796,Z1796⟩,⟨(R u49 Z2524 49),(R (R Z6811 u40 40) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3488,Z7294,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3724,(R Z7639 u92 92),(R (R Z165 u12 12) u20 20)⟩,⟨(R u88 Z1162 88),(R (R Z5189 u62 62) u126 126),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1970,(R Z6162 u74 74),Z1970,Z1970⟩,⟨(R u63 Z2811 63),Z6991,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4020,(R Z7756 u116 116),(R (R Z379 u24 24) u40 40)⟩,⟨Z1341,(R (R Z5580 u62 62) u126 126),Z1341,Z1341⟩,⟨Z2210,Z6442,Z2210,Z2210⟩,⟨(R u127 Z3045 127),(R Z7122 u74 74),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4638,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5749 u62 62) u126 126),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2350,(R (R Z6646 u40 40) u104 104),Z2350,Z2350⟩,⟨(R u127 Z3261 127),(R (R (R (R Z7231 u40 40) u82 82) u92 92) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4866,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1822,Z5866,Z1822,Z1822⟩,⟨(R u49 Z2542 49),(R (R Z6856 u40 40) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3538,(R (R (R Z7380 u40 40) u104 104) u116 116),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3615,Z7443,(R u65 Z25 65)⟩,⟨(R u84 Z949 84),(R (R Z4903 u62 62) u126 126),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1871,Z6010,Z1871,Z1871⟩,⟨(R u113 Z2632 113),(R Z6896 u74 74),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3765,(R Z7674 u92 92),(R u65 Z233 65)⟩,⟨Z1256,(R (R Z5472 u62 62) u126 126),Z1256,Z1256⟩,⟨Z2083,(R (R (R Z6207 u40 40) u82 82) u104 104),Z2083,Z2083⟩,⟨(R (R Z2885 u24 24) u40 40),Z7030,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z469,(R (R Z4418 u62 62) u126 126),(R Z7791 u116 116),Z469⟩,⟨Z1407,(R (R (R Z5637 u62 62) u106 106) u126 126),Z1407,Z1407⟩,⟨Z2244,(R (R Z6507 u40 40) u104 104),Z2244,Z2244⟩,⟨Z3092,(R (R (R (R Z7155 u40 40) u74 74) u104 104) u116 116),Z3092,Z3092⟩⟩,⟨⟨Z707,Z4716,Z707,Z707⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5778 u62 62) u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2399 u106 106) u126 126),Z6722,(R (R Z2399 u106 106) u126 126),(R (R Z2399 u106 106) u126 126)⟩,⟨Z3325,(R Z7256 u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3649,Z7485,(R u1 Z42 1)⟩,⟨(R Z1070 u86 86),(R Z5141 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1913,Z6066,Z1913,Z1913⟩,⟨(R u49 Z2719 49),Z6927,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3829,(R Z7702 u116 116),(R Z294 u86 86)⟩,⟨Z1287,(R Z5525 u106 106),Z1287,Z1287⟩,⟨(R Z2133 u106 106),Z6298,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2952 113),(R Z7058 u74 74),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4502,(R (R Z7825 u40 40) u104 104),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1492,Z5705,Z1492,Z1492⟩,⟨(R u76 Z2278 76),(R (R Z6574 u40 40) u104 104),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3162 127),(R (R Z7171 u74 74) u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4813,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1760 u106 106),(R (R Z5813 u62 62) u126 126),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2493,(R Z6756 u82 82),Z2493,Z2493⟩,⟨Z3413,(R (R Z7280 u82 82) u116 116),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3688,Z7604,(R u65 Z116 65)⟩,⟨(R (R u22 Z1098 22) u24 24),(R Z5165 u106 106),(R (R u22 Z1098 22) u24 24),(R (R u22 Z1098 22) u24 24)⟩,⟨Z1944,(R Z6110 u74 74),Z1944,Z1944⟩,⟨(R u22 Z2769 22),(R Z6974 u92 92),(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u79 Z340 79),Z3864,(R (R Z7734 u40 40) u104 104),(R u79 Z340 79)⟩,⟨Z1304,Z5548,Z1304,Z1304⟩,⟨Z2150,(R Z6402 u92 92),Z2150,Z2150⟩,⟨Z3006,(R Z7101 u74 74),Z3006,Z3006⟩⟩,⟨⟨(R u15 Z621 15),Z4554,Z7842,(R u15 Z621 15)⟩,⟨(R u22 Z1514 22),(R (R Z5731 u62 62) u126 126),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2329,(R (R Z6629 u40 40) u104 104),Z2329,Z2329⟩,⟨(R u127 Z3249 127),(R Z7216 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4849,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1800,(R Z5843 u106 106),Z1800,Z1800⟩,⟨(R u113 Z2528 113),(R (R Z6832 u40 40) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3495,(R (R (R Z7336 u40 40) u92 92) u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3733,(R Z7644 u92 92),(R u76 Z176 76)⟩,⟨Z1171,Z5420,Z1171,Z1171⟩,⟨(R Z1974 u104 104),(R Z6174 u82 82),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u127 Z2834 127),Z6997,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u88 Z391 88),Z4044,(R Z7760 u116 116),(R u88 Z391 88)⟩,⟨Z1355,(R (R Z5586 u62 62) u126 126),Z1355,Z1355⟩,⟨Z2217,(R Z6454 u92 92),Z2217,Z2217⟩,⟨(R u127 Z3056 127),(R Z7131 u74 74),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z671,(R Z4652 u106 106),Z671,Z671⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5754 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2357,(R (R Z6651 u40 40) u104 104),Z2357,Z2357⟩,⟨(R u63 Z3271 63),(R (R Z7236 u82 82) u92 92),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4875 u62 62) u126 126),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1832,(R (R Z5872 u62 62) u126 126),Z1832,Z1832⟩,⟨(R u49 Z2546 49),(R (R (R Z6866 u40 40) u104 104) u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3555,Z7390,Z3555,Z3555⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34145 ok34145)
