import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s38909 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342661) (lf 7748434241857140441124) (lf 57349)) (node (lf 2214830105) (lf 756690501989793816) (lf 2214830105) (lf 2214830105)) (node (lf 16175079631) (lf 8043744299713359953998) (lf 16175079631) (lf 16175079631)) (node (lf 16175194347) (lf 990899676537126980) (lf 16175194347) (lf 16175194347))) (node (node (lf 79791760605869319544422404) (lf 3342709) (lf 945864778902454320) (lf 79791760605869319544422404)) (node (lf 10994520702000933650442) (lf 10469572636) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14430134471) (lf 1098953083654496264) (lf 14430134471) (lf 14430134471)) (node (lf 16712130791) (lf 7453151213295266594824) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805715085) (lf 107213658587176) (lf 8560280145480326545468) (lf 10805715085)) (node (lf 3825655849) (lf 8043708250025619996712) (lf 3825655849) (lf 3825655849)) (node (lf 139103322218709) (lf 1044916484390510612) (lf 139103322218709) (lf 139103322218709)) (node (lf 17249050845) (lf 8560280116893024223240) (lf 17249050845) (lf 17249050845))) (node (node (lf 12550643867) (lf 1008923977362178134) (lf 12550643867) (lf 12550643867)) (node (lf 97926681115941660810297348) (lf 14227767368) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 120952655151152) (lf 1892455) (lf 1892455)) (node (lf 3326221) (lf 9002956940865608237068) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597587) (lf 3408207) (lf 7453367401470543560740) (lf 1597587)) (node (lf 417827) (lf 1116985074618007576) (lf 417827) (lf 417827)) (node (lf 102158438020456222074355730) (lf 9150666041026793046100) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1657395039200673840) (lf 1004423676470984774) (lf 1657395039200673840) (lf 1657395039200673840))) (node (node (lf 13624254603) (lf 3359103) (lf 9002839868166017318962) (lf 13624254603)) (node (lf 12684927117) (lf 1080949679992668188) (lf 12684927117) (lf 12684927117)) (node (lf 16644833494) (lf 828739303625916428) (lf 16644833494) (lf 16644833494)) (node (lf 13872528070710125199416) (lf 765686706665242632) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14161436819) (lf 13087752250) (lf 8117477228414757322822) (lf 14161436819)) (node (lf 33539064487979) (lf 8855446054063609479208) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827035) (lf 882795693293994020) (lf 1827035) (lf 1827035)) (node (lf 2105591) (lf 7305649320498383061004) (lf 2105591) (lf 2105591))) (node (node (lf 51129237020685) (lf 6420169578360718196752) (lf 51129237020685) (lf 51129237020685)) (node (lf 98531217821735768159698950) (lf 136353669906516) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500754985) (lf 990889780932476978) (lf 66527500754985) (lf 66527500754985)) (node (lf 3391773) (lf 882786895388868628) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221568645) (lf 3359067) (lf 9003056033251550101540) (lf 13221568645)) (node (lf 12282355847) (lf 1116992771199516696) (lf 12282355847) (lf 12282355847)) (node (lf 64327672045651) (lf 1004384089891045384) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315731) (lf 1044950569250971730) (lf 16846315731) (lf 16846315731))) (node (node (lf 86321394720901) (lf 954870333050617872) (lf 7748479288848530505784) (lf 86321394720901)) (node (lf 62125695688721) (lf 7895990182247599030312) (lf 62125695688721) (lf 62125695688721)) (node (lf 9224371956933029675210) (lf 1004423672578670604) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056315) (lf 8560090965708674318344) (lf 2056315) (lf 2056315))) (node (node (lf 116558702747794) (lf 963877534855512118) (lf 116558702747794) (lf 116558702747794)) (node (lf 9224227823600260169882) (lf 8264961095818015064110) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876647) (lf 1098968476817285156) (lf 876647) (lf 876647)) (node (lf 8658067553) (lf 7231925394598193938444) (lf 8658067553) (lf 8658067553))) (node (node (lf 121508719730829) (lf 9297915697060171284496) (lf 121508719730829) (lf 121508719730829)) (node (lf 1477237857281671176) (lf 954863182198407222) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 136905372803241) (lf 1004418177973239864) (lf 136905372803241) (lf 136905372803241)) (node (lf 3162411) (lf 7305757411287486660628) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13355786375) (lf 3342691) (lf 990893079265738800) (lf 13355786375)) (node (lf 57728186064937) (lf 92369446043676) (lf 57728186064937) (lf 57728186064937)) (node (lf 134704470319253) (lf 891817738707189768) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104933028069) (lf 6936606350433440595976) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11745222795) (lf 131954482479128) (lf 8117513249515194957880) (lf 11745222795)) (node (lf 133053122240658) (lf 8264961092519480180776) (lf 133053122240658) (lf 133053122240658)) (node (lf 68725987057749) (lf 1004403881905946644) (lf 68725987057749) (lf 68725987057749)) (node (lf 2072701) (lf 7453367386077380771848) (lf 2072701) (lf 2072701))) (node (node (lf 18143619751945) (lf 131954482479176) (lf 18143619751945) (lf 18143619751945)) (node (lf 1441184869865881632) (lf 102266795671606) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 7852597349) (lf 105015306240048) (lf 7852597349) (lf 7852597349)) (node (lf 3187075) (lf 9002857861673805905932) (lf 3187075) (lf 3187075))) (node (node (lf 1319067) (lf 138548129792016) (lf 1319067) (lf 1319067)) (node (lf 5033730061) (lf 1135020364117164104) (lf 5033730061) (lf 5033730061)) (node (lf 16846250155) (lf 945859282216828988) (lf 16846250155) (lf 16846250155)) (node (lf 3359035) (lf 9002920916466635718676) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 155655) (lf 3260743) (lf 7231952429390097743908) (lf 155655)) (node (lf 2214797329) (lf 954848888546885656) (lf 2214797329) (lf 2214797329)) (node (lf 16107962574) (lf 8265123242996786741326) (lf 16107962574) (lf 16107962574)) (node (lf 16040943823) (lf 1044957722250641476) (lf 16040943823) (lf 16040943823))) (node (node (lf 79174032212100) (lf 3449251) (lf 945866977925742640) (lf 79174032212100)) (node (lf 11745452171) (lf 123155772080156) (lf 11745452171) (lf 11745452171)) (node (lf 14430036119) (lf 1004384090159480844) (lf 14430036119) (lf 14430036119)) (node (lf 16577880247) (lf 9002677715489687502856) (lf 16577880247) (lf 16577880247))) (node (node (lf 1812111379) (lf 1080971124227833896) (lf 7748524331441874059332) (lf 1812111379)) (node (lf 3825541145) (lf 8043735271623384268840) (lf 3825541145) (lf 3825541145)) (node (lf 1135030266232520916) (lf 765702102982148132) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 139104664395965) (lf 666609713886167052) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12550627467) (lf 1080983770423492698) (lf 12550627467) (lf 12550627467)) (node (lf 1026937276495052932) (lf 16107044936) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040927463) (lf 134153237332016) (lf 16040927463) (lf 16040927463)) (node (lf 3522833) (lf 6789140490831622602772) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1409359877) (lf 3162451) (lf 9002893903664964468772) (lf 1409359877)) (node (lf 10773348921001831055364) (lf 1008901980485435416) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 133605361361107) (lf 9298167937122211463254) (lf 133605361361107) (lf 133605361361107)) (node (lf 2105585) (lf 1098987173548294214) (lf 2105585) (lf 2105585))) (node (node (lf 13624369291) (lf 3506559) (lf 8117450195821876772914) (lf 13624369291)) (node (lf 103365502861452) (lf 8265069172313467502620) (lf 103365502861452) (lf 103365502861452)) (node (lf 67626072694859) (lf 882810539720867852) (lf 67626072694859) (lf 67626072694859)) (node (lf 16712130793) (lf 9002776794681489833992) (lf 16712130793) (lf 16712130793))) (node (node (lf 15944596496389) (lf 14228676692) (lf 9003002008747719229510) (lf 15944596496389)) (node (lf 103916399648923) (lf 9298239969427482083368) (lf 103916399648923) (lf 103916399648923)) (node (lf 1585337444088922204) (lf 1004411579561197604) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2056439) (lf 8560027917512914272268) (lf 2056439) (lf 2056439))) (node (node (lf 85837127663781805736280076) (lf 8264843985735028801552) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1035945575865442498) (lf 136353804124246) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 66528037642313) (lf 1098983324385181746) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408159) (lf 1044916484390125588) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11074183301) (lf 3539291) (lf 8560172049193664806954) (lf 11074183301)) (node (lf 126456052433064) (lf 136347495497752) (lf 126456052433064) (lf 126456052433064)) (node (lf 64327135158293) (lf 860280996443275272) (lf 64327135158293) (lf 64327135158293)) (node (lf 2007157) (lf 1044956072647655516) (lf 2007157) (lf 2007157))) (node (node (lf 702640716170477700) (lf 1080971122617221136) (lf 7305793459875714990136) (lf 702640716170477700)) (node (lf 11216124826914795094032) (lf 100066832859176) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9224371956382669815962) (lf 1098955282677751820) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255266875) (lf 7305739390291907379208) (lf 8255266875) (lf 8255266875))) (node (node (lf 1237015) (lf 1116999922186387510) (lf 1237015) (lf 1237015)) (node (lf 68723570860061) (lf 1080959575597318190) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892581) (lf 882810541734133802) (lf 1892581) (lf 1892581)) (node (lf 1056889) (lf 7231952416195958210572) (lf 1056889) (lf 1056889))) (node (node (lf 8117414157133615939724) (lf 7895990169053459496976) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 5302214667) (lf 9298167919530025418806) (lf 5302214667) (lf 5302214667)) (node (lf 1117024664621465768) (lf 1044940129259290680) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3457327) (lf 8560136008302017871892) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13355901063) (lf 3309929) (lf 891816085010481200) (lf 13355901063)) (node (lf 12416524453) (lf 7895963154052764991516) (lf 12416524453) (lf 12416524453)) (node (lf 16443416773) (lf 909801897895477256) (lf 16443416773) (lf 16443416773)) (node (lf 9298276040563618513108) (lf 7748263089678137262088) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 13892968591) (lf 13087506460) (lf 9003056044246666379320) (lf 13892968591)) (node (lf 1396180759429439538) (lf 7896044225443127574568) (lf 1396180759429439538) (lf 1396180759429439538)) (node (lf 68725987057693) (lf 1004410478975811604) (lf 68725987057693) (lf 68725987057693)) (node (lf 14020102025499227619420) (lf 9002893888271801679880) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10330320810210796666888) (lf 963883583041880142) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1441222253261226016) (lf 123157516910646) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 7852564517) (lf 122607894986800) (lf 7852564517) (lf 7852564517)) (node (lf 3293443) (lf 8560172032700990390284) (lf 3293443) (lf 3293443))) (node (node (lf 1826977) (lf 1008885487811231760) (lf 1826977) (lf 1826977)) (node (lf 182525104832524) (lf 1135023662652096584) (lf 182525104832524) (lf 182525104832524)) (node (lf 2072811) (lf 1044938474623066172) (lf 2072811) (lf 2072811)) (node (lf 3350935) (lf 9003001981259928535060) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3457353) (lf 8117396144929766834212) (lf 1138821)) (node (lf 6509830161) (lf 1134992876326060056) (lf 6509830161) (lf 6509830161)) (node (lf 131956429406352) (lf 9150593980134220103758) (lf 131956429406352) (lf 131956429406352)) (node (lf 16040714415) (lf 909835989198389318) (lf 16040714415) (lf 16040714415))) (node (node (lf 1138699) (lf 3219847) (lf 990907372917112880) (lf 1138699)) (node (lf 102816082649227) (lf 7822239228152575868956) (lf 102816082649227) (lf 102816082649227)) (node (lf 15101255893) (lf 860280996711710732) (lf 15101255893) (lf 15101255893)) (node (lf 2039929) (lf 6936714436824497684488) (lf 2039929) (lf 2039929))) (node (node (lf 10134659219) (lf 107214061240366) (lf 8560199085085080240196) (lf 10134659219)) (node (lf 136901614297257) (lf 9298113868637915480104) (lf 136901614297257) (lf 136901614297257)) (node (lf 1135028616763703452) (lf 1004400584444756004) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1056887) (lf 7748299120674179547148) (lf 1056887) (lf 1056887))) (node (node (lf 1286173) (lf 1117024662070427760) (lf 1286173) (lf 1286173)) (node (lf 47833655336967) (lf 117661569302606) (lf 47833655336967) (lf 47833655336967)) (node (lf 16040911047) (lf 882810542271004722) (lf 16040911047) (lf 16040911047)) (node (lf 3293461) (lf 7748371182666264117268) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2483134469) (lf 3293523) (lf 8117477209723059650596) (lf 2483134469)) (node (lf 15369314469) (lf 14227767320) (lf 15369314469) (lf 15369314469)) (node (lf 133605092909203) (lf 9150666047623862812768) (lf 133605092909203) (lf 133605092909203)) (node (lf 8255332403) (lf 1004418179181199434) (lf 8255332403) (lf 8255332403))) (node (node (lf 1140957195) (lf 878287698908119056) (lf 8117459203021131530290) (lf 1140957195)) (node (lf 1360147563759878158) (lf 9298113862040845713436) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 138003542139091) (lf 891789698409218060) (lf 138003542139091) (lf 138003542139091)) (node (lf 141303956283577) (lf 882780298319101960) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10182981046451145187346) (lf 16107724912) (lf 8560280153176907939914) (lf 10182981046451145187346)) (node (lf 102816351084699) (lf 11677532206) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843421) (lf 945846088077295652) (lf 1843421) (lf 1843421)) (node (lf 2023647) (lf 846753699786522636) (lf 2023647) (lf 2023647))) (node (node (lf 103914386186389) (lf 92368640737296) (lf 103914386186389) (lf 103914386186389)) (node (lf 8486466157489704943750) (lf 136354072559706) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108807751488355205487820872) (lf 891817741928415288) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3522847) (lf 7231952420594004721684) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1105927) (lf 3408225) (lf 990889780730806320) (lf 1105927)) (node (lf 1384489) (lf 1135023662652096536) (lf 1384489) (lf 1384489)) (node (lf 64327135043605) (lf 860288693024784392) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724936103172250681444) (lf 1099000919389798492) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5301739535) (lf 107214061027352) (lf 8560172056890246201400) (lf 5301739535)) (node (lf 11289920813158002606098) (lf 116559507521576) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 68725987057755) (lf 1004392886789505044) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599003) (lf 9002839845076273135624) (lf 16980599003) (lf 16980599003))) (node (node (lf 12282159251) (lf 981891933633462330) (lf 12282159251) (lf 12282159251)) (node (lf 139100906021021) (lf 8855392014166615818286) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925351) (lf 891806191083634730) (lf 1925351) (lf 1925351)) (node (lf 17249050873) (lf 8117396131735627300876) (lf 17249050873) (lf 17249050873))) (node (node (lf 270359) (lf 9664266256) (lf 270359) (lf 270359)) (node (lf 129207314800843) (lf 7896134307331279798330) (lf 129207314800843) (lf 129207314800843)) (node (lf 7181262891) (lf 882810542942093372) (lf 7181262891) (lf 7181262891)) (node (lf 3162419) (lf 8117450179329202356244) (lf 3162419) (lf 3162419)))) (node (node (node (lf 40133852209159) (lf 3441009) (lf 1044938474622779440) (lf 40133852209159)) (node (lf 15637881001) (lf 9150341751067296202780) (lf 15637881001) (lf 15637881001)) (node (lf 121510330671253) (lf 1004418174752014344) (lf 121510330671253) (lf 121510330671253)) (node (lf 1135041812513980628) (lf 6051198663690790535176) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10035172900632860393480) (lf 981891931620196380) (lf 8560172059089269456956) (lf 10035172900632860393480)) (node (lf 135802102669491) (lf 963862685005971496) (lf 135802102669491) (lf 135802102669491)) (node (lf 8389369885) (lf 909832138022010900) (lf 8389369885) (lf 8389369885)) (node (lf 14020088513050675216444) (lf 9002902895471056437256) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1269787) (lf 1117005970372755534) (lf 1269787) (lf 1269787)) (node (lf 614467) (lf 12482838586) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 108864469516336) (lf 15638241477) (lf 15638241477)) (node (lf 3211529) (lf 8560181039900245147660) (lf 3211529) (lf 3211529))) (node (node (lf 1826971) (lf 8265069165716397735952) (lf 1826971) (lf 1826971)) (node (lf 12322920488879339945998) (lf 1080987063388209224) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 2072805) (lf 1004411581708681284) (lf 2072805) (lf 2072805)) (node (lf 3473729) (lf 846766893926055972) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204359) (lf 3342667) (lf 7453331372673524531236) (lf 1204359)) (node (lf 15100813457) (lf 954855485616750616) (lf 15100813457) (lf 15100813457)) (node (lf 102158438020456222141603906) (lf 8265123246295321624660) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13577380161132323209264) (lf 945864779774967878) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 5033517067) (lf 3441021) (lf 1098999263142838320) (lf 5033517067)) (node (lf 1400997) (lf 954848888547246108) (lf 1400997) (lf 1400997)) (node (lf 136354475983060) (lf 122604942131212) (lf 136354475983060) (lf 136354475983060)) (node (lf 13872528070710259515496) (lf 7748371176069194350600) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12013723795) (lf 981891932828155950) (lf 9002956971651933814852) (lf 12013723795)) (node (lf 136351858475176) (lf 9298122875837170237480) (lf 136351858475176) (lf 136351858475176)) (node (lf 778331) (lf 860290893927120932) (lf 778331) (lf 778331)) (node (lf 1007711) (lf 738667307924226060) (lf 1007711) (lf 1007711))) (node (node (lf 18143888187405) (lf 9663873040) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217821735768226848834) (lf 138552290541646) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1892551) (lf 1004411580500721714) (lf 1892551) (lf 1892551)) (node (lf 3424537) (lf 6936741465019331723284) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630814725) (lf 3424599) (lf 8560235096289913225252) (lf 4630814725)) (node (lf 15503581353) (lf 16643981336) (lf 15503581353) (lf 15503581353)) (node (lf 8929206032956583854226) (lf 630578720997998600) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16443662547) (lf 1044957722653294666) (lf 16443662547) (lf 16443662547))) (node (node (lf 9887580933094851559428) (lf 13087408144) (lf 9003001997752602951730) (lf 9887580933094851559428)) (node (lf 1071961176664260750) (lf 9150666010240467468316) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 138003407855819) (lf 1004413776973873164) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249018089) (lf 990866690986606600) (lf 17249018089) (lf 17249018089))) (node (node (lf 117108525670547) (lf 16913031292) (lf 9003002015344788996178) (lf 117108525670547)) (node (lf 7010609527555859234970) (lf 131953073193006) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1843361) (lf 1004423674189283364) (lf 1843361) (lf 1843361)) (node (lf 9445859000902036996286) (lf 945832893065068556) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121506840682637) (lf 7895963147455695224848) (lf 121506840682637) (lf 121506840682637)) (node (lf 57729259970569) (lf 138553498501216) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751488355205487591464) (lf 909828286174543928) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3260709) (lf 8117396136133673811988) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4764917767) (lf 3514795) (lf 882806686598234160) (lf 4764917767)) (node (lf 31338833158153) (lf 1135030259721961496) (lf 31338833158153) (lf 31338833158153)) (node (lf 14295916693) (lf 1004406080123928584) (lf 14295916693) (lf 14295916693)) (node (lf 13724936103172250566740) (lf 5460866824533992112136) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 9731956875) (lf 113262784528408) (lf 9002902921859335503928) (lf 9731956875)) (node (lf 133602945163411) (lf 131952670539816) (lf 133602945163411) (lf 133602945163411)) (node (lf 8389369947) (lf 122605479002132) (lf 8389369947) (lf 8389369947)) (node (lf 16846250203) (lf 8117414143935113560072) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429905047) (lf 116561319460936) (lf 14429905047) (lf 14429905047)) (node (lf 1564855) (lf 8855446057362144362542) (lf 1564855) (lf 1564855)) (node (lf 1925315) (lf 990885382885965866) (lf 1925315) (lf 1925315)) (node (lf 17249018081) (lf 7453331359479384997900) (lf 17249018081) (lf 17249018081))) (node (node (lf 221199) (lf 119856431841296) (lf 221199) (lf 221199)) (node (lf 1053955576127045770) (lf 963883575726948424) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1925291) (lf 891816086688284732) (lf 1925291) (lf 1925291)) (node (lf 3359031) (lf 8560181044298291658772) (lf 3359031) (lf 3359031)))) (node (node (node (lf 40134926016521) (lf 3539313) (lf 945863679390810160) (lf 40134926016521)) (node (lf 128104447385737) (lf 8855220867485170778140) (lf 128104447385737) (lf 128104447385737)) (node (lf 1761367) (lf 1044940126038065160) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 6789068426640514777096) (lf 8121147479) (lf 8121147479))) (node (node (lf 10035244966473436856328) (lf 878297596123529256) (lf 8117477222917199183932) (lf 10035244966473436856328)) (node (lf 16577388723) (lf 1116985074618269736) (lf 16577388723) (lf 16577388723)) (node (lf 123709890977949) (lf 1004418175557320724) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980599005) (lf 9002920909869565952008) (lf 16980599005) (lf 16980599005))) (node (node (lf 6107127819) (lf 1080980471888609364) (lf 6107127819) (lf 6107127819)) (node (lf 1663171) (lf 131953878499386) (lf 1663171) (lf 1663171)) (node (lf 1876133) (lf 122609103093808) (lf 1876133) (lf 1876133)) (node (lf 3326217) (lf 8560199054298754662412) (lf 3326217) (lf 3326217))) (node (node (lf 1564815) (lf 8855401004873196158992) (lf 1564815) (lf 1564815)) (node (lf 13893197967) (lf 7896161339924160348238) (lf 13893197967) (lf 13893197967)) (node (lf 7584210991) (lf 945863686705791044) (lf 7584210991) (lf 7584210991)) (node (lf 3178821) (lf 990882084149395492) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 8560090981101837107236) (lf 155653)) (node (lf 2214830097) (lf 10469212184) (lf 2214830097) (lf 2214830097)) (node (lf 15101190289) (lf 8265105228598277226574) (lf 15101190289) (lf 15101190289)) (node (lf 16175194343) (lf 1004423676336767044) (lf 16175194343) (lf 16175194343))) (node (node (lf 92918464454791) (lf 3252619) (lf 990900775847247920) (lf 92918464454791)) (node (lf 10994736874783047434250) (lf 113260167282716) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16577650899) (lf 1099000913752653832) (lf 16577650899) (lf 16577650899)) (node (lf 16712130775) (lf 7748299118475156291592) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805715081) (lf 927848736896958504) (lf 9003002003250161090620) (lf 10805715081)) (node (lf 3825655833) (lf 8265069178910537269288) (lf 3825655833) (lf 3825655833)) (node (lf 123709890928797) (lf 1044957719029415956) (lf 123709890928797) (lf 123709890928797)) (node (lf 17249050813) (lf 9003001974662858768392) (lf 17249050813) (lf 17249050813))) (node (node (lf 14698127515) (lf 1080981571400237142) (lf 14698127515) (lf 14698127515)) (node (lf 125358554259650) (lf 14362001480) (lf 125358554259650) (lf 125358554259650)) (node (lf 7449944167) (lf 122610311200816) (lf 7449944167) (lf 7449944167)) (node (lf 3375377) (lf 8560280119092047478796) (lf 3375377) (lf 3375377)))) (node (node (node (lf 873778601320824964) (lf 3440975) (lf 7748515306650433257508) (lf 873778601320824964)) (node (lf 1351717) (lf 1134999473395925016) (lf 1351717) (lf 1351717)) (node (lf 120410953392339) (lf 9298239993616737894484) (lf 120410953392339) (lf 120410953392339)) (node (lf 16175194345) (lf 1044943978019749958) (lf 16175194345) (lf 16175194345))) (node (node (lf 11476787339) (lf 3383707) (lf 9002857882564526833714) (lf 11476787339)) (node (lf 1548453) (lf 1116978477548503068) (lf 1548453) (lf 1548453)) (node (lf 16644833492) (lf 1004403881369075724) (lf 16644833492) (lf 16644833492)) (node (lf 136905775554793) (lf 7231889363602151653384) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 7748434236364146507923) (lf 1597512) (lf 8560199086184591867974) (lf 7748434236364146507923)) (node (lf 11585104750433446281242) (lf 9150593959243499175976) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1827031) (lf 1004410480049553444) (lf 1827031) (lf 1827031)) (node (lf 2105583) (lf 7453223273088327909388) (lf 2105583) (lf 2105583))) (node (node (lf 51131384569877) (lf 85771570872336) (lf 51131384569877) (lf 51131384569877)) (node (lf 127008023109831) (lf 138552693194836) (lf 127008023109831) (lf 127008023109831)) (node (lf 57731273269289) (lf 1004423675128807474) (lf 57731273269289) (lf 57731273269289)) (node (lf 3490077) (lf 891794094777827348) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000375941) (lf 3391835) (lf 882798990016774186) (lf 10000375941)) (node (lf 15503646895) (lf 1135009369000722456) (lf 15503646895) (lf 15503646895)) (node (lf 51132995624981) (lf 860277697908342792) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846315699) (lf 1044957723190165586) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731940485) (lf 963877532305375248) (lf 8117414170323392626744) (lf 9731940485)) (node (lf 3288670225) (lf 8264925063722461151272) (lf 3288670225) (lf 3288670225)) (node (lf 8191345281055680184474) (lf 1044940126306500620) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615707) (lf 9002812823478508863496) (lf 8389615707) (lf 8389615707))) (node (node (lf 116558232961156) (lf 981891933365026870) (lf 116558232961156) (lf 116558232961156)) (node (lf 1548349) (lf 954858784151896110) (lf 1548349) (lf 1548349)) (node (lf 942183) (lf 1099000915631702052) (lf 942183) (lf 942183)) (node (lf 1056893) (lf 7748434228663000907788) (lf 1056893) (lf 1056893))) (node (node (lf 6936696433977169445004) (lf 95667175669776) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1663051) (lf 1116992771199664182) (lf 1663051) (lf 1663051)) (node (lf 1117024664621465828) (lf 990896933730746424) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3244331) (lf 7453331363877431509012) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1171591) (lf 3178857) (lf 1044936275599491120) (lf 1171591)) (node (lf 57727649128457) (lf 756690504137375772) (lf 57727649128457) (lf 57727649128457)) (node (lf 14832804037) (lf 891787499385962504) (lf 14832804037) (lf 14832804037)) (node (lf 139104933028053) (lf 7231754255613330292744) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 13892706443) (lf 136352529055768) (lf 9002956965054864048184) (lf 13892706443)) (node (lf 133053390676114) (lf 9150404808059149271080) (lf 133053390676114) (lf 133053390676114)) (node (lf 53332555767837) (lf 1004406080929234964) (lf 53332555767837) (lf 53332555767837)) (node (lf 68727732084797) (lf 7748515291257270468616) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 31337759285257) (lf 136352529055816) (lf 31337759285257) (lf 31337759285257)) (node (lf 1441222253529727024) (lf 12214403126) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 7047258181) (lf 122607492284464) (lf 7047258181) (lf 7047258181)) (node (lf 3219847) (lf 7305793435686459179020) (lf 3219847) (lf 3219847))) (node (node (lf 1319063) (lf 927820693310603280) (lf 1319063) (lf 1319063)) (node (lf 6241738765) (lf 1008922871206674504) (lf 6241738765) (lf 6241738765)) (node (lf 15772246187) (lf 990895278490615868) (lf 15772246187) (lf 15772246187)) (node (lf 3391803) (lf 8117513229723985657876) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 155659) (lf 3293511) (lf 7305739405685070168100) (lf 155659)) (node (lf 270361) (lf 981870486713761816) (lf 270361) (lf 270361)) (node (lf 15034073232) (lf 8855419053356566134862) (lf 15034073232) (lf 15034073232)) (node (lf 16040943791) (lf 1098986074036666436) (lf 16040943791) (lf 16040943791))) (node (node (lf 92368171745412) (lf 3506553) (lf 990902974870536240) (lf 92368171745412)) (node (lf 15772016811) (lf 131951865233436) (lf 15772016811) (lf 15772016811)) (node (lf 16577650839) (lf 860277698176778252) (lf 16577650839) (lf 16577650839)) (node (lf 16577781975) (lf 6272631650169745866760) (lf 16577781975) (lf 16577781975))) (node (node (lf 3422724115) (lf 13087653934) (lf 8117459212916736180292) (lf 3422724115)) (node (lf 8120639529) (lf 8265096200508301541416) (lf 8120639529) (lf 8120639529)) (node (lf 1008927827197329564) (lf 105014366699556) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 16980353213) (lf 6789068428839538032652) (lf 16980353213) (lf 16980353213))) (node (node (lf 14698111115) (lf 1117012567442522202) (lf 14698111115) (lf 14698111115)) (node (lf 1026937276495052932) (lf 16643981384) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577798375) (lf 134148203995184) (lf 16577798375) (lf 16577798375)) (node (lf 3178773) (lf 6936714443421567451156) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483101701) (lf 3195219) (lf 7748524313849688014884) (lf 2483101701)) (node (lf 10773348921001831055364) (lf 12214255640) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 120410819158163) (lf 8855446081551400173658) (lf 120410819158163) (lf 120410819158163)) (node (lf 1990771) (lf 1098987168514957382) (lf 1990771) (lf 1990771))) (node (node (lf 13624500363) (lf 3539327) (lf 8560172053591711318066) (lf 13624500363)) (node (lf 1433647) (lf 8043735265026314502172) (lf 1433647) (lf 1433647)) (node (lf 104576584825608357357961242) (lf 882782499154460684) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130745) (lf 801715503818473480) (lf 16712130745) (lf 16712130745))) (node (node (lf 46731190542357) (lf 14362894422) (lf 9003056051943247773766) (lf 46731190542357)) (node (lf 138001394393267) (lf 9298275998224501112872) (lf 138001394393267) (lf 138001394393267)) (node (lf 12987084341976450695200) (lf 909832139095752740) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056431) (lf 9002749775282748817420) (lf 2056431) (lf 2056431))) (node (node (lf 85837127663780156267462668) (lf 8855139796094808195088) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 963883583311200390) (lf 138552827412566) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 66528037642281) (lf 882810542673657912) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440927) (lf 1098959680723877908) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221666949) (lf 3293533) (lf 8560181056392919564330) (lf 13221666949)) (node (lf 126455515512966) (lf 954876376337989656) (lf 126455515512966) (lf 126455515512966)) (node (lf 64327672045637) (lf 74773166424072) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727597867123) (lf 1044956066809110620) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1171471) (lf 1116999919636250640) (lf 7453367412465659838520) (lf 1171471)) (node (lf 1466419) (lf 102265856147496) (lf 1466419) (lf 1466419)) (node (lf 1810525) (lf 1099000914021089292) (lf 1810525) (lf 1810525)) (node (lf 8255135803) (lf 7748461248061741924360) (lf 8255135803) (lf 8255135803))) (node (node (lf 3691192343) (lf 107214866546746) (lf 3691192343) (lf 3691192343)) (node (lf 8389107741) (lf 1116988373153153070) (lf 8389107741) (lf 8389107741)) (node (lf 1925349) (lf 882798991828877354) (lf 1925349) (lf 1925349)) (node (lf 8657969249) (lf 7305739392490930634764) (lf 8657969249) (lf 8657969249))) (node (node (lf 8117414155484147122316) (lf 8264925050528321617936) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 7181393995) (lf 9298239977124063477814) (lf 7181393995) (lf 7181393995)) (node (lf 1117024664621449384) (lf 1044936275599810616) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3506479) (lf 9002857866071852417044) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1630343) (lf 3342697) (lf 909830483788398640) (lf 1630343)) (node (lf 11342749833) (lf 8043537106642709839900) (lf 11342749833) (lf 11342749833)) (node (lf 14295802005) (lf 1004413776705437704) (lf 14295802005) (lf 14295802005)) (node (lf 1135043461982863588) (lf 8117197971152999383048) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 7600842263877932630150) (lf 878301993364799516) (lf 7305793462074738245692) (lf 7600842263877932630150)) (node (lf 1396180759429439510) (lf 9297996775047603634216) (lf 1396180759429439510) (lf 1396180759429439510)) (node (lf 8389369941) (lf 891817739512496148) (lf 8389369941) (lf 8389369941)) (node (lf 14020102025499227619388) (lf 7453376393276635529224) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 10330428900450345598996) (lf 981897981551394894) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1597507) (lf 131953610063926) (lf 1597507) (lf 1597507)) (node (lf 6778560549) (lf 107764957872176) (lf 6778560549) (lf 6778560549)) (node (lf 3326211) (lf 9002893890470824935436) (lf 3326211) (lf 3326211))) (node (node (lf 1269911) (lf 1080943082922901520) (lf 1269911) (lf 1269911)) (node (lf 182525104783372) (lf 981902372551442504) (lf 182525104783372) (lf 182525104783372)) (node (lf 16980517093) (lf 1098981670956818492) (lf 16980517093) (lf 16980517093)) (node (lf 3375425) (lf 9003056024455457079316) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204357) (lf 3162443) (lf 8560118002699601379364) (lf 1204357)) (node (lf 794657) (lf 11274616856) (lf 794657) (lf 794657)) (node (lf 16107962512) (lf 9298167932724164952142) (lf 16107962512) (lf 16107962512)) (node (lf 8855513644349823500462) (lf 909835982755938374) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 2885787659) (lf 3375485) (lf 1044950569250865200) (lf 2885787659)) (node (lf 1053944579064422538) (lf 8855256896282189807644) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 16711868629) (lf 765688908842614796) (lf 16711868629) (lf 16711868629)) (node (lf 66528440393833) (lf 7231862342004387381256) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10403094675) (lf 927848737299611694) (lf 9002920942854914785348) (lf 10403094675)) (node (lf 12416630952) (lf 8043744278822639026216) (lf 12416630952) (lf 12416630952)) (node (lf 1135030266232471708) (lf 860288694903832612) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1056879) (lf 8117234002149041668108) (lf 1056879) (lf 1056879))) (node (node (lf 15944730714125) (lf 1135043458626453624) (lf 15944730714125) (lf 15944730714125)) (node (lf 56630687948871) (lf 119860592590926) (lf 56630687948871) (lf 56630687948871)) (node (lf 1958119) (lf 882803389875388466) (lf 1958119) (lf 1958119)) (node (lf 3326229) (lf 8117306064141126238228) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630618117) (lf 3342675) (lf 8560199067492894195748) (lf 4630618117)) (node (lf 125355601207428) (lf 14630469656) (lf 125355601207428) (lf 125355601207428)) (node (lf 8929206034056162730178) (lf 9298240000213807661152) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7718199347) (lf 990902975072010314) (lf 7718199347) (lf 7718199347))) (node (node (lf 1946263563) (lf 878294295977984016) (lf 9002902918560800620594) (lf 1946263563)) (node (lf 11745452175) (lf 8265123215508996046876) (lf 11745452175) (lf 11745452175)) (node (lf 138003542139083) (lf 1004411577950584844) (lf 138003542139083) (lf 138003542139083)) (node (lf 16712114409) (lf 891787497708060680) (lf 16712114409) (lf 16712114409))) (node (node (lf 10182981044251920580612) (lf 16643981347) (lf 9003002010946742485066) (lf 10182981044251920580612)) (node (lf 138001260109995) (lf 116559910174766) (lf 138001260109995) (lf 138001260109995)) (node (lf 17248821469) (lf 1004418176631062564) (lf 17248821469) (lf 17248821469)) (node (lf 2023615) (lf 882782497342357516) (lf 2023615) (lf 2023615))) (node (node (lf 121506572230797) (lf 756683907067609104) (lf 121506572230797) (lf 121506572230797)) (node (lf 57729259987013) (lf 138553095848026) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751488355205487820840) (lf 891813887665029176) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3178789) (lf 7305739396888977145876) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1006706695) (lf 3440993) (lf 1044932977064558640) (lf 1006706695)) (node (lf 31339370061861) (lf 1008926169741606936) (lf 31339370061861) (lf 31339370061861)) (node (lf 14832804051) (lf 828737104602660872) (lf 14832804051) (lf 14832804051)) (node (lf 13724936103172250681428) (lf 1099005865245966440) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 5301723147) (lf 1597464) (lf 9002893914660080746552) (lf 5301723147)) (node (lf 11289920815357025861650) (lf 117659019165736) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 53332555816989) (lf 1004396185324437524) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980598971) (lf 7231970428395444469768) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429642899) (lf 1008913531397734458) (lf 14429642899) (lf 14429642899)) (node (lf 16980091037) (lf 8265105211006091182126) (lf 16980091037) (lf 16980091037)) (node (lf 1990887) (lf 909832139498405930) (lf 1990887) (lf 1990887)) (node (lf 17249050865) (lf 8560117989505461846028) (lf 17249050865) (lf 17249050865))) (node (node (lf 270351) (lf 113259361976336) (lf 270351) (lf 270351)) (node (lf 120410416439435) (lf 8265069188806141919290) (lf 120410416439435) (lf 120410416439435)) (node (lf 1958123) (lf 882808887433527356) (lf 1958123) (lf 1958123)) (node (lf 3227955) (lf 8560172037099036901396) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13745036271621) (lf 3457393) (lf 1098981670956531760) (lf 13745036271621)) (node (lf 15637749897) (lf 9297915703657241051164) (lf 15637749897) (lf 15637749897)) (node (lf 134705007206549) (lf 990896930509520904) (lf 134705007206549) (lf 134705007206549)) (node (lf 1135043461982748884) (lf 6272559592575707807752) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 10035244958226898321416) (lf 1008913529384468508) (lf 9002893916859104002108) (lf 10035244958226898321416)) (node (lf 12416639127) (lf 981877083783888936) (lf 12416639127) (lf 12416639127)) (node (lf 105181121531399715726983196) (lf 909808494965243924) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 14020102025498824769596) (lf 7748542312855034740744) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 3959660571) (lf 1135020368882270286) (lf 3959660571) (lf 3959660571)) (node (lf 680003) (lf 116560715481146) (lf 680003) (lf 680003)) (node (lf 15638241445) (lf 108858027065392) (lf 15638241445) (lf 15638241445)) (node (lf 3227913) (lf 9002902897670079692812) (lf 3227913) (lf 3227913))) (node (node (lf 1237135) (lf 7896161305839299887120) (lf 1237135) (lf 1237135)) (node (lf 12322920488879339913230) (lf 1135030259721961544) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 138554573144292) (lf 909834889686761540) (lf 138554573144292) (lf 138554573144292)) (node (lf 3506497) (lf 882795691481890852) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597575) (lf 3391821) (lf 8117414159328276348964) (lf 1597575)) (node (lf 123156108116112) (lf 981877083783626776) (lf 123156108116112) (lf 123156108116112)) (node (lf 102157552558725185994768402) (lf 9298140914424935563348) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1657386792662138928) (lf 1004418178912763974) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 9597722763) (lf 3473789) (lf 1099005860212703280) (lf 9597722763)) (node (lf 12684976269) (lf 963856087936204828) (lf 12684976269) (lf 12684976269)) (node (lf 15034138836) (lf 860285394758287372) (lf 15034138836) (lf 15034138836)) (node (lf 13872528070710259515448) (lf 8117306057544056471560) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14161207443) (lf 1008913530592428078) (lf 8560280149878373056580) (lf 14161207443)) (node (lf 136351858475176) (lf 8265123222106065813544) (lf 136351858475176) (lf 136351858475176)) (node (lf 778327) (lf 846766896274964516) (lf 778327) (lf 778327)) (node (lf 974959) (lf 6789140486433576091660) (lf 974959) (lf 974959))) (node (node (lf 33537319477269) (lf 954842291477086224) (lf 33537319477269) (lf 33537319477269)) (node (lf 98530627489893313900199942) (lf 119860995244116) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1908841) (lf 909832140035276850) (lf 1908841) (lf 1908841)) (node (lf 3473689) (lf 8117333085738890510356) (lf 3473689) (lf 3473689)))) (node (node (node (lf 9463472261) (lf 3473751) (lf 9002956954059747770404) (lf 9463472261)) (node (lf 12282306695) (lf 16912449560) (lf 12282306695) (lf 12282306695)) (node (lf 8929206034056095482002) (lf 1004379691844468744) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443662515) (lf 1098989367538212938) (lf 16443662515) (lf 16443662515))) (node (node (lf 86321394720907) (lf 878301992559493136) (lf 9003056040948131495986) (lf 86321394720907)) (node (lf 3288719401) (lf 95668786282536) (lf 3288719401) (lf 3288719401)) (node (lf 120410684874907) (lf 945832893937762316) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249018041) (lf 1044909887320358920) (lf 17249018041) (lf 17249018041))) (node (node (lf 117108525670533) (lf 878304194132918326) (lf 9003056058540317540434) (lf 117108525670533)) (node (lf 9224227824150620029098) (lf 136351119769646) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 843877) (lf 1044940127917113380) (lf 843877) (lf 843877)) (node (lf 2105473) (lf 990868890009862156) (lf 2105473) (lf 2105473))) (node (node (lf 103914386137229) (lf 8043537100045640073232) (lf 103914386137229) (lf 103914386137229)) (node (lf 1477237857281687620) (lf 136355548954736) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 108807751488355205353373736) (lf 1004413779926663224) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3309861) (lf 8560117993903508357140) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9597689991) (lf 3539297) (lf 891813885987192880) (lf 9597689991)) (node (lf 57728185999397) (lf 1117024657037197336) (lf 57728185999397) (lf 57728185999397)) (node (lf 121510330785989) (lf 882810539452432392) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104933028083) (lf 6051162634893771505672) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9731956871) (lf 117660831105048) (lf 8117477220718175928376) (lf 9731956871)) (node (lf 133603213598867) (lf 136350717116456) (lf 133603213598867) (lf 133603213598867)) (node (lf 6241869853) (lf 801722103908155412) (lf 6241869853) (lf 6241869853)) (node (lf 16846250171) (lf 8560136001704948105224) (lf 16846250171) (lf 16846250171))) (node (node (lf 963870385950048390) (lf 117660831105096) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564847) (lf 9150593962542034059310) (lf 1564847) (lf 1564847)) (node (lf 1990851) (lf 1004423674591936554) (lf 1990851) (lf 1990851)) (node (lf 17248952545) (lf 7748479264659274694668) (lf 17248952545) (lf 17248952545))) (node (node (lf 778267) (lf 123154966773776) (lf 778267) (lf 778267)) (node (lf 1053962173196812426) (lf 981897974504865864) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943819) (lf 1004411581171810364) (lf 16040943819) (lf 16040943819)) (node (lf 3424567) (lf 9002902902068126203924) (lf 3424567) (lf 3424567)))) (node (node (node (lf 40134926082057) (lf 3178869) (lf 990899676335603760) (lf 40134926082057)) (node (lf 128105521160329) (lf 9150368772665060474908) (lf 128105521160329) (lf 128105521160329)) (node (lf 12617996332616565440534) (lf 1044909887320743944) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8121147447) (lf 6936642379230459625480) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731956877) (lf 13087604776) (lf 9002920938456868274236) (lf 9731956877)) (node (lf 16577388695) (lf 1134999473396187176) (lf 16577388695) (lf 16577388695)) (node (lf 139103053766869) (lf 990873288258060308) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980598973) (lf 8117513223126915891208) (lf 16980598973) (lf 16980598973))) (node (node (lf 6107389979) (lf 1117009268907638868) (lf 6107389979) (lf 6107389979)) (node (lf 1728707) (lf 136351925076026) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 115455096930352) (lf 16443547845) (lf 16443547845)) (node (lf 3244301) (lf 9002920912068589207564) (lf 3244301) (lf 3244301))) (node (node (lf 1826959) (lf 8265123208911926280208) (lf 1826959) (lf 1826959)) (node (lf 16040714439) (lf 8043735292514105196622) (lf 16040714439) (lf 16040714439)) (node (lf 7449960527) (lf 945863680263340100) (lf 7449960527) (lf 7449960527)) (node (lf 3195205) (lf 1044925280483147812) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 548869) (lf 3211591) (lf 9002812838871671652388) (lf 548869)) (node (lf 270365) (lf 837755296490422296) (lf 270365) (lf 270365)) (node (lf 16174932113) (lf 9150548944137946316878) (lf 16174932113) (lf 16174932113)) (node (lf 16175194319) (lf 1044942878508122180) (lf 16175194319) (lf 16175194319))) (node (node (lf 92918464454789) (lf 3375481) (lf 1044943972181000240) (lf 92918464454789)) (node (lf 10994736881380117200906) (lf 116558702215196) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14430134423) (lf 860268902083624972) (lf 14430134423) (lf 14430134423)) (node (lf 16712130743) (lf 8117233999950018412552) (lf 16712130743) (lf 16712130743))) (node (node (lf 720655664502898824) (lf 963877533915988008) (lf 9003056046445689634876) (lf 720655664502898824)) (node (lf 8120639543) (lf 9298086847040151207976) (lf 8120639543) (lf 8120639543)) (node (lf 139103322218653) (lf 1098983322371915796) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980549853) (lf 9003056017858387312648) (lf 16980549853) (lf 16980549853))) (node (node (lf 12550627475) (lf 1117010368419266646) (lf 12550627475) (lf 12550627475)) (node (lf 116561454579844) (lf 14630469704) (lf 116561454579844) (lf 116561454579844)) (node (lf 7986815079) (lf 127556167467056) (lf 7986815079) (lf 7986815079)) (node (lf 3457297) (lf 9003001976861882023948) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1089541) (lf 3457359) (lf 8117450188125295378468) (lf 1089541)) (node (lf 1315073083908046852) (lf 11677319192) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 133605092925651) (lf 8265123247394833252438) (lf 133605092925651) (lf 133605092925651)) (node (lf 1974511) (lf 1044943972181205062) (lf 1974511) (lf 1974511))) (node (node (lf 13624270987) (lf 3408255) (lf 7453367409167124955186) (lf 13624270987)) (node (lf 1351821) (lf 1134992876326420508) (lf 1351821) (lf 1351821)) (node (lf 1794139) (lf 846753702135431180) (lf 1794139) (lf 1794139)) (node (lf 16712130805) (lf 7305676339897124077576) (lf 16712130805) (lf 16712130805))) (node (node (lf 1220629) (lf 13825064995) (lf 8117513257211776352326) (lf 1220629)) (node (lf 11585104750433446215706) (lf 9298167911833444024360) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1827023) (lf 891817740586237988) (lf 1827023) (lf 1827023)) (node (lf 2105567) (lf 7748371178268217606156) (lf 2105567) (lf 2105567))) (node (node (lf 51131384569869) (lf 6862891436130552741904) (lf 51131384569869) (lf 51131384569869)) (node (lf 118211393151111) (lf 119861129461846) (lf 118211393151111) (lf 118211393151111)) (node (lf 66528037642341) (lf 1044940128856637490) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522845) (lf 945837291111579668) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074117765) (lf 3440987) (lf 7305793452179133595690) (lf 11074117765)) (node (lf 15503646855) (lf 116553870278680) (lf 15503646855) (lf 15503646855)) (node (lf 64327135158341) (lf 738665112055087112) (lf 64327135158341) (lf 64327135158341)) (node (lf 16309182643) (lf 1098993770618060882) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537279629) (lf 981891930814890000) (lf 8560136028093227171896) (lf 10537279629)) (node (lf 7583703081) (lf 8855220874082240544808) (lf 7583703081) (lf 7583703081)) (node (lf 9224371956933029675162) (lf 1044912086343999500) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615675) (lf 6936804508817045258248) (lf 8389615675) (lf 8389615675))) (node (node (lf 954848892909928580) (lf 1008913531129298998) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4094124061) (lf 963865983540854830) (lf 4094124061) (lf 4094124061)) (node (lf 942187) (lf 93464864096298) (lf 942187) (lf 942187)) (node (lf 8658034801) (lf 9002812825677532119052) (lf 8658034801) (lf 8658034801))) (node (node (lf 8117288054694580748428) (lf 783705504831881232) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 6107553867) (lf 8265123229802647207990) (lf 6107553867) (lf 6107553867)) (node (lf 1080992019110461608) (lf 990893079467360312) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3309867) (lf 7748479269057321205780) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13355835527) (lf 3211625) (lf 1098979471933243440) (lf 13355835527)) (node (lf 57728185999369) (lf 7600815248872875294748) (lf 57728185999369) (lf 57728185999369)) (node (lf 16443482325) (lf 1004411577682149384) (lf 16443482325) (lf 16443482325)) (node (lf 136905641205973) (lf 7305541231908302716936) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 11745222791) (lf 138551552344088) (lf 8560280143281303289912) (lf 11745222791)) (node (lf 1089973376620322962) (lf 837761894499958824) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 8389402717) (lf 882810540257738772) (lf 8389402717) (lf 8389402717)) (node (lf 70926889558077) (lf 8117450172732132589576) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 31338296188937) (lf 138551552344136) (lf 31338296188937) (lf 31338296188937)) (node (lf 1441222253529727008) (lf 116560447045686) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 7047258149) (lf 105015708942384) (lf 7047258149) (lf 7047258149)) (node (lf 3260675) (lf 7748515293456293724172) (lf 3260675) (lf 3260675))) (node (node (lf 1319055) (lf 954842291477479440) (lf 1319055) (lf 1319055)) (node (lf 6241689613) (lf 1080980466318344264) (lf 6241689613) (lf 6241689613)) (node (lf 16980517099) (lf 1004423675799896124) (lf 16980517099) (lf 16980517099)) (node (lf 3506491) (lf 9002956945263654748180) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 7453313358275015016484) (lf 77978150488493595035746308)) (node (lf 6509830169) (lf 1008892084880637976) (lf 6509830169) (lf 6509830169)) (node (lf 16107815056) (lf 9150566958536455831630) (lf 16107815056) (lf 16107815056)) (node (lf 16040911055) (lf 1098986069003329604) (lf 16040911055) (lf 16040911055))) (node (node (lf 92368641532038) (lf 3539321) (lf 1044946171204288560) (lf 92368641532038)) (node (lf 12550758539) (lf 136349911810076) (lf 12550758539) (lf 12550758539)) (node (lf 135804116164807) (lf 738667311078342668) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781943) (lf 738665108900970504) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570207763) (lf 878301994572759086) (lf 9002902928456405270596) (lf 5570207763)) (node (lf 8120639513) (lf 8855392010868080934952) (lf 8120639513) (lf 8120639513)) (node (lf 9298167940976811344028) (lf 90166329212964) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 9445872513900345000124) (lf 6936642381429482881036) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14698373275) (lf 1135026965952036954) (lf 14698373275) (lf 14698373275)) (node (lf 1630279) (lf 16912449608) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 134155384815664) (lf 15638257863) (lf 15638257863)) (node (lf 3195157) (lf 7231862348601457147924) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630585349) (lf 3227987) (lf 8560181053094384680996) (lf 4630585349)) (node (lf 1315106069256880132) (lf 12482723864) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 133605361377491) (lf 9150593986731289870426) (lf 133605361377491) (lf 133605361377491)) (node (lf 7852679251) (lf 1099000917913403462) (lf 7852679251) (lf 7852679251))) (node (node (lf 7453250302387237781643) (lf 1597475) (lf 9002893911361545863218) (lf 7453250302387237781643)) (node (lf 11142328842871013457934) (lf 8265096193911231774748) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 104576584825608357357895706) (lf 1004410478438940684) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141303956283625) (lf 828737101985349640) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10182728842672787832836) (lf 14631329882) (lf 8117513259410799607882) (lf 10182728842672787832836)) (node (lf 138001394393259) (lf 100067235512366) (lf 138001394393259) (lf 138001394393259)) (node (lf 12987084341976450695200) (lf 909817291058266148) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056383) (lf 7748398199865981878284) (lf 2056383) (lf 2056383))) (node (node (lf 85837127663781805736230924) (lf 9297861653864642740240) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1035941177349128326) (lf 123159932829786) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129453998121) (lf 882806688410271800) (lf 62129453998121) (lf 62129453998121)) (node (lf 3473695) (lf 9002812830075578630164) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221798021) (lf 3318163) (lf 846774590507466800) (lf 13221798021)) (node (lf 126456052383878) (lf 1080980466318344216) (lf 126456052383878) (lf 126456052383878)) (node (lf 51132995510293) (lf 122604673695752) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727597867109) (lf 1044957723861254236) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1140973579) (lf 107212852920344) (lf 7748515317645549535288) (lf 1140973579)) (node (lf 63225878437907) (lf 11274879016) (lf 63225878437907) (lf 63225878437907)) (node (lf 53332555817045) (lf 860277698713649172) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980599027) (lf 8117396129536604045320) (lf 16980599027) (lf 16980599027))) (node (node (lf 5838675991) (lf 927848738104918074) (lf 5838675991) (lf 5838675991)) (node (lf 12685107357) (lf 1135002771931070510) (lf 12685107357) (lf 12685107357)) (node (lf 1990885) (lf 1004410480452206634) (lf 1990885) (lf 1990885)) (node (lf 1056881) (lf 7453313345080875483148) (lf 1056881) (lf 1056881))) (node (node (lf 8117414157133615890572) (lf 8855220860888101011472) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 58829979607051) (lf 954865381221662778) (lf 58829979607051) (lf 58829979607051)) (node (lf 1925227) (lf 1098983324787834936) (lf 1925227) (lf 1925227)) (node (lf 3211569) (lf 7305793440084505690132) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1122313) (lf 3285391) (lf 945859281344233520) (lf 1122313)) (node (lf 15637749925) (lf 8264898035527627112476) (lf 15637749925) (lf 15637749925)) (node (lf 16443416725) (lf 945860934235734024) (lf 16443416725) (lf 16443416725)) (node (lf 1135043461982863572) (lf 8559919828922833928200) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1187857) (lf 107212853280796) (lf 7453367414664683094076) (lf 1187857)) (node (lf 12416639155) (lf 927833887450136616) (lf 12416639155) (lf 12416639155)) (node (lf 6241820701) (lf 891794096455729172) (lf 6241820701) (lf 6241820701)) (node (lf 114852675792889672658288700) (lf 8117459179931387346952) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10330428900450345598984) (lf 1008919579315667022) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 565315) (lf 136351656640566) (lf 565315) (lf 565315)) (node (lf 1908965) (lf 107758515421232) (lf 1908965) (lf 1908965)) (node (lf 3482023) (lf 7453376395475658784780) (lf 3482023) (lf 3482023))) (node (node (lf 1269903) (lf 7822347307946563190800) (lf 1269903) (lf 1269903)) (node (lf 1695823) (lf 1008923970718318664) (lf 1695823) (lf 1695823)) (node (lf 1974501) (lf 891820491177246788) (lf 1974501) (lf 1974501)) (node (lf 3408193) (lf 801730896981262372) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597573) (lf 3195211) (lf 9002839860469435924516) (lf 1597573)) (node (lf 10805813393) (lf 819747494782369816) (lf 10805813393) (lf 10805813393)) (node (lf 1728595) (lf 8265105231896812109908) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 1004413780866187334) (lf 1974385) (lf 1974385))) (node (node (lf 5033271307) (lf 3391869) (lf 1098993765584617520) (lf 5033271307)) (node (lf 12684976293) (lf 7822257242551085383708) (lf 12684976293) (lf 12684976293)) (node (lf 16711950551) (lf 105012756086796) (lf 16711950551) (lf 16711950551)) (node (lf 70926621122665) (lf 7305649318299359805448) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12013707411) (lf 954870335063883822) (lf 8117513256112264724548) (lf 12013707411)) (node (lf 136351858475176) (lf 8265105207707556298792) (lf 136351858475176) (lf 136351858475176)) (node (lf 1826911) (lf 828752497765449764) (lf 1826911) (lf 1826911)) (node (lf 1056863) (lf 8559955859918876213260) (lf 1056863) (lf 1056863))) (node (node (lf 33537051025429) (lf 702640708586242064) (lf 33537051025429) (lf 33537051025429)) (node (lf 47834057990151) (lf 123159127523406) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577781959) (lf 1004410480989077554) (lf 16577781959) (lf 16577781959)) (node (lf 3375385) (lf 8560027921910960783380) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2483200005) (lf 3359063) (lf 9002920925262728740900) (lf 2483200005)) (node (lf 12282355881) (lf 15033171992) (lf 12282355881) (lf 12282355881)) (node (lf 8043744303020015894674) (lf 9298276037806919712880) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577896691) (lf 1004423676739420234) (lf 16577896691) (lf 16577896691))) (node (node (lf 1140957189) (lf 878297594512916496) (lf 7748542335944778924082) (lf 1140957189)) (node (lf 16040452267) (lf 9298140883638609985564) (lf 16040452267) (lf 16040452267)) (node (lf 121510733373595) (lf 909832137485139980) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905641238713) (lf 909801896485978120) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10182981046450943836164) (lf 16643981379) (lf 9003056054142271029322) (lf 10182981046450943836164)) (node (lf 138001260109979) (lf 119858445107246) (lf 138001260109979) (lf 138001260109979)) (node (lf 15101304993) (lf 990896932388569124) (lf 15101304993) (lf 15101304993)) (node (lf 1958111) (lf 891789696731316236) (lf 1958111) (lf 1958111))) (node (node (lf 88521223348365) (lf 7600815242275805528080) (lf 88521223348365) (lf 88521223348365)) (node (lf 40136939708425) (lf 131956428636256) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807456308923179341512744) (lf 1004411580903374904) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3195173) (lf 7453313349478921994260) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764803079) (lf 3473761) (lf 1098976173398310960) (lf 4764803079)) (node (lf 26940786647049) (lf 1135026961187029016) (lf 26940786647049) (lf 26940786647049)) (node (lf 14295916741) (lf 1004403881100640264) (lf 14295916741) (lf 14295916741)) (node (lf 13724918087124272316500) (lf 1099005860212703327) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 5301723143) (lf 107214597963800) (lf 8117459206319666413624) (lf 5301723143)) (node (lf 102816619585683) (lf 119858042454056) (lf 102816619585683) (lf 102816619585683)) (node (lf 6241869909) (lf 105013292957716) (lf 6241869909) (lf 6241869909)) (node (lf 16846315739) (lf 7305757404690416893960) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282159239) (lf 1135014320964337722) (lf 12282159239) (lf 12282159239)) (node (lf 138551150198940) (lf 8855401021365870575662) (lf 138551150198940) (lf 138551150198940)) (node (lf 1892547) (lf 909820589593149482) (lf 1892547) (lf 1892547)) (node (lf 17249050849) (lf 9002839847275296391180) (lf 17249050849) (lf 17249050849))) (node (node (lf 778273) (lf 116557896908816) (lf 778273) (lf 778273)) (node (lf 1053962173398212802) (lf 9298113878533520130106) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 2056427) (lf 1004410481660166204) (lf 2056427) (lf 2056427)) (node (lf 3309875) (lf 9002893894868871446548) (lf 3309875) (lf 3309875)))) (node (node (node (lf 22541666230281) (lf 3482023) (lf 891820483057057840) (lf 22541666230281)) (node (lf 101716168319113) (lf 95667980976156) (lf 101716168319113) (lf 101716168319113)) (node (lf 134704470204565) (lf 990866691188293640) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023543) (lf 666607514862911496) (lf 2023543) (lf 2023543))) (node (node (lf 10035244966473436872716) (lf 1116999920441557020) (lf 8117459208518689669180) (lf 10035244966473436872716)) (node (lf 16577405111) (lf 1008898681950765096) (lf 16577405111) (lf 16577405111)) (node (lf 123709890978005) (lf 1004413777510744084) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980599029) (lf 8117477194329896861704) (lf 16980599029) (lf 16980599029))) (node (node (lf 6107144219) (lf 981901280086278228) (lf 6107144219) (lf 6107144219)) (node (lf 1614019) (lf 117660227125306) (lf 1614019) (lf 1614019)) (node (lf 2007269) (lf 122608834625584) (lf 2007269) (lf 2007269)) (node (lf 3260681) (lf 7748542315054057996300) (lf 3260681) (lf 3260681))) (node (node (lf 1564823) (lf 8265096187314162008080) (lf 1564823) (lf 1564823)) (node (lf 13893198023) (lf 1117024657037197384) (lf 13893198023) (lf 13893198023)) (node (lf 1957999) (lf 909834883244310596) (lf 1957999) (lf 1957999)) (node (lf 3522881) (lf 891802890870849572) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204363) (lf 3457357) (lf 8560136017098110894116) (lf 1204363)) (node (lf 303139) (lf 1008898681950502936) (lf 303139) (lf 303139)) (node (lf 102158438002440724053245970) (lf 8855446078252865290324) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1657395039200722992) (lf 990900782491205702) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 10403029131) (lf 3506557) (lf 7231952437086679138354) (lf 10403029131)) (node (lf 1548459) (lf 981870486714122268) (lf 1548459) (lf 1548459)) (node (lf 136354475983060) (lf 1004400582834143244) (lf 136354475983060) (lf 136354475983060)) (node (lf 13872496543863466164280) (lf 8560027915313891016712) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12013756563) (lf 1080971124630487086) (lf 9003002007648207601732) (lf 12013756563)) (node (lf 16644513960) (lf 8855419032465845207080) (lf 16644513960) (lf 16644513960)) (node (lf 778319) (lf 1004406082002976804) (lf 778319) (lf 778319)) (node (lf 14093889000144529899614) (lf 6936714439023520940044) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 51129505521685) (lf 1008885487810838544) (lf 51129505521685) (lf 51129505521685)) (node (lf 98531217785703672605851654) (lf 123159530176596) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454243913) (lf 945860937054306354) (lf 62129454243913) (lf 62129454243913)) (node (lf 3490073) (lf 828743699055116308) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10000343173) (lf 3490135) (lf 8560280132286187012132) (lf 10000343173)) (node (lf 15503646889) (lf 100060390408216) (lf 15503646889) (lf 15503646889)) (node (lf 1744981) (lf 860268901815189512) (lf 1744981) (lf 1744981)) (node (lf 16577880275) (lf 990907373118521426) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731940491) (lf 107212047974416) (lf 7231970454783723536440) (lf 9731940491)) (node (lf 3288719377) (lf 783718698971414568) (lf 3288719377) (lf 3288719377)) (node (lf 138003407855771) (lf 1004418175020449804) (lf 138003407855771) (lf 138003407855771)) (node (lf 16712016057) (lf 1098953083654111240) (lf 16712016057) (lf 16712016057))) (node (node (lf 85771907383428) (lf 107214598111286) (lf 9003056064037875679324) (lf 85771907383428)) (node (lf 9224227824150620029082) (lf 138550143057966) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 876645) (lf 1044925280483532836) (lf 876645) (lf 876645)) (node (lf 8658067577) (lf 1044912086343614476) (lf 8658067577) (lf 8658067577))) (node (node (lf 121506572181645) (lf 8264898028930557345808) (lf 121506572181645) (lf 121506572181645)) (node (lf 1477220814650114056) (lf 138554572243056) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 136904835915945) (lf 945860937456959544) (lf 136904835915945) (lf 136904835915945)) (node (lf 3326245) (lf 9002839851673342902292) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10134560903) (lf 3162467) (lf 909828284765110320) (lf 10134560903)) (node (lf 57727112224777) (lf 1135039055815114776) (lf 57727112224777) (lf 57727112224777)) (node (lf 134705007206611) (lf 882780300131205128) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905641320661) (lf 630578717843881992) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 11745239183) (lf 119859854393368) (lf 8560199078488010473528) (lf 11745239183)) (node (lf 102266796662930) (lf 138549740404776) (lf 102266796662930) (lf 102266796662930)) (node (lf 68725718605853) (lf 1004400583371014164) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846119099) (lf 9002857859474782650376) (lf 16846119099) (lf 16846119099))) (node (node (lf 13745439023113) (lf 119859854393416) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094107697) (lf 9298167915131978907694) (lf 4094107697) (lf 4094107697)) (node (lf 1089999768121016514) (lf 1044940128319766570) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 1157563659344281824) (lf 8117414146134136815628) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 188431) (lf 131951059927056) (lf 188431) (lf 188431)) (node (lf 8634058124478159274122) (lf 1008919572671742024) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943787) (lf 909830485197799484) (lf 16040943787) (lf 16040943787)) (node (lf 3506487) (lf 7748542319452104507412) (lf 3506487) (lf 3506487)))) (node (node (node (lf 79790579942186610048679940) (lf 3277173) (lf 1044942872669356080) (lf 79790579942186610048679940)) (node (lf 1044936279962452104) (lf 100066027552796) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 12618104422856248672278) (lf 1044957718224109576) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986667575) (lf 7231790284410349322248) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731956873) (lf 92363808899107) (lf 8117513251714218213436) (lf 9731956873)) (node (lf 9076653869361651925142) (lf 7822347321140702724136) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733455517) (lf 1004423673115541524) (lf 121510733455517) (lf 121510733455517)) (node (lf 17249050869) (lf 8560235080896750436360) (lf 17249050869) (lf 17249050869))) (node (node (lf 10537361555) (lf 1135023667417153620) (lf 10537361555) (lf 10537361555)) (node (lf 1613893) (lf 138550948364346) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 122609640030256) (lf 16443547813) (lf 16443547813)) (node (lf 3260685) (lf 8117513225325939146764) (lf 3260685) (lf 3260685))) (node (node (lf 8191210140627507527822) (lf 9298167898639304491024) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13893165199) (lf 8265096221399022469198) (lf 13893165199) (lf 13893165199)) (node (lf 7449927727) (lf 1004418178778546244) (lf 7449927727) (lf 7449927727)) (node (lf 3260741) (lf 1098968476816900132) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 90119) (lf 3227975) (lf 6936804524210208047140) (lf 90119)) (node (lf 6509830173) (lf 85766739034136) (lf 6509830173) (lf 6509830173)) (node (lf 16175079569) (lf 9298122896727891165262) (lf 16175079569) (lf 16175079569)) (node (lf 16175194287) (lf 1044942872669577284) (lf 16175194287) (lf 16175194287))) (node (node (lf 756683911430455428) (lf 3424633) (lf 1098987168514752560) (lf 756683911430455428)) (node (lf 12550791339) (lf 119857237147676) (lf 12550791339) (lf 12550791339)) (node (lf 16577650887) (lf 666609717040283660) (lf 16577650887) (lf 16577650887)) (node (lf 16577880279) (lf 8559955857719852957704) (lf 16577880279) (lf 16577880279))) (node (node (lf 1204243) (lf 1008913530189774888) (lf 7453376426261984362564) (lf 1204243)) (node (lf 66524279136281) (lf 7896161319033439420456) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103053717661) (lf 1099000914557960212) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980549821) (lf 6051198665889813790732) (lf 16980549821) (lf 16980549821))) (node (node (lf 14698111123) (lf 1008926176385433690) (lf 14698111123) (lf 14698111123)) (node (lf 125357547602052) (lf 15033172040) (lf 125357547602052) (lf 125357547602052)) (node (lf 7047274567) (lf 127550328922160) (lf 7047274567) (lf 7047274567)) (node (lf 3490065) (lf 9003056020057410568204) (lf 3490065) (lf 3490065)))) (node (node (node (lf 872488965) (lf 3490127) (lf 8560172045895129923620) (lf 872488965)) (node (lf 1315106069458231330) (lf 95662343831576) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 118211795902611) (lf 9150593984532266614870) (lf 118211795902611) (lf 118211795902611)) (node (lf 1974505) (lf 1044957722384859206) (lf 1974505) (lf 1974505))) (node (node (lf 11476885643) (lf 3441023) (lf 7748515314347014651954) (lf 11476885643)) (node (lf 1548429) (lf 7896134290838605381660) (lf 1548429) (lf 1548429)) (node (lf 51133398278219) (lf 1004406080392364044) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775554745) (lf 8560054936911655288840) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 15944596496403) (lf 13826023502) (lf 8560280150977884684358) (lf 15944596496403)) (node (lf 103916399648939) (lf 9150666016837537234984) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843297) (lf 891802892548751396) (lf 1843297) (lf 1843297)) (node (lf 2105535) (lf 8117306059743079727116) (lf 2105535) (lf 2105535))) (node (node (lf 85837127663781805736280084) (lf 702640711539064848) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 127007486173319) (lf 123159664394326) (lf 127007486173319) (lf 127007486173319)) (node (lf 62129454227529) (lf 1044957721042681906) (lf 62129454227529) (lf 62129454227529)) (node (lf 3359007) (lf 990873288056373268) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221601413) (lf 3490139) (lf 8117450191423830261802) (lf 13221601413)) (node (lf 100067236446342) (lf 123151745351704) (lf 100067236446342) (lf 100067236446342)) (node (lf 46734814781461) (lf 1004392885984198664) (lf 46734814781461) (lf 46734814781461)) (node (lf 9224480056519836713138) (lf 1098993765584724050) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537246853) (lf 1008913528579162128) (lf 9002857885863061717048) (lf 10537246853)) (node (lf 7583703057) (lf 9297942731852075089960) (lf 7583703057) (lf 7583703057)) (node (lf 9224371956933029609626) (lf 1044957718492545036) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8255332411) (lf 7231952413996934955016) (lf 8255332411) (lf 8255332411))) (node (node (lf 116558702747780) (lf 1080971125167358006) (lf 116558702747780) (lf 116558702747780)) (node (lf 8389107771) (lf 1008901980485648430) (lf 8389107771) (lf 8389107771)) (node (lf 106994141370981130044981282) (lf 860288695306485802) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034785) (lf 6936804511016068513804) (lf 8658034785) (lf 8658034785))) (node (node (lf 8117414157133615939732) (lf 7822203192758487072784) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 7181295691) (lf 8855446061760190873654) (lf 7181295691) (lf 7181295691)) (node (lf 1117020816129425576) (lf 1004423675531460664) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3359023) (lf 8117414150532183326740) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1237127) (lf 3260777) (lf 882808885621522480) (lf 1237127)) (node (lf 89464347826477860678565896) (lf 7822176177757792567324) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14832803989) (lf 909832137216704520) (lf 14832803989) (lf 14832803989)) (node (lf 139104664461525) (lf 7453115184498247565320) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 13892706439) (lf 878297595318222876) (lf 9003002001051137835064) (lf 13892706439)) (node (lf 1499191) (lf 7600896320263237877800) (lf 1499191) (lf 1499191)) (node (lf 6510321693) (lf 882786897200971796) (lf 6510321693) (lf 6510321693)) (node (lf 68727329235005) (lf 8560172030501967134728) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 84626873552489231146975240) (lf 954876383787122766) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1441222253529661472) (lf 119858981978166) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 7852564549) (lf 101161445556272) (lf 7852564549) (lf 7852564549)) (node (lf 3285391) (lf 8117450174931155845132) (lf 3285391) (lf 3285391))) (node (node (lf 1564833) (lf 963849490866438160) (lf 1564833) (lf 1564833)) (node (lf 182525104832580) (lf 1117009263874179144) (lf 182525104832580) (lf 182525104832580)) (node (lf 1974507) (lf 1044940129527726140) (lf 1974507) (lf 1974507)) (node (lf 3522875) (lf 8560280123490093989908) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1106053) (lf 3424585) (lf 7748461263454904713252) (lf 1106053)) (node (lf 270353) (lf 1080949679992307736) (lf 270353) (lf 270353)) (node (lf 131956429406352) (lf 9298140911126400680014) (lf 131956429406352) (lf 131956429406352)) (node (lf 16040911023) (lf 1099000917779185732) (lf 16040911023) (lf 16040911023))) (node (node (lf 92368641532036) (lf 3187075) (lf 1098989367538040880) (lf 92368641532036)) (node (lf 15772115115) (lf 138548935098396) (lf 15772115115) (lf 15772115115)) (node (lf 9076798001593970114710) (lf 1004392886252634124) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577650871) (lf 6789140484234552836104) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570453523) (lf 878304193596047406) (lf 8117477227315245695044) (lf 5570453523)) (node (lf 66524279021593) (lf 9150539916047970631720) (lf 66524279021593) (lf 66524279021593)) (node (lf 1135030266232520860) (lf 860285396368900132) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1056891) (lf 7231790286609372577804) (lf 1056891) (lf 1056891))) (node (node (lf 8043618171440365453450) (lf 1135030264486920288) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 47834058006599) (lf 116562057658446) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908967) (lf 860288695843356722) (lf 1908967) (lf 1908967)) (node (lf 3277077) (lf 7453223277486374420500) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409392645) (lf 3277139) (lf 7748542328248197529636) (lf 1409392645)) (node (lf 11342749829) (lf 589848) (lf 11342749829) (lf 11342749829)) (node (lf 120410953375891) (lf 9298167939321234718810) (lf 120410953375891) (lf 120410953375891)) (node (lf 7852679219) (lf 945866978798223434) (lf 7852679219) (lf 7852679219))) (node (node (lf 1155085) (lf 107212047581200) (lf 7453376416366379712562) (lf 1155085)) (node (lf 1360147563827027982) (lf 8855392004271011168284) (lf 1360147563827027982) (lf 1360147563827027982)) (node (lf 121510733439179) (lf 891817738975625228) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249018101) (lf 846751500763267080) (lf 17249018101) (lf 17249018101))) (node (node (lf 83418980732527781374738436) (lf 15033983072) (lf 8560235117180634153034) (lf 83418980732527781374738436)) (node (lf 138001394393243) (lf 102266258800686) (lf 138001394393243) (lf 138001394393243)) (node (lf 1585337444088922144) (lf 1004413778584485924) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2023663) (lf 828739301008605196) (lf 2023663) (lf 2023663))) (node (node (lf 86322065875085) (lf 6420223621556246741008) (lf 86322065875085) (lf 86322065875085)) (node (lf 1035945575395639430) (lf 131956025983066) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66527500509225) (lf 1004410481391730744) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490079) (lf 6936804515414115024916) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7231862348606289805445) (lf 3375457) (lf 882803388063301680) (lf 7231862348606289805445)) (node (lf 126456052433030) (lf 1117009263874179096) (lf 126456052433030) (lf 126456052433030)) (node (lf 64327672045589) (lf 860285394489851912) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727597867093) (lf 1098999263142862940) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3154255887) (lf 107213658325016) (lf 8117450199120411656248) (lf 3154255887)) (node (lf 11289920815357227327522) (lf 113260972589096) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 6510321755) (lf 738671709124853780) (lf 6510321755) (lf 6510321755)) (node (lf 16980599019) (lf 8560117987306438590472) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838921751) (lf 963877535123947578) (lf 5838921751) (lf 5838921751)) (node (lf 16980091067) (lf 8265096203806836424750) (lf 16980091067) (lf 16980091067)) (node (lf 1876163) (lf 891817740988891178) (lf 1876163) (lf 1876163)) (node (lf 1056865) (lf 7748461250260765179916) (lf 1056865) (lf 1056865))) (node (node (lf 270363) (lf 102264245534736) (lf 270363) (lf 270363)) (node (lf 99740291233317385788735498) (lf 1008908577555415098) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449960491) (lf 1099000916973879352) (lf 7449960491) (lf 7449960491)) (node (lf 3244337) (lf 7748515297854340235284) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13745036271623) (lf 3375473) (lf 990895278289027120) (lf 13745036271623)) (node (lf 12416524425) (lf 8855193845887406506012) (lf 12416524425) (lf 12416524425)) (node (lf 134705007206597) (lf 945830694914506760) (lf 134705007206597) (lf 134705007206597)) (node (lf 1117027414004498644) (lf 9002641686692668473352) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 26939175837705) (lf 927848736091652124) (lf 8117450201319434911804) (lf 26939175837705)) (node (lf 101717107957911) (lf 954855485617012776) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718556701) (lf 1004411578487455764) (lf 68725718556701) (lf 68725718556701)) (node (lf 14020102025499227422780) (lf 8560181037701221892104) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 10330428900450345582600) (lf 1080977173353726030) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 581699) (lf 138550679928886) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 122608700391472) (lf 16443580645) (lf 16443580645)) (node (lf 3178761) (lf 8117459182130410602508) (lf 3178761) (lf 3178761))) (node (node (lf 1564827) (lf 8043708236831480463376) (lf 1564827) (lf 1564827)) (node (lf 12322920488879339946054) (lf 1008926169741606984) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 2072817) (lf 891820484734795844) (lf 2072817) (lf 2072817)) (node (lf 3440961) (lf 828752495148138532) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138823) (lf 3244363) (lf 7231970443788607258660) (lf 1138823)) (node (lf 15100813469) (lf 92363808899096) (lf 15100813469) (lf 15100813469)) (node (lf 50033618231379) (lf 8855401042256591503444) (lf 50033618231379) (lf 50033618231379)) (node (lf 1657395039200723048) (lf 945864786217418822) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5033287691) (lf 3416479) (lf 1044956066809086000) (lf 5033287691)) (node (lf 11476967565) (lf 927827290380369948) (lf 11476967565) (lf 11476967565)) (node (lf 16711950549) (lf 76972189679628) (lf 16711950549) (lf 16711950549)) (node (lf 66528306077753) (lf 7453223270889304653832) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161191059) (lf 963877534318641198) (lf 8560235113882099269700) (lf 14161191059)) (node (lf 16644513974) (lf 8855401018067335692328) (lf 16644513974) (lf 16644513974)) (node (lf 794719) (lf 1004403882979688484) (lf 794719) (lf 794719)) (node (lf 1007727) (lf 9002677717688710758412) (lf 1007727) (lf 1007727))) (node (node (lf 51129237069845) (lf 756683904919994384) (lf 51129237069845) (lf 51129237069845)) (node (lf 56630687883271) (lf 136353267253326) (lf 56630687883271) (lf 56630687883271)) (node (lf 2023655) (lf 891817741525762098) (lf 2023655) (lf 2023655)) (node (lf 3408153) (lf 9002749779680795328532) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630683653) (lf 3408215) (lf 8117513238520078680100) (lf 4630683653)) (node (lf 11745435783) (lf 16107044888) (lf 11745435783) (lf 11745435783)) (node (lf 8929188018558074372242) (lf 860264503768612872) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846332147) (lf 1044946171204460618) (lf 16846332147) (lf 16846332147))) (node (node (lf 1946296333) (lf 9663963152) (lf 9002920932959310135346) (lf 1946296333)) (node (lf 16040452239) (lf 8855446047466539712540) (lf 16040452239) (lf 16040452239)) (node (lf 138003542139035) (lf 909804096918732812) (lf 138003542139035) (lf 138003542139035)) (node (lf 16712114361) (lf 945830694041813000) (lf 16712114361) (lf 16712114361))) (node (node (lf 10182981046451145187332) (lf 16644595832) (lf 8560280157574954451026) (lf 10182981046451145187332)) (node (lf 138001260044443) (lf 123156980039726) (lf 138001260044443) (lf 138001260044443)) (node (lf 2105569) (lf 990882084351082532) (lf 2105569) (lf 2105569)) (node (lf 1958079) (lf 909804095509233676) (lf 1958079) (lf 1958079))) (node (node (lf 103914654638229) (lf 7822176171160722800656) (lf 103914654638229) (lf 103914654638229)) (node (lf 57729259986953) (lf 136354475212896) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751456828358694338600) (lf 909832140437930040) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3227941) (lf 7748461254658811691028) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764852231) (lf 3490145) (lf 846777889042399280) (lf 4764852231)) (node (lf 57727649128485) (lf 1080987063388209176) (lf 57727649128485) (lf 57727649128485)) (node (lf 16443416787) (lf 860290892048072712) (lf 16443416787) (lf 16443416787)) (node (lf 13724936101522781798484) (lf 1099005867393450088) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5301985295) (lf 13086818328) (lf 8560181064089500958776) (lf 5301985295)) (node (lf 133603213631667) (lf 123156577386536) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725718605909) (lf 81370236190740) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846315707) (lf 7453331357280361742344) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429642887) (lf 113262784528456) (lf 14429642887) (lf 14429642887)) (node (lf 1564859) (lf 8265123225404600696878) (lf 1564859) (lf 1564859)) (node (lf 1990891) (lf 945849386612178986) (lf 1990891) (lf 1990891)) (node (lf 17249018097) (lf 7231970430594467725324) (lf 17249018097) (lf 17249018097))) (node (node (lf 221207) (lf 117657408552976) (lf 221207) (lf 221207)) (node (lf 981897982089117834) (lf 954876376337989704) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1925323) (lf 891817742196850748) (lf 1925323) (lf 1925323)) (node (lf 3326259) (lf 8117459186528457113620) (lf 3326259) (lf 3326259)))) (node (node (node (lf 40133852274697) (lf 3506545) (lf 909834881834975280) (lf 40133852274697)) (node (lf 128105521160357) (lf 8264925057125391384604) (lf 128105521160357) (lf 128105521160357)) (node (lf 9003002017000365523092) (lf 1004423672310235144) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147495) (lf 6567707497755597504520) (lf 8121147495) (lf 8121147495))) (node (node (lf 10035244966473436872712) (lf 1135014318951071772) (lf 8560181066288524214332) (lf 10035244966473436872712)) (node (lf 12282388631) (lf 1080956277062434856) (lf 12282388631) (lf 12282388631)) (node (lf 139103322218715) (lf 945837291984273428) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105067245789) (lf 8560199052099731406856) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 6107127827) (lf 1008922877850550356) (lf 6107127827) (lf 6107127827)) (node (lf 1630403) (lf 123157785346106) (lf 1630403) (lf 1630403)) (node (lf 1876165) (lf 111057050353712) (lf 1876165) (lf 1876165)) (node (lf 3293449) (lf 8117477196528920117260) (lf 3293449) (lf 3293449))) (node (node (lf 1826967) (lf 8265105194513416765456) (lf 1826967) (lf 1826967)) (node (lf 16040714443) (lf 1135043453861691464) (lf 16040714443) (lf 16040714443)) (node (lf 7584211023) (lf 1004413780731969604) (lf 7584211023) (lf 7584211023)) (node (lf 3547567) (lf 909817289648767012) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597579) (lf 3359055) (lf 7305793448880598712356) (lf 1597579)) (node (lf 352291) (lf 1080956277062172696) (lf 352291) (lf 352291)) (node (lf 102158438020455122562727954) (lf 9298167936022699835476) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13577380161132323209264) (lf 990900776048754758) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 11476770955) (lf 3539325) (lf 7748461271151486107698) (lf 11476770955)) (node (lf 1400973) (lf 1008892084880998428) (lf 1400973) (lf 1400973)) (node (lf 16644751572) (lf 860288693293219852) (lf 16644751572) (lf 16644751572)) (node (lf 13872528070710259417144) (lf 9002749773083725561864) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14161240211) (lf 13087719478) (lf 9003056050843736145988) (lf 14161240211)) (node (lf 1531963) (lf 9298140890235679752232) (lf 1531963) (lf 1531963)) (node (lf 1843423) (lf 882810541331480612) (lf 1843423) (lf 1843423)) (node (lf 2105595) (lf 7231862344203410636812) (lf 2105595) (lf 2105595))) (node (node (lf 33537050976269) (lf 6198808649475800924176) (lf 33537050976269) (lf 33537050976269)) (node (lf 98531217821732469624815622) (lf 131955623329876) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500755017) (lf 990896933328093234) (lf 66527500755017) (lf 66527500755017)) (node (lf 3375389) (lf 846758097833033748) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074084997) (lf 3539287) (lf 9003001990056021557284) (lf 11074084997)) (node (lf 15503532167) (lf 1008906378532012056) (lf 15503532167) (lf 15503532167)) (node (lf 51132995625029) (lf 666607518017028104) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880243) (lf 1004423677276291154) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537246859) (lf 927848735286345744) (lf 7305757431078695960632) (lf 10537246859)) (node (lf 7583703087) (lf 7822203205952626606120) (lf 7583703087) (lf 7583703087)) (node (lf 138003407790235) (lf 990868890211549196) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445854497302812360888) (lf 8117369107938839773192) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 954848892909928580) (lf 927848737836482614) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9224227824150619963546) (lf 819750794525327406) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942181) (lf 1098983323445657636) (lf 942181) (lf 942181)) (node (lf 8658067569) (lf 1098955282677366796) (lf 8658067569) (lf 8658067569))) (node (node (lf 121508719730837) (lf 8855193839290336739344) (lf 121508719730837) (lf 121508719730837)) (node (lf 1477237857281687560) (lf 138555109113976) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 136904835899561) (lf 945857083193573432) (lf 136904835899561) (lf 136904835899561)) (node (lf 3522857) (lf 7231970434992514236436) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1122439) (lf 3309923) (lf 945857082320945200) (lf 1122439)) (node (lf 31339370061833) (lf 6420223628153316507676) (lf 31339370061833) (lf 31339370061833)) (node (lf 121510330785941) (lf 1004410478170505224) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104664576213) (lf 6789032397843495747592) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 13892722831) (lf 123158389325848) (lf 9002920936257845018680) (lf 13892722831)) (node (lf 133053390700723) (lf 819747495990444072) (lf 133053390700723) (lf 133053390700723)) (node (lf 6510321749) (lf 860288693830090772) (lf 6510321749) (lf 6510321749)) (node (lf 9298289549712696230074) (lf 7305793433487435923464) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 31337759301641) (lf 123158389325896) (lf 31337759301641) (lf 31337759301641)) (node (lf 8657510449) (lf 9298276001523035996206) (lf 8657510449) (lf 8657510449)) (node (lf 1876069) (lf 1098971775352168490) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 8560136003903971360780) (lf 3162371) (lf 3162371))) (node (node (lf 10551960966120767406094) (lf 136349106503696) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 6241738821) (lf 1117005965339246664) (lf 6241738821) (lf 6241738821)) (node (lf 16846250187) (lf 1004413780195098684) (lf 16846250187) (lf 16846250187)) (node (lf 3522871) (lf 8117477200926966628372) (lf 3522871) (lf 3522871)))) (node (node (node (lf 79791760605864921497911300) (lf 3309941) (lf 1098986069003108400) (lf 79791760605864921497911300)) (node (lf 1400875) (lf 102265050841116) (lf 1400875) (lf 1400875)) (node (lf 12618104422856248573974) (lf 1098983321566609416) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130803) (lf 7305577260705321746440) (lf 16712130803) (lf 16712130803))) (node (node (lf 9731940489) (lf 92363809120296) (lf 8560235109484052758588) (lf 9731940489)) (node (lf 1515577) (lf 7896134297435675148328) (lf 1515577) (lf 1515577)) (node (lf 139103053766813) (lf 1044940126843371540) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224719069) (lf 9002956938666584981512) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10537361547) (lf 981902379597906006) (lf 10537361547) (lf 10537361547)) (node (lf 5704851525) (lf 13825065032) (lf 5704851525) (lf 5704851525)) (node (lf 15369543845) (lf 120959097602096) (lf 15369543845) (lf 15369543845)) (node (lf 3293453) (lf 8560235083095773691916) (lf 3293453) (lf 3293453))) (node (node (lf 1318945) (lf 9298239956233342550032) (lf 1318945) (lf 1318945)) (node (lf 8781650092016033906830) (lf 9150539936938691559502) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449731119) (lf 990899682979577924) (lf 7449731119) (lf 7449731119)) (node (lf 3293509) (lf 7305712384087305895972) (lf 3293509) (lf 3293509)))))))
set_option maxRecDepth 524288 in
private def p38909 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x130629084c0870b0dd41c2438386ea0e0a1eec37907b90f5e1bc83d687ab0de41ea443386f610ca1a0c35706810cee1ab833a86730d5c19c443b86f610ea21ac37b08690ebe1bb83ae891f148c24742fd86b20bf21d8c37707610eb61bb83ac87530ddc1d443ab86ee0eaa1ecc37907b10f6e1bc83da88730dec21c44c98a421322262c5210989130e29084c2898f1484263515186f2454292bc37724ad489e1bd9226a4fb15f48eb519986b2466293dc04722d111d60258474a3c3042c16891e1026949e60b5927790a61e6644487988573091c1268593057149d608b81448f531ea40ef5273806e0e028fac13523ea0e02938c7dd107b216441e47db91121f6a937c287067149b60c081c2a4d7091c124800f0a9208ca934c65524cf0e043ff887ea4cb042c571526388ce023a930c30f10fd497e2cb858f0d7d49762f285eb0ab9496e0c58140a4b31ce415b81fca4af01ac2cc83b0a4ab0394070802287030db41c052538aaa006c12552518a2e1d3c295524f9f4e41bc0cf8f3aa437486c50b830315bd486e184921aa49b1b4427f870c886f0dec21b524b840a0d140b981a6a493112488a524788a2112488b5245840e216c0d387a58fee1e92921c213246949060bd86cb082e12aa90fc6d30675180e90f90231f1a110c812452f8a2e14ba1c4c0410711171e2c785c68c03180c300855ca47f214c443c889110d48f628b820709c614aa50ac30b061a0c1450a523b818a072a91ccfe9223a111c89c4ae386da00dc09991f5070110de322843694832b8c5205237a0fe3eac2239094886f048421b52358a2e1d3c29591bb06cd48ce1bc85e30ab90cf61ab833c810f00fc02f808695c70c241818ae2948329041808a20a463045c21c522f802a006c043522da44a48a2915c5230a3e1272914c05f0499489e2908523086548962cb85930e710b4611082d0a4470dec08b8436a4431b4c19e521fa43e3e4421f8f92a43f11342239036a43b0dec21b521b860228f290cc58700aa16dc040921790d21dde4268776a42b00f404548138b1e09223e3c8130f8d484e06782ae867f0d5c19f521186ae1b4c19f520f83020722906c5630b6d0a0610f80930501482e307860b0ab9482610f80930509481e1dc8563070148169028303061a2db2902ca39060a28aa901c0490279480610f809905091ffe42687fea3ff15fc0268232905f15f43354791821a00d4224918f0f1e04ca187c84d0f2108ae2b4821d105e20a4436888f0f7221ec115830f0ca947f635b831ca3f715d4383866aa3f31c248fbc4650cd947d640087938fd21e4a8f9cefb1e06111477251f18aa2154c36f51ef8a96153436f51558b3245528f6c56d0b1e470a8f5c5f90ed947a62fc861ca3cf1d0c1b251e5818a02fc8a280630045478e3e087b2a3c31f443c551dfa3861d4439c51dd86ee149429183b0a3b7026414151d985120a2c1ed47d1911e1f428ebc049046547562ae865b0be5474e090843aa3a31dc43fd51cf85da455216cc02322ba0b6417e51cd81420f5a8e5c18302fe0f5a8e4c52322be008c0be81fca38f228c3e347a1912e1e828e2c813103d470e36786cd0ab9470605083d8a37f02841ed51bd8daa10a4262452d8a2e084c8dc852d23771fcc42bc85910ad46e61098368a36f0d5c36d86010e7146d629083570dba1ce21c3c04b070d46ce331870ca363191409082e0839b18d42ae86810cdd072e0e581e1039946be228810b026946b62b2822aa35708a48d4c07f234f1ed43b8c8910ee146963698738a34720d44518794a3430974114519f8ec21fe28cec2570451466e2a78549075908b610e822c8ecf1d9c43e8656a3331a3c0ac82fca32f1854206519581fe02228c9c6430dba0b8a8c8c449021a04d28c7c569045946361b9862d021a107a8c5c1350f1f1ee4356c86d0f1d1a8e35186ad0e7146260a6867902da1a7c8c3c79d10b2222a8c2c46d011d051e0a5867b05d61a7c3ec88a31109050636884c4811f051c0098140811b023c007808ca307170c8c0c6a90d721ce28bec37922f945fe8bc813ca2fb178c05583d8a2f71b6c19d5179822604440fe517786b60ae28bac5250c220ffa8a2c1af036a02fc0fe81110192008c0d781b52289202e426880a9027228c4374803911e204a3b0c761100545ce401888f10c5207643a881c88eb0dd423a47c1911e1f028b8c805102900163b3882e8003001400088658b0e0e723b1c76310c920163b18804a2df0dd42358384a2db0dd42bf8386a2d70a8c79844758af611d28b4c3750ae20e1a23ac4750711459e3a2869aa2cb11ac8b1c37507111f4e1ba83868f871f4c44187c28f0b21d43c25161842a03040e2515f82a6055c011515d82aa0544011515b8a42037c06d80230856131426185df07b1456636881830989455e06782bd01ed4556035824c8edb21543b688730c39454e08a82e08ce7020c04280228cdb19cc2a6866ca1b7078c0f581c8a197432c86783e121b5432e1f183e5219545460bf818307b5453e0f281ed03914536225843f21c54526176831684530874114491d8aa60b5c12748c9a292247415e88c8a2970de41ba90f321f60f7c8815149857e0b1c45a514780c6451603381fc8717011c1c55143808605128a0d1412286009c0158f06a287450473880311cb14506014802f006a396a89fc21306c9) (ReplayFast.packedGroup 6 0x2e2a975c40117162e5c03b80d101e14ba62fc82bf25c54b9e06e92e5850e45da96fcbbb177e1cfc54684f106860d5496f89df058e4b1c97187ed0e2e4a1a96fc73f04ce0d0c2018b970bee4b7c5d886dd031a4b8c15f8b3b050e0d04298823523621312971d2c725c34aac30e52df8e7e13c40ba86c3078a1bbc96584aca5bb21043cf529d831a131a44fc6ef06c31e9444f4267a53a099c1a98a8c84cf099c1b08bb715b60d0c10384e70e9e48d4942825310b61fd489f529d86c22edc1098bbf0e822b6c1a184e5250a48d4428887d253a4b6e5bd92cf8d8a1bba961c05f04951c4e272928a86c34b3c1a192c315b61d6c28f840708024a544ef8b8b172e01e410780d101ee1e0c3c291c7103e1fc41b0836706021c4c5b6921307e20fcc1ac8b3b078a0e3c3038bb117521b443478738a5874b0c5df52d98b1e092a96bc57707054b0e9678adb0686101c20089df17162e5c03c80d10e864a5410792c2a5ab060c26352d38b320eba968c6c309594b3e56d8bbb058a0d0c5c585ad0c364b3643c87f525724b12965c7e911394b262fb8b96a35f46bc30e4621831a1b74263461b8c421c4c30d52c7840a4b163a68366a5870d9c07b87978f0e1fca133c26706a61e5a960c213257f1d3c1b392bd8fe6215c29752bb81ba45da95cc20b14714ad601f82328f2f2a343cb8bb709ce2a343cb8bb7040e0d0c95a9234a56f037494c52b584ce2b6c16285ef17754ace439861ea5631b4426352af8bee0e3c1f952ab8fea21e23cbca8d15b628e43cb92ab13be023456d82c3147201d474682a1016e3972955c40708062e2c5dd8b9700f613b42d682c50bee2e842488ba9071e0efc40788710c351e5e5468a3917161e5c0468adb00f6099c95582a31d354aae9558a388f2f2b6c03d826706860c243cb8407177616b41628ff91d72425c01f91e48f2f080428084f717422ec4095817502de069c3d08796a557277c5468201068613dc5d880b702ea06a43d087ed06120b0c1b051af90ee14ba133c267177e4aac8d752ad8f3a1fca955c26717162efc56d8a3900f64aac0468a3915b60c7418492951d594aae203840317762e5c39f85ad0bee13ac5d08617092221c45d4880f071e0efa954c37f078a41da133ca39177e2b6c1a18267176e1d04106928510b61fd4953c309227d099e18e8a3915b60c245c5807b252a3ab40468b8b15b628e403d8267177d4a963fb80f71676032c0688287254745dc3088b96a543101c2018bbb172e16b42fb861e90ef215c43b529f903e1e0a94ec2c505860aec5dd89df16764a6e06e82872533181c8bb52978c2245da94ac2c505862eec20389dea52702dc07c47bf8bfe0aba133c40708062eec5cb873f0b5a17dc13386190f7e21e2948c57107054a3e00287fca51b1b0c255528ba50a1bbc944c87d10a14a1e43e86eea4df004c90e52598fe6490642b9282a43303445cb52078d861bba8f2c5730465476e0c18bb0a3b31dac42751d580b601740fe47af8ed21eba3c4c0f50c3a1e2443c51b38ace49a28d7c4e5176d46b67f985671ff946763a0918f89d24a128adc4451f411f9e3f3885aa2af048432282e29483010c8f24a1581b2456a455c35b24b10b661ac82d8915315d48ea48a7876e4862295c7470a55051e1838146914b0d5c93748a38a32490244bc02d240d225650a8a408f2308743c848918ba2476a447c37923b121961b78864911300d48c748838ad208b243ac21d2359216601b91ae909b1d448d948478aca4672112c21d04490a1610f82848507087c14143cf86e20f3a3fbc20f22ad0e661b78398873f0dbc1cf4227843a089a169c22105a50b3e11082ce883b0dcc20e439b86de0e6a1cec36f07390e861b783a088330dcc20c442186e6108220dc373083512b628c84ac87e314741f847ab8fee1eaa3fac7f70fe91f9e3fb87e68fbf1fdc3ef47bf8fee1efa3c4c7f70f11077e42c81de8f4721643d1482790b2209a3f4c859108d1e1e42c87868f3b21643ce400d8fd200323dec7e90f791e063f487808ef31fa43bc47d78fd21f5a3b4c84d0ed1212e426884a8eff21343bf4831909a20c2439c87510e5209643a8824902321d440847c990ea1f2241cc8891071203e444880e90fb225c44a4843912e210a40dc89710351f8e44b87e290bb228c42e476b91461daa420c8a3108120d64518834903f228c40f47e191461f823ecc8a30fb121b6436887c902f220c40b47cf91061f3a3bdc8830ef51f3644887cc8a8f223c2a3475f911e1d7a414c88f10511c76455871c9143229438e486191521c7242fc8a70e392176450871c8a8f21742a347b190c2151a3d7c85f0a8d077e3d781de8f5b1eb40ef47ab8f62077a3d3c7ab03bd1dae3d381de801b1dac00647698ed200323b2c76500191d7e3af800c89571464255447d8a3611f223dc51b08f511fe28d847e87df14741f743f38a3a0fca20fc373083d4a1628b852a8a53145c294525b8a42496a941c21324a1487e1ab921e87130dd41c441418a420502043c26b010d0e2e1ba838aa4430d5c910523186f648c28e7c599239d46e63a791b8a403174490051cb86f2472a8e6c3792399474e32291d2a37f0de48df528180c2466a8e0c37923810e1e1ba8386a37b14848de527f808e1f4a8b2c57122c945ee1ab917aa2b313fc8ac516f809645ba1ffc52507fd)) (q (ReplayFast.packedGroup 6 0x2efc3a1908b16764a945bd8347263a0d9a90cc217039607248b791cb20ed422e06884cb09f2140c5d88ba126820f141bf882110360f9a3c4c9df041e2eec845874d26424a8c14f92c922ee17d430892190f114a8e8a287a113be085c1338bbb21164c849518bbf0a0a3cec0e581c922de3ccc1ef8f370bd24542951c74d041e099c99392c926462dec1a392ef01a20a7c95152c9819603a49648788a64f099c49b8f31254a4cc2990c9df041e422c5dd8267228a1e8410b8937015e4a945bd9309177e14140e5914f039245bc0c190772396223c94b53098e9a099c36283472642132c26c91daa54b060445282872646070c08a82a9009249528a2d309176e1e84209874f13be083c49b92a5018e02fc99393431afe360c942852d10aa1e1407a80f9019645147d3816314714d0e27292fca64f1d3c49b84cb036606e4942852d10aa1e1407a93270196034459d8b9706b614940fe915d24094c2605792a584ce1e842098bb713be083c9528b3b0c0e4c248a792e516f64bf4272834720dd4c265db874f099614b491a92fd04ce24dc1a38b7b03020a1c452833f0c86179c2f6855d04864812952c41325fa099c9a189df176e1d3c10784e520de4a141a3885516f61e1498492a4a68b1a1c39c534393be083c0678bb70e9e132c94288550f0a03dc98489dea6830f1499fc5ff07e14cf636b833d267718fc39c53398bfe0ab299bc5b7266b1d8c3da532383024c8a909c0610111422e9098b3aa0ef422c1f283e320ed422e83d83e12115484e5dd874d0bf2277c30e886f238e484a999c6db067d4cc61a38b7aa3d71d2c8f5852ea3b7476c0e4532f8ebe4a4e3d9822c8f431e8454689df25262eec2f78bbf13be2a343d09293177610045cb932f057a2cec1618adb016e080c1a592eaa65f277c0688a8d016e080c07a87850fe24a7c97e532d850e4b940f69210a65705cc1a281a8a53f0d2c3a18366a5274a4c05b932b1676099c1638203068a0d2c5bd8bbf050e48440f692e50bea18445cb80d1253a4a7c07a532b858e1d341019329819e17e43c447a1951a2edc27389df016e080c209874f250a21543c2932716761e8497ec5ef177d1e8642887a10406099c1a592fd03522dec0b88175050e2ec436e833ea64f033c15e80f4a64b1d049425323850e4be697287178e560cfa1f7c6c50649099e1f7826725f11c4e109874f0a5d099e1a182670e2e101c5db874f04261394942885110fa0fbc1a692da84cf277c1338712a6434c6c1b3531f90fa1fb2133c3ef04ce1d0c97c530187860f145d886d125a9099e1f7826725f30d4c5df426786861c5c2008b9704ce2e2c98f9301057a4be2980c20f26020d9a98fc343041e479c3f787990e2e10045cb8b8b04ce4c0415e8b3b147201dc5b6c16d029608d45b653018fe61e1c068820f260203da98ec6c326374a1c3f652ff90222152389c3ef13be2edc1a98bbf069a2dec362874f04220d0c38952cd81d2102a38bc3ef25fe085c28f8bbb04ce0d0c38b89df259a1d3415f8b3b06a60d34062835b01ba2efc5bd81050d8a28e497b806d0416479c3f787ed0f3221f437784cb09b22ec40c181fd038a05240928166a633217c976c83908fd4b365dd874d06864bb4966861ca5db2eec38b89df25fe17dc2018b968e2f2eec16383ef06a628e497683ef25fe083c1a18bbb258a1fbc3f98787177e1fc4439873f0c3a17dc5cb87ed10fa1c5c37784cb09b22ec40c1851f0bf22cec1ad80e9042e07f451c81490f32099c07c80af038a049497b8166a62f01dc07b52ff87de0d4c5df8bb71776139497f53158dde227442b8528a5ff084c3a58267068648d494282bf25fd4c4e297927702d94a76369929ca61f011c1c2479f82e6132c27b81a917621e7c4208ba8a53b0fc41e183c5176213dc94e530b84524b7e3de880087df4b7c2f783ee97531b2c1e284ac87df0d0c9858a8d261e2edc96f8b8b17761d34102826708062e5c2fb9313099613b426d8ba1176212443688ba914720e3c0a692e3057e2cec97b83650fde1fcc41c882708f60fbc20a83c309814b8e2fb874d25c54c4e9878bb726160d0c54692df17761d341a78b7b02e608141339313057e2cec98a87a10fda4bdc1b2531584ce086451c80dd040a0d0c0d381a9025602bc5d08105092201b45d4814d25ee4ab61b292ad02d94c4e2018b970bee1d341a192e2a61f2eec54684e7261d4c4606b83f2a61f1d34102826706864a1491a885b057e1fd459d930da5ee44fa985cbbb0686277c5469293858e4b1c3f98787040a4a4c984cb8b260301dc51c52fb8dba132296fd2df25f62eec980835525364c0c59d53078bda1572982c0c3017a008a981c40517162e5c5468bbf176e13a41038741250a213c40f85ff01ae0fc41f983c3078a0e3c5d88ba90dba063426484c70846144a980ca8d177e4b7c5db84e90e82081c133834313be02dc94292f525ff216c59d87f525ee479a97ec17309d2081c42887a1016e06a297dca8d177e4b7c5db84e90e82081c1338343250a216c3fa92e923ce4be659d92f7846a4812979c0d107e60edc30f52dfa5be4bcc5df52f5857a033c97752f3951a099c20389df016e08143a1834308022e5c06892ef057a2cec975c23525d54bc602180c8a5d728e490292eb0f2e479a977c3670f2e03d216dc6d7030a0b6c1a052ed80ee) (q (ReplayFast.packedGroup 6 0x2048d3d1a704514d460c686dd09892e2e3a08b8aa69f036406d8022a69b1e5c1b4534b82e61b141915349869e48429a3c74f2687084429742eb8cfa053c175533d829a19e423e533184024c9e278889ea10b42141da907ca64713a4588532184b23fea98ec56b0701227e1a4889ea6274c4c98e901304aa418a98ec26304ba3fba989cead1d9e095c747530d90a62154984c88710e61a7c38d8616a60314bc98187df10b52f266198a5917924c045f95303860e052c33d82eaa60316a40a34b2b8b522caa97ec159091d4bbe2688a10a5db1b0c59d52eb841a05b296fc6790d354b6e0be81c28237047c08d81fca58f108c25052b989ca139c2678ab4a54f13942738a10a54b121423b52a187fe102294fc4e509ce137c558416f8e9605ba94ec011002e022a94bc20d26254a561ab818103f94a2e03b85a6a47b247495252358fc61fb23d0c3510f4148660c09220a3b318ec33745cb8a0a085c90745c98b9215242e5488f8c2224cc074888f046e08e41d783fea397145c0a691d90a5d46762ba866aa28b0a745dfc93308192eee03b816c976f081c8ce4bb1807a02221f8c3f11743209442a4b9782fa04e40e24b8ba50a4a243764b7b887611da59dc74125152b6e1bd837909852a3600c813c93bf4bb44114937830e07f23f2c7a30fc9227e0b986c5113e06a249ac28922ed24ce0749296904345e40a147af86ae4cf23cfc03d23aa008a3c4d28925091b2602083848d8f1e643f7836882df081c095816f247916760c184f9039114b608a814286c3152c2ab866e84cf0a3413342d5908621420b3d2df070104a63c48129080e2edc109874f26864a1442d87f505aa2cec94d8b7b1472059c3a7913f254e4bdc56d42d58f1204a42038bb70e9e084c16a9343250a213c40f80c5042a10145cb80d710424d045d884fd09450b563c48129080e2edc109874f151a139c942884f0fc20b5459d860701ba4a6c8bb8b7b04fe05cc1a283250d8a4bf216ac7890252101c5db874f04262a34273928510a221f454682d506964bf216ac5ef080e2edc54684e70e9e2efc98192da84cf0b540114167868e4bf2094c52d17761e2413389370f5e4a5415f8adb1676059c54682050251059e06e835b0432147c06281051e6e0a24339817d22f2070a094c78917761ebc15f8b3b0a5a4a5456d8403172e2e2c10c851f04ce24dc5468129246a02bc5468bbb057e2cec06e874d04ce24dc1a28167177e1d543cf92f70be217a414f836522ee1fcc395860f0f461c342ae92ef0cbe13b45d04167868a1b1427886ef06c24bba094c2bf167603741ad874d0bee099c49b89351266041497b8a3900da3cdc13f828705122dec3398173068a277c083836503ba034c06a87ef0fd61fc43cc87e110e6059c192861702521b1c364859c9e6f09ac15449df8a3a24dc0b9834506ca1fcc41381df07e205241e281fd1762062c0c386728f5f4ae43c487af167603742968403172e08645dd826713be2a34062932316f64c245df85052432072498091cb1e6d277e3d78b3b17761d343c4852d08062e5c5c5826713be2b6c2d692a110f21fd4962929f068a2efc5bd92e7050e183c90885c9031a06245d883d7078a42324efc7af16762eec3c4852d08062e5c2fb874d25ee4b841b447af97761d343c4852d08062e5c3d789df25d60da24efc7890a5a100c5cb80d717761d3410c8267126e1ebc4ef8a8d018a45148a781c9020a476e0be817f0ce52db62988eb893bf1e242968403172e035c5dd874d0bee4b1c94f8345177e2dec4ef929c8f5f17dc970452d97761e245db874b0a5a084c16282bf15b62cec06e91db151a085406281050f5e4bdc03692851472214c3cc8b6ca3b714b45dd82bf16760b1456d8bb704261d2c3c484e7250a216c3fa91daa5df099c49b80af265648d65bd92e7050e1cac19f8237030a4c128edcbbb176e1d2c97b913f08120d1430892e716f50fbe0b983ee8a5b2edc109878917762edc8ed8a8d042a1d2c06287af0a5a48d459d92f725d72b6c1848a38a59b05f40bf80228f5f099c3d752358bf247a63a5876d2509476e3a584e7250a48d442a834510e62dec3a5878923b62cec97385f50c39476e3a591e88f5f132c26791da87df0d241f745a7829605b22cec59d0b4e1eba952c2f705c12086133920f03922dec0b8818317624d045d48843104145162fc84f917624d044efc81f10de18723d0c181242105be93b816e8f131e844ef8267126e083c3c49145042e0b0c16382bd15b62eec59d85ef08022efc29892a5015e031c9908b7b068e4baa952cb9704ce24dc95281c916f6060c8e58347176213641e290f8a28b451497e8bb70f4245143a789df041e1e241618adb057a2cec9a1928510b61fd45db826725de2dec9669322a5df1d3c1a3930ca54b4c8c0f292a4a5531b141a386eea28b1e244ef82c71775422e23681428f13099c8a287a1042e277c10789370f1210045cb80d1211602bc06380f50f06207c954931d16764c845bd92fd0e860d1c97753218302229499181c7022a495298ec21704ce17fc9a083f117620f0c0c184c3038e4b2608b845902854aa65cb8b8b09f2140c5d891cd17420e14954508ba28a1e242008b9717161e8410b89df04ce422c0e581c9243245bc8e592a39e763ccc1ef8f36a117099c10b820f126e132c27c85051762) (ReplayFast.packedGroup 6 0x37b470294190b0e316c9b5805f1b3e09446b5824f1b5608a42a885530f6a1d8c8fb870726df0d746e851f78aea4e726ced415006a19249f0836d1b3a4dbc71193f300da09741dc82290f761ffc44b941d087a11346a78e1d23ee50929f9c0350aea4f841ac835b18c24fdc9b5805f1b3e09446b8824f1b6208a42a885530f6a1d8ca11939d8be619ac30a86910b654dbe3248d9d021600d42ba835906b64dbc1d983b518f24dac02f8d9f04a236141278dc90452154c3dd830f283e1cb40f78671087a119422b81351c92131427884db17654dbe1ac939d27e6506c128825b26d64dbc62853f3806a15d41ac835b18f24dac02f8251049e08a42a987bb0ffe0e0421e844d0ce21c14724539d80aa4fcc9a9939d1b9147de35b870523ed4d4e01a816304b24d4aa0ac649282e00e46ce9415284e01541da93f3273a372412c942b045235743dd829f285150ae12c94210452379c3dd82a728531ddc6c28cc3282703bc03f53f380720db42ba835904ba504c11493f30e0a1ed444b8763087a4e3434883170cde481431c8dc3087e36f2a13c06d0c92367401c836d27c2388c12e83b904521eec3ff8897087a50746a7939d284b15d49f0835906b650846eb87070ce209f42a98248a8430d5c1908b70a83b0a7c9f88caf07c23842a0ac57527c25084a0e8ceb18c2367ca0a8d711b62508e383835d1bad50862ba8cff18f2367ca0a8d851b92507e383835d1bcd5076a0b941b04a2096c9b5939d18a1506e1d993f700720db42ba821d0e5a07bc1ac835b04521ecc3dd87b50ec21ffc3b18381271a10f4348866d0cde1c142a9862b0aae18e41278547098a014400b805f073a0f6c1e38c66a82f4f846f68e0519ca505c3838dd12832316c6cf8d6b06ba36aaa0cc58706b2097401583b704521ed43b185b70d22481418b8daaa82f38149f08ded0aea505462d802b282550561ac835b00be093c2a9846d0ce1504e2c3857504ba0edc11487b50ec616d42db86150d2217cca08c5570cd5503e31c940d822e118490e4d35837e06ec69a83e519154ffe00780190285367e137936a9b3b500c9f08da927fe36946ce825104ba4dac6274d9d807208a41d985750f761ed43ff876307024e3421e86910cde19b431c87051b3a10fc6cf540ba66a16caa04c7b50ec64e32a03c1670451354e1ab835906b6091c12480191aa5501602a81630101500e1ab835906b6500616f82dd0aa6006412753ff86ae0d649ff53a986ae0d6470593a91b214ffe6cb93a91c514ff62a8858123820fb41ce53fb81fe4fe62988412a7ef4f841ac835b0b02161c127805f18c14fd62a8824ea7e700ac98553f186ae0d6c9f7c5e301560a4a9f6cd9b08394fae0158874992315dc64853e9a66a16d29f1c26923ad4cde0099162a32f15441ec4d538aa60b92648c38319221f4a678c565266e21d2648c43d27c20d5c1ac835b001e00440098025009601040268047048e093c12885510aa616042c782e5192233c47118ceb1a4a365c2b2810b04521eec18781350342118c70e4cf199e233fc61e8ccd0aca0edc02a82290f661eec3da87610eee1d8c1ce807f0b6a0fb4076919699e30d5c1ac82e5087a33c46218c4f021608943dd830f026a06842318c7299e30d5c1ac82e506b60a4c9f183db19e20f8c04a93e91aa60edc2318e489aa7087402a836f06ae0d641728d530ec21d7c1cf810d021611e421d8d9ca7d3118c69a53e78f661eec3af830f016604d2648c35706b60a4c6618caf186e322c64883b700aa0f6443a83ed10cb1ecc3b088649b3720c43dd4d538f664d7a678ccf11c22354c6338d2b1b360dbc10f809300aa042c9f2935e9923330c6428caf193632d461b8c8b19220dbc110810b00aa026443a93e58ed21eea9f1c72d03de115423184c4a7c30d641ad93df8b3201ac127478f806a058c3c753dd802e093a9edc5d7237d4f6604493d7802e03229eac04b08e20e129e9c3f522f94f462c38398a79f12bc8df53cd89024f2e03083aea79315ec1c153c78a62126a9e2c62b083d4f0e2318384a7831ee4436865088df11bc1c153bf8c7219a29dec35706b2048432282e4a777175c2f953b988ce4ede29884a2a2cb012c8b253b5809a15fc8b153b18c5e042c9d882d10faa1f44187887b02664ece1868654a7630c1418193af8266498432a53ad857a2ce29d5c19f14fd4ea631d82de96fb0d145be53a78a62144a9d2c01d02854e8e3bd87b6a6f74dec11453a18d7a0c5a9cfc56f0cdd4e761ac939b8d6e0c5a9ccc6390e0a19c253fca7f068e2a3a9cbc041272b15dc3e9478f82661e3c43a5393876e161c02a839ea72315ec1c4538f806a04cc3c78228a71b0ecc2c3920ca71716341d753898c66043c20e538796620afc5c45385822e050a9c1c57b08d20e229c0c35926ff2d8c1818a2ea6fb08b49bdc65526f321b43dc537780821f4a938d27108fd4dd61808ad0a6e718e4918537186020c0c509536f8d6e0c529b6c03f0afa08ca9b5c35906b64da602f8246a6cf0d1c5b847d98fb21faa9b2ca81171a0d245b853638aa60eb4218c431091d4cee321933aa6c314c420549358046495449a535f806a08920d4c0b7040606a29aec57b24fd4d6e8bb828b0472157234cc6790d314d662ec85f2a67f035c99f53578cf2053423f43f1842203441f8852ea6ab00ac12c856926a7)))) (q (q (ReplayFast.packedGroup 6 0x316c6428c3698b7020462883b5019233ac0c88451026d04b668f8c5b1ad633942b4802b02c608a43dd830f0eee01f407680ef195203240c88791025a37e408593bd1b2106ee624835906b6163c1278019001e204c128827304da319c68f81bb08ce050a0ddc56918b600ac11487b910da1eec3bb8d6b0032005c028800f18e6322c03e80ed03760322645c569191606ee0dd936e991704fc21e813f08b237e431693b298e737fc2b48c5b005608a43dc886d0f761dfc6b58019001e32a40778c73191602e40c884f1027e195c22c862d1bf1322e04980951a924fc46f94c738032003c6304c6786b20d6c2c7824f0032005c028800f10260944139826d27c2326c6308567186e00b46338381193e200407687bd18e608a468580ef191531ce06481bb045234641ae8d0a98cf19243968727076a38741f283df195e32d47084c378c921cb43938c7307ca0f7c61b8c67196b175c2b686270be60a9c3864c9b86b20d6c2c7824f0032003c4098273193606f42338144993f00b41c091d100fd326e0fc81e7020a321629886270825318621e814298af0aa42ec829298a3020403e83b51ae203bc6574c4986b20d6c2c7824f002e0144007881304a209c4139826d27c2344c6d58c511b6215ac01c83b504521eec3bb87ff00fe31841c080ed019226946e684510896337c0de8dc2934b163c3bdc56f0d661dce31385c28edf1acc9db42cd99224f841ac835b1a1e34eca0a87730ef633fc12882691b5631446d8940306da26942c380551b1e08843b78761073e11e416685cd0aa2155c2a3824f0c5e18cc00c8dcd1b7a22de22b921c859b4f846d88c5100aa1d841cf8479044236ac016836d06b20d6c6248dcd059a024400b875f049e043c2a98dbd281a042c66f42cd9b621d841ce83ed0f8208841ab835b052622dc1ec8d470a8e36dc04c9201059a1d7a624d3e11b62314402a8761073e08846d5802d06da18bc6248cdf0a8e22dc23c822118a24f846d880551b5600b41b6835906b6024400b801d049e154c3af810f1b7a116490e476f805a1dbc1528c60989318bc110836d021611441c087f90ec2151c3af8091116f0d5c1ad82931b62351c1ce85d107da0f646db477b86b20d6c93593e11a761dcc64f89a528061dec627829905463124a108c568ef7500c9f08d3b0ee6327c4d2877b1b2e0a641518d4f2842375a3bdd40304a234ec3b98c9f198650540fc81e7190a3584152810519361dec07788b6990b327ca0a8d3b0ee609446618221054a1dee01693e1134a32141c08cd50ef532162c383590ff61d8c6a9477b86b210f43bd80550b0e00b41b6835906b64e34453886302c61d84642839d02860fb4083801d00321d7c12783c90aa20f6465a4cd58b0e4f844d2835919aa354e3bd920c99ab0154016836d10c621a43bb87ff27ee01fc1c0816301de02c421e8cd50ebe041c0a14c9f8ee634ec9f08ded18b601541db826519fe327c6b5940310d236443bb8d531952357601394129aa70a8414b8dd12842352267fc35906b649aa661c35906b6003c1178246993f4f846f68d3b18b60edc2c382691b560944a0a85b70d2e4ea263cc7c1050931866d88d65193e0154a0949a587660ee4630477b8d2248123b9d4151c0a0a646ae821f27c2388c69d8c79076a0154016836d03f2079c2bc82a3054a379c6618d85020a024c07789a500fe1dbc3b987790ebe1dec400810701720e040c8819f087a33fc0248144934b330c69d8c7901de379c1ab81e703de094412f8d531b9236949f1832119fe070c0cf89a4a82b5054a0c82991ab95066a0a8e0527c2388c69d8c79076a500c6d294210546379aa0acd3b27c2158c2b08ded18b60edc9d4c2a3053237446a49421275134ee135936a9a1f32446878d3b0aca158c68f4d3b9c0a15ac69d4d0f9922343a9f9c5510be520ee412883aa6e315d433485570be5394e07f8bb09c93461c0b54e178c2a16d26cfc479093d36262eb91c09a5715d438286689a1f362468f8d0f1a561adc6c48d1f27c2349469d83b32702344a6ced371159134ae1ac92051a55343e69d83591a7e343c09486971a570c5c6894d0fa806343c69f862f044234ec39383590e661a4435f831327c234946cf8c4300aa00b41d9858706da09449c68d0b10c621a43b085470eee0e742e6807f07da0f1c0778d2b2382322a6c4d3e10e4e0d64399835b1b3a36247118ded1c520db401c8e490d221afc6cf8c6104ba0ee411487bb0f6a1ffc3b18897241a10f422284510b02385c675824f022e003c0a14e49a7c20d640948697062e36c26c4d3f31b1239241ac9205062e3722724cd891ca6500c6d2862f00721c9c39986910d7e367c63c8055076a505412882291b0a1eec3dc87770ffe21b403f83810ca203bc21e844b08a21b846618e4919fe06f49d3541586b20c4a932c45124c936261ac8d89282a1a44a0b82510625505e01c9409045150561ac8316a7ef01540404d898766161c01c836f0e4e0d6439986bf025236249fb805504ba08a43d987bb0ec21ffc1cf889708f210f4902849d1b9a14c42258dc2a7ef31fc34b8c509b1300e49b5825104521eec3da87ff0ec60e042da843d0c2a36246e6844b276e370a6c4c12906b61a5c9c38d88a7e71c9c3998e051c16506462d8d9f1b564e7635f91f78d2e04a26ced3e106b20d6ca0a80351b3a) (q (ReplayFast.packedGroup 6 0x9a418e4c9d8a461484083810d021632f464e864508751d9e66387671c2236c428f81e903e2148404781c91c8b1c142844e118ece388c65e8cc7193232cc2b1851f0a46332c708844507021fec3b18dbd1c531a4424e4e238a4614846fc4767998e36c46538cb30ac610f4233846d08b233046658cbd0dce18b470883810ece1ff270ec1152405384601c802d191e30ec705c26b1bad381621e8451088e332c65e8dff8c72489a6fcc117086932661288c9904ae098c6478dd7187537ce1bd91d29baf15e495a4db19b620a8c6478257193136c66eb8cb30ac636c440087bd054608a46474ded8a3e148c6f3c6910941375e01c82a3191d36c66e88db11982372421e8467070200dc6444dd18a4214946e6c5d707a9372628f85210e161422659c5230a4a0ee41d98c3b1966370e03083aa9b7b148c292938d1b6f495c6594db187be0f9465c4da58e821bca505c47f076e1a7a45bc6dd031a0cfa418d077254518c631886c505a51f5603592d28953282c9778a0c872f1d4c8d24283823622da0ccd2d70faa0e5c0cc804d0082012c738810d0c5a10f4012801109523a5c1ed84a5083e20cc3c98282895301340208da4850746440d088308333009414187d50ad24b5c21e84a91b1e0874316837311121e443d987bb0f7220a4187886d083e10748c886570caa14640a681990326068439e86c30cf21bbc44c889d10721fa423f84ad012a1da402b81de89530a0c3ea8569072e18b496b843d0082012c0128011045a1ecc414841f094a0f6c74084a709510a0e3ea92d7072e012c020810d0ad218b421e8025045a1ee4436865705061b9c2544283887a18b42b4802500960104086822d0f7221b432b86e10caa15dc1418e790d2e3a1c6d5c6270be50a0e009804b008204340878e7700163464020804b1cf610f43168569004a08b43dc886d0cae1b84008800f082a154c321829d1ce60a0c74083db08c622869a884c503060d521cbd2d70082012c2eb8397021a3a041f184a988c63a121cbd2d70faa175c316843d008201340258025001e22847388e81043a15a404a92930aa217341b988290a8e1d7c20e8479072e12a2450c7d525ae01040268db11b5636dc6d58569009a01046d885cd0c5a10f4012837310661ec420e88a1072e4f9c44448a1801e154423c83af0bae010477583e3114136de3de88889b57013402085d71b5536c610e821f0bb23a2a6d5ce971b4b0f8c41848a188c63bb2418c4631d351f5602087d51df2013474f804b1d12043496b843d004a004c00885d707b6129441887c11052107c65785450a7e18ac7618d8f1dba0a747549209063e0b8a418d2d70082012c744810d004a1e2c21e883102691f5602092d707c61f52418c1a10fab118c7814677826a107c2fec8290f1512a61d78e7e876320c43ea439384ae4fa2141c5d10c5a15a410e8c3f06e608b43d987b90f82151c1c9886d0506129c25486550bfa195a1c9c373100620a42a383cf08320fb41c98479076239fa2fec5fd0e7a19dc94388a09b2f067c8c84d918da213026c7c19f231608b26c2c5d707b135c62a8824a9ad7178c1ed4d658a6210226b0c4a31a8e1d5c39c4d538a12060c2894d4f8a12144c6a4c1830991351e2518683093534fe12e862d021e4fb49f54d3b864e0b8a1cec587076e01541ce4d3585da0932692c587076e16da68fc4030759346617682e09a2720cc3c981329a1f1a4424f4d0b8d1e4bf267fc54b0a920fd41d68ceb802e0f62672c0390459172e1a885ca99bf00c40158e6299ab0a340c48338999b0b4c42c83490cad330e442869e996b15a4317822905a21f443d94caf821e18cc20f4ca98aea19c264dc5752731324635b866e99171adc3364c858e921a6c1b487f5111931fe16987d70f6131ce3fa836898db058c1dc8ae298cf00ec9ec4c61802600740644c5b8d7a0c6a628c56d0ee5313e222865498931a5c32a4c4380764652409c03b01fe484a172c5870b690b3602f8bb083770d5c1ad8c56825b0d641ad8c91059a204c1368273189204b40dd82e5189e00e40168c42989f0d641ad858f049e0064007881304da313c6858d3f18a20d7468c4c519a6a11b40a24bc386060c345e14c4f8ad60d641ad881304a208a43dd87ff06b20d6c2c7824f0032003c4098273189e422c63f4c4f86b20d6c2c7824f0032003c9f08c4f1c520ed46308380989f0d641ad858f049e0064007908a85cb06ec096835906b6163c1278019001e422c70541bb825a312417281ba986f1acc2e141bb9c160d640dd42e586b20d6c40982730b1e093c00c801700a2003c12893e1186e0b940dd8d0485cb00e42b582290f760c3c3bb8c5b18ce04cc09b810b021a06441728c51189d319e0b1877b18fd0b961ab8359277a0b9431d8e4498b715ac62d837f26a5316e1ac81bb18fd3146628807d01da032261bc35906b6204c1368d3f03771acc902412d98920d641ad858f049e005c028800f10260944139826d27c206ec0968567186e34946218ccd076a00b40b1845127ee30f68e88380986f159c01c82290f7221b462d8c3702c633ac1da9380986f159c0fa8733187a114461b853118ce123c63684a10c5a1a4432a4c67987a4ef49d88c4e98b7159c01c82290f761ddc1878c5b01da01f461e84510266042c0868c4f277a31b262dc567007208a43dd8777061e) (ReplayFast.packedGroup 6 0x107c09a84db0936119474553b79ce2161c95193b71c35509612d8228a76f33642bf810d0b0e4a8c02f853b0a3e148c250849b0cc6119474593b7026a068c0d08ddb1b6e00ec150808b19c6094411453b78a861e2c414841f099e13645dc533788d21c943989391266d33662c3843d088e1124a0e9391280515fe2bf803519c515fe2c3859b287e00bc01b8db7283a15fc93f4c658b0e16040fb873105fa3724a1393b719b200d40148ce32852319266cc1f70e620bf42c08cd919c65094a14c26b245150966e494270b0e36ec9db8d990216147c291929310ff126c0b185870a76150c21e8c6d02665074187846910fe3124a0153b78b0250a266cc5812852161c6dd825b1b92509c0fb873105fa147c2918d990216336494993b70f1d33662c0873503f6017c12791771dba5094392851f0a461cc42cd84a109361afc234846519b25072a14c5230a4a0ea2949c5230a4a495c6324dc98a3e148c6e48e4588da126a6e4c59b0e4a147c29187311d2d36ee291852524ae36d26dbc5230a4a36da67ec26f245133d601c940699c7148c292942e8ecf0f2ca1f8e4d0a421d9c64793db08ea4a4c6978d2307be34e263fc6b718fd337612b825d1899334e3bc880c8ecf0f2c63e8cd30ece1a442b28475283a35bc12b85b710d61ef4113476799a61a441e58e4d18fa14843b393db19ba095c12d92931b0614849ed86b707be36ea66ec0390aca08a43da87630b6e50949498cd987be3a2a669c3cb18ff147c291846d09312e4e3b38cac879750fc7268c7d191233445c983cb0aca2e4c9ae8ce9007231fc40087bd108e336263fc52127b633d41c083df087a391467e4b93a852498467443cb9c9a322463e943f27ce33a466880391a0e511429093db19ea0dc42b2821d284e148ca23838107be10f42228cfd19f237241bd91d3086a338c66e8107078e31fc1908cd2878f148429283cb078e2e4aa23c52127b633d41b88565043a509c3fc85470ba2334e14f8cd2a87f0a94a1f54458a461484316862f19f237cc66e48678caa219c2d95443837a147c29084670a1550f6a1e943f037a147c290850b08ce50f2a1fd43d1c9a50fc6445441837e023aa1fc76727ab4f5465648a78ac600b4453543d9c9a50f41528c88a87b50f41528cc0a87b50f41ef82a522de32b2a1ecdd1054a32e2a1dc4571bfd50e622e8dfea86f00740a25429a8520ecc6774e4d9ba23932a1ac1150279480e01888469c9b3934901943388ce4ea2a18c565234150be2c3942da4ae34a292cc2130e9e49641b4542b88c6484a901ce4d240633d2a14c5230a4a0ee41d580611881480e05781e903e2480c0e1942908c63722901d20328530f8467452038a3e1484231850a9c9b480c72654278a4614942c3925719dd4bbe22a92eea407480ca0fc46b2751480e90183e5283d509629185250b0e495c70a542384c635f2a10c563077209742db541f87c637daa0ec5230a4a161ca0dd2571be1506612b8d6ea82b00f4a09c26f281b017c04554038a46149492b8e2ca40738d49d4846b07c2380a8e6c04b07093a2e29185250b0e395e92b8e209c9b33f41f18cf49c87159471cc0310459389e2538cae9c1318ec6dec11505c5369e13a92b499cb15ac6724cc78a4214948e64c7d98fa4ea42328cc71c99340e28f85210e0a143a663d3e71c120f7c6de4c7d8a3e148c2908e5727ce38246e885671c720f7c1f08e4d198e31f4745850b0a1206440de86e11a0600dc52a8e4306f6474c9138da70c56480a52ac62d14aa464263ed3e71c12374471c83df1c9a395c2b3851f0a4610f42298e430c5a4dbc9f38e09280631f472b802d087a159c43f87ff07020ed47135403a7ce38246e88e390a4a147c1f08cc727e303fc20553ed808e4f0a9f3c51f0a4a332e665840aa7c70f542a593768ecb00143b253d98a3e148c9dec46309354ede21e849aa76710f49d4c51f2733148c24d4e978d7e1282713d3391c4d211691f869e8f4f064474b46318c5e1e4c2b388590216195c32a81750c620b4426e84ab108a1f6c98140d38a3e148c28a85210a4a3094604814f267a034c41c87a6a457119c9155381829a08343a0927925094dbe6f386549c47116471153398a46149492b51dd80c24772745c451088a3a2c68153378d7e48aa977c435244e4b4e2a69336a5671adc91552a38a4614946e152618aee49fa901c51f0a424c3c90185090a16382437081910ace195c93088589c8b147c2908e449df31c142328ef8a5271c1428f852108e61422909c51f03d207c4290850b1b92070a901c5230a4210f422884491c12390c8e8c385002610d28d2c577232b118c1c1516d8aae10ea845c34106a93be628f85210a113b7629085250156178c1ee4ea98c760b8a74fc7090a1d3a5e370850e9d17388c72140d5809a45b2069c0d301aa1d7a740c8870d3d39de98f86ea9ce3148c2908df29c0b147c29184a094ab498432b44a98952381452984e914a9381626984dd14b136f66e88e389b63035c99c4cb399664a12665c1fb03d215dc9bb927f0209329e6538368996721dc30f4ca7a5661fc264ec3ab0752003c2a487d290cf21b44334c998af2475a3b3ccc71966158c6d88ca719321d9c64480371c0a0e0440087fb0f261ef43b18dbd0d2248ac64e8e71199611946608e73834604d2738c6910d2e08a46518c8f1c23))) (q (ReplayFast.packedGroup 6 0x68469c439f8abe1adc1cf82510639157e1cf855f1a2e15fc62a82631ad1157e1cf82571ad10e7e1cf80390ac601341d993b3280d0e7e110804d0766158c2cd855f191e328ca1f857f04d24ecc01b8c3b07021fe440087fb0ec21de43b1839e8b9b067c09a455f809a0ecc17485631c9a00bc9d983810ff61d8c6f685b6873f0ba42db85b50e8a192428f805527ee0e7c0b092df1116215c2978ad68543088402683b30ac650ec32482e9197a393401793b307021fe440087fb0ec21de43de87630542157c2db85b50e8a1734699857f18e201549fb839f267a18c696f8835110917369018d7c8abf50ec2af8d3304ae35f22afc57f284631c2150ce4d005e01341d9856327660e0440087bd0ef20a8412d82651a6615fc63842a1805e501463882290afe34ca110c04d28760a8411093b3006e157c6be83b30ac60e043fd876305d2147c29282610b6a168e30a84088abf0a84a1d8d991b8108862b1851f0a46166ca1f83cb1c4631fc2368d3304423702150c04d0766166c3b382a50542157c77c8d388abf14849ed83df1a5d0a8629093db054a157c01b804d0766158c9d9838110021e4c3fc8829021a095c12d8cdd026a06446818d791b0635a471386b70542358a2afc037009a0ecc2b193b307021fec3b188010f7a1e4c3fc882905d216dc348852127b6043409a8229032234bc6818d390abe129c9e291fa8b4315f413482328abf34e40d18d1c8a8715fc6264315a6ea2d92175c21d1112478c44842a184de0c52110c25b1c52505a0fbc57d1921067640587ba832f371c63b80d380525012026c78f19b2034c2b18c65009a157c8b180d30ac2500c2b18ce281a707dc949859b0f1e3364a1f80d3032e058c2d18dba832f034c0cb94030b361e3c66c87250e6247fc1348dbb0d7e1a5c51c419781a604be23493a881a74ce4632836d275210f40fb9293112e1ff443688010ff20ee42cd878f19b250fc3c68029025e034c71084531d16065c2a18ae306da4ea421e81f72526225c3fd87630772166c3c78cd9287e0ba40b18dbb04d20bb46ba8318832f0db444b87f910521f441dc8c6d15c6057417540d3a8061e4c3e88c6506da10f43c681250a461484265847706f610548e985a10a86088442c926915c6195c1688197033a18c427480d2825f31941b693a9087a07dc94988970ff61d8c40087930ff2166c3c78cd9287e00a4174857d08ae3a2c2328cfd1c4204bc0b18dbb04d208cc00882a106320bb42a142a19052148429282210c66389c2a38e150b9a0f72097c78d025e068c0d0887f054236da6bac691241a098c6ba4cfd83ee4a4c1dc82e90d221adc90682651b753366291852528591e3e9d48cd91d161e3ca01862d03ee4a4c015825d0aca147c291843d04521ee4436936e8f1f07dc949825d0b361e3c1e593b3044611b463f827d15a11e3e9d981f7252609743c6878f1b3236ea671c46918c9336666c943b28053366291852106f6474c2a18cd919c610f42288435244e4b4c6324ce383ee4a4c12e93eb0f7221b431785650a3e148c9b74cd98b36388c1e54c658a461494a0d438b8af60e2a175c63305a21074175867d24e11e36086810b0f1a3a2c3228542862b0bb418a487f8a461494632485f84ba15943c7800926a507de95181f70aa21524290852510be03fc6db83d526ee38541f08df090bf147c292840a8f1b148c2908107021a10ec74545a18a461484316862f1d16474c2a141f783ee150c3c68dbb23ba1c94398859b0b4237c499b8cd88b4347741e385859b6e0f846e88e14878f147c29293f08597112432a41f7a3ba017c174873503f607dc39882210596161417e824d049e09441358d2922ee159476e8e1506e21684a01885f006a08a43d9943b1d1618cc1e3854690bf393414f8db68b4336ec39287310b3619249ce4585a3ba33f42c285a11a5116162c2826f00be148c2908565006a35d412b82290f661f4442f862b0c663a2c21d8013011516162cd9415079515fe135936c8a87148c292887e85d3161c2cd857f05d250742c292930a86507c1e545858082504a2a1c5871bb6500c174941d0b0a160c29d85430a46145429080291d2e338c8d087b30f761ee4414830f10da4acc9778e8aa5670434224841d0266107c32a8657029a1a5436193189d2f15fc17485a3283937fe0d186e714a9376e174941d0afe11a495945a384d247fa174c5870b460ba421e8451088e500c6ff8e8a85d315fc2c382e92806366635b8e0490bf0b9c1768d9902160b42174c5a3006e161c2bf859f19c60ba41dc92930b4309d46eb42e98b4600dc2cf8ce30b0e15fc2c285830a76150c93486950b4200dc1c087fd10da195c93482ff0a461454292925704d2376c42f87db1d2e366417482ed15913a5e01b83810ff21f4408582d126062b8a6edc2690a421b0c56a459f8a76150c2cf45a38b0e15fc29d85430b3650fc1e58ce31c4631fc01c8e8b280611142cfc59f24d20e042d0930a8b3f14ec2a1859f0b464dea6e4d37904511e36137805f1a691dc63b8878c98cb495c6ed487fa4ae36622bfc5871b76147c2918c651ce215fc9498dc900523a2c086887e9d17148c29292571c3537262cd8dc9079533669ce94028aff1c9428f85230e62166c74b8c651ce2161c9518e1b1b92509c66c857f021a150c28f8523276e1ecc3dd8829061e) (q (ReplayFast.packedGroup 6 0x4b3a4efc30d265519f61c7867d13bd51ee22984c8a8e71284a3984a2a8f30434286547790fa1ba2a3ac72f2682093c033848ea8e7108c68543eb86fe0faa96ac05f011113fe27f92d4a8e301dc8d1546f8c0a102aa36c01d003203aa93cd27924a151ae26484530a2536963c48da4a8d32a2c0958b9ea48b491494251f58e9647d2a33ccd300fd277e4ef83f2a8cb13541e2910ea8c71c44990546182062162a2fc21510b1468e0a69451234605b2a2ec4e906963852a2dc30525d951660928476a8af0dfc2768f66932b00740bf8994a8a30534a284ee7a04e09547735455898e13040c3921ca8a71d1ca275451871e19e423f544f841a4c02a26c74b0a5d512e3a58528a8930dfc276812b1fa1511e298870ca88b08d418b827c828f16a40a3544186864c6280fc3b9076e407aa1ec2ff263150ee0ab824ea86316a4a1451a7a34e01f2a17c58719e1485e02a921705c950b619881fca8531d2c969852ea84f1d3c94b5425823a07f2a11d18702d94b1e96384a2a83f06340c28438a83b118c8b784551fce043489b51a98056389c1db80552351506e2339440828f1d140a35419807208a2a0bc01901114d8e11a8316865304741944843840a0d2c8f347ed863a43420e7d363020906b642187ec835706ac0e781ac83af075c0d35413892e023aa03d39d00d61844636540588f21282a01c4a30942114c24753f7830a19ca9f8c14b25594fae3a492aca78b04a45b58307146d4ab610592aca76f06341a0539d80d6092a9a5c06726951f663a4820b0fb13c1670a8a569de33bc478283b31dd13bbe1c78eeea6eb01a424483ae86530ca417153739fa6236c7f5536f8c2210229b1c21908114d6e3a39339841a14ba747d00926723a3a9a9c14b252d4d2e179824ca6830fec03583aca4d3004493447d9a6061f641b25339876a402a99bc4551a154bfe97f852e9d030d9474087eea657082c985484584262112994d2790a5d4c861c7847ea633084c98551bb83e6041270ad28323763852985c74f257a385290bd21700fd4bf608d843a908b211429752f587ee45f2979c46509454bbe35b84a2a5db19ec34f523fa47e14ba974c88710e14b4e42a88730c2d4ace35e85c8a52704a4945c30d146d49ce593830d143d49c615a8612a4d3005c044523d83c207b4082522d842a070a913c3f7238147e601b84510c5e46ca8fac14d252d477603083aca3a708540824a1583da285252ac44914a90a0ea1d8282a397482c9ad51a1841a472a8c5c2c126510b662ad82d8989315846244dff888637fa2cfc0390b3d363e0188d8ea2c7134497651598ac6505a89fc06724793be6104928a9d3f1d349744e97841e4bd2745d36b245931fe2c48c7e910b04744424e45806a08a20cbc563032d0e5e1ab83969b2f00bc6cb4e2981ae4d025d4c17b175114ae28b852a9aeb09cc6ba478d8d1e1e32713c02b2861337e01c8cde88631a1c2184e2386924d2a2cec2170b39225e1b688969123087c4484889843a222270ac74f227d37b6092943c88c311849b94ddb8a4245626e3d31304a6098474e4dbb895e0f6a6dbc03d028536662b18039284935d62b786b30b8d35a62c4858b0e7134761a68287116d027e04f809b22ed345e9428ba107e5340e00e8013020206e40644cfd83061312671c041011133662aa854f0b8532f603483aa994707ac0f181c4992300640a9936298ff174c2b6855c98db16441d64c5980ca07f261ed3131473097c1329320932b050c0e24937842a036c0fe48db889611447f3488583e207bc43fd33b05c5216629280df03f9202e105816a8f1f0ddc2cc91c28f1b115c97e477591b615723b3c205041e082c4ca45cd868a2a222d0c5f701a21fcc3f88787104e21cc97980f68abf18242ae44b5815212d41ed45438a4224da1e4c20526550e7e3a392de85434a0c162885b0fea46e2110c62f05a1065e1d99272825f147c291859b0f1a04bc0cb82a11a461594a1d8dfd04424ecc0868035073e32b46c78dd50e0e0f24286c035231608a21e4c51f0a4206440d08e0308ca14321cfc197054204bc691943b1bfa00d4086821d078e317c1cf87b328610e7e02680550a424f6c6fb836f0ec20e741e4875e854304bc2cd943f276608840cb943b009a37f4086857f18be0edc01482a11b5e058ca0287750d5a04ca150d43f0b4209a402282a3195a04940f481f11baa070c0cf8a628443065c11082a10afe317c1318d6e854309448ff4221832e04bca0c8d22832f01342b183b304420a841cf81970a86096c2af8d1d191e3934017819f276604348fa455f84ca01341d985630b3650fc9d98037021a157a2a1c197073e0a84110804d0766158c2cd8543287e4ecc01b810d0ece157e1c088010f2615fc62c85cd1875150e0cb82a10442150c02683b30ac64ecc01b810d070220043c987bd045234742e68c8e8a87166c3c741978b361e3c0cb85430542088402683b30ac64ecc01b810d070220043c987bd0452157a3c7c51f0a461e3672283ca8ecf00b402683b30ac64ecc61e9404832f150c1cf82ff0542088402683b30ac60ba42cd943f0afe4ecc01b810d070220043fd87930ef21d8ca0285b718761a448fc8197034204d22a1c39f04c209942a1839f04b60a84110804d0766158c6478e4d005e4ecc086838110021e4c2afc1350a3e14840c88e9f191e) (ReplayFast.packedGroup 6 0x3ec47de84451f6d2b8e086844715c554462c9824aaa1f00b48d951ada35a15a42b5907eaa1b5434228844721c5543686984492199542ea858e7d1d061114744550baa1611442238efeaa173ba42248ee2aa1318bc32b4ebb9d76096c7465507a46e11242289078aa0b18b432b55038b1242162b685c4a0eb2c8415f8ac29d6741d475d8eb307663ac283ad085076e0ee483a5501957a0afc57b54ff8c5a53f601b8451236504863228120a9f74e8c11254f9a0b2416c1da8eaca9ef046c21a54f58b52187aa79c2130416291a471c9df11c553c67f184451fa153be3a68368a88f123c25049df861a277a95ec74d0c39456e3958723288d3e968ad8fa490ef512c43b861aa3734af48dc4f71876a3dc28d7c74b235d18663a68618941b084c10582051419109e251842709412ede2a682e29293206c42847e7976e1f9c1f748e39292238aa76c2bd166153ae2148512a76b118c9da523f8e8e48fc1cf54e98bb60fdc1ea54e7934226aa270c64f09c22e2aa11d1571a154b7e0a6942325bd539623384a2a31f1cf48c754d7816e3d1aa69c5010e195346089813ea98f0af459b54c38076032260dc4f109b613b460d54af85e609f216cc62505b152ae247849ea8fb174c2f95475842614baa27c2a504f90b665e382d8a7ef17c42ae42d985b22d52551caa300454b5601d92d4a7af31840eb49a1857e2682090c12108714eb676883b521a54c06094830d13314bfe032848e9ef300ec04448458e922112782c9e10696268a61ac62329852fde15e891096ab2d544e14bc7858e4eb25aac2bf13b927e61638bc683571e8c0d549c5938a27aa4e4cb5513f227225aac2bd058e2d524fcc2bf13f1271615f89c49793003c9eb4bc7857a2d225afc1c908ce070a5adc72b0e5e51f2158c0d70561283e1d982e493bf0c1446a42d98c4a0b624a4c303129126461d98fb08e6f0f7c39ac3e51ef10b6616c94d28d430d4c0e442d985b2174c50742d98d42174c0368b5b13be53545e48c3513221d245fb8215010a020c39b87350e5e0bf4a6380df10b24a54551817f05b20b8a4c8c21500da1cdc618899123b61d3c5af8bc6986b09bc3504bf796be52aa5e4cbcb0d41277e09486a116b61d24a6a89df295609bc5e58bc90ba601b439b87350e5e0d3c07f8b5f04d60bf4a6382a901be0cc408181fc9797020ca524bc9a9764c624efcb5b025253044ef94aa8f1313a43c44bc790b2531a5afc149252d2d6e2fa81292956084ca189386967f15d42f94aa38e6e1cd408c942495270a340564a7b83124fda52ec74d06c90efe97f83be94531d241b246a18ba618943508a0f8806531a350ca0f0c4a174c25086a104625344a6346a18942283c31294c3237648f42e987370bea531c13e80df07f6216417f94db03fe1a842f89387025252aca1894c12631283e15282a7018a174c39b872b0e6a1c8c2fa862501f60404a6394c30c1a100c1fd827d0942128c17f947508ae0dec229811b0e1a4c1411d8a0f295e52fc3a48bc9069628a47824a0f941e1d2c53d94d71546513c59f4a0f842630d454987492602283ca2e8a5c94f7084ca188b5f14f52a8e5fb945d15452d0615f8b4e95272f2c549945d178d28a615f931914522d6c3ec8b40a9c718ec1704e818e923a02a6ad4d50251533e02a94b9805646aa953c067294930d6a578a7b28ba30d25afc2bf28ba2d7a782d4b91e0a4c643ec8bc69e0b533c9538f04a9c32e345c384d11709537e2ee8292a9bb15c4a4754db842a031408254d98b220ea28ddc1e3237552b698c94ac967f0afc59f54d7857e289aa3acd0b28e9535618694d3946e0afc51246a18e5e1a82a67d4cf14ad534639780df07f604140f186a1891e1a841bd855ea99f0afc51454cd84760b62a65c129061a234a2e6c5cd16ed53261868a2ea98f164c30954ada95a2fc2a62c5312235530e2b6948e94f729ec15f8ab8a97f52fc55b54c1977a0d2c54554bf857e29daa5eca7506962cf2a5dca8b068a2de2a52c7370e561cd439194a4a9734c6461854b78bb60f62a5ad11d227a0ecc89454b38b523c04893d127076a446aa58c0df081152be61882bf16b552b615f8b46a9572ed415f8b36813b027404d81fca953003c00880ea80cb01941d654a78c721302a52d225049d528e2728e1494170c345054e498cf20534724869ea94329840958ad08d431a84247549f80ee05a223dc14d284d0ef6383867082d30e3c0a6931110461e64407883902d20ef4223847aa68316449a04ba1871e2e84297549d8ba6184a5d0cba12621526e2168646a933154c2ab86129417053433c820b0e920d2c8f392ad0fde20e44438a0a82d704ac105834b09de479c3f787f30f321e8c0b5415585fa0554125549783d60502a4ac5312891075e021813c82d7075c0b55493875a342aa48c5311f71523e2c485c28abf18342af5471841251c2a46c73d0c9e1a6a93bd27702d1461e8c3880aa91716a41bf8fd28e231c44a28545b8b52516aa44c37b0c8a1572816c03b0115330e81683b5204d1c4633c883519851a8621284a28d3b1a84388869ca90f19e434f4dc79b8e097c98951239dd6448c1dc9106a90b060c21c547f8e8251faa41c3470d8a193c376548181d607f2a3fc4e50a5151f626481eb091d49e60958a748cfb08340a59278829f035c0a7867ca657193c59947898f12))))) (q (q (q (ReplayFast.packedGroup 6 0x15c06a8d3880b3148c29295ba80af015c02c92611c0501660fd862703f6185402c8c772ba615ac63e95d105d24fa471341fb80b231dcae98e570ad600e428f8525081e03b46c18255235501661e3805780ae57441288627210a015c2c795d080af07ec63b85210a4a5754701805727c638d202bc1fb18ee575470180570ad24e0c7284057998207ec63b95d51c064a8c7108e4d27664e0c72895cf006208a43dc886d0f760c3c3d988290f8202541b7821d0a3e145429295cd0ed2363c9c781350cae4df402c80571bca08040c9876b0f52077c42787e30fba463c9818cb51b46388c73892011c7e356c20e8327072a2f4aaeaccc107c2374471a41fb80da07ec28f81e90a4a04142054e578a46149402a8e56aba7148c29283b9076a31f4add8e209b9315a46e49504ab9b043408595ccaba331f412b8d82ab9f18bc31695cd9b4639c471f4da58e823692ae5c10d089218b420f55c98aee4eea692c56504ba389c99a8d24ab8f489c0748e9cab8b060c10b84f9038d570e26b88a2ab8348640c0920f038e010c29655bf8cca19742ae460f86b6183c39c55bd842a03140e455bb8b1a0ea2ad5c18b2b55562e01d958aab7315d433455b788ca3062adad5a50aba0f4426355b38c6e18e467e55b1831a56be36e833cab5b10f4251559986f215d4acc55ab830e008a98dd31b06c956a60f9848eab4f07b426452fb831a4bea606c51d0a323032ad2c6d50db21572ad1c56908821b9ca824d0f887a343a947c567251d56862eb943781520f6a5fdc51d0a32145c604849117f5303e0089436981b30343278c0eab3f120422984af1b76155c219559dab263482acdc5d50bae1302accc5d70ab9565e22a92d6ab2b147428c80990ba20f3aac9d2031ad90b3e31782ceab23117c918528f888a0e04947958f8a32146c3168418ab1b06f4931558b8142008aac4c2a51a814f4628e851b27a1561e9479582ab0b00fc04555838a32146c086841aab0301541cd42d18c660b42abfc02700fd4cfe06b933eaafb196c330855eaaf70d643428738a60f179c9834d6b815635aa8a3c4051d3b01ac74e50458d061afa80fd147049d3a8e930916f03893a568229049076e3a8a671cf831ede0edc1d98e6b19c63d9a661ce95203e330aabcc9b100ee284aabbca2f00ea274274ec59907593a5674e8e9307663a52abac07b00f2266296ed33b05bd06a65d492dd03511f960b983ef0fca06a2ab9cb8d2ae62e029bec56926f955ce3278128aad745f4ab583d88c7b190431e8738aae31a1c39c8641091d408e2209022aadf111481b556d9b0a45f4ab5c0e122ed55a622d92d69ef73dec7c283df1ed5559e2c7824caacb18dc31a8738aac719ac24b8670aac309c42e3555f8afa19c22f1d1bf0db6178c19f5255827204ec92a47bf81ae1efaa7ac5a929ea1c6c34f555d8ada170aaadc6810cfe1572aacc36903ba1fbc3cc8ac49df3083c18186c71df14fde2f493f6a69b083c9a680f697770b1ca774ac584122eea3a5c74b268526fe1e983fe8c3f1c6c30f49af935e2b1415e89beaaaf04a43278b8caaab17dc09b5547aa8e2bbaa6cc3a929b2554e2ca8738a75b35a42e149c593f227125e3d3ad21b12d565e38b54935f0b1c15f89aea27710fc225913aa4cf017c0115247a4ce491c9b952e98b522b621b3c20f06cd1a662d485f925d21a623e3c5f9055e1f1ca7a5135a26a44f4253913aa9eb1d14a7a533f8bfe4cfc1b182aeaaa34d3407a554f8b1e170aaa6c5a90d3d499e933911eaa97083c078879706c954aea95907b213211447d352e9a5d2187aaa4d07b07723ae2aa3cb0f0b522c32970c5df07a946e610991b886c7209c3e5412f825e31f209bc74d25c20d8a098c137000604c2aa2c58d0b89550e9f28224aa8309c49594cb38e96081c6594a5f94be0afc5374c378b1230daa9fc1a1034a3e7aa9ec5770be541d6572834514c528fe1848301147d30ae15a952c956f30ac61984dd156d138e58d8b2509ba29b2266c4e309992d665ac907482cf11440b3553ba12e420c1d9907aa73b2fcc1a58a9ea4e316b430d508da0fa3cf41f0908ca27f046489f45dd8bba49c2988c5ff262132463438c9089ff1b4427f52278b324e72218c5db244d054e0a98430a4330d4490c5539a0c641641d9905aa80f164ca03553787f631b2a81c6232a05293e184830b149d54d61bc920aa4ef083493b55338026006404555318b1215c42e2552f9306262420b8978aa0301846364619841618625a4d501058a0aec5a453c380824f0aa96c05f2a21541e2248f64a4cf44ec2238feaa02f405c78e52378ace00dc22892670cb13e96a838fa5246d54aea958fab08963e82a95c44f089a41fa5a8c2bb058a2d42a25c2052a311db63a5876d289554a606e8104aa4f164c12446198c3253ba5acc2bb058a2d6257ccaf9061a285aa8cd51929dd31ce3a6820b18e621e2969c74b25a64a12938c59324e154961bf85a9078a4442a91d25915e954860cf867ca55716441fd86128c334aac30c52c5aa324b12a8fce5f07723d22a8ed06320b20ee47564e659cca0ecc736512b87720ed48954c218b5e16b4610551b8b521c463a28710aa334aac95e5017a02e0f8480c525ba4b6361277fc44b087e3bfaa8bc3e5212d13362668a6aaa2b2afc15f8b0c82cf33942b5803902cd544e2b390409f6f) (ReplayFast.packedGroup 6 0x394c77d498786f60dd488a8021223a11246db8fd091e750b4478c4df09aa261a466d465125223cc26f83770042005409f88b1080a23bc1ba837906f60dfc8878d470936123c0f583c515b623c2458c8cd00360dd400a88b101123a0aa32c9290042006c1ba8015080e231445888ed0112233409f8e8380ee3a0ca328ee5088e3a12a32c443087e39f2741c37506f63a0c77d844d1dc52316203801b002a0224462496b86ea0dec1bf958528ca25ac4b484d5082e4452a32c37f06ea0de41c7946512fd56161ba837706f6442c88484431f992376359939e918b50b4203840128c20dfcac288c511ba17bc91a48dd86ea3b9403b88dcab0b0dfc1ba837909aa3b9488783c5117e01dc46c546180420dd400a837906f6255c4ae84d5078a44b4887844702863f7aa16c18315b54e8e1bf91cca46b13ac26a898ca39b0dd41bb911b1dca45d61db910aa1f30dd41bb90ef21ea0ed476c50dd81d245d25facf5d21de0f8487c4b7d8c8210ca593d30f239a071252dd5c722ed1656130835d20390efe5be8a7e82df0efc0b744e1868e1382271d23510850efe8a3808c82df1ea404687d522aa489c27191cf0c3e489c74e8933280e0d6c95191550b2a138c3ea82ff00c2571c8168403011600f40ac9585077e575452d90dd00da2b5c5098ad902de4e8a271ce9d0faa45540ac922706b62c9ca3044cd899a138a593c7d522aa466474e806106ee4a8c91395c7280e24cc2ca84030116010401e95330b320d6c0f08331285a3aa4171887f0aae15342f98b2709462fd423b558580c25612a16d42d22ad2de65bc8bbd2ba70d1c70a52478e7212e4b074a578e02295a86ec29d039530c62ba95fa97eb1c043ae43bf858a0efa52dc4931aa61d4452bc6f90e710efe95192272b8e3a74a0391550b2a1f540ac808d00c2022c01e804109020efc249840312660d6cae981fd14ae473c35b86bb0e721784af98d5314b62e7a52bce9d011a018481695c72ba61f548aa8159244e0d6c95181fd06ee1664a038595011600f40208481077e124c973869108060094a999199164e354c7548a5714b6072c5268c1d06860834184930a94af295c1308253204e37947ca90412072114418481d294af394452b8c1c964f1d44aeb904494b7180c12b924694af3944611945d155d0efe3ea9155244e187c8aa82ed1d3a0234030902d0806022c020806d071a295c52d8bf518620834593874f077e095c8048f1b2b9a0f848064a57a2aa0bb474e808d00c240b4201808b00825734b068bf114ae16bc1848f5321a20f8486e560d8e9201b41c682132c1a2e22b08c3f51b09583e31e8438a4db0d3493645958b2a1a3c9e54a9383122a4a922c20709a64912b06c5af077d582e2748207167558263a886bf0cc6126ab03c5950d064f2a196c5e1065a0a4ab02c4b10dbd580e27284df1621580625c847682df2b5c56c8a1302de2982a80c6052a0157fe56c82bf157552062e985d50e71345e06b85ff1a2d027604e9480abfb26c415e8abaa7e715249f949ddabfa2772af4c5750c7219c24eed5e913b957f616282c7136127fe16189feabf7482c2ae85d922ed50b617b942cabf351a451b55f7955e3074a2e8c22abeb1c7c32355f38b320ddc2f8855d0f1e191aaf8c5d30bb24aeaa08c54b282157be40f9310935726ac15e8a78abdb2dac1818a36abd7196c330855c964f0c2459355e985862b62af3c35b01c202a40fe55e5869629fa4e3c2bb0586271a4e6c2c505760b0c4e655e381be03641ec55e18c725662aefc195021204d2aeec25319eb15ac67a55dba44e4554499919924ad57663828b3eabaf55f433091deaba30a3ca11c6db06814fa608d84af08a653dc9f484850aae574222ec45d284532f61fa8cbcabab07f4ae9c103011935c61ed95bb1ae1574625a81fcab9f177c25983daab9b0fd474e55bb9ad624cc1eb554d814a0fe41eb55458aa615342e1553f89664b82a89ccff07ea1f4c0078011232e0eb2a86c3f5075950c63b0839ca84b0fb41ce54238c724fa625784388f2f440c22890ee81e71e5c079518b8cf25532101c203016e462a9f1c303057e54629d9d42323314ebe2a585570ce14e8e3a7806d252e0b1415f82130e9e01b4293814b275e4e8c09485a9108a1c6ca1853a389264e8c56853af959a2cc411a8b62a747082c2498b9d166614bc11a885316ca1e642d3c3030b4d46a612e91a8a68b0b1416389c0a59f14042094dab8ada36aa097c12f2ac947162919344a35710f4047952aa31f15342f9469f858e4b1233bc57904f9187e8cc82350639074e316810d275d061e0c3842b098503e60868d8f0a7e19da079c0f303a603e2256c7450fde1fc444388730c3e1a7a16ac4cf078a4a1416a84aca30f1cfc9674c9f8ac60ee464f4fb78a92154c3384e57a38a38a2728d50d1f6d38fe0908d0a8d8f082c3634e35924604a4493945112550b4608782d09c47175c1ed4e218b7a16fc2ae4e038e52123a6f2c5632a25368e018822d274602e26c1c30914b5356e2ac854f0be534e62a8854b0b8533061ac8151284a31de34282fc97a71d240a69187290d267696681c2910b0074008813c8fc70fd43eed2691b091ea62b695448a2b45e46db43958416083c4ce4327866a22120a7c5ff029d07eea9f8f0903463cc202bc1fb1c06015c69c8dd11c6a0a941f08cc083f7)) (q (ReplayFast.packedGroup 6 0x2ea445184ab029223bc68589df0fbe1fbc3cc888b080610040448cd90d3a4e8c224880b11ad222e39a8749073e0dd41bb946111b2160c1bf820b02da45d497647df8e6a1d241cf87df28c2160ca2d946512dd1f7e39a8749003600543ef469b8e6a1d241cf801b002a0ddc1bd87f5093e342c4ef869b0fbf575c20184011192022466c83692746082c46b469b8e6a0e7c24f84790fbe518444588d92606160a33ac8cb0a0a1cd43a4832106ee0dec424888d114623bc685848f13be19d434d8649062e5752477c8ef12b525c6186820b177523be39a839f06ea0dec1bf888b222a105c4b484012a5e33642d4911a91630c84465839f1161238e1bf88ec9163008400a813f0a621fa41e288ef080622c23f4c37506f20dec887912d088e3f7a0d3c345040a1cd43a4817b06ee0dec68588e306ca1fcc3d187e9034e2ea409588d8864317bc4c4839f12ea232c18f873506ea0dec2988cd912ba26141bf85a912e2445c88d829f054e110422190492c26447ca4583211c1242aa4c2c989073e25d439a837506f233644ae837f0b5225ee88883e3223525c64c4839f12ea1cd41ba8cd912ba0dfc2d48f6892c717dc2fc85832bae243248bc37706f619e433d963091eb3d9c7be84451f0923561bc837b0992354c26047358e6a232e1cf84a28e6b1cd42038735080225c41cf897b12c6232cb0689171315232e1cf897b12c6232c00f8375002a23d406480b70a62515a39ac39f12f6156c2a7896319b2235433489930e6a262cb0688f509de14c44c1c02106ea00541bb94b5027e261a39ac39f12c625ec39a8971122f14c444548d5ac3e262c39a89710a62587c4c58963073e25ec445c37506f213541e2837f221d21167728eed07663c0239accd912c60e7c4bd801b002a100c26a8699811214c49d1439f873e04a22fdc93d00ee22ea1cfc39f0bde1cd41bb837b0d32342c2fd892f11c60ddc1bd8d0b0e8e0dd4a3a8853110e1a743248477024a211446a88e128b6235a422c21306ee0dec6858747265205240a5848f122e19d4422469d8d361a7433d89168e6b0ddc1bd86991a16006c2aa8d652bae093a34cc4a10bf70e7c2f785590aaa17ec1cf854f0ab61404248877512b61a644bf898319b216a4445801b06ea00541bc8089080603fc4b483c522621cd4888488b873e1404248895b19b21a644bf837506f2222c2018969078a448c77b83b52221222e1bc88c3130a01dc77b479d86ee0de4b1645fb8bf6234a3cdc87b2a091a6627d96188bf71e6c00a8021027a23a4a02839f06ea0de41bd961f0a0224b423b8649124617ec45c84071262336420185a909b6249c1e291308bf717ec49395d70802242c49882c10d311e6e46994cb029a0e7c2838479141624bc491879b158a22e420384031262546c493479b92461e543cd879d106a21cc4458e352bae1004201890b126222e43a282c129e9282e0a6837506f61d1c106923f26521924a2c4991842a0314a9446998e8a1a62430c3b31f410e7e1cf89388c9b26447d9464b880e356a1cfc39f11a5151e2fc85ff12621014493439f825222b421e837706f60c34505892f28ba58ec474885310ae58d43cc88390fb6221c49686c309a20e7c4958d0b2606247a1cfc5170e7a0dac33c814d073e4e0499e948710c24bac326864b0a8d282e094830d0e7a156c2a7866b0922248c4958a0b11d258e43ca879d106a222c71a918b080224c2b1cc37506f6140c23b8491024a58e4495563ba5061344a2e892d2c6a23a2b1cc14d101558de7598922974317fc5d0563589fa50b2b19c78301e157ce28d851912fd52ce46c814d12d126162ad854f0ab20dd42aa837706f61dd44c288c3130625fc03b85a92be652ca891c37506ee0de489145fb80ee082418691a28b070ddc1bd893f1a1625a22a3c0290b0604348c8878b0ec220a42a3841d0bf60e749ab4a558ac2295248bc9470b5224f2486c37706f624346858916ac6325fc6858942a8ef51dc428469f8bee1a7a659c59b1965263e3a78743131d0b4e31982d2ac5f1024209962d81be0ffa988c38f262158ae20085f2ac530f8487d5627a5f6143aaf2c0950ba20a12a0cc1f10e71313e2b594188f87159c31782d10fae220462742d3821e0c8416987c32401108628d851908414cbe10e8031012a4cba1dfd5e5077d558e2ad854f2ac55896482838f1205588e136824cac431f049004ca78e9a22fc45785f70416329a1a8c215004200541a88507018a050c936435186a20604ade561f89ee5862b0ec49b1a8e123ab0dc3c512cd2b6e1bc837b15b613040f6872b22ed58661bc837b1b21582e362960aa35f17dc8d75617853a45da458c8b111d958567c28f0301de4262b09c37506f643fc880843f21e1583627c942cabe7129c77e55d78c220ddc1bc80e907fd57561ba837b219e438422290e6ab0b07ac0f181c691e723cc16182bb116923ce45982bd11f12336a328929119a23cc24d498786ea0dec4c391151ca711247e8498786ee0dec4c383b3224a111c7eb4987a26e111c7f348f391e60ddc1bd84a30d06123c0f581e321b6071c4c386b31ca64e8a8e6d0e507723b32741c37706f218141ff4e53803600540628088930f006c1ba837706f6261c7299129296a0ed42e0921523e5261e1ba90ef130e473435e90cf06ba41ea729c01b06ee0dec2229125076a) (q (ReplayFast.packedGroup 6 0x558c49481430112248c03b950a835705c43d687c9055d069e0658309034e23ec48582bd01da06f40d587ca837b007c00d8375002a0ddc15785f912621704044963683571e1c3fb80771245069eaeb89268197032c0a2c303123d032e181820b0612160c1bd837925f60bfc00f8377123e342c34281450196242c45c892d0a8e035c493840506a2100c49888e9125e582415f84cf19650516067890a819724e40a2890b01963a0c0d54145828a22e400f837b06f24bec1bb81a70356244c48d8919121a125c4888915071e135c20b8531224906ae06b8926834f100c4974145917224c40ec837b06f24bec0a2891909a24a0c427884125a21344941885510e6458c1e2835d12264af42fa879c828b0dec1bc92fb0bf20afc49684d123d1007e34d839f028a0c840a2801f0d36069c39a839f0ab6153c1bc837b037a19a41e4850925f623544a989550d821d1c32781aa837b17bc0de43c986ea0de41bd910f225a11148994145803e1a6c1cf855b0a9e1a741e4866f02891a661bc837b0a6244b21e4c37506f20dec298910f088a44b20a2c3790a6244ca00fc1bd0d36069c39a839f0ab6153c00f801506f20dec465869d028a4becb0f960d0cd225543278699080e03220a2c8cb0d3a06f4200869b0e6a0e7c2ad854f028a19a41e4864f0d32007c00a8531080e2314064469986ea14c434c43c9931a0f144b94145834e06f44658401079214c40a243c992a20f144a64145837a101c34e869b073e008400f8375002a231406483c90d8a1c1c0a28699088a394a362c1bd0da61d6c362870c8d3b06f434d839f099613b4a324321899623c4b0c83208d3344741f08f84837b06f44984321840613ac19088f68ceb432c7a843c986ea0de41bd912d222a0f847be41bd8d36069c1cf855b0a9e0f2434c8d5b037a58644a884d50cde1bb20dec4cb0d320f2434d81a70e6a0dd41bd87051f4a1a743748505037a254c33a830524b11ba61cf8021002a04fa34ec39f004200541bd8ddb027d1a661e4869d0dd2356c3828d5b0dd20b9c1bd837925f61a6c1cf855b06ea3e9434c850b22a6486234cc39f0042005434c46e986f60de497d869b073e156c2a786e90cd248d437646e98d360e7c2ad854f0cde1b4c1bd837925f61bb44788755069e1c3234ec37b06f24bec1e4869b0a9e156434e86c50be61b4c1a786e90e1a1d5447886ed86ea0dec84c9091088a41ea374c3750d360dec7d2837925f60e7c0108015028a06f634d837506f20dec0de892d082e41e484483e11e711b161cf855b0a9e19ba34ec39f0ab6153c3378d5b0da6258c1bd837925f60f2434d839f00420dd400a83771f4a0d3c3628d0b12fe13543b6869d13011b164b18021002a250c26a876d128a1a763aa870d0d33141409f467586ee0dec4a78d0b1275172e394870c8793232c6ad81a72c3e0f244a8869b034e1cd41ba8379057e243caeb8cd9129654944a643c987921e8414f85ca87930afc16383c90cea22d4aeb840c8ceb587c201869b0e6a0e7c1ba83790a62518466c837f0b52192e88d8f6907c644421e4c34f053e487c162869b073e156c01083c905c2160e11a88fa87930afc0108375002a239c488813f292a23420d3c1a70d3506a60d492a883571ba40d4d2411139069e0d381ab0e6a0f2449741a78e6a069c0d481ab0c9623a4b06867509d6193c39e86c50cf219ec48b817b0b0519d6275873d2906226444389df2919192e0d584eb0e6a193c0d4855b0a9e0e7c0d3866906ea19d4325942d11c64472325c53106ee0dec685839f0931160e2c1864b25a1160e2a78559078a58ac2c14675835613ac39a864f0ab6153c1cf81a70cd20dd41bc8675226644741f08f7b054e0d1c8a5467586ee0dec68581ab0e6a0e7c0d385091ab6100449684eb0c9e1cf433a89691752210444994828ceb13ac36295c30c97210444986e889c324c42fb892687931b1410984e08643132ca1692348357069c49c41a986420d2436281a703220e7c0d485110406156c2a786690e6a007c00a81ab12ea192c33a869901920f2420387a312f222748c3469986f2356c7bb84012c3519d605b8d5b080e2302325c32106921cd439e839f12ee081c3c441ab8e7a0dd41bc837b0c9e44cc89c911d0dda0f8422381ab11390c860d38191073e06a4288839f12fa06440108375002a04fc472944912c9080e27884ed12f906a60d383450352080c00f8015032203242ad854f073e19a439a855906ea0de44188dab0e92192c05b832115b60a747ae8f5707be3d62325c191118222f4276898286430dd405b8e9717ee515c48a42038a62232a0d4c8cb0c96069e0d3961f1195069e19088cb0cea136c0d381a90d3a1034aeb8cd909b61cd41cf87a50d32230448a820312f11a6600d80150d311e964b08911117a080e3a282028d3b1cd41cf8375080633644ab896f12ce16a41bf94c48353069c190867509b6232c1cf83ed078a33641ba837706f214c4887912122620ecca308958834f19d419088cb003e00540c884070192100426d839f06ea0dec1a281a9034e1a7445f895712d202dc1bf84171ec91a7626d83c5175221243d2924b024a14c43f441a989b605ec4b381a9118119d6190839f0cea135449446758cea1a6e1cf89288ceb1cd43a4832102f61b2c465801b002a0ddc1bd88b10a0a1a6c424888d0cea) (ReplayFast.packedGroup 6 0x6c2aa824e8643234c03680f101961d3c9a9891e83bf3d4c1d98f4a83b34b940f688a48357032c0bc4195803603c42aa824c81e3007c078831103b21af40ca88e1121201ec4b0419591f60ddc0ca854f002a08cc036840706ea494c30381df1d6609546614195832a233c0d588d683b3007c0788311002a006c04581d9003e03c41bb837b1a16032c35b82af092e257c46b847b12b50abe0108375002a0dec0a1950b1251076600f80f10622153c00a823306ea006c04583770d7a330c759837b1a1624c447d892b03b2095c777892683b3575c20288f2832b065445e80751201065603d8077116505e63a791b881e305e4078890911c2032c00d854f06ea155400a837712c2022c2e2807b05823b1a078c17906ee0dec68580f124a6575c0ca41ab80f222ba0cad22f01960ddc0ca81ab119e22cc480962503b106ae06583770586230c45788bf035622f20cad22f01960dd41bb94f91d5a22f4480807511ad03c60bc801b002a022c078819483bf0374065895f29e6536c97388ed12960d149854195803e494c06e92b70c0e31dc3ab868506b2156c0108195020a07a439c833305c506560ca925281e3005400d808b06ee10141bd8d0b029207cc8dd840701e2065614f92b681e303c446789051206240447c890704161d3c5d040f1802a006c04580cb29b6283407888d712ae256c4af891111da1d3c98c932901ae06548d040f181960dd41bb94f901e20aec03d9427123506ae03d81aa83b301dc764417982f224c20d5c38f1d9105e600d80150356022400f8685046a05a41bb837b1a16156c2a785590aaa10142f78671092e263c0bc877511a2237c46c88e511ae084c272838f1a2d05e64c7837706f6342c10581788357007c342823502d217041288377019609f40d581d903be22d4157891100ee0b02157c0cb06ea0ddc86490d11d8e0edc48841df803e17041bb80cb06ea077c86490d11d8e41641db82bd1179077e00f85c104fa0ddc06581df057a22f415782c19d920ecc76742af81960ddc156c3b50772435a0efc0cb06f241741f082a51e5d0766065801f0d220dd41bb88d1115e0af4756906320b6229c82c41ab803e0ddc1bd8d0b0ab6153c2ac8555080a17bcaaf8497131e06ac3ba88d711a2237c46c8213174106ae1bb837b1a1617bc105801f0ab6557c24b81aa837b189c75941738a6220c20a2c59b1d6503de2fc8e57257903c646782bb11a1032e46980f10196100c00f8495028a0c2447d892b1246249c11a890b01ae101c49882bf255e0d8c3df40cb85fe156c065802105c6007c0a28c7703e60ddc1bd8d0b01ee03c4105830911f624bc49082350e9e242c0bc82bf257e0d14a6d88e882d31d5c2e086be81ef03c417f830300360054045817301ee05a40de8235123d06f6105801f003615541bb837b049e342c34296090357263c0bcc923126224bc495890b080a2e84493416981ee05cc17f80150036022c078801f0606156c2a785550eb2125c0b4824f0d0a24c435f85ef0ce105a611a8407128d03de00a801b011603c400f8303041601b407b84950806125c30a8923123e24ac49384e1125208d40b4890a81ef05cc00a801b01160bfc00f820b0606032c1bb837b123e24bc4908d0b0d0a08d4b04890b12720afc07b4173802a006c139808a82bf411424d40f7868e4afa078c0f1061223ea078c0cb01ee0c0c07882350bf503c61bb837b01e2057c685891e82bf08d44a040f181e208d449d40f182be082caeb801b002a02241ba837706f208d449f88bb01a20e3c0bc8edf1dd60f84078415f846a24f207bc0cb06ee0dec0a28d0b02be06f44a588bd1222256c0b98209019e146c0a6876b0f0606ac07b41bd82be051400d80150112242c0de801f0d660b9c06586910ab600841ba837b05c606ac7558eb71d621f0c75e41bd9216006c00a808906ea0ddc75981ab857a22e20afc15f116a01dc488415f82f6057a0d3c72b0e1905ee03b88b882cb0ee4825415f82be05941bb837b028a342c065894b117a256c067851b034e25840b987ab03be216c3e58bf70f7e255c20085ef12be51fc4b2417382f605cc4ae88ed2c6a583424d41a7819e0b042fc82af0f96215c0ef874b02f605cc4af895d2c1a23b20bcc20b003e1e0c3c28855268e251424a89410a3605343b5817b02e6250cb0688ea81970c0c48f830904160dec1bc92fb019622e449688fb02f2575c202879d0806242c49885f5125e0afc26791e882f308d4493837706f6342c495820b121605e4497874f1742248a0bcc92706ee0dec68588b902f2007c3ac851f0ab21554369957b080e184a0bcc92b06f60de497d8177803e24b424b8929078a48d420b869881970c242c181a701960c2417f837706f6342c105801f121624ac47d85ff02ee1d3c49784971246527c4944177803e082c1bd837925f60ddc68595f3057a17fc495814d035624b434281d902ea05dc0bc88e9037a36c43e591c710ae209c3f5934306ce24bc1a18217092e0ab428295c0837b03b418f801f0042006c1ba801506f609fc3d0832110aa4d0c0de892e864317fc456836b0f0a2094156892f07e248043fb87c500de01cc3b442ad803e1d64ab186bf0b82248c957893083b317fc15e837b01da082c00f802100360dd400a876b0f5a213c3f587c926860d9c156892f068609fc90881bd892e)))) (q (q (ReplayFast.packedGroup 6 0x9741dc94b901da15ac28f852505d2097471387b50ec6385c20742e58f6a1d8c17249238f4e5412490c1752489238e29185211b1a2484317862d11c5243662a83d500ae147c291849b08ca2432487c56724c924366e783d500ae1c9428f85230e62114c23384a11b82338423186910d7e18b46d7805929fa0ed46da41e9917207a4392873110d21afc70248698c4e21a245cc51f0a46243c24d41e984d2239ca1f8c7d11720f5402b85210a4a373415182a5276a23ec5c981e9124610f42298927112e20043c9890d0a4a14846e6819f026a04341f08e30924f0f84635492391720a940f8c3d52426015a0f4c1e903e2070c63e88fb172637540cf83d500ae147c29092130a1e119422986e11c1e29546fe49219ade46cc6c6491f8a3e148c2928b95071e2e9a48dc6bd2ac1246656682c313a1245e18884a0922b0db41b78df0922723c463e491187aa015c231851f0a461af424c490f87aa119402b490d87c2377a485c4650ce124262328508920f003c54649059906383c1da8e2c92071acc8ec490187aa48ac02b48c5805609646e444d1918a13a42688a8691f723ec01b802d188123ee674802918bd23e62c7962291ef163c2e248b9917237b21eed16d07b923ce018937c91e3147c29186bd094123be2b4950891db37dc76e8d4c91d718b43178d331ce23442471c8e31ac523a62d485ad14e1239e35e831c91c737cc6be43d587aa21a628f852508110f5647385250a42238c1ea851f10d2332c6fb486991ce149429088e307aa35e43138c7d05d2185428f83e50ac632e420580ed01fe31ac1dc802d04c616d4434877700fe013602a804c91cf189c1ef83e318fa147c29293e7195a102c47382a51a45239e07f8c5f01da46a402648e5918a2ee2471c5510aae1f32470c62d0c5e37f47388d9491bf1a0433f87cc91b310e431c86cd0e19235e1ab851f0eaa1b4c2c848d5870a0e0c007919a914f082445348d389665802468c34b068e2812467cba91082213ca3f48cd857a0b0c56148b98ae622e20e9c16303a5232e08684470839232622a9290918f139426c8bac918b2a2426e8bac91870f6c1ff41ad89ba06b2460c2bf258110de24b8142877b15d41de406980d231620c6c18d0dba4d4421b833c917f1e7c0e248bd8fd2071245dc0e70045210e06380bf0de506b60ba928d035a210a45cc27723ad22d62b4825b18924de4113432f865e0d52459c857066e063a458d1c7056317fc15848af9d3a4eca42ec6c309a221744279324915b1cbc39186be91530874aa148a781a2053403b83212c6516ee1a981ca8b73163c13985c48a7716ec29d85b88b231644aa94015802a57ea452c0151861228e00a95ea913b00547104899802a56fa446c0152b15222e00a93f690e70054ada4857802a569241ac0152b55209e00a899c904b005493347eb802a49523f4c01525991f7e00a955a8fb30054abe47cd802a4c1a3e5c0151545099e00a82668f93005453d47c5802a476a2afc0150abd1f0e00a8c7e8f7f005449a47ad802a4d3a3d2c01523951e8e00a920a8f3f00543cf47a1802a4c123cec01524b9180600a86008f1300545204783802a47b23bac01523bd1d2e00a88a88e8f00548e441cd802a073239ac01523851c6e00a915c8e1f005450a46f3802a457a339c0150ce5008e00a80228abb00542ae43518696210c98f83508de31904258843a8ddb00d4374c62f26f91b160f7941883531d0c0d444d7841e135a34fc34f265904be096812e8d3b15bc61b469b80da30f22adc4250ab51a6601888828bf715ac6f245a388d24f221cac213072916861078bba8b071a24a66455b8aa6524a2acc30d27d50a0e31c82828aab0c0c3ec454f9266495a2a3c74126291386836843f20cd135e15e8368882f115c33743f38bf20afc96243f1a7ca389a1e4c74325510e7e90091e319c90dee3a0852e86f31d3477c43778bee512a1bac49706390dae107869e86cf1b443864363842e140c0e243518de61c3c3784321871e207c41a83f30e364c82157c58f04e648a20fdc4810fa906ae35286af0e7105de31286292ac905165f98a9f09ba2fba09fc1fb249d03e64e689ae81e3132426186d10a25032e5d1834b150902260cf80f8804305643479402803f15b42f9401b80363b4c1db90f080370ed41d98eda802b234c0d5892f1246006c00f8021002a125424b840301960224b0689271256050c0bb850512d5032e00f849712510226010801f092e005409f88e912460dd4a4a401b81e2006c16388b88037248c15795d701e21d340d580cb0036231c4b6820f0b422eea00dc2af2bae03c4065801b06ea00541bb8089064205146534321803e1254078874d0196083c5dd87ef0b421e64a598ac511b10abe078874d0196248c45c890b019e234c03b934c835706ac19095d7055d0c8607882bf12150abe07885270b45080e2b3838082f70edc86440f19262006c00a832101e2006c2aa817b049d065610a8b5e82f7248c1ba819506ee007c2e08eb304061adc12882ab2bae09a4661817b01da4adc164829f0f9a337c3da822482f7248c469801f0816125c0bd82ae8407065400f85c11246156c078802105c20d44aeb86070bde0d8c13e829905460a9494c92b703b207b40f2840b26c2072424b88cd077e080c87c436380360054190c0890642101c497435181e2) (q (ReplayFast.packedGroup 6 0x9343f4871b03f925de00c882492eb124c3ea497383da07940e3496f890e0ba24b6c72912d71c7c35f41b3837206cc0fe4397872e46d428445e18bc206aa4b4c3b7242d259e0ad81fc92cb43dc1dc8ed4929717ac3a981770dea252a4b1d3350a7525861dc8e6092bf0d6c15a858f12b5257612b82551db5256e2e189598fbe0fc24abc6fd0ee9255624483aa92a7004c497495185da4f7a4a7ca27061a2d2a4a6c471049d252e238855c928f0454011494593aa266409589a292873fdc7fc83e31e312506379848e927f02a40fe44c5906a1312260c857098124f61aa8c5692770aec4e54939a1c206847a749378ad2391249ad35127dd24c615e89e6925f161417044bd897a1b12496c857098d24ae368818e92533c6c80881a11f11249e0c4818500451f6e2b693ba8faf0544091470f89fa1c3a36cc01d0316464c26446cb81c60364208452b87a21b64ad383fe840f1b2c103852b109e21040ba84ab0fc2214c3ed8323271220cc3eb930305a1249690392cb25190a46148818925f1248e2bb8014923f189c3d4406780ce018c0fe49158772244e12e8cf4922318b4465490f805e06848c8490d866207f2482d40714b6489a480c03d078d23ee47d89011fca112c7e74901887e11047ea48fba9e23fa2478d22727be0c448cc48ed9ffa426c12e8ebc91d70f641eb85df0989238e3c1801e80d307f43f483c6809b01340344591809a164245fc04d117d05de0268176835701340d548e1809a4b7245cc04d2bcd0276026809c91570134a40487f809a491a434c04d2c1d20860268a56902301344104801809a46023fec04d27d1183e026860e8a2b013428a47b1809a33023d7c04d29ed1e9e02695708f3f013443f4789809a4eb231ec04d0c791dd602695648ed30134a6c4739809a407a398c04d2af51c9602689368d4701346b44397809a0e5a2d8c04d1ac11616026933a8a4b013494a411b809a046a291c04d0f3d148602687ae8a3f01348ea449d809a22aa238c04d2449107e0268e8a881f01343c443f1809a1dd21eac04d0d450f3602691b6879701348c143c7809a45fa1e0c04d22f10ba6026873883fb01340fe41e985fe28e46e38eba83273bd477083e51ccd0426026863d25f9016602681af22fd015e084819302690136434805900ae31f40f485250a4601346e183b30b09015e70288b90d2201641ea80570e4a147c291873105d21afc24d843d08ce114c1e083c719f2341c0f4862d191200cc8d943c780b20df40268037078e53f43168dc111c657746eb88ea878f01641be804d1b9e238caee8dd71a850f0602c804d04a209e467a8d3319a253fc6a142e985fe1a4402c83d500ae147c291849b0d7a10f42338c7d07960ba42b1803707021fec3b185b1009a01b428f852317062e1c8fa8a2e80b34f9c02c4391833e368a02cc39100b214945bf8521078a2e121c8cdd11bed016602692a31be2245445c8e0f11c20f5402b851f0a461494250849b0d2210f4233845319d237f408683c118fa158432a887b03d220a4656841d00b200bc1c78391124a1d7a1e0c04d254637c448f804d00da166c1e0881110aa1c4a0f8c5530a9a17120f4c3c70099016604a809311d9013645c83d500ae147c29193bd07aa015ca19804d18be07a4641856903e20f5402b851f0a46310424d84a1081e114c3488c710c5a195444087bd189e094c626404d83d207c417f83d500ae1c9428f85230e6200ac12c88b9009a4ea421e846308a6128434886bf00b224142b4937b11c218b41da8e1a809b147c9cc88b903e207a412c83d500ae10f4233846319ea33a4707816303e207a412c843d19ea0f5402b856926aa00240268055271e31f4632805908e233ba0f4c1e9188e07c41ea80571c0a0f340b193d90d22348c4878c7d00b21acc6948d43076a23aca7e43cd83d233440f481251c9a24a464741f183d207c41f88d23079a323c726812509390fc61e681e903e2323c623890d1c0a1a4435e86b718fa39346a183b911d61144a8741f1921a107c0f88e0500561a4435e8c7d05d209741dc8cf083e30f3448683d500ae07c41f88e4d27aa0f2a1f8c6bd1222240467441f1883e00ac10e83cd07aa015c2908525024a373424e8cad1bee0dc404a81f108ca114c7078dfd0ad204343b48c7d009a0fc23b4c5250a4237346fb837100b237c402a932e83e30f3409281f0893b0f54a158056883f0f341ea8057093a049420f942b18bd107e1e6841f187512761e68e4d1875107e1f08dd118d50f360f483d500ae147c29093ed079a311c62f856b007224a4620840f275211942298c8318e2043420f87bb0f720c3c43689230269107e1e683d500ae4fb462f81e9188e24346278cdd1225103e1ea805708a2111c641943918e10f360f4890d124e23c463e804d05d20f5402b93ed0a3e148c49488fb0796127410e85651c4e103c3d987bb0f7a20a424d837107aa015c21e846508a6383c6fe88e1021a107c3d883cd0ed112761ea80570a3e148469185630772127421e846508a6225c6a18d3310021ff4475810d0f2621b432b87a7026912761ea80570a3e148c290849d0a121a4435b86e1246e350a494c3d52886015a487c3d500ae348c2b183b915c634cca1c8e711a86243c6884927998e0f5402b93ed03d2147c2928c6b1bee34bc2078c7d0c4e1022207c56b009a) (ReplayFast.packedGroup 6 0x13f409d916087df2a7c1f78bce969f2c2c15d8b4e9ee72d1c57a82bb10613dc642b86469ed32fcc54f84f106a112de2f784b69c53537c00b94a4896f0c5c714829f256e0a942f680c3017a031477a831305fe1d5c2e086b70d5603fc8a3812d080a3624312927f141612dc620823f0f420614644913f067112de096810101f60f1c2938f71096e3da494f92b9097a11da7b4c6911ed112de25b850e9ee304b40808c8900ce1bcc0ad83bf030e3852158c84f238e207c1584f659eca385e29384cb1c2e4ae27b2c8d102923d7609681fc9c530c5c77a82ff0eae1adc35584050c4a3ce40f3923d14163d741098f6525ce1b5c8da943d2572494442791c7103e3dc48a98e2906713dc610992b924a2213c40f91c70a4e143c7b882a91c5309fc158c2b128ba2a0e5cc8bb31c522cf2158ca7505622a0a7b8c29901aa0ce48d88c4d08ee032a7b4c3bf1db73b6c76c4f659eba0efca1e4f5d8c4a3ce491e86ab0eae3bd429382ff042a261c0e48b5f1cce04942658f590cfa2dbcae98b609eb328b4ae98a3a9e7309bc1894a11877e3852468c21326324944429879902da23445084f35a6ca3852520c8350046143c5204f21810a19cc379811b091d3be614e92b68a8f13942a34ef585fe51020c3c4cb2572061c94f4eef814e0a4a626d239189a492447d4eed86660aa276fca8106962e3276ed46b0a1d3b6e880901b1a4a43d2521c11b10d128465219319068a284276ac255207939f62878513096e39f2764c7411d913b3e2888bf69d9351dc942479d8bd61d4c3ce873523893aee8e690ce9d4f0ecc8724ea5861a04a2103c4d3040d3a8608180fd03f930f661e82e89d2b0d24b054e8b8c72048a060c067049502ee05d80c100453a1e25084a308b2342a741c32b0f3d332e0c18cca9cff4e5c6c2908c9cfb124c4b34369840a0da2738c0d70f29399e1cb920e999707bc362818119951e560a6816d06421e52732ce651cce407412c8eda9ccf096c1328e909ccb4314803825d1d89398e1248e61825a11c2524c3090616292272bd04307723a82729c2d7062539361f0906a89d32bec57a84e914c5379e23c8de69c6b07240e5803d0fd138c641a84c29c5b406c76c825d220138869918a669c3707ac056871a94d7133c2738a6a9c2f4b1c2614df189ca37c20c5c8d327b506260c581890dbd383e2eb8d851c1229540fe4221821e0882288c50f092e1442704c835286d381600e8d849bdb502c43a4b159bda425a570ca1d06062b824b3c51f12cd2c0e5708ac3162a053c5814dfd89ce137c5334df79636136c5364df383d24c4a6f8c4f114d937b675c83b72105379601b8f069bbf0c2c0944dd58d0e31026e8c4c70992114c90e4559829a15626e7c6072a5937066c288309b6b0d5c0fe4db18056469a010c0210941074e01481d29b5f15ec3e94d9595a62b2455d814f159d363600b82469afb4b045924955809a25540fe4d7992da41143b443c5878a4cfa486c35902b224348cc4d6fa0e23abc1dc906692d33fc48388eaf04ba25a26b4cff120e209747574d63a3324812508c8d11421358684b90610d2e42626adcf3d1e660ecc79a49699fe241c475790690aca00ac4b44bc38c4e09f251ecffb1fea0ecc7f94305978629241828a3c90c33ea44308fa29a9b1bcc6444145a57205126a1c7ad23a534ce34682fc9a5f47c4963848e9a53267c03b8a629a47113c7724bf78eea2fda246c48d05d1345ea75850e9a2317544004d07a4f2289267ccc47068133c605083fe99df163c39c46db8dae1b6c44e4c4186ae0ba41e6c3cd188133a636b834099c3241c5d84cdda4be1afc342824e99b3046c21d4cd18dba4eda665c8ab0dbd19c62ba81770ce1331e3ba919c9983124c0474a55802e295265cc4c30dbd07e631e921c83cf079c0fc8104956f4ae455b4cb3a57229dc2788b5c995b019c1234ca7842a0712647c4710e71322608080fb03f9320e34682e898ff1ca419582fc92ef005c4bb4c5998b239941dc8f7098fb144c287845325f531c63a88730849b0d6c174868d0b2e0932635c62905d13196303835b0eae1f7c1744c5f88e2093261dcc3b1e3d31667b18f69076e398a62ac44d11f5313647d84512471311e2ea8c418dae15724bbc00f12ed30f68e2868b0ab930ee79083b31e51057e0af84a2986f0ee41db9109221a11048854c31a63227f2606cba329462e72467c4e5119d2fde31e847697773dcc7b583b51cdd2ea642b949a97431d448224b93888e11447c04b4b8c7a2b8e08d921c95b73c3c78b84451e212b162c883ac95472a8c7e98e87076a3f62551caa307720ecc73f4aa39cfa0edc7e6468d8d1a1a242ae45df8bbe0ba2546d277267129ee213812294e31a0c1744a5ba012404c1d9900a94af17642ae4a55803a056a520c11b08ed122e24584a09473122c1744a278df61c0c1744a15862e282e35586bb05d1281632186de92c33d7c4b08f5693bf1f7c90249cda33212824e5cec5217a0ed485f49af9cbe3d241da8f4a933b028c07549938ce61eb4056498f805a158c90b41659d2a263c0b28ea4931f0ecc1da8ea6931b109ca2349658fbe1afa00dc01b12ca43aa4c5d51f1ea526266068bfa930f48f49164985815236124c1c6850d7d26060dc874685f304b42c282f9115615724bfc50f0a26215ca3d497d825a07f438d873892f3))) (q (ReplayFast.packedGroup 6 0x9340a784a1240a03f4081862914ee020c03685e727be093c09685530b2e11c479086c1003a062417081fd02922a0c1548b5f19aa02ac7b28fe495074814036834302521d2498c92ad146929de251814f849a081446f81690bde053c1ad80dd02ee08e4452414f849a08142e0814f14db03fca274713946a0c0c5b4414f849a08142e088df02d2192420287570b461c4c13e923d03ce189474e82a3156619c42498465029e4dfc51fc4b71d65053e51f814f00363da251fd319077e46d46e692b90ce91c4e126820511be05a42028083010a189408180fd147e124c236846508ae22f4506826b1f9a1d5c10288df025a0ba436080850106101470785e702d2192438982a9172a259c261818724a23b2440fc81f109d1c4e1a18355236a1c4c95c884f1b4a207e40f8a82947f29dc0fa86709163084c3898ec9109e2f844588b4c849b17bc12648d1a00e415c12a8ec490bb38240fe45ff823a07f2274c4e91c2a2bd2126c627049a17fc07f80c5040a0a946f9889515ba2b5ca2e8a608cf70614644424d8eae217412685ff01fe030c05e80c525360d5c10285e70bda0a9414f87df12ca37cc45b8649080a040407d862524fe234433d82e90d82290c24d86f3147d23462878a6d159a4ae475d485d854e17fe468923d049a0d5c2f686250c5217fc151829910ba0ce24a9cecd20c2098c872485d92a608ca2ffc5ff112a17fc46882051be61014126929b10b928fe5708a0d093637f4928848f1d92213c1c68b052bde2b1a42ec6290bda179c1ab89650ce219ee2498a3e8bff2f3c46882051be618a431285ed0bce1014126929b06ae128c250843d187a1b745fd812915ba2b2455d8ad7159e2b543a4867b0bfe084c42e4bcf91a208146f986290c4a17b42f38405049a1f7c4b291b50b4637345e7850f181b2b34865898a95d71d5c35f48d1849a4a6c9b443258eae1f7c62042978eae35e46e184930ce109361028325049a03145758c0d052e2342606c8951be62b5c1df93189607431482b82631d892bae07f824d849a0a64468d2b724d509362f3824d064a08146f988d106860efc15494db132225de06c8292849b0c9444a824c91a3225498c8ad6849b375c2f685e700da0c94575835505524da44bb9155245210148be860706b618a41268a7f0d8205240f58fe51c2e2342575d3691b9e017c91492b7242a154c2cb829d0c52332c9164a7f894230f43948d2e864b1d5c10285e70bda0c9406282a5053e4adc4b2840501fe37cc1df812d0ce2124c5819319147f365490d43258bda179c3ab8205080a18941928dd704661f7c4b2923d03ce004417486710eea0f6451f43258c4a10142f685e70eae08145e7835505521f7c4b2917d064a48f40f382e90ce21dd451fc46508ae32e2192c205179e040c07e85e70eae17b41aa89650c920aa413f929d2a66461462b81bb18ca19c43608e7d0926259c0b88a3f077e0c945708fe4864b1d3c389884f10a21f8443e83250dd62baa51fca7f147e3f9253fc35514fe0efc960859584a6165253fc355263229fc494813f04ae43940d28f52979f17b42f38757040a2f3c91e81e712ca2ace5598670979f081445fc2150c4a10142f685e70eae4a74a9987df12ca2f3c39686370ce2332c23288be979f0ba436281f514ee2ace232846d194d29de65495e90936154c8ee848e896f0d7400d42058bde101c10243c589da13c460f4205a74230342f385ed078a189431480ff096e02bc06282a724fe101474e82051566283453b84a0956704b406180bd187a1bcc6238c89047e2aa60c287a094ef3034153829f096e02bc06285ed24fe03fc20283c51d3a081445b812d0c52189495b80c3017a0bfc3558a0b18821b0411f8fd30f42006c0c28d4d029d08162e6801b153e08145e743c598b63034202862501fe17b493f829f256e0a9c06280af096e0bfc50683191fbe0d5c45b8a0b0d823f4c7ec8a7706962c946098b5d185e0aec1e24a77955229dc27183c515653f4e9ce8fd29fbf17345e78fd9a7be006a5e7cbf3179e2a7c3a19326981b101c6064f3997722a2447282051ced30363128f3925360c4c6068317080a1aac35b85c10eae3f6425b82ff236a143c137923d1fbe0a6406a83392362387423b8a35148e2a24a248b9c9fbf3a747ef939d029e124c04792d71fea31620a7c14f27393fd6551819f15113f7e28786911fbd3ce618b86ab0eae3f6425b82ff1e72079c31282e90d823f965dc8a8909e23f3a7efc8e51db53f666068313062e1aac3ab8215096e0bfc13781e7247a18945af81c91cce282c26586c11f9f28d45dc8b7704160d1c73b4c0d9e7210140f38343096e0bfc3138625053a18a495b8e9d062e1aac50586c11f9e0d548da8fd90926023c96b8a35148e2a8c544812b18193f66506814f1fa72fcc0a28e769f9f3ce40f386250626101431382a31d3a0c5c50586b7053a4adc2f3923d04a212dc0768191042a1ce42a9870f25ae2e1c62c816519863acc018809301721dfc3dd8c4f0452480c2b4911e9f9b053c5c34f7b825a20420c9c3e30325291e5f98a4717c605ac54f4a6d94da124c581cb0315e929b65928a1d161605ac5364e778e864c6a271ca77057629b21f7cbf3153e138c1f74b958f923bba0a7cb9516d22cdc0a78ba694b31d0c73b91e68953296425483508e1f0d34a6d86df0e1e) (q (ReplayFast.packedGroup 6 0x3cd41f74b0f96a2545257cc0331bc92b8601880351e1d2b260bc8bf08b5b16b4afb4ac783023bba55fc4970d911bc6a9586f11f492ae620483ff156735acad893ee952b14c401044298852130253cc2bf158d29668328f9d08a241624c7d07120ce41a41d9898e94932c441a58a668de34f342c884810de1287635286af11562cfa508d0591f3a111c82f49cd8bb22cfa4e3ce771865263e83390731f3e47e4826497b8bb2007a4a9ca95068e2ac2474d1732719238e4748ab90b5e29ba467cf33005e3e8245fc6d318ad22c685f90c5076642f2412ca4915f1207e49984088fcb297c15d8a788e1f447c227911a8ddb47c473042b9a6d6017c9b480dd05711b662ab918e8a9f153c91346a7802a02322cad07f211e0f8479f452b8a56165481283e31e3d16561ef83e11e4d14ae791902107ca40c2288c6a711562262274d00d1e360f8480444e3a0ba3cbc1f090588953078c0e144078766263a0e9c44903a50c96105832484f709ec47344058baa238a02bc02f00ad0f161868bd2852f13c414b42918c1214aa070c0e105210ec601c931c86930dc499740f7857e03da193c74526190c962fc93e2839f00540e742d5887a57e2044c03501110a5e1a487e482cf3e7482c8fef02ce419214ad29f078a2ab2141d199048652220bac0eb03f9053e4e3814e82d341fc8278ff30dda3e820a7c9b7057a2afa045c63b1d15005620385ef0c4e053c4e68685052a05a41ac80ed0c2a005420286250116031406180bd054a0a9c9308a6d05fe1c6c6448e9d02ea0efc1d8801b09d105d60a789cd0bda179c0c283270649022e4e68757029e18943988405002a179c313816901da48f474e808b0aa6090c0ba819129b6578c14b829d05461c3c1a6828325ae2e1c36f8cc31d66059462c849b0062024c68580b909621dfc3dd9203169e0dfc4bd4297802a05d4a6d80d9042a053c4e686850116090c91e86250bda1d5c0b4898723ae315c5af8e668507053c4e68295002a46ec77a8c7682eb053c4e68295002a46ec2028e9d18ee0bfc3ab86250e621b04313816901da18540ba828315ae0a5c158cbb906962a2214bc3b1141a035400d88251cee2fca141c175139a0a540a78015237631dc50686850116090c20282ff247a1d5c3129319077e46d419c92b904fe0ac20bac9cd052a053c00a91bb18ee1a1417f87570c4a1cc4360834306aa46d450e408b880a053c4e6801523763a7491e87570c4a1cc42f6816906b21f3442b87a70936022c125800f00321c943e9813d1d9d022e4e68627029e1d5c2f686250e62215c2f38325080a0a5474e8c7705fe0054348816901da185495b89911df20a64288808b0b9a0ec46fb8eda81174ae45084015829e2734342875702d20d64312873102ea0054141855301160bcc750408b80be022c01f902d19960cbc4a986d8850700540b492c2802b05d417f814f02d2273402f902d01fa1d5c31287310d824a7420281030bda54cc036835925364adc8a382431df200549a588570f4e3a844598e3509963f3c7ac847b174a2e445d588cf16e905d60a78169052a2734313868500be40b407e87570c4a1cc4360929d0bce10141ec8103011600fc2f6937700da0d645759199117e0bf414b849b0c920a0c2328a0d03d62264261824309520d0c154827f02ea2acc9ce8ad705aa54e20bac343141a2a0c95c8ec9116205d42ca953a8953283440f93191ee654e42718a590952304c6148e7116b9207e5068a8325722e2c40f925095674ae4158c2b124a12a0e51a830915ad25a61848a2e876325a44ae8e9104c64072168ccaf07620b4253fc4e709ca2a92536c71b05f9273614a8169029e0c744e64a1da6323ce24a4c3e712924a124a9c3370551209654f84f117e511c62218c5522310cae587830d14310c9e12287a0852b0a540a780bd01861c6c2f685e70d1a0d64314862519120c9c1744295880a053c41286270bce0a542f6868d15d618ec2d187570c021cc43e685ef02d20d64238867108ae11941958a8314fe48f42618599156629b44a98a1d1dbd29b600d94e114d92ace6068a3f159928761ae8eb2865718ec2f7832b06522acc1aa46d9a53a503401f8c56852b0a5441285ed029e179c34685ef02d20d6453f86290c4a161417487cd0d8211c454182430db20ccc45b82a90a1e47fc50e8ddf12a7254c55dd2b911c928762878a0d181a2b7450e8a6b10620d7459d4a83a56a54cc15483330f3d29fe2f6814f0bce1a342f7816906b218a4312858505d2332c91691d71dda36f250ecb23061a287216ac2bb166d0a5641285ed029e179c34685ef06b20a541aa82d7065618046354295869a0a520bacb1f14e62c143a7817505a929de94f83c5151129b676c906f04c6440236cd1570dbe0b8c36c80130466315a412c2ed029d156e322941f22ad11c66c28dcd003a464a0b4c14f02d20c44202823d04761f34250855b09450a5645784a082d3053c11e87cd0bda179c34683590c5218940bb858502d227320a7c5ef029d093686790d5076a3b32102d11d22520ed4781414f8c4e053a0c4c2952115053e1268205029e17b40c492b701ba0a243d2829904fa02144128405192212820c4c24d040a29b41268205029e062413e923d03ce46ec31293df05460a6431485ed0bce128461e87a70e521f342478a7f23620ce20c4c24d04d6) (ReplayFast.packedGroup 6 0xabc115853702d20cdc157822b0a6e02340b4815502de1a9c18c860f0d62107e37a8e610e950c6624f831d06310abe6eb822b0a6e0abc189847b12da107a23dc2af062608ac298808d253a100c33a432987ca5242157c6a702aa0234115929d02de05a429b8329063a1254157853108060ae44868acf15a60e3c1bf8f631b0a442c1f1910686530c644c1849e855f08ac298808d02d20554353831d092a0d6408180fd05e60ae4750870f04ae180c29584bb0f5d08ae115815502de02340b4849b04f60abc18cc319233108ae0b484a3011a0ca435b849b2a6608ac3578337883e1bd49148593025e32a2194c3290d4e1a2c0aa431986b2056418c8d0a865305a42518d470d4e0ca418986bf0ea24fcc914432986b605a42518d470936023408180fd02aa05bc35381591a163a842ad91990d764dbc25e42b995a20b145cf41698652125c19486a702d2198c60f81550d4e1a2c0b485e12a660ca4331865d0cca4db43538155011a233c08180fd02de01b41ad82b90f4648a42a884930356259c19b86df10ee11ea0b4c5e1055e1a9c0aa868b0bc20ca4467849312da023407e86a706b60ae461592290ea215240b4447b921a11ec3268d9c8bc30ca4364808d0d4e055407e868b0cba19941ac87a3048645dc2f088988d931a9c0aa816f011a03f4194929d0812263c35c95030d920ffa4c7c6a70652233c34284932c12263c9f992c2931f02341948685119e1a9c0aa940d001e4a7420480fd02de22b41ff8d7110ee124cb048dd700da4b9c486847b123e19361aa826104a63e5480e93ab187511ee1aa8a5b08f622c4326825727563d4a43bc18310ed247e5658c9115ad233e94e83290d761adc0aa86a7119e0c4a486cb89058a2b32467c40906b205bc345893321ba30ac46995ba8fcf28ec50187e714591ff62af83fe8d172ce4aff4329811a0c7494e8329080614c433acc331b0a1916865867516460f7c7a643299bae05540b7808d063a128419486a70812191434593688c9b19347dd468b926643749148d6b0d164b1c27d9497091d191618e86a702aa05bc046840909420ca43ae936921ba316c914841f0a92154c33588d28653040c07e83592332056468587fd0c8a3a8419482a890ef13f465347fd921a4eca378d20304ae50222e2c25719e9055694e81548a4704b4291415582aa16e601e940c866305e456b431582f22e1a0aad39702a908ae1ac815923323a84754855b06622414685415584560c5435781550d4e183c37a841f0c1e1c1437a86b10e621d2c3068dc0862b16e40aa822b011a040c07e86a70b8a0c547d2952b0a62359424d84810de22d34a818dbb07fd1bc6456812d0ffa0ffa18acb8115a228c45cf831518e649c22e2c5b9062512f625e8a428b731a9c2e2856d0b71171611586852a66055404680fd0d4e17144b688ad0d7e31c43ac93f30936466461492c30be64b945db45c586b254cc115808d020603f435382ff0d7617147d2952b0de235943fe88768b8b02341ac81550d4e1714201849b02b23a844678bcf1c4612ec68548cf9062132c65c45c59aca370218cc55b1d4105560aa808d0456124c24b86650cc603f4353816988124fcc9dd947d27960ffa0aad5330456023407e86a71bae055448f856d0b8a154ca8186b9092e10f43488c1f08120ffc71186c911a613ec170880102d232541f28d7e82ab54cc11584970926023408180fd0d4e102418c88cf115a0ffc09685d71c4605544b384b516a1055611584970632023446780fd0d4e102445683ff0bae25b4a9986910d0a31c42f993f30a9a055417192e5258524461a592c082ab4fcc0aa82fd25764b9c0f5829d245a0efc4c748cf86260234115849706321aec353840901fa1b2443bc3ff21ba183496146c99c460fdc4698730863308ac24b84930d4e0184a9b96112c0e0ebc9f9960906260d6416fc821106108ae11586c90456023425184031b0a3532115c22b270608ac23286a70b9216bc83e95171e79047608e81191b6a0b7a115d3971bae1a9c2e48bd30b5e3cf483e88cf087a02348468e7f1c460f9420192c7094211e418c85af20fa3fec84d8fa920c6424c9e2862d122221dc1158a348b5f04a42d78acd0b562e225e9c6a70b9202345e988310b2a423429881290d2e16bc6ca4bd3979e388c5e98d848b5f16bc9744d95959a2e245178b870b560c9c9ad4d838bb60f6a6bccff119ea419a6a6c31d1866138a59cc2c51671236e3a886be8e1f4dcc46d870e9a5f28c41848ad08bbf52643ba45db8bb6177a65cd259173910d62578434919f233c01b80331e1132bea088b3e99232b7474a8a6099071c1c59f4c6b913222b262fc21524d9316e91482b9083e0a1c8f84c558506342a59cc2bb167111ee5698ad708f6284a4b4c9691599183e9d78b3e893b183c9a5849c9867377c7528a129857017c6158c2f8e62317a358c3590d0a22aa288c6b10a2130a62a895f125852c8e8658f4895c317c44b24a7f80722b821f7cb2314fe0fba552c4e71549307e5a6801e98273f2480e910521fe43c44448d9b122130362788e7691b74dcc46d844d22792f863a8896497a7100ca394bc197ca29145a1832517812f3e1fa919723b92e9645585f297172cfc4564b758ea21c3252fc35919051f963f282c514bd2d4625d8476969f49cc1858d82969b15442a585c49647)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x291e25183111d2240340a284130bb22cfc14c829d13220a1c289808f077e291c6f2500d828a0a7c20981e70bb217c48068424a0274f7c55c8a1506663672806c3111d22402e11c82b512b13fde27684df153d3fd67ec911a9fe70c449ef48f5a3e603bc47a4f239fe641f412e8eb092a704ec4a94ef9825a154ca1d87a69d931b649f985752b3251f41ff481f817e031c0114145828a207c06284129d6f26cc1638af69d3f2e2416389d09b3b0bb4a004c8996aa54ac75b481f903e0bfc6594a4181f604045208c888a231b649f985110c1d075e0eb8b5d96ba4f5a40fcd9d028a207c74f82ed1d213a7e153921f0689109618e842509450d165b883451501367640f82ff295a3c8a5aec11302223222212c5e90be20c5c25091490d1a08f44458667084a191a523cd9d0f2d21967f890711d5e41a4713805510c90516209923d05fe3a7c151814516ba3b244c38edf2632291a5aec1451d3e0a8c20991bb247a079c17f9211081224cc42c821509463be45ae8b48828b3a7c1518413247a065417f8ff51dbe05142bc93f3277625fc4964ff59d3e0a8c209923d032a0bfc908840912663be41348b489df33be47914fd9a21646a47724e9f85520d0c17f8fd899672e345c3945d15012d761888e90828b051470a8b86938f2834a5f8cb31cee271c74f8b5c9e472b240bc8f229fcb24cc7efc0dd039d3f6698c8b869fa7488c6fc8553125936f636c8dbc9f9b0fe4418417580ce0bcc0ba4fa592663a727b9c0cb077e048418c4f6b88963efa7b4cfcb089a43ca323c88b0e6a191a2ddcf1919ea3cca283c5070b753d96127831104953b2615185790092023c0a195bd022e3b242844f6383da07940e14f5986221ce2659ccb31d3e2ada6a1c1390276350a7abd3f304953d369f987389e7f3fe484b825d1d713ce60528d8499ab22dc66a83da85df0bbc17883350d8a07f2288c51123393cd61ab83be86d72dfc4e8836b1711091e2b688f680c7489c123952700c60ffa791cb471d3e2a7a790d25917e235fc5a34f0f91760ffa309c61305d122ee07188ba9e1322ac95582e8834f1c8c0d34f039b9e258277fc179176a35fc59b4ef982f217322e5c7210b95381692d8dcc97ab2f5424f44338866487470294549deb39844454bd58aea342c31c93bf111617a42c98336896b12d45ea4ea996622e2475489d0826f17e409b4ef1a16e0f847a24ee9ac523d82771c49506393b6600893a48c27398430946418df21904b024ed38b162082246d5910962123472f4ecf815a1bca764d3f32776132275dc569278208b275bc9d516662e7c754c20f1afd3a465178b3117120c945b14e8b8be21cd43864e7f96d22cdc51a832517690cd60fe83350cb92e6e54284db17352df63688b7c8ccb067c7c144ad895a1992707c5fb0ad2159488f4de58b720a5471046ed8dda092a66ccde519b2383a73ec52b19be339411685650c952b7e56f8a1715ee0c9455e4e71803234d2733c5f92895397e31e92229c6b3b6487783b922013886716901b19ea43ba595cb2b165137de89d8df685a742a4823911505a6443a70dc4ed09d629ca277cb8d09de2a02707d023205137de88b8441223d2ad627584ed09aa2ad26f2d03f2ade40926efd13d2236111489b4dd79dfe3b8c2208ee89bab133c5cd4dcf87c60f948764db59c422c2a03aca4515de01d44f24a2d945a0d1c51d4d9ba49a2362090c8b70242366a6cec4df09da2a226cdc33b06721904a0f47978f2e3f1a6cac20b1aff17e4a8c4d71a2363e0c1f091309a9b231c5dc4cf18306130a675c4df09aa2eb266cc44b087e40ea65ccf0d07c23f0a64ac65f0dea164444547338e521cbc3998c3c823b0474170485d8bae0fe442e492b9cb60994794424984923984369812d0492091c6568e61002e00644954c9195960d145304b939de244ac88683b7223d132642b84c895b72b6c5c995071ed5148682b8ec501de3d1a147c521051e1ac2639c46d273d316e76980ef1ead1ac629086b083a71a5c2b081d2989b0ea41d5855119d530ee24a83aa98570f948e642c1a0b20ab679783e520c105ee0bd82ad058121fe241887e985303bc7724bd587f207f25e9d5b10a11176e2ed91be96f7124c5fb8b7a976f53240944b779e7a0ee472e409b813633c25a8d31913792ce62728ec882f743440bd8ec6964707cc70d47eb83ca1fac0e24a4f82520c3451a4a43827206bc026802294574fbc6ea92328ccf197c333855c8657293c195498f8c7a10ca147c28f0ab9259e1fc80ea92a704e43df490d801e0eba180c3011b3923ee27b9060919f39740cc8eb68f5f046417047098e12144a205c01508151dc672f8f5304ba3c6a25ec4bd03f91b26351855c8d634ccc2ae46a7805a00dc73c4659a3324552329c6590a7e194a33ac7710261199610594ee8af71e3c174430186120c04515446f8af611ba32ec11905c5193623285128c07143c66c84768bff2ddc1a38bb888e311c41d745e1a6ce2e3207bcb8516622e2407b8b7e8b73254c1a5834517a9156e455801e89532a4c01141ad95122eb40d68bb888f706940cf8fd088e347c42c843378dfa1bd452f42af83d612a2115c5d70969055604680ff02a9046608c85fe82d30bcc03441558b724e5c11586a7055e07c42e4953302d2055429886b3092a487415c8319989a23ec2278470855f) (ReplayFast.packedGroup 6 0x42c46b883b71d7d1e9e2ec82990eba51cc25084a30f4e0ba46b5900c85630cdc19782b1055215e45388539080604149f9806494e3079c3ae84a1090e2e92158c337111e0c5c197923d03ce03dc17f82990bb24f4c74e87d505ea07ec20180df08f21d748e98b3f1e121b041588a710996498c63e8c1302523f3c2d48b7894e338d426192b9138d0ac61df82b118fa385c6b881290b525302358c75d247a4fcc20486b101be474c1df488fa6c60c7238bd2e7050e1c5a19bc32f066e0a9c0f3831d062e0bd411a82d9144d0cde18e85e90be24d8c16c831706b21a3419b8821084a08f429b8e8a8a9f0cbc7d2829f12f24d8c7fb432f865e1af41978d391b560cbc2b6888f186a34e437d87031d2909c613888f6865f411c07b8a71208e0cbc447829d1fe6104c24a854e8a973bac77b83b31dc10cbe07b832f1d66411c5aa432f863a412420683fd0826411c2a592ab205a223c15193df27c20bcc17a85390a6e07f41749045065d412e0fe832f05d1412681685f30826411c9ef93e105ea14dc4555047a28a223a816c88f053a03dc17f85f10bd21c1c38586fb0e060d4c209840d126640b43c78eb301f20b6474a4c899a7217ca447c88f256609c4447c88f01ee322407c92271d65408e0d18e749913223c07b8a71111e3fcc6444ac99592072a644d0230826223c29c85310a6e322482282a50af24eec5aa8830a08b3a749ef93e126820ff4a5782f50db2332c0fe4c898826408c44785370a620bfc9f093410faa331c2488c88a04703dc44784130eaa408a816c4971913023c64450238bd217c43c78a7196aa3aca3c7d2ab27be1e3c52f488f977e03dc209888f14e24114816829f0b3a10348118bc0a08b0a1c5df502d877e006c811cee30fa929c61ad85f10bd21034308831d12b2090c189488f882640b4811835b0db21034499861101d20a7c14382350f4a16748f7888f062e1d64538502d81ee104c811902d0819410e14383bf20633a7400d502d92660a1c11a83bf00361f5424a8316a0470d6c2f885e90eaa103430880e904721e9439a89570e1a30f427b888e96f70efc7b988b716f54086aa49096a03f3f841f08f16a03b0f8c8894f419e820f8c8524e9594be0c5a521c1b51485268e4ed89e113463a544e7500d8942123c963842708b21b7c02787ad09513b5e0778ed69fe303ec95040f79fe24acc07b4ff184e203da7a6c6f50dfa1e22790c00f23c93ba60f683fe8ceb52ec96985cc810319d40404b71971a2e1c540960b16e13aa65308ad715ba582c5654b6396c62e1a742c2b50f7d2b6e56d8fa69c9b098c12b8e9a96c728bc094945316c52e268be82a8966314c418c49c5a442315a246c63d0919051624b91fa81ef03dc1538145138a25e4201834305fe2cc25a4c26304ae3a4a4e2c2ff138a451407b4adb9d0a03bc7894abdaa1603bc56d48b99b0a295445c482f8db22cfc2ec82a92abe125c41744e19dd243ca1b5cf311c9a419a07bc4e106d6051417f80f71d522e2415280c50a622af45a48d951e7d2e2610c810501b63d5a5bfc525052503de270836b028a09a475480f7018a3b7c17f840316632dfc5c48b31057e555207bc219055204142018e670bb2036417682932b6203da733c219025a399a754c4e105fe27164e28ea89d6f14c45ea4e67a47a3d325eac1c9241e3bba270c4e11cce47f2270c12d06d6051427085791e421d643558ba492f30864a9444e19cce0dac0a28bd51e421a443ac8497092a1f5418982ed0486090475b87d5025a0a7c1438289056a0acc2f08edb09de085c4c881cb12f227ac72f802520e641347f884e10dd13c8618e8e67828a08d418b869104d20dac5ea8497092a1f547338eb792663adc4c8840c9d6f3b7c2778eda9ccf051411a83170eb204b41b5826917aa1aac45584950faa125c348829f050e0ad42f08a0b1db613bc2ce86d90dbd13be2778b809b2b2e342788a8097ab14c40a24b47a0f241fc220907a86d705145a38bd506860a9c14e870b0e0e1bec1a9831d062631c424b836b169246ac5c0436b92660adc0e7836a97ab2d1c0a2831d0d6e1d542988b751d161b44189824317aa100c07b4bd596920bfc75449eb9d6e0b0c16289ea957b2d2450b8af71b2a2af25e0c9331ad643725a3c1450eaa17a42f88b47054e0a7438587070df60d3c1a98e6111162f546ce812d0a722f0424b831705ea297c30982d907dd2f060968e611cce0c447ac8bc1247a27148d54e679cc20c5c24f82f514be2ea416c94e910612f560968933046a0c5c4ac82b7039e10325a3c1450eaa17a42f88b470d6e1bd418b8e6114be199c9a08bd4968f05142988b470eaa3a2c11e8e90968f17c40a2823504721cd418b86b70a622dd2564c14302260722523c2a90eaa14c429c870d034e1b4c62b93ef01460ffc082840c87df0fdc418414587de051414e829f08263c846a18a4705fe2d240bc8ac9168e399c54f43ef828a0a7414f84131e42350c523827f05fe0a1c1f78ff785120a7c0f38de506393c860a2829f08263c84a5891d29e43403452382ff141a2d240bc8be31fee3c82806c145053e104c0f3827f05fe2644143828909460fbc6f2c5f10812184450586d10f1e388c86e4a47828a104c523900d1bca0a7414f8d43087a094414c82ff1dbe52b46bc4d43a47a350c9164de584fe0bfc4c8828707dd)) (q (ReplayFast.packedGroup 6 0x2ddea1887f88e671c843994b0f9c360a5255cc265212d2a1e623833e94eb0fdc43f448d9bae47ca22fc45f091929c61868a24948f08e47454a41870e0e0c28181ca8a0f15dc1c38506946705fc0564a15899e139c5434325975e2d9c5198325166927fe47990989187589c1aa48a5813e45dc4b980c88a9f03c42a785148fcb0c4415a94a48a9f15dc2a7838280c7455486e80628a2b145418e46319cea3ea41db8fa288ff19e40a6863108fd14560788577025a0c5c17a823d0fca17cc28a88aa8fcb0c5c17a82ed0fca03c42bb888d88aa191a417c7550e6a534a3f2d2d701e11ebe9a289ff16511e9e38b90968f1f37e40c18fd285b70b6c1aa4769846e3a12392c2370f7d1c5e75c8ff91a4a420a33dc7bf049d19468b780f08bf7069ca3e45ad944e4fca2d5c0131a32154c69a454f892e104a28ac5370eb910de01e84368a23113c7b544cda1ea44041d990ee897b004ca0b449d9c1e17ec8148561204d12262428483097910ce1ab8c471415109683e8cf51ff50b761ab82dc87530d541ab904a851f0a3c54543a597ca16ac5f3433ba7b60aa2197d3c1044d03c607882df84de0552167c5150385092e2b28d8e831f318444640f78dfa3252078d54101e20cbc07b8eb304961aec09682cf0432100c24a8c3b07521da400b801901b601349f988d70da2536c0c742cf81ee03c41258eb3059e0a7c7d282de859f03dc0788eb3059e0a747d2824b05bf3fcc91342d596ee3cca167c32f01e203dc6b782cf1d66102406f83f523a620c463e83be859f0cbc0f380f101ee092c3558eb308120fd41fd82de849703c407b8eb3065e092c2018e9c849703c407b8eb3065e1284244824b054e03146b78409074a1e8421283bf06ae19ea125c0f101ee3acc2508487065e092c1678eb305aa359406f83f523a631f41aa42cf81e203dc75984a1090e092c1978eb31ade128c6a182cf05ab10241fa8830859f12842408d650a1e0fd497d83be84970cbc0f380f101ee3acc2f4854f08124aac1fa82de81e3550407841ad8ada553a078c1ad065e03c415381e7247a0b3c16a821912f204149f980db1eb2092a16ac2cf01e206b419782d506760a741538fe50d150cee18882a7247a46ec0f3829d1fca4fcc36c8409049e037c00b80190e4a0b841aa834119a2574439588c285ab0a747d28ff30d150b3e19780f1054e079c14e82a3035a03dc37085f10bd21d4438386fb06a63f941678403092e12543b4808f19862e4c8a082d4859f10241678cc31726337c16ac68b1c1e1a4412882291cc21ee42ae886d0c561942167cff307f6075e52f831281e306b419780ed01ee03c4152829f018a030c08080fb059e4fcc36c82d5080636240eb84950752006c6618f3506761f9435b8531092e2c3c571837f09da3f646ef433b88060ea40b2875905564aec452872f0e56125c298849d086653445c98aa306321e9a0ebc7590db20c4474e812d0036075c3d78511077e0ce419d81850e5614c45bd42d581e20b3c36c832f053e06b407b840912661a2c204893301f6040406283111fe6006c09683bf0f5e45ec66a833b0e563fc2167c32f01e2031414f82a5035a03b407b82d5092e0b3c2668cc30b5a1f94587837f09da14c47fa45ada5761adc8ad44cd859e03c419bc29f12090b3e16a81ad0ea20b3c11c86b70a623a2a16ac0f1053e1024499868b059f1b84078832f018a0a940d6869101ee09447f98cc3025a1adc70781d71726089c55187b910da194c68382bf05a903c6078832f05323f94345826901e10a3e53a8a03064a29f2078c1ad065e03c419b82cf035a03c434580f105520cbc91e80f705fe264438b83bf00361adc9e987d5092611e4240808f274e130c6098e35063216b414742cf835a03c4154832f059e0cde4bc868a859f06b419781e70d160a246f240f1865e0c4416780f112f2399a078c2cf05520cbc07b80f11fe6006c7f98311247a079c9f986d908123d6412780df042a00641df82e1067a1cac55c40f186221764197923d03ce03dc4c890430e2e0ad41df85f3003628541fa87d503f647bc24980f0859f0c4415485d9065e079c34880f70dc217c43a8900b0f1e1adc5238cc31726102466f8ebb01be18ac2af9012851f13346da41ad863a03dc147829d105e0a8c153832f066e094418b9149046a0b6418b82e718b205940498cc319be48f40f3834301da0bfc2888b931c1e08a43d987bb0f721f043e8877f10da02e40c88355063e33441a082852bca0b3c3608545035a55342a590af076a42920d6c1911986383c5c98c59020a073c0ff821907fe143c7118011003a128c09e843d08ee2a8c20a81a10cae2cec0d649c79266073a417c28f053a3e9419782a703ce0d0c19b82ff22921ac474e82f50806037c3ae91d31e120d543608cd12632271a3d3c2eb149209542a5407d805601f2358cfa527bd0a3e18e832f051e03ec08080c3017a0cdc9f980c5111e03dc4be812d03d6016418b851104761e840c283bf00363a742018a4109450ac6887913107664482147c31d065e48f419b888f01ee0b64158801b0f4e0aa42bc86b10a6e14e429893f303920a3c1df46b1855215e435847a781ee316400d888f062e0b9c19791bb03ce0a642ec8cc304760bd417687a70a72100c417853122fa2e4c5ea8699077e1ecc18f87d1059e29c41f28f4094e3) (q (ReplayFast.packedGroup 6 0xe142a4890c82770d4c282813b02fa48ec2f7840c82fb072427f813b0a721d54282840106a6072cac281c703da07bc0be85f1018e1fa40bf85fb01ee197c3fe45fb91b21b1403583ff0e5e52aa0bfc5f10bf605fa1d3d0dd0c2225bc3ea41c9827614e428285d722a20d4c0e3413b8276175c8a885390a0a07246c486a0839304ec2eb91510a721d5428283a70aa60d4c0e48e8b2b664f6a1d3c13b07ee175c8a883a70a721d5428283530be207249ed8ddb0da2488c5a3c12d187907f679181fc8af72d1c77b8df6874f04ec22c8ddb27b60d4c29c85052b4207220bfce8b074e0ffa09dc5f10bd204ec77a87551cce103c0968019022e04442bd413b86a617c42f484ff0a0a14e40e4817d1b3607bc86d8ef50eaa05fc007813b0af7127c399848f2a6e15ea0bfd16f06a6141429c81c902fa07bc8a790db1dea3fec0a1846d192a172c366833502fd3bd67fa865b0eaa1bd477a4ff58a0a0d4c7fa8ffb0eaa1c343c186be9ff745bc66a4ff783ce0d8a0bfc17f0c8a29b49024ff58d4a172a6cdc7550a0a11642308d9a9fe309440aa8df29fdb15a49e082289ce304b41b147278e4e1cb43864d19a47a1f140aa42ef85de04723a9c54d0a9239c468c46c98ea615bc37a85e50c46255c364440b858e3f4a204c40b081132161058679061a321241dc83b26213f662fb9518895b0c342564fd3841201dc3a4830d2ab24d325f8d25917e13f3e9cb80f095f329fc57c4959825a25627d4d5ed28521c4a197c569065d3e8e2e6942929753cf67aa90d307c2437a688c9591a22007a78cc49b12831a0c4a04eff8bb20a7474585f29df700c4a7d80b89dd309cc0aa4ed5802a51ba4adc56d12b53a462c6950c9cd700c41144e038faa43726b2c5310816359266ac5ef01e12d1602d80ea95cb33547748338926324c45a2429795ca298c4d9829715f502060148080991f43741ff81ed03ca07cc7018c8e9b1b414c755825d1fd935c65e08d8d07b5327677d81991cd530de78c8e5d04ba3cf25c1c48d186e375a555ce6b1f060edc7b74a57945e2e1c5c694e127022e0a4e2c0151d21253639095f4917f005477f86518426082c51a436386c6005432842f585d20bd44a6488d8b52192a39fc73f2661184e26c8c1b155516b62bb80f086c70d8c6b8801501e216b43098317229208d49309395247a00444e246138aee465493f93951daa2dd40088239117d16b600a80f10aee4fcc36c8a5724fe0aa21b1c29d054e48f400a80f11fca16b411e857705da33e417a83631d9a4b5c10a888d06a916b600a80f10b5a003c9ca45ada94a093c2cb85ac86c735c41b18219002a03c4930939525ae54a415480110bb20a4ca9e86d319290d8e2018219002a0a9c078923d2a524b5c1b18497002a03c42bb829d062e452411e82f519f20d5438186fb0bd2184a46ac8d50922327251cc53714710b6e84083b721250a6e14d82da9f4338545da4f718a6254aa791c48515c535c606a8c21802a03c25bbcb771f412d065a08c1c97a71acc50e4b4d8b922d342b69503183e1f7c4104b49a4322f4a2c8c591075d2876aa2939e8e6f2d2479146c58d5e1a94455874b143a183437a81aa8c9735c439b864a897f0ffc05484bf0d892b863828ae0874b551c61083a49c7f38fc8cc4cef99de09f237fc6ff0dee1b12689cd1323193dae0358022897f12fc1ed4f478da2515276ac73516e93a16399848e9ceb1f545e04b779f520ee473a4a899d0a2a221eecb77112d047e08f83dc9d9b00547a343dd815212ec1ee4e4da1ca3b341db90d4977b393476a4b3d967a0afc5de4a89951e139c5dc4a15942a2a227a3d4b102092a2654484db17593d063d08104824707cc09188ba9c2f490c56b42bb9c2e0aea773c4fd03950f5e25d83d696932d247734f35a0fe33d47fe492f83fe071450642dd85ba24ba6e8c5091aa6353c2408dd09e033c0483d4f33aada175c9ee83d89e0333d47fc48eb91d6130a77bc44b087e4252775d25913b53b867c18e6b04ba3c9a6a6c8ab0c25231e4638d4c9807145c28d851d180526b62f789ac9dab3b5478049ad8e0e153a4d4c9a909ca26b2423c7bd108d3b5e02181429d9f39841274e83942a2a225d9ce6727ad231e46384cf176537c66f88e8314e52e268e08b889d7f16042da4c5b98b60f8476b4e8589ca13c45444e8389ce2c92733c139081d385e16195fc857726c415d89c29a2f143c68b8f7083530c640d44e0f857a2cf26fcc23d05f137de8488445213106a60d484df89be2e742758bb889bf137c2728ba28cfb2d945bc8b9d0cfa28c20d4c1a9173937963ef8aea9bbf0d5c45b833903da04226ebcdf71bbd25662f489589bab2b2c1a38adc9b6b1c143074d43981e49d469ac1411c4534969028644997332e47df4a1d943a4dc2675c65f0dea1bf477a4ae18bd21c0457041a9974606a45b9494b8bca252a02cc1ef00b1063e5e4818e98e71acc6394c958eaa534a62fc71f192919062ea86409327031462f48b3810a264a433c56110cd01660f08058814f029c4594c958e563a0a3c7c78f0a9a488a55ccab91d7131860f581f31d9d30a65d281a503463c2a609cc291ecd2d7e3f481c882ff3b640bf8b5e97cf04ec09c8022974b3ebc86181a11e8d2dee8a690d296472c8c17e43678eaa13dc1b34b7999d637545ce440f825a103a538ca710251) (ReplayFast.packedGroup 6 0x3f6ca9b83ca9deb1cd41e54b5b855e3e5c7d5825504ae2d6a6a4c3f523b90abe0e0827501e235247de4275855e09d42b887d3002249ec78b83831dd20704682858f0b86118c35c86a91fd2104c204923d0f3a360c77a479da37a21ca157c2750ae21f4c008927b1e2e0e0c0e08d05234a125c7f485c3291e162c9f98a2706ce388c77a427584ea4e5c74442759f5609d49308f1684eb15dc13a82af1fc109d67f580ef2a263f6c8d48f2083833eac0e0825104ea3a24131825f1fd6239c7de41c18c4e1e747cb827503823a223cec79d054a3c5a3cec79d04ea3a247d580ef002a26c23cec2751d12189c3ce81c11f2d1e767d582a304d23f2c1ae8fbc84eb4e5c7ea801506fa09d47ed80612a021e747bc8f168f3b18a43ce427584ea3e5c7ea8ee91fd618547d58f4d8072159412b8875266a283a7a2c56304c60e748b98a0e8f3b34141f283e11fd23f8467f85d707ea54fc45f41c19fd618541728e271fb61eec3ff81c10aee544c9308fe11e2e0abe1f191951fd107062cc86251fd634147ea8897087a573474e87d51fc20ff4200879d07c20f7c78b8fe90a26070415781b296b73a247748fea84eb3eac0aa82751f7a0a8c5ad4f2384a20552790c0d51f2d3bd61f18fe09de30d9c2094ed387ea36226a4c2a31f562d6e1ae8fca90d3175c2578dbb29d2007421c88690a9a1c0431493ba954b2d6c6a483ff0e5256a2199cc9d226e0edc8924123824613c42728a9e82472a945f940a38e560aa4091828d014626fc36f412385521cacae78c5707fe0ccc0914ec38bde4b3a707c56d186a170c76993f2939f2cbc1a389ce965f383c4f049cf965e0af44e7405d9ef2319c02d805d03653a863ef84a09753426c8438ffd05ca3af2343c68717513a460f681e50389379e5f384a2867735ac19d48f185f24662357c57500d616641d78487075a4f8435788ab0aba18dc31d91c50c2223c26edc46d25de023c09d8c8a9b530efc1438b549b371bcc7424b7b9b362dec8734d9b9b36438422290ce9b37453422090cc9a6b49fc759466d8d6619b2569d3f5052507660968ea082d70c440b5813b15ae076417f817883b317bc4ee416b862226c450981d915a605aa0ecc31115ba0bfc56b84e50bc6385415d89dd0686375430382ed03b12b4e03b8acc8bc7496456b448d85760054aff416b86222b743a18a1302aa0bfc35b8497092a2b44569816b029a29849568217068637549078181031a178c98781c70f1e12325dacbb5002a276a364c5750d923d32267c4cf09b22c9264acfb724bd310e22c88851a6919761b1827c85df161417744a9823224fc254865c927f046417b893f0045249e4939210883f107c2f9433185760cc2178c72105e20b72165c62d05951f1e16380cf0f8d26068ca80f092df100c251439f868e0e7a4a6c58f1fe1248e13688f68d070564358465981da1e8402894b88c8f15a40158259045101f682a807d058e191a03ec07d21763254802856520aa095c34190ad189e1ed43b18a0f2166196416f87d523325734358829f1de1196603e90bb192a40142b2905504ae1a0c8568c4f0f6a1d8c50790b300d616643dd87ff0c8e36a476180ef112e3d1421e8e9d075e57341fe90b707be42e432c80f119aa100428980c7017e260232cc27d0cb11a0e3239055272e3b0c077896e8c8f191c761805f272e42b434190b907ca248a341c6471d86017c341892398863d12341cc95200a415403e90bb04ae191c7619397215a313c3da87630f661d840578ef12b9a359429890b307da161c9c683b31bce0e62323c07d2176191c1dc8ef5215a42dc93085771e8a46541f190b88c8f36a4036864700fa325413e836313a1191e64a900500fa42ec82a91a9216601ac2cc83af1c4e1edc3e7806d04ae489c8aa940705563e9434782c90c2a176432386831365191e2cc807d21760ee485685772a7a07ec3234683992a401482a807d2176095c4c892e7053a41d4851407d9dd23b0c6cd8f4520aa3254802803104aa01f43dd822480fb3a44856857120aa366c7a28ee91d8603bc64a900504aa1ddc34190b300aa01f48b28fad02c6376a341c06b0b1e3a4485683af1d3a366c7a28da92a264d041fe90b707c6189c628840521721a0c478956905d225344914e91a0aa366c7a28ee91d8603bc64a900504aa313c3dd87771de23bdc859806b1d213bde02a83b52afd366e15386270ada428c82a82711b353bd61dc83b7215a544c85942e58aca097471383b705c93a962b282e51c8937de34288da9bb7246c8504c95854632526cdc35d214132568518c9521420d7482a4cad84da3c8496c4c9581aa415416f8ec3192a42ec13182a51e8a03bc85683b904d203c400a89b2992b09dc8ff8c3d8c4e03c24b7d2611e890166483805b001e01640da851e921b0fb420648d98696298245fcc3d0b211ff66c1801d10d10f7684b8eb907ba420a1b0c2e903560d840e645a188da36da079c2c701e61682362d22727651a867528a30855f210c1574353a8f243320e4c1c90a0a0d4c09d85ef01e21a843628413018a1f14ade922d15c25392362c1550d4317bc09d86a10825107e3a8841f17c11a8609d8215018a3b3232fcc33117d17ee77494da8a0f196c44e45058276141410a80c51dd23b320e4c1c925ad14162f7813b08250726930850682ff05d4656417d8706)))) (q (q (ReplayFast.packedGroup 6 0x190c19a42898aa61a1a141c2a525aa09f2133c2310be5081e3e2923c828f005405182a8825f005407885ad0d6e39c424b83888237046c00a9386823753b44e840d986c60c4a051c0a301ba0d6c06c812f0bb2051c10c8207053a0a7c14382892a523f3c20183d9003e54f42988155010a020c11a8e9d0ce624041df811b0c8a2cc423b8e3126fe2e6c2664207828e1d5410c80a3025e0a7414f95290a62291c0aa414781460ad4146829f247a0a3c14c8267050e0a742f880dd06b6036409785d9039e199c4af882105c22f847f884a3094211e41038147188630cc322414788ee0a0c0a34207887a11540a08acb15ae284c648812915aa081c53042e18be203c41c1831d08aa124c0a08e74851f1764a9e80f101460a1c14c80d905c2090c11a9085051d0b8614680a3050e0a742ec829901b20b841df8ea906022342146c0a301ba0d6c06c812f0bb209fc7748155010a020c146953d020603c411a82b504720a7414387bf12020efc5b88a0d02362a240d4850f0a864dd445887132bda1d3c94287e710a221f41818b61230e2dba0d4c47703510a3605182b50bb20a342f88666851b055405182df046a3ba41ad812f1042236c513810301fe028c06e835b01b224040a3426781460d6c09785d906c609f42b6895e827f490c5c340a3827e176400f82670a62036413392630bb2036414f813f05320a74133953d01e20a3413e8085172a4e9c07e810303b24fcc36c8d6508a64dd44be80a301563b72146c4cb0a62007c7f882d70d16385a133c13f0bb2007c09f85d9051a54f40aa829d04ce0a6406c8ff105ae489c1abc01b15990b5e46c8adc851f3fc448f428d84ce0a7409f8299053e036409785d92a7a0a349f782931dde005c1708ee903b20b5c1df896d115a33742638759141a2dc414793752c5a13342688ab711ca2cf48d78b98851f166411e84cd064a0a3c2698e7e851b099c14e829f01b204bc2ec8357051a17747748b95010a03f408181d90ce625f448081190e36165c19e896b028d177609f842d85321764170c01f04f9051e094920503de280c53e8a8b028e2a02133c13f0bb2079e2d685f2827f0a7c09785d903ce17c414e8267027e3fdc07887d300220a4c3698b75063904fe14f82672376079c097829d0e4e069c14c85f101b21764170871f0da61cd4149801d110a1e7c699828f027e07bc34592050b7a09f2170c70d16ea1d54170954f04f90b86345865e84cf0a740f3829f025e17647748155272e2e54042808301e2172c46d826727de0b5e0948645176e223494542678b961b4c146833d227e1c3401182670eaa4f7c4c641f5923a157411e82e083df30a45d28f51033e3ee20f3c1e706b21c0437c870b053e036409785d90be20a643468a5f24c617d40f791bb228214c48ca8f0908124bd4506873301e2157c348892318ee18ac2cd82d727663e8c24d84e1202e10f49be41ef83ce17642f887010df2297c77493c301e22b842ee840307f600820f3c29f085a07bc0fa81d903cd10b62f887010df2132c14f80d90bb210b42808463141a03c433388210bea209c2498ae10b363ba43ea89c51cfe0a3ca1495ed146e2dac7d09521135d209e2ec8667053e1ccc5e581548e6746ec78494028ccf1ccc750442d8be2176421687330fbe127a216c53125ae03c441080d90bb2142c24d84a315c22d3444e842d25ea4bec71440d983920a7406c80dd06b6085414f94db0512055433983c125b5036614c82150bb22b1c33380d90be64fcc00f85ad29b609f44bb83570181199e2ec8ac7053e0a740ca40d9853e08542ec80d9053a3ada06cc97b070a3ba414f8215025e1764251849b12de199c413801d01b202ac14e80f117aa25b445686d9081237441ff482792f61fa40aa829f042a176414e86730526209c08a95ae92f71764008803d13260a4a4b7c215002e036c0ab8b7e8ccf0a7414f82150bb214245ea412f8bb215d42f9897b1dd215d42ec86fd1302157433388a3025e25bc2ee49818dfa1bd4730497b930217644bd86f50dfa0a7c0f386a311461b224bdc97b130315d42ec8299053e079c4c0827d1fe2340c4e687050dea1bf40e48383039a023c17492f51a0a343c55194a11425343e1fd8fdf255534164b486449a0715d45adc5d919d617ca4c0c5750bb203c459f8ceb0705248e2f8898115c11ffe2d180f08ae703743d244afa4c203c221cc2ff02f2276a19bc2ff06290abe9e784af0aae553421c8d03023509d61fa8d64838315cc491407f84ea3f5403f8feb055e0ecc7ed81c107723a24ae68fe107c20f7c78b93fb1fd10abe03f8feb038209d47ea82af1f2e00e42b58b5b04521ed43b187bb0ffe1ecc3b083b1066e3f6c2c38d051a1e11e41cc83ed081a359407f8fe907ca3c5a687cd0f271934165ad82751faa0abc7cb80390ad608a43da876300fe3fac19b8fdb271a1a443dd87ff076210f43d987611d12367c9c9433784ea3f54157807f038203c4682827d066e573480f4d0584ea3f541578f97007215ac5ad82290f761ffc1d881c12b9a07ec7f0831907c24fec78b407f9dd23a242b681c104ea3f54682807f076a3f6c4fcc58d0b864d04688407f9dd23a240e08fab00fe03b4077840d1e2e0a7c49989f880ff09d47ea8b5b055e3e5c7748e890ada00e42b582290f761ddc0e08d0500fe014402a858f080a) (q (ReplayFast.packedGroup 6 0x25be0968bf692af04b4663494b825a2b12480c12d12ad2386096894a80cf04b40334069825a01a2455c12d12010136096804c82ef04b40bb41ab825a06aa437c12d11c10276096809c90b304b44554821825a20823cfc12d0f3d1e2609687888c7b04b431e4775825a1dd239cc12d0e71208e09688588d4704b435145b1825a16c22c2c12d0b09147e096851e87e304b41f84747825a1d1a1eac12d07a90f1e09683c6878304b41e042e9825a0ba2400c12d1695170e2b6858d0b8507f609681fc8b8704b42e18857100109e622682788c3b07cc97f43218bee4abc190882310de20e4a31861c92d7082498b45a78416169a3d1c7a32575249e1628a78902304b49ff80eb1021248ea638bb4923f18b43178f43216a0f84853491d8a8a31e248dd52315f6139457a490d825a20021e6c7290799197e096865e8bf703742fd47258022007439248fb861a28a2133c267055118fe2f385ed0c0e0a1c97281ed04721574620863f19f1170609688df0b821d5c30386bf0eea08e43e648e5862e19860968a0a8ae7198432d857281c3037407048a389fa126a43ec29912651fde49984088c17182c45182a7034d1bae94486ea87930f244728be925ae3ac43fb8eb907ca0f7c72e8eb5014258446c483f908023b2475e82a70dce3aba3fbc531079323945f4840917c6139475c85130a120f2406f94da87932f8c3a084e513ca0844942885110aa21f43c283c90fee2f3468e8b4291cb239409d8b6d153223ec72e80b707c627941388eb491f74c3c75883df1d6a028413882a725e2408c75748e591ca17bc20948e588122f8c522820d002a2f94051893323d62d0a3bbc3f518991d4e1348753046510c6486839c84f3112c03f4277876a533a138c5d70806578c6c481ce831f09c473d93971f7e10c413b8fc707ca0f7c7868fc301fe4f6c0c795c5082509de096843104ee1b841388e7b272e3efc38286f90e0201fc2f8877704f21a8c3c48b4d1f16222c3488251007218ac7f6477784e239ec9cb827719aa2b843828faf00fe47dc7e444f7a9d20fdc27b8408886317bc13bc2711cf64e5c7df8f9f04ee3f1c1f283df1e1a3f0c01d829f0bae3b4c21880ff114a36ac7e08fc90766046a13bc2771f160a9413b8f8b0af209c473d939719724eec00a808684f304b41388e7b04f2189c5a642778eee09da46cc5d71b551dde1388ee91cf509de1388e7b1f9209dc30a93f30db24fec7cf825704e239ec9cb8fbf19723524acc8fc100fe0ecc46c42779f9209c473d93971f7e3e7c7a68fc104ee09d465c427784e239ec02ec12d00b909c61388577070609dc138926101aa0aa42bb877726b218542ec8f8b1e1a0f8c7e18dab2a263f241728fc08eef09c42bb838311ca3f1c675877691cb17bc138926101aa051c2bb92cf07051dde2f7827101aa49840a38f0d07c63f0c2098367067509c67cf827104be098c7d78fc9098e246a138c12d1f7e3e7c47d8f8b189e1ecc3e08777053e3e64138801511ca3f0c44882ab02360ee41da8fc91f8215b44fc48e59f3e362476988e4879724cc08d4271825a0a7c7cc8f9f1f16313c3d9876104e23f041da8055123a3f0c6c493fd08620fb41ce8fc90ada189c20283ca923b1f0444882ab023509c614f8f9f1f4a3b4c7e183df1f8e4fe431385ed1f9209c408d47779f3e3efc7c58c4f0f761ddc78682a9197203bc77b917d07ea3f0247dcfbf1f3e0a641528f0d19720f947e382751aca23967e08933076a046a46cc12d1f7e33d465c843d088a21a47e240e1850e45dc11b872b01c22aa419f41858f8622b2070c28701c20cfc1548185045e234611b802291633b5420946c78d8e202a3c8c0770f211cb624983168dff14c40af410983da060c08446f78a62119424d8d6507f609d429884650902121c1d186ff25e61cb40d586f70a1215d4264472d88ca1cb43828d4e8dff1bfc6a9488d8aea18040d543698e9a0da243fc0ef1e0920ee07794e6904f1b9c54747e799a63bda21ac48108691f9607780b88f7f378c13a8ddc886b114c21a801d2b3d141e22885068e972cac57d46658cca068c0d08f5e8ccb19948804735821a344a399c62f23c11c9e57782c313c91ad60d1819f1f09141e2b3810b0c5e333213bc4631f8d09c61dc927f1f7d06ee41d945082cf059c0e082710a9e03c435a926122d21b2400881ba84e3059c282856d04e249841c392d715023b0c0f7427182ce17a42b68271053e257c08d905909c63cbc2098d6b07ca23ea138c1c102ce09c45df811a84e317a4370856d20b23fbc01c858f0b861574348874b0c563aec83241678382141405182a924c203c406185e9048e163c2b685c30e961d44745926304e2059c08d8237124d09c61a280a31dd217a4370856d04ee046c95d81c104e223dc61a87c31d8a401c28386910c5600ac75d90c684ef415c07892b324c209dc0a346878d22194a02ec0ff00b9197e5ae91428bbb03fc02c4009a71e00246d84059976204b402c45ad8ac6283a15ac55305690a36396828c85e31cbc178454386fa2be2269c0e3137d0f5e05483d689a31cb462f44c78bda16b2051c015014510a67ac827c86b30d0c7b9416986b205a21c4c7e504f905d61ac817486c7010c521435b86b6402a0c9c4cb032507e643f81f8866b3fcc13e42e1a4fe290215ac54d08510a3e9ef8ef8851b) (ReplayFast.packedGroup 6 0xa9c152840906ce0a5460f4533854a24cc201829516b10dbe225845119f500fe14f800d0c4e00fc6a28d8706db0a949308d0d1ada00e444187b30ec2200caca8d771da635cc10fc3b327a100fe14f803f081224cc93086290c4e189400a851b0a2e0a9c2f685e7043e22dc18489f7057a2d4a184c015168e215c2cc809b02360c240638d9b085e12e478743098b9a530c00d421f802a146428b89fb057a2d5a01fc00d0a3a146428d84010bde00fc6008495131100fe2f785e70bda0a9c1528401053e02bc28e81d50e2a146c45b803f043e2a9c5e89327180d087e00a84010c52189c3128495168e215c633821f04fa09e611e8316843f0c746e38ace807f02fc27c81832b8a23ac08b840e801b0034664829f1abe56240068cc91b164984706803f190215ac12a819d189e38ac3d98ed31006565471d400d84f238ec1848d4101aa38341f28e4f001a09d4715407d881254fc299894a801b0c246a080d51c1a0f94727836d04f238ec01f8c81004e0154190880d0f020a646af821f012600341978d8b1c8e03bc086810f017201fc03e81911c390c2613c8e3b0bae00fc640821d06de357c05193d31ad638ac2aa8e0d061202c48d48e550c4e36ac209829d06cd155613c8e3b06de357c9e98e2b007e32042b5855486df024c10e82791c7600fc64083091c1a15acae68572865f114c434430984f238ec01f8c81004e45bc96b951300fe10f4715836f00aa0c24ac1810d0ec909e628c83e11c1a45bc96b80d500fe10f46a083e31c9e55a47239583011220b46f58817053a0cba01fc5b91dd2395413c8e3b272e383401f8d4100720a7c6af95951b16211c40c45b9999209e471d939707c238321d8c4952ab909e6ae68278807f09e4030803f076238ec2eb961107ea38240528955081109e613c8e0b1a810ec69cb8e0d07c20a94664427984f23ba472a42799c564e5c70683b327a2201c3b088170ff20ec413c8e3b07c25654664829f1abd09e69cb8e0d0b72393c1f282790bba33222dcd3971c1a10f428c851b0a2e3594298886907ee2fb45f78e4709a6111c251807f007a25022b9ce2b0aab06746c5432fab2a357a190c51d0a3601541da839a86131154723419d8072147428d825500aa0ed4114819d07350a36394828d05f90b3e6858a0e8543072c86d92311d090a6e3a889330516257c4b2429584a2028c77480150ada498415380bd018603c42c784052aba1a4414d86b1052a1acc486818528fa18ac37081671d1e0cbc5e3429b802a163caae80f10b061f0c4864295802a163caae8405054e189c2b6859b0d66243435c85f528fa3a2caf684cb0a6219449698712846f130c1fc88ea8463083caa8416d829a0c8206ec0770412214c42a87990f0a05b40ee896a81172ccc52380e10116055411880dd039e08dc14a8a30846f4c3c06e94db011e00545268be528d20c2403d8cd51cf1038606e808b02aa536c1188015046e100c5cf80cb058a038414ac2c50612082c7ec8b8e846f0374045815529b608c414a823717390a5600a8a4d155e308c60e830928b908de14a8231058a08dc5288911141108de1188309054108c60458ad081c328249718a4a81b3085414d408b9666022c11a80e105be0c5c35b80d881c30d0c07082cf0b7215541188979028e09b4251849b0ae62e82118c555046e08e41a180e1059e16e400a930f068a08c43aa85311a3e3a2c2b98a1d0d4205ea118c4a31a8e15cc11888da8aab0d0c13580ff028d0b3e06e821513220a6e0628207059d022e59980dd0aaa08dc0458215132217ec0628207020a021416f8ca703920a6c45693c70e4a1d1a14dc0150c1d099e1818b6481172ccc11c855501ba00540458ee905be099c05191770c1e22b2133cee90ae6236c33f888a81172ccc11b82350472155406e808b11f216fc3d28557046225e48dd923d028e099c1aa92e5050e33e43088c6d23623a1424d426781ba00544af89c6846303742df87a50cfe155c11b8239002a1e84118895f07e2182c4998d64846302bc00a829b01c22e7c39f8a3081171554599808b0cba15cc645827c8117023c599855504d208c42b982a5011508c6456818981464aea045c0dd04621e9431d86370aae08bc00a91bb247a022c0c4876904cd15565998235146204a42aa8b648e7f2a145d1873f16e504167bd803d00860412523c0a3126529161ce805528cd255629c8954921f1a5c7f646578cae15842b4903d1e523e54487903886f340dc0d08f90825b27545cf8a3106f22d92084c12d02110abe09682ae81b304b406c488d825a2232434c12d10d1290e096945e927f04b449f465d825a1972254c12d095129060968ef48d9304b43644a39825a383a1b0c12d06c122fe09688be82ff04b40bf47fd825a1ff21d3c12d074d28a60968a3892b704b44ad4591825a1642177c12d05dd289e0968d4c941f04b464742f5825a0bd2505c12d169927e60968cee818304b40604489825a12224f2c12d14e90b3e09682ce86c704b41b140f7825a03da4e6c12d1cbd117e096845e90bb04b442e41f9825a07e24e2c12d1e1112d609684b4885304b4214498f825a263a2edc12d0bb506ce09681b288e304b4238455b825a156a301c12d0c0526fe0968d82823304b408c4981825a2b8a2efc12d0bbd25ee0968c2e92ef04b45134671825a19c24aac12d12a9))) (q (ReplayFast.packedGroup 6 0x170a101c03f003e04840b786271956080c0d6836d8a3a146c24b8495182e2fe4163840313e5080e658851b0a2e0db4225820317d9112e313856d0926553a1b6c51717c6080e1da836c82df00fc05a8ca11956048400f800d198a098434b82531962080c2eb85d9196e324caca881910061ef43fc8c4f112e323461c826b02dd080e006803f024232ac05a8ca1198a007c130844b040613cc64682a306ba3292279c6971b321ee443685f30dc2194a225c69704a632c42a48579191a33d445a83b90c5a30e49e68cba840700fc6558cc5016a328400f8261001a1a5c1298cb1024217b42f386250c5225942258cbf07be080c65b444b8a32146c28b85311aca30b42118c2684a70ecc47493d0840714741fa8777081212445ff40b58242007c01f800d098e03c430a80150bce094c31286270c5202d46558cbf198a0f7c65b82031872369c6468f4d0fc632c2101c51d1e8a573465840b5802a185428e85170406381c700856107c637d405a82df18ba03bc1db8def07ea1ddc4f8849113d902d67038615089603bc05a8c5d1b4e348412b88750f661ed43b0876327a216d46f785811a91112e00a851d0a2e27a420089e28407159c1f283e10066392c71983b10b8a4a3c1018d371c7a1fec6d3863d0ec631d42ae82631d7d0ec61d983b91c3e1f8c63a425381e200fc1298cab0c4e14c401f83b088472d1c1f3c4b310ae12c427943b1998a145c5c383b905be30e2129c01f0242131c07885e70c4a18a41f3803f001a094c1f080ef07620b7c63443e7802a147428d851707ce112c4fa89f713e2108c5a384b310ae13ce2cc82ce8897005420084f513d90f9e00a851d0a32145c4fd840113dd094e07884c704a634846d38c5d01de005430a85190a2e27545da84f513b1094e28b84f30f6620a4ac78dfb0a62114c5ce4121801a00fc00f812104a603c400a84c7089632ac28b83e71a42369c62e80ef0a62276a1f3c12101e2189c70385610c2a3354655851d0a32145c27982570f661ed41d888030ec637d404a83cf0a8216cc32785311771094e00f800d007e04842258cab087a36b422284cb0e321c541a182a3053a1c2c6908d4b0062094c1b787b3100656546fa83e70bae21a440e8dab1bf6226c703862d0dde243a225c03f001a007c0908cab087a3804227844119ce37ec08b84ed07c637d40fc80f11b5a112c690825306ba374c14e8d4b01263bec07680ef059a3172225c00d007e007c090843d1c0211046fd844f19ce045c65583e31bea07e40788dad054611161ae8dd286df15a41298e6a8243112c0908cbf0896111471e836f022e10f41f08e330ae607e6312862903f115ce1f08e3303aa387c08b80f11b8a117c6db8c7488bf097c07787e70641075624087768243111421e8121197614c44348cb706fe07546499595102a20140fd8cb127a20c84662836d9dd230e20eac5190a36145c05185d903a904862228451087a04841b6837f07c2117c6ab88691aa9117e051829908be38bc19d92f50a6212cc2d8841288bf028c2ec85190a36145c29881d5882622c45f78bed0bda18a42588b4682431114228843d024207541b6c70b07c2117c434836d19ed117e3858cf306db06fc9d341d59bc221a41f08ddc824309fc2228451087a0d0c15485790242005407883e106da38bc6df81d527750db6434835d1b7104861a1827f0af210f428c851b0a2e0dfc1f081210bae21a467b80490a62359413a8bef17da0f4c6cd41218a36145c71785310242104c4588bed0c82179c3148b46803f00fc006801f06da325c06a8d6d0ae610f42258451088a360466b8d7b0a623594024811710d2104c45888bb0c52117c1ff457380660f846bb83e51b0214c413a84131ae6189c6c385558766080c299d19f27a10db600f803f06da0032279c69919ca32aa1b6c51d0a32145c64b8d0d06da36041f183e51aee35b42eb93972a2615dc96b8387189635cc21e8cd7111206843d987bb0ec2212c1ce84f31b0e1b846d5436da34a35b464b83e11aee0db49fc86271b0e18543da87630ad20ec46b3869704b614ec2d9837f0b3d0ec62eb851d0a36145c26380f10c4a18a41d88b47174e10045c843b18a32145ca9f84b308022eb21b6d1a519ca35b200fc03f003e0032162c2c5188a099469e42c584b6096463d401f802a325c16282a31a1a0db46bb85d7076203c46b68d6707ca360438593bb003e3fc46c3869722b233fc6b943b18bae578c00a80ed272e15dca8995c9189648f46b987030e161bec8d48d8722d21a8c9488011039e1e74711436d87c20f8c6b691a51b010b1664b80a305520b146bb80d507c235b2162c579002a4eec06a80f11ada359c0ea83e51b0107562eb85790e0213dc37c882114be277a01fc00d053e0a940ea8d451a1a00fc07f8c4b0056220c3d98761100656546bb8ed31ae649841908d6c807f0a940ea8d0d001a0a9c14f8d45007e49841b684131ada361c672856d0f66200caca8d7727b60d9c9dd41d5807e0a7c28d81d524c203c4209840d126603e44e482830b1e0ec20eac2a5007e0a7c28b80ff058a19740ea840912662d620eac2a501fe0b1432e80c5054e00fc14f80af0a3a14640ea8715080649840788dc71602299445b836715ce4c9c58242c5854a00fc14f851d0a32145c299855518160b1414a8b008aab145c14f803f0a66) (q (ReplayFast.packedGroup 6 0x3b2207bc0511946003428e85190a2e2fbc5ee95b3030607140f2857510e6157c2a883ff1d0a115c25184b90355014601b80f70242014207bc037001a014423a80f71a420a6413040f7801a15d423a80f70c2a189c0bb85e71c0e15746b685650b020e4c90140f7801a15d402884751c02147428b83e31bea0fd4b0893bb130a2f7400880f70276350a130cfa5023635b2028c00d00a211d46f74051801a0984197856f00a20d3c3138df504e7175c9dd95d90dea1bf435195e12b3238141fb890080a3147428d80b507363174028827324290cbe1308e0727a220343de8779065e317402a800d1c4e348493e82511aba35b21a7c807102e20343de851d0a320254aca83cf1a9614f414c8e391a410cbe0068e071ada480c2bf8d208647104c206813b07ee2d1c54d426188ea0032054d3d1016a31ea01bc00d006e321c05484751955094e319810f0841076e00685190a2e2fbca7284b3035502a60068037190e11b405486710c1d02a6054800d0aea00dc643846d0e0a1bd437e8cbf07be10fc65b8cbb0bae5784a078b470c1a0f640e48c0e815300342ba8037190e11b428e85170152503c31c848303b61c1437a86fd197e0ba41ef855f196e3ce45fe83d70a7207f20edc037190e0034a078481196211b428b866d277e331424a83b317c502a60068575006e321c23680a9196e175c08f81db0dea1bf470283f706c1076e0068575006e321c23686712775047e00685750a3a146c28b8db50a621c1431286290a122ff42118c14815300342ba8037190e11b428e851b0a2e0f0c1ef8cbf1b6a14c43828d4f0c4a18a42848bfd07ce305201bc0a9087a003401b80052b06115c65d40378f7200dc64b811f195615ac0ed8cb70bae00340548e4504ae33ac6d58cc4806f02a421e800d08ae32ecac188330f2604341298cbf023e32ac01b8c8d054639cc65242538152119400641db815200340ed8465197d076e08f83df1955047e0548469001902a600680a9198a19b435986c88153047c65f80a91962069c655844d032d069e2d1800c8153047c65f800d0152110c2268cbb195618e4240926f1b5d02a60548c39023e32fc00681a70b4632aa0d3c3b9034d02a608f8cbf001a4e44655844d001a4e44655851d0a2e0f7c65b8bcf07ea0294054895517f9069e28e8bd707be0fd465b411f801a047c2378caa823f047c2238cbb1936003208fc00d023e32ac0908cb10e0a19b46628197876605be2998196828317541ea41218dee003208fc46f001902d628e851b2b01013624083f50756300c08f8539009900fe70383b718b9007e1f28e32801b00fc05a857726ee04849ca92d70022388c2318455001a005491e814127750036006803f003e02d4090816f0aee4ddc9ca92d708aa076c07780111c46361428d8517034e276a0edc19918dd069e200849127760d9c14e8933139105be2bb93771872544c65880550bae147428d939522de03540088c87191a361444483f70f661d849c983a1198a1604313895b1b55048605a800d007e45bc06a92d7087a04846438c8d11121ecc414958f08aa32ea090c0b5001a4b5c21e80d522de04846798d2d11121ecc414958f08aa38ba090c0b5001a007c96b93950aee4ddc1f18121033231bc22d8c7482430f8c2bb916f01aa4b5c21e812108aa465471e4121812a147428c958f106620b43c987bd102e56541e7853d0242333c12a8e6a8243365c4448d1b053a342205ac0b5003e05bc1a781db07c204846dc835d1bb904861b7834f02de003409081db07c20f9401981a7016a09841298de90aaa1efc6ec42619b961554191425386de0034090816f069e159c0d38253065e3904ac7862d106620a43c9887b1b2e195468086912771094e1b7800d02420d3c00f82610d2e094c13a8435065e386221ad58f0c5a20a443d8c4886df0d3c0b7801f001a04840ed83e107ca069c05a803f1c96371471982610d2e175c1298e1f27a60fd4154857906de2f846f285f286df147428d8517180a2ffc2488c1083b70a8c1a781a702de02d4090801f07ca0f840ed8dc51a2a36e46e585c507660c8e13a8db283b70d3c0b7801f07c20f9415181a7024200340ed8e4b1c6e34f41b787b31052563c1978e4083b70d3c0b7801f07c20f9414e82a30686048400682610d2e094c0ed8d2d1a6e09d469341db84c21a5c12983e107ca00cc38c81db0e2a0dbc45a86e90f661ee42a2862d0f8221b432986ef11261f8419192091ab2355c6aa84351aa10d3e0d3816f016a048400f800d1c0e36b434b834f05460a746908d4b00620dbc45a86e90f6615143168d930f8248246fd831f22ad0d3e00f80b5088a36b20d3c16f016a048400f800d0c4e069c6d684450ada0a8c2258d211c020dbc1f187b30f7237d4414886d2776563c370834f1bf623bc8ab8d92834f007c09086270ada05bc05a800d07ca0f840d382a3089637147198d3727760dbc37086fb0e061ee43c4886d0d0d112e2b6870b147217cc1b6c6a90d7221620d3c6270a32146c28b81a71472359429884130d521ae405189330ab62d0424984fb1849069e1f083e50c4e15b46e28e3327763ba40d38a4118ea163422f8e1e840717544868d3882df007c090816f0c4e080c2c6955d06da189c2c6955d0a32146c28b84f3092630942258c0289e7189c28e85190a2e30645fe844b87f6) (ReplayFast.packedGroup 6 0x31ec40687790136034c68080432709026e00f82a505890176002800d08ae18e42cd85630b0e087c3b0886300ba19bc02886910d6e16dc1628d152842314a02ec21f0ec2218c2c38005001a115c31c838d003e00ec07f8f230b5a483430a8691082610349df813b0abe026c0644051854a007a026c01f1c6e0abc72540058aea0032001c01f0006011c6d7800c8007000c006800519ce11b40284005800a000c00f851d2b0620ac4028037009a381c07f839d18b9013601b801f0a3a381c1ce92d518b90016001801f001a145c21e8051009a04342218e010a62047c6c9863b00ba045462e880d101200a43de8005084214fc1168d2103ee36b40b18a34823f000c21e8051009a110c70082531056201408ac531003e003428d805d18ba4e4c70386b325e50146001801f00a2094c4158805022a177462e4115801a147428d805527260e8470385810ef501460928d93022a007c76b804d803e00341c58ce68007000c21f8447087a1054026825310562014028404d803e0134190880d0f7a047c0b78cfb032e01147138cce832f14c41da838d003e065c0ea81db037235920edc5190a2e2fba0eac53106c106e614881b9154a12d405086f2832f14c41a7416f803e010cac6852d1b41047e00f811f2b1a00347258da10ade240a08fc00d1a021dbc67d404d82de007c026801f01fe12f408f416f803e30fcac68c74809b017467d400380061fe43b088292b060142001c00d0a32146c02695830836106400181070a7e18ac1c083b3076a05bc61f8c7318f505be08f80371a01047e2d0800c809b20ac402804d00a3087c00680511aea03de00f85dd1a010146190803718f60ecc054404d905620141908197009a00dc63d404d832e20cc3de801f01fe00dc0438d3d02aa15ac1288e44806f2694006401f81ee14c401b805107ca013408f805119f605bc00f8e1f032e3ba4725401f81ee14dc00f800d07ea0184a9b8dc3250230ec4a5877509222fec368866882df31d408f8cfb009a007c02881d51c960ee40b795cd1c3d07560068c7503aa34dc2be86b304da171a0eac11f19f601442b581d503b6371412c8e4483ab047c67d804d003e01443d9876110520c84ac18e1f03aa38f20edc00d0d6e389c725856f2ac101360288273089a111c71e804d1c3e076c72583b327a220343de8037060e34dc9018d80860f007c0288273089a111c71e804d1c3e076c725800d0aea0ecc31c8d8102360a64a9a827b926655b20edc05104e611342238e3d03b60032139c11f00a200dc1f28cfa809b013400f41db8c7210f446e401f803e14c407bc0510a32145c07b8bef06fe146428b80f71832146428b80f717de014401b83e503b6146428b851d01ee30241fa8051001a119428c85170a363094006878d178a387c1d983b51c9631d4249827b185a294c1838dc483b703dc0ed801e81ef09cc07b8361801a1c14326427381ee014401b851704e600541d8836106de2a7a1d8c037002a014428b89e906df0f9400f83b10c4e392a1b0c0b7006d09ce07b8051001a145c2048273153e007c1bf83d1155a33ac59f4273881209cc0288037001a0f9400f8de307a2320a139c11f006e067c0d28cfa81ef145c08f80f7001a072c383827302ee15d428d8ca90cd6124c5d342738826346465340f7801a1c14484800d0aea102402884fd069e36d431481770c0a03dc21141db80a2003428c851717de0dfcadb411f83b6102413981db023e007c00680510e0a354c2898361069e15d464d84c907462a921b0c11f001a0d84239801e86c3146428b81db183201441bf8bee803f014401b83e1003d076e08f8051006e0f841f285311c65047e006846d001a175c1ae8575023e076c31c922308c212e425d8b4707ee1804a5b947d002207246a141db801a175c0ed835d8aea1bf431485f283b70144006811f06c20fdc0ed834f0bae15d41ae86f5168d0d3e28d8517069e2fb21aec00d0bae15d41ae43618bae15d4702835d8ce217ca0edc5d7001a15d42008b3f0eaa1bd40e682e8823f14c400684731aca0fdc02885d7023e0dfc0ed434f8a36145c1bf8c1484e711b400642618bae36ec00e845c80a300342d1800d00a2381c2b782610c4e09ca130c037069e09847004051869e380401b800d00a215d41b0877d0f72564c6908d6d06de0a646e98d4b034a024c1eb8c5d1b4e0d746d643d7804e1f921b0ce01000a0034236845719ce0e4c6fd4051869e3804028803706c231741db8def2b9a09821b0c00d0aea0d3c700803707ae183c38386fd0dea0f8c6fa85d70afe0d841fb8b8887af00342f786708727110cac1436f854656721a7c00d0aea1c141a786d92bb251f407bc5d501ed0d3e00681770e0a15d4485432f89a6315a07bc70508ca06acadc407d87ea018403e405180a200dc28e85190a36145c07b8beb17da2f6420189e7016e2a6c191c4f90306085c0e240f780a2069c6738037001a147428c851b0a2e03dc1978e0103422a5c54f8a9d080610041f18df507a215d49dd86fd0da20c8a197c53101ee00342328517001a069c0288ce7006e2a7c0cf87091ba503de07b85310a2e2e1a07bc1a7006e147428b8e0101ee0d3c1978bdc869f069c7008051006e147428c8217038a060c5ed832f87ea09861f18df481ef0144006851d0a3203dc09d8217038a07b40c18bdb0802))))) (q (q (q (ReplayFast.packedGroup 6 0x28544a189ff1e7506e6774859b142a32740dc8b37057e248a0dcc015285228dc7d08a8b175e058c1af892083671c8c39788590be64e54204829b001e52920cec589033a069e00a9085054a0a520cec2190806162477480152a5252720cbc0150d3905e61fb840882df139458d41578a6235949e383e70a1102a63fa80a8828b1afc4b686851cc50506134922680b7016c1ff412185d2215c4df411f92de128a027c0c7009d00d601a89370f760c3c3d988291b92572c26e9190822b42440778f7c820f3c9c0778ff881ef26a427384f113f9039624783fd0c39027611a80c7017e08ec38d87e90139034e0d881b700ce379a067c2c7134103260bc89db166e033c11840bb8022265202fc27d00be3b3a001c0030ed502d600187aa8153000c38e40a5859a09f2050c067288a52bc7ae80a512cd026e0a283bc80bb14447b4400d801a15d493f800d0d6e01741528627001a0a7c7f888e1054e241404d81550c4e0b5c1ab409b801a01740aa80150bce021c0bb888d0d8215d43ef829f120a0a9c47082a50c4e3fc431286490eae031c665890b0ce2071c452849703fe026c541896916722cbc759409b82f6046c48d408791c211b4338405d8c4e003400a86b70505014639b88ed1b1a0c543178eb316ee455422882e723c100fe4b6875704fa25ea01bc31105b900362f685e70eae189c4b282df002a0a9414f8627001a102424a8d65054e1f5424b8d890c4a17bc9308691006e0aac04f929901ca00fc028805d1db501460f685e11dbe0ce4028897280bb2e342758b80807f02bc5c98cc3003600fc3738a3b13c22e644538baa807f059415882eb11222a8c3e08043259214b43d98ce505a500de00a8757054a0a7c2f68627001a102424a8d65054e1f5424b85391b12498424e86250bde1a4401b8251007e046c5c98cc30036059459782270dce1ecc1a39621056100fe69a87a7007e15ec5c0403f939a20044b984ee806f00543ab82a50bda189c0068409092a359415387d5092e14e46c486250bde498434882bb1a6a1e9c01b84ef0f1e25cc40040379a6a007e2bd807507910036313829f054a24cc0068813003d003614f8933080200542f685e70eae189c4b282ff007e039c7bc805d001a00dc08d405d9a6a0c52028c0c7128d00fe31283ed0bda179c3ab862712ca1f7c15385ef054a0ffc2ed91b5007e0b7c69a85e110c9013600a82ba801b0a7c49982a524c20a9c01f811b172600340b2403f8c4a0a7c49984010cc200542f685e70fbe0a9c9308cd50eae0bfc1ff85db097246d401f849b1d0a210c18483bf14ee385201fd2611766062a006ccc30036005466a869103da07941fc82bb165e094421486e70aa60ac41cf800c806f189433086c1002a0a94930849d054e0a7c66a86910c2a02bc265958d0a6235941f68933006e2e4c661801b02ca2a8c01a88890f661eec3dc8803061e21b41658b2f12461b94294884f10a2210440d83eb07d2577c04c85d109560f3a01bc29f1aca24cc152801f866a489a006d11b0aca18543e685810b6621ac3de8e271c8a3b94a0a8fd0800f15bc3ba855c800b18e420b4003806e000c00f800d007e00149ae8dee800b0144001803f1a4e3894002801f0772001c67680432b1a387c964804c800f0144001803f1a4e389400280871c32001c70f844d1229001e00684570c72001c35b8d2a800f000c01f8e25000a007c00680071c3e1194ac6809a800f000c01f8db31c4a00141dc80511a4e001c676844d10bd001e001803f001a02a422b801f281e01741ef8e130142001a054c003007e389400283b900a2349c026ce19087e244a01fc03f000a01b4028801f053e09f4482403f800a0144006804d0d6e069c7038d210242376c7008ce7015237ec1c9803f10650136090804d1c96007c1ef8ed31c6d01360068ddb02421adc00280a9016a021c67d843f009902d600283b900a233dc6988e3d089a17146bd40a9801a115c240849e800b02a4002800318c6048463a801f07be3b4c63440a98006007c00680a92706204c6f740a9803e00349ae8c5c813733b40438c9b1c31021e2239587112d017608b804324ea06bc0da80bb0f5a055c7ae404d801a146428d88970ff220a420d8253020e336c17694e2807f1ef4713403b80761f0c01f403ba7e600ea01fc6c90dea0f5201dc7c30ade55740a0855c800f045c20792f0800700dc0018005000e0ecc1da8c7a800f069c01f4005803e03fc96a4003834e000c00f80051bf6001c717829f006e355c720959522e2087a003c01f000a000c0288d31034e37ec6bd856b033a31bc07f926900760e34006851b0aea175c6c4829f1b3624cc4984005834e00140038c5d016a201c40b81a7001a18e400f829f1a9656546fa93db0bae566425c835d1cc1001e00281a7003e03fc934803b001a115c31c80c9000e14e47bc84bd290a147a003c007003e00ec07f92690192003422b85190a36145c5f18bf317da10245f784eb090a10bc70088bb0365001e00f803b01fe49a4064800d08ae146428d851702762fb45f78413085e07e427f4005801a115c00f8005007603fc93480c9000e1414336400780ba001400f80ff1e46021c69e800d08ae147428c851b189e33d43d9876110060e6c1cc80f7000e150422683cf0099001602e8005001a115c31c801f0cde1adc3598dcb0152) (ReplayFast.packedGroup 6 0x3e6c04982850502368c2e780a909ad014e37080a315b63c12005c34b1b9100263168373021a46446cb95df026619940cd8ee102ba389c3d9882926fa572c20e84a526ae388c41f8f7700a602d2001d2d7087a15dc3e9939702fa45bc04b80d50b46026489c9037226e32747f185611c4e1eec18780030396002c87e4003812e02647be916f1fc6168c89c80d5206e4b5c21e93970aee1f4c64e817d226e389c3dd830f00ae1dfc12e85612282544c12983fb225a04548488371012a00241eb816102ba049c1a4805300e2000c05a85990faa213c42484c1090e12449288bef12ee4a345f9400b9efa067c6c7813100160e4403b8a808133025c2d1822d1f02035479293971cd205f47bf916f1e22389c3dd830f04ba15842bb87d300264b5c21e951304a60fec04c8191039633c428681310216058c0e48f431e9e134417888c70a6e0ba204cc25307da08b404b95131eea168c7c080d51e4a4e5c734817d1efe45bc7888e270f7221b43dd830f0f66200c2b085770fa6004c96b843d04aa09b426d84f10cae23bc2a2862b1e860f3c04c8d3b1e5909b612e850d0262042c0b1829d1e863d3c7d2895084ab3e047928e691efe3c4471387b910da1eec18787b3100609742b0843d1eb61b9c0d1865711de14342a2862b1e86002c1e784a503463a0c41382e311ae20ba116c0d522de4e5c8a0817d012e0f8c12a95131fba068496b843d272e45bc04b80d50b46544c779902f1fba4224116856501de097e286800b1df50956a89912e845b094412e826520763e441bc900f22aa473c1738733200105f61169290812f120422a817c80a7014c04b88a884a72354204422d8ae216348b48773001e124c9c54227854e48f210fc56d0ced07fe36d890c83f3095c08cc5651bd904060f687ea80fb01f49cb8ed080fb01f406a901480fb00e48d290e70446040486381a300fa437ca8990d924c2072c54083b721d2189cae4833b028e3bc203ed26100fa439a080d1a521ce0404874927b1eaa04641f190de823345a400886271b0a175cae483f70df61c0c730895a82034694873803904ba040486c83b71c4e3a948d487b30c2a03b43b084308203544c86f926100fb0f8c7aa403983f200e48d28fb080733e7408c8f890ad60404785807d1cf203bc01c83e104ee3ed4ae68fb28233046431381011e1601f473c83e11f6a087c3ed82a302cd04667dd8f9d023201f473c81011e1607e4077826307c23ed42eb95d9044e327c02a81fe844f07e41be843d10d2394208cc1011e1601f473c81f90c2a3e74077826307c2101c113410180fa0a947c4822d1f76040430a8f9d04fa3d3414f89051f6504061528f8900fa39e41168fbb04ba0ee42b58f9d04fa0a7c4f580ed020203ec32c82770232576c7d9422d8c4e0a940fc84cb2922104c14a8a0a844f3ecc13a8fb4843f07e41da81ff84ea3eca0fcc1f901aa089a0fcc1f91e163ee40ff8f8903f23c2c7ce822d1f76480c3d987611f724e5400883e3043e3ed2116c1f91e163ee43138227272a00441f18fb50bae3614ae483f70b1e256a113c1f91e1607fc7dc421f80fa39e4a898d85284a3eca0ffc3e51f6107e69308fb11f7201f473c8f9d07be3ed47698d891f660ed414f83ca83b71bf4174407da72e3ec47748fbb03b6055407f80a31f3a094478583e507c23ee47da807d1f660ecc79b82a31f121bc467a8691087a524425141db811a076c774939708263ec414183291e15076e9cb8fb11dd217b42f39269011a0a0c78583e507c23ee47da86290c4a3614ae784010cce0ba20d9c1ed097d00e612a825f1f1100b6019802d0072396a095c1b30256281a0e2cd7100c5026e04d81db05fe071431485ed0c4a48140fbc23d11e107160e2862708021d6c04d81db05fe005414185ed0bce18940fb827d05320a8c11792050b3a1a3452f823d25c20be459141f78c4a179c2f682ff03b600543138283038a100410b875b013649a490282350476297c5a28bb1051a14c465141c58942026e04d82ff0c4e1d5c2a6855702ee259204dc7570c4e072417f86250f9a15242a8868112ca0ba404d846502ad026e17f81db002a17043ab86270c4a1f3434082e90d8215242a889650c92072466581f7001a072c0e28343013607fc11e871303f22cbc96041f986f61d0437541f785fe072431381db002a237c2e08aeb08da0294aaf822f1db23edc9ff8583049d076e619875702aa0bfc3138015039217b42f389650b461abc18089691d6619c444c824305750756185830d1445071e25c87fc83831f7c41041b9919a24ec4de412b825628ba0d9c12b1501069e0cb8589034d065e2c480152aba067420486bd1dd246ec91e8179033a17d42cd80150c120fdc30883fb1046290c0ff856d014617cc9a481b30236065c32284cb089619d44e541978366067435e86110236065c00a8ee9030a18ac304856d0be61b8406f83f7247a028c0568589210a09448dd882303fe0fec34881790bea166c0dc8583038200940a3844b0a563fb41028bbb07ca40720dcc0151f5106ce00a86090ada17cc774923d01464d2406f83f7015a18440bc88310896070462b4105811e08540824179802a1a740ce81791dd249ec91e80152a62537434885710b1217d4738919522ca329c497892d01aa028c96b9395030a06cc1548235119210f431583430372)) (q (ReplayFast.packedGroup 6 0x65c09a875904da1a441288049007a012c021802500260044007828101e2179c30a84011d3a36146ed8497092a1274047815b042e00dc11c86070f9a14c44e6862b0c9614ac11487b90f6a21b43b1853b17262e0c32a40378022003c01b8293133a1492140c275009630f213ac13504da012401e827d0c4e0194a09413584ea0c5c09a4275826a1af409a826d04ea1fdc01bc03d00921ac4021804b01e21d5c2f788df0c2a0aa43488251004a004c008800f1eca5294767811b0b0200dc6618c5902ca376ca0d81f9012612745c9864b0452388c3dd91b509721dfc1aa8b8303221ba41eb8ec084eb00f41368049026a1a440258043004a004c008800f071209d47b28ad3066a15242a8858103ea1aec33086d3065a03c430a811b1566330c0fc864b08ce055a13ac26d001e00f40248389026a012c11c8275011e03c400888df0bda1d5c20484930242380a13ac03d04da012411c828b0556003c1c4813505fe09440258043002204945f381c904ea019430a88df0bda1d5c63287cd0c7a04840ab86d51cfa2de413bc67d0f6e23d43e782c884eb376c09a419780963082083c1071d3504d601e804904da09f40ae803d009209b413e8627001e163c1278043026a24cc2088197031104d6136803d009209f42df800f0b1e093c09a862726b109ce0fc852a84db0c4c00791552ace0c04024803d1b8e012c12ac17b15990196024803d0096010c008800f17ce07241398255028e46ec91e81051322290c10a81bf023603c44fc83010572307c0bd83ab00ca1204136427384ea09cc11a8b5483030aa462b85d90302311c0fa833c84eb09cc0e48049007a012c021814723760d34078821f04fa553c6de8c7684e700f44ee89910d15095612a89dc84db3edc5bd425584aa0724024803d0096010c15480f10859095602580f1053a0124007803d04fa163c5df824e826b0a2c1ad40df8d0a16fc1f840a587ee0482034c03300d200b4012838480d300cc016846b049500b60168cdf1d26009c78f4033806612f40198255049601a43138437082501a6052815480674e5c12580251dd2037c08181550806020c12980a311560f0403481c90fd22f9c45982a9026a0f4c0df8033118e3cec7b38f831ede0ecc0b74033806200cc463902484ab50541254253811e08547bd424ba282150c9cb824794fe3c7c0178f8c845b0054078808881bb03749a14203a88a046a0f3d1a50395078e2488b1883b721640f3405b80c2016a0d6c697285d067e21e952b246215ea0cdc5932939065635b84692b7105f637a81da82cf17bc9fc808982161c0437c8705022a022437c8701022a005408584cb0bd217c45708167104217d4902823505b204a4945876d0a62293a08ac56d034e04520b3c68d2409042e08585f10bd217bc26581670a02199c41085f502fa046c5f8876d170d05f6308840882f304ac5c0416f9782046a0b3c1670e021c1437f41678e021be4351856d0ee6042c385890d0c46059a085c7010df205bc0bc856d021505e62f885ef02de35948ca8531082605e4051872f09ee0fec2af84a1280605ec0a981eb27f622cc0aa41799042104c0b784a30942122c27d8463090e05ecb1795a103b105be57086f90a6224340b0c1a7116103663e280fd01fe065406c4151856e1cbc12082fd03c6054201dc03b2a8a196c36c415d8c4e06b20a8c1511e8104d634187d48267251416395f88263189c1234115921a042e3518772816b55d4abc40a99d1a3af43748eaa812f025c3e186270152080ca9e40a9812e163c44540978ae20e0c31385532a8a19fc36c83f102f2125c45840959ea23d3c7aa80351e3502266198df7060101c624685e280af3e9c84c90971ff242442b0947880a70bb43eb400b899e05bc58f4009ac062c942758b0a800749848d2857725ae1f4c007800900e2002c2bb87d3001e168c06a92d7272e0024029817d04a60a747d28097193a000c3ea807100ae100421e848710b211e402b8343074618143e688bf0b0a1b040448094813339dc6184095a12e42647fc8d3f20a1022600a8615072a2cbc59d892280a715dc3e9800f0012014c038c7030df61644243953712ed014e3ea85770fa6003c029805725ae168c24880710746094a038c3ad0f9a18142c28289118d015e9f985f3075e121c42c40538aee1f4c00792d7001718a49f983af0922124c3ae4009800615dc3e9801101aa45bc9cb914125ae10f40be80970b460024005805300ae15a4ad186e71bfe22046e487bd0d32396412e8f1480af01fc35a810d026a1ab43dc935f00ae022472184a51c4644d202bce6f04ba3e1a029c5a301aa45bc0be93970006025c004800b25ae063c0298f6107c6544c87d4053887a05f406a803504a239943ea84930639002e029800b1e3a0f8ca89901880a73cac1f195132069002e8a0800b1e0e0f8ca898f8e801737fc2b08f2907c6544c81940098aee1f4c00880d525ae10f464e80091e4e406c7c9903f1b2e0434316878b1052107423c87d4801345041c68009031e38b48819101021a24dc6e4862d0ad21ecc3dc938f105221b4ae5841d05961b0c9ab8695250e20da004c00900fe44f47c2810d049500268a0838d0ad2002c08680091b1e1ab47c187b91c4d002e2b4862d039645047898fe70d32097447988b50f66372434a86930f821b8c005834700a6) (q (ReplayFast.packedGroup 6 0x68c724407d80fa035e0378e1b14ce13c4588407d80de37c403e8a01092e06bc4cf8129061a298c69481d080fb01bc2788adc80df06d456b8a6109b613b4265806f02aa005403e8b1d161a09c4079407d8806005403e8497092a022c066caef05722bf450c8b0701ae05b203ec5f1014605542018015025201f415c8271092203342d480f314362c04589830d0e2103ce6c892b108ae089c1b340cd95e6046c15a87a280fb01f4412837715d901f609485a90c3621e43fa8c3306d101ce2d48b1c80df29842768ad11426298427684910bde1b8403e8af7136623f447f8af113d61d3405b814d092e04a441289710cf2321425680f304621b1c3f985a500e601bc066812701ea1d7c3cd407d94c2132c27684db0bde0774046849702521724186831d092201f41b385a308ae05ec3bb8d9080fb1b8438382a7041a11ac06a845500fa450449480391b9224e2106c17b0eee19120eecb0915e626ec0ee85ef1639077650d840b092e04a20e8c209025207448d18a6f080229920e8c7450c2a082403b88e3231106d626584e714d637f42f78a01041a1b4453781b514c6513442d87f503a21d44331884d068604540ee86bf05fe29720eec20d14de51340e8872f0d0209d20e8ca6f0252238c1868326836b149c20941af892229a207ac83d0f0e11f40ee81d101e9039649a8d6a8087399c021930f01e2003424f401f9d66007a02cc61f062d010e02192c900b2010c24a81b5035e210c0728f5c80b302fc02c849306c63a1c18b4059818a016415281b5035e210c7ae80bf0086128c35e89412b8e0c4419a82b30d61039618b92c9063a1a3c11e80e483c30a7414f85d917a9020602a8080806b110401a410983c2042214dc71f0799091e2a1824681c303845994293841623ea148c04706650a3e2a98d16823b12a408e428d82ea29b2145ce351c410a268bd8ae4850b010464e4281812e507209bc2bf026d09d62f8895884db12244004193815e064a0fac5e70bda07d212bc93304861f3420641f58c4e37920c0c1ab1bc904c63148e6082431dd4acc410588921cd2075c1551321037e50f8a210b52285a05ac0b52aee2b32069cab50c262ac2025d29d0a4501261db885e807f32bc28a403d802a32bc32e4037a84633441ed4025807e0094024803d0096010c0098011001e03c42638015006e0c7418b8627288a08f40c081b1036e05d420080d2806f012c01280f119aa131c01f808f006e012c021801108ce037c2008dc081bf119c22c843d006e00f4025804300221284204862707da037c41881232c220f7483d40dfa0423acc55d96110746130201fc03f004a00dc024803d0096010c66a86bd01be498c0478cc1092e03ac544902081d746ac34880eb04a210943ea81230e2d03ae5668737186e0f9479f40df804a012c0788011001e2f9c06f8495080236149e380370096010c41840df8022003c5f3803d0086012c024802501e21af400a8cd5006e004c24d80df020a506c0d881b702420c4c0ac8f5d1f9a03aa090c691066a137c3d3410581e2037c24d86bd0bce131c3ef87570552315c082831107120cd414791b5072e0a82082c49b062604145a483971ca61802082c8312c2236144f28d0a81bf03c42f384c70fbe1d5c66a860718ca055c08283130486037a082c23901bf0484418403f9bb600960128131004a00f4024856d1786553c202803f03921d4408a9413082500fe01e804917860094202856d2a9e51f4486402580220094021804b007a012401b80df001e07d416a8eb32a6e584412b907d20ee119c2988d650dee0ff483f81050d2e104c01f812884af012c01b803d00223accb08804305aa095c1f08eb484af012c01e803700223accb088043077242320fac03d009237cc13e8acc832f1dd465440df9be63ab47f7906310ea1ecc27187612c223614a12905a810f126c24f80658eb2260a01bc087002a019401b80df06220aec032803701be021c31285e7098e1a3431482e90096189c66a80150092010c008800f048604840cb8be702ae07ae325852b04ae05aa0cbc04b00ca021c31484c70c4a00442f380370d1a090c09080df08660c443138cd5009200f40218355011e0efc24b901712ba3aa206fc065111e019401b82f3010e179c263868d0c5218940258cd5002a0124021801101be08f43e68c410c7a315c1aa81b1036e05d47ae840102c3039425040df863a0192043c065009603c2032c0df009200f402580430022021c61981351b8e05842f68065159a05ec4c5961124c6432a0b0c049007a012c06f8087026a371c61980370086003c0b08065011e065c0bd89eb023657c44bc8c550941065e6198e9d2a6e0ff43ea9227120a0624972829d192214842488b5082c304d461986290c4a2b340bd8e9d0faa0e8c47841358ada171a043c0df026200dc342808700ca023c24b80370d0a04d4043c08715d504d609a80a3082504d603280df026a104449980f8826b00f40248dc701be461445692bb0919037e01e804904fa189c2c780652aba504c06f8049007a09f42c7862706da557206fc037007a012410f827d0b1e189caae800f0022004c0218197113a04d4154806506aa058406f4135846a004c00781f5026a33a20cbc235053a176462b86db03ea0cf409ac1eb18ed00de024803d04da00dc09a815d04f904d618b803784ea) (ReplayFast.packedGroup 6 0xa8c025875b035e131c2f3829d054e100431281d7120a023418e83130d22125417680d3042e125c29891fd25ae02ec0168d850152095c31e81eb011a007a054c08d02fe04240d8831900ea053c05440d38e52189414e85ef0eb60d548da86d704ae14c4348808d028205ac24b80d28283002424687a680e3189c03885ef02aa012c3ad81af0c4a10042988ee31d3a0c748fe849725ae023c04f816d1d663b7a038c04b042e14c418e8497001a2b2401281ca8097012c0d7841280d305f44ab405180c21642025c1af098e012c93083830fa6014400491950b46115405a828480a306bc263804b0fa6004c93091ff116218a42f3831314be060c18e85ef11ce01440bb819480a31a4431485e71162297c1c1843d24c202341c391410bde465405a816b0152231c15d824310ad012e26381af00a208cc0088409053224cc8eb82a3011a22c447383130282012c1448629098e179c4588a5f0d1a102414c893305460a940a082f3036601a41fc95cf1eba072c10d40698bde0ffc7b183bf031a046c1b54051835e023431484091162179c26388e700e2075c3948313063a00340dc816b00a246d442b81d1048616641974051801a06bc204806911ce0bb42f782ff0a1e14240c8846708ca124c0288e75057506e62f788c7035e0c74006840900d20c4c45884c70c52179c473807103ae1ca42f791b510ae090c2cc824509a6315c1aa819106260bb418e808d05fe47f40dc82bb00a106e60128be725923c620b5cbbd1e7d01c60d785ef001201c4046840911ce0bfc189831d037205ac16b41b9837238544998af5053a38d20dcce1515ea06e4810407188120bfc26581c1053a24cc03841d1835e131c45885e70c52075c25884b30812108c2f788a31185070631481af081222c42f384c70382074427e81d58846126a0e8c1af0bde0c74284840905fe124c73a8330838306bc04685ef11ce2b3416b818c835f005407891ff095e131c0aa80a30fa6003c0d786ab0d76076c0e089771fca54420e0c015095e051a0d7c01501e24b5c0d7831b036b12840019336835f0054078837525ad068e0aa8eb280f318a420493a70a1617ac2f280790846126203dc6cf0d9a22744b640798bd617940e0407580ea068c03d80791335068e4db8077143106362f685e70bde005400d86290c4a10240d1800d179222fc0d7818d1c6906be28784230941068e204801b07ea35bc00a89611b9e38d463e8c5b1345063655d859910ad027e0c684010eb6068c152800d0c4a027c4ab811b20e635a4aab8d788347189420085ed0bce068c0d7956d02363cc483383e50a6241ba0d7c36b0a6206bc5db8e110c8906be00a84970ce2023c6f2818f04d204ac39341a38802179c00a82a91712405c13f836b12ba046c14382971d3a080c34885311b2a3b6a04fc607002a0a94006809f12ae4bc46b28d950f2e0a2a0c6c4012061060e38f84d11dda1e7a0b6c3bf1e0a0d64065818d053e263c55e414d809e3daa09bceaf20e235bc1db800320d1033e06789aa824f125c3ac860f0d7d040697b82d881eb17c42f4841e81e71c84394872f0d1e062402f40eba0f20b4482740e1802a1a2a068d2d7002a125c2e480d51fe20554004926112f2005424b85c908c6000c61980d081bf028c48240d792fe0efc4968abb17e9034e60d80d281a3393408d9060819b03549cb865c80fb02242e540739256096c12c8e6c80971d4c00785aa8017341c599400980de072403784cb001600a400482170096060c03e84eb1382288c10780730f5e0554200809b164e2bec582837f00ee034476387951dc62c62039ca231382060c10b8b2715f602341bf807280fb00a4568407380ee3ac2025c02900962c4426a8b1e809713ac26c8b0880532b742728ad7001600a456c8a131362125c094840b159900a60378add00162b3404d84010922125c094873d0052265c4da89b9041651441c7883f08fe1fd43738364805301bc26c8a1309961004248849702521cf4104807700522bfc2ac86e725bd00a603b8491092e04a439e821701a251c458981831fa60af45608d1d15d20d1c956954b029202bc0808f5c801701bc26580290016060c02580151652035c0398d7c809700a4005800900de132c272804b0306035a025c0151642060c10a80c510ee2e5c541804b026e26445614029802a00a403e80cd01be13ac1d240df802a1d2a066c02900de085400a80cd02aa2c4426a8b1f03064fcc4c880c080fb00a400a807d0252125420180cd16222ca457d8b19160a1d341bf838f0bee0eec40788710c2d033620184950052005427580e1019a2c3203ec029002a1a4403e84eb01c22c3450c82b9065617e430c407d8052132c0378b1103aa135458f818315f61a4410a801506fe172459387ec805300540378497025200a45948a230e9612b4039c0eb124d00a603784970252132c00a819109b201f406f830d00e612440c180d705261fbc3cc8839110e03cc5788af7029a19e42ac933d22ce202c01491910bfa572a079c2930fde20e42d48b170ab20edc9ab407380e62bca03ecad5092e04a400a84910306035c509873d05260c3403e87ef0fe24c2458b40d7868656f203ec67904160c341e28e81024a0d0cae2406f80de13c4530406f80de37c406b807d002a29cc5948a230e9a08040f18497025219e40ea874b1d02)))) (q (q (ReplayFast.packedGroup 6 0x5417f81290e92032201bc013004200dc02cd16f03cd00de00f826f0046004c01e86271d660fd441884fd003e00f431380150bce004c31480231d6600dc1fa8401098e199c16a8021026e10f400b81c90c2a094417f8831211a132c23285951dd615840588059094211c41d78691066a0c7c2c082990b66219c72b891d10c501663028493074604a462087490bfe03745164037846a1cb43ea401b8046006c08d816f00e21f5200dc01f04de008401e80130bce131c31486270802181400b81c9002a0bfc00d803705fe00f400a86270026072400b8605080218a426385e70042008c00d895308ce2f9c8a78a93139d00de01e86050c52004c01085e7098e005c7b183ff117e00dc2cc829a806f00f43148605002e131c00a85e70042004c7b183ff117e008c0e48471140a124c02c89ce8037006c45f86c1072a01aa011c021007a004c2f384c70c52007c31384010c0a005c0e480150c2a0bfc33880230396436c092802517624b2476c87e90946126c74283112c22130c134803680d73c0c03c40379062094401683350a560aac11284df04ed008e0ea8508804300f400985e7098e18a400f84010c0a005c0e4829d05460d3449980370042128c18886610936055c6518e9104de237c3028627066a093c1ff848f097247c2010c01f04de00f43028017053a24cc314801f05460bd4009834d1b3a131c2f380370c4e10040e480230fd21f4c010806b062e52bc53d406b86223d948f884fd08564e6c23b4023807a181400b829d126618a400f82a305ea1b0400985e7006e0d0c20081c9002a185402780a708d2008c00f803d0c4e004c0e484010bce0a741518933002e18a401b834d0c0a0bd419a8f65009e01ac74883ff23e212e42529141002a18544678ba9066e10e431882db00ee0412035c4c72329008e4918547165d008617a87d31176008c51995cd07a61b7c8f8896f049e3d94010403792660d342008605039200940df81b1036e0bd401b813917ce22ec519816907a647c433d403782863b649c28f7b046e0ff436f91f102a6245c1274017807a131c01b806b062e1d5c46f809f011a003c26387d30132005c6c28d651061027e312803c813300f4312803d006e01ac263831711be1d5c04c808d81ce023204cc00f098e1f4c00f803d0c4e0b7c0358013002e0064468811b18b200dc18b939b032209442048d65042e125c0f081431592059401f82a301262ccc66182bd1df5023600b801f07fe08fc052407992c2316c04c40378476007a009c03d0bde131c00a801f0c4e004c1c38025006e01e4047821b120e04f434884930222102442e8269004a005410d83c708120ff409e81170226023c21e8885286a33849eb812505fe376c233823714ae2aec62c82051986247c4794079806e004c012803d002a179c263801f043604f418b83c70222045c346823d02c100de00f803d098e179c00980250802005404784970a7250d4442813d062e044c34682350519004e00f80790026125c9b180368027007c137803d0bde0bfc659803d0812189431480790bde131c00a801f0c4e185405b88df09261adc330821b0026032c3e68239011a1b74301850f15760ff404f8b14811b00f42f7862706aa023204fc6c1165e248c2a3809f1e09004e01e8015003e02dc10d86b700f2124c18888df001a1a4420486250c52179c2f786270c2a03549ca91a508aa000c00780130366056c7ae8a8901d202a43d340b780f203c4053c1b5062d027e15e94bc806f00f401b84010c4a18a400a8539013e0bbca3682ed05b9027e01e86250c52179c2638e95003e09a401b853900f21244298803d0c5217bc3128957003e189c13780a724c20a9c14f8477016e027a053c0370a6200f431485ef0c4a255c03c80d308ee029c009939481a7007c01e86290c4a18f406940a7803e09bc39480370a7201e4298803d0c4e100431485ef0c4a255c263801508ee4e5400894a9062e05d411e94af0752029c15440e593a6270c4eb81bb133100de01e86290bde18944ab80790bce189c00a840901e249849cb80d5272a003c008801305ea060c39491a508aa000c0da84a103660b3c072803716c62a244d1828519c603bc58a40f1807a18a42f7862512ae01e42f384c7003e199c06580d384f21f32065c2e90c860a3c4b740b79bbe0efa054c00f02363b3c3608b2f12462a241098b3b050a21fc555408d877e063203cc08d015200f42f786710c4a4b5c00f86272b5a2cc405b8079093e1204137803e816f04acab9807e8153023401e85ef0ce2189431492d70c4e003446f82e9274e46ac38783190c7a071c3e6858101520a6415183590f2e144427040a9807a00343488615049609ca046c03d0c4a18a400a801f011a237c18882e90d82275401e85ef019600543b3803d0bde0bfc0548c0d174502a654c8ab114122a443a1807727e1023601e8629007a17bc0658015003e0bfc0948ba313aa2a143a4876709e202dc74b8351113e4cac31f8b7280f314c403c404b839a05f201ec04b007a104a038c493111d012e3ff801f1f9e39c201fc70f17262a8c228844f22ea2e4c6918aa2807b131c01e84af01e203540a392d705522d6c2a7403d803e03c41519397012e00fc738812f0e0e00f201fc0f10fa6003c14e840d135a24cc9f98f65007d007e0d7801f23fa153a00fc8e700e2) (q (ReplayFast.packedGroup 6 0x51c079897727e61b641278055823a4662029d4d50039013e009818912660404026cd650039012624888b88087359432540358086005401a8cae8087005401a803d8aea17cca3e85d5035500d607f87070063382c0a3402f804a4e12013c01102162362008c6450bae006c00e80270022189c6d58505082610343aa83f707ea256c4d7824d0b161a8c1f289770da23b1c4e581a5178220ec1604011804e006c0088c2b1315009e013801d003619142eb82c1043e00bc209840d0be60fdc1fc8755023645dc11c81211dfd00be160801b004e191431280311785009e00e801b0c8a0b04013801113d6185431295cd005e00c614c827b0235009e31389ea803b0b0432285d72bc6028c00a801b039e3f941fb83f5023605ec2b68dab0b1e290200dc6450bae009c00a80a3020603f477481550106021470481d9006a0fdc20183f512660b0408d803d1e9200742f98667039205f446d84a30942006c952401d84a215242a685750af2434c52d897d049e24fc018801d07a60b9c8cc909d087632d408790cc806b009c32285d702aa020c77480851c12076408195cd00863d2477490d120b210246e68d850bae055404180851c12076412880fd0206005401a8049009a1b4425c8b3f27e64eec86690d30af2402401888751e6624fc3d982e7213a1f44110404d8a6e28a417482fb14a9012600a872b05b25264262849703f900d601a8dcc80873734156803d023600d60c482350e5622e424284c4804f19143ee864507ea00ac7748027006a00f60ef83e51d4e435201ac02b0c8a009c1fc83f7006a0ab4b0b811a806b19142eb926907b600ac01384130b3a0ab416681ef15420b1c4d3402b8c4e185432283f50056382c017c02f07ca3c6c7978f4b1e9a3d4a017d061202243547a690e480570b3401c86450bae49a41ed84010c52189c30a83f507ee3d24864905921a200bc2c38e0b201207e4348811f0f9a04c42cb84a300d2234a013c7dd07f20fdc86784130a6e49a42eb83db02aa3d2482c82cd00720c8c0d080cf22ee08e414e8121217a0d9c6d440118c8a433c7a48ec7004e00d4008862520b25734077817b005655b408d40359e923b1c01386450bae03b4af181cf00573b1c86883ed07ea43240bd8a4504c64162008cec70bae43442068011101a1ef471390090af20a8c14c85f3217a416449981c9034a20ea008c3ed07ea0e748644003a34a000c9cb92610026025c06a92d7272a11541428011006a066477e8e9904b63b2a008c0970099000e06a92d7012e00ac9cb916f00064984009843d08aa118c9ca8011007a404434d8048807b4504009804f007a40fc0219040809f004c7ca8f9300870994024403d82c600f4792903920560de413283b7010100f60b181d30e6a40f425284a71c4640ca015c097002600ac111869a8057565c01592d6806f004c13e402b84464e5c009802b0012025c13e402b88c600ac009803d008600dc04b913c8087025c89b403d812e439201bc62d0ad2118c21e802b22de231432386e10f7221b432a8691006e3f9c1408163271d00de2bb8627191100ae015939722de000c93080130b3609742b2804f2b2e4b5c21e846300864e5401e80370c5a014c32393791891014e1118039012a02cca3c404f84ba166c1119397009b004c024c27d0011010e8739129009201fa01bc03d006e00e47eb83b7035900de10e8937006e1eca01ec29121c206b4892403786e604340e9875f00aa435201ac0730ee100b69a4834480470134345402194060c0c53e401f86aa13f45f38e90803700941e3401987e62cca00bc08f2bf200e2009c01f007a189c00c84090036004c9cb80d525ae125ca224013807a007c00d86250032179cab587250026102410b8d650322189c30a82510042010c01282df1bb64b2400b823516be2f9c18b829d05461a4461d802d093a00d462c81650126008a01acb811bae33644b188748037004c01e80190812085c6b280150322007c313801b0042010c01282df1bb6005c5af87e9054600d418b84970176204201ace9d093a0944188817501420244011811b1061008e0168eb318b2330c73587bb0efe02e41eb854b03260f846094021802600f400c8409042e005400f8021001a027418b40218026006420482171aca007c00b81cb117a0a8c137804e8037004c01e80190812085c6b280150bce131c0e48191003e189c30a825124c24e5c06a916f272a4b5c234845500060b847518323087a125c248834302e2454400d812901ca0084597873d004613644928285020e2b6c3c8961480470af459a4021962a18c44678943175200d416d401b8236015c5c684d91709006600d803d001a1004251803d003600343028013039218a44ab8043017e498415285e7098e008400c818b14be239200cc0e70032181402d814d07fd008601e801b001a181400981c90c52255c02180c724c2100440f87e90042109c23b402188a6014c18b401b807a100400982ff0042016401b802100e20aa400b80130046006c0558d6b17ce3b9a00dc06b0046124c01e802100e20aa42f380131c06006c5638ee709fa130c01292c880e309a400f406b803e09a4447803d0c52008400f84010c0a179c26382a900d6128c33384a1062e0ba411e81b510ae28ac00d406b807a100417f8037862a00f401b80af053e0034499803d0802) (ReplayFast.packedGroup 6 0xc0401380e1031257c41218c6a805b007400b8049159a007400b8031247a028c0098ff105462c0c0168ede803b00c491e80a30026000c01a801500923f94017801d02f6573401d93de803b00bc01880a31fca004c13e82a30092000c08d9057003a3b7a017c035081200c4009827d0546012410f923d0146000c00a802f047a2a1c01d83f727760fd413a93b3094100ee009821f04fa0a8c11e8a87045e00ec2c1888b01ad00be01880a3002609f41518049043e48f40018035002a481420f85510bd2175c99980d6803b022400e402792ea3aca00bc013000600c4027400b809a00d400a8d4700161ae42ad804d006a126c005801517a6069c48681890026000c03d86d10da6102436287a92c5a0c049ed8026801700d46a3804d0026002c46d85f10cb605f42af840880170134009801700161c7c0cb896c802f013400980150ba62e2a005c017009a06ac0c480350936004c0018031002a002c7f880530d8a489c685802f13264e9c5668b0f007e010a029c013000600c400a830115be013e06f817a801700d424d8013014600c41528c99054648f44c3833f077e1b140c783010015005e0c480350936004c05180030062005410f827d27760a94151822f18c248f419f8017115e08f452180d6802f00d400a93df2c5d002e0098035002a283400b800b057e35fa026c0350945012610a803500623b32021cb0b05722924921403b8d9602b201ac035002a14dc2028114806b00d42018031009a073c06d8013009200ec00a827d01aa3a740bd85371e72010c02780532525013e66e849701ea177caaf404d809a0c0400a804f0b921d640ce84050e61013e00980d1009a012401a8403006200540278b4f00a609c402140538b5204a2027c04d002600ec2018015092a125c1808685010e013c0cd817c809b004c01a840301a20132024c03b0236000c024404f983e049a024c035006209c40b940038b46000a01dc035043200c4a944035802600d42018031054a0314024803b1fe2014c06f804e80a7005456c8a6315da17dc4b4944a8077012493084031b1200d4152801503e204d48428c1f141600ec24a8497129a3d1c0cf8ad0809303149308035002a014c09a9085183e00ec3ac8495092e1a8c5be804880a700d406f8035054a3fc4930803104aa00d41808035018602f407d82190062008c0c482410f960542027d2611d65012615c865f166100d60098031054a0a5413e40338d52156a018c013006a3ba402488ad02aa021407e8103006200cc55f84970eb214c4129826d063228c2019c015006228dc02480fd014600d477488ad22ee289415f865123d628d2018c033006203f401a8ee9009222b40aa808501fe040c55f84970eb214c4129826d0632099c00e4033809200c407e80a3006a3ba4456917712da0554019875111b6017c151807c806705540248651006200cc07e80a3006a3ba4456917701060214036801500aa013c41a81d90292015c94b852f2bda214c3cc805306062d8459683471181015e2ff805680ab03b43a7874d1769013e0aa80490ca200c401980fd014600d477488ad22ee03fc036805503b2081c1df804f02962da45b7916316cd01560248031006603f405180351dd222b48bb815500da052402780d90686015402bc713255901560aa8ee9009200d406c83430ca200c407e80a3115a45dc036852f10a61e64029801522c60c92029c5a716dd013e3288015077e0c9473f9163252e0c0c5b7403381fa028c01a8ee9115a45dc4b681550f920d0489f81d88063012401a8ee912da22b4398873b18e2055403680310686013c1aa80330f8a07640a492ac809f0554774803512da028c3e4834105ee0762019c0490062055401a8ee912da22b439887590e76040c07e87b10ce631c405180ff06aa1f1451981d90292056465e849b087a03fc07e80a302aa01241aa8a33078606441a18651012245dc01a8083010a040c77480ed019a0a8c49f84090066134c463804f00a605bc09f4053929200d4774849d02aa0944036801501da4ce4428881b07d23bec51e8b3d00a636949d88a8c80a7400c1d98ffe809f2ed41f98b36806303fc01840499c1605547748053009e028c01a8083010a03fc07e8103002a051c37d8703019a08b42f885e91cc215740248689046a297c1f78a2680a700d4705804f1dd2055407f80cd235a00549f982df01060944076805300aa100c68f8d6500ae016451e8d5b2a7621840d0825e80b30b7c01a8e0b009e01542018ee902aa094407f80a3019a014c00a93f30106359408180fd010a012411a805880af01542018ee902aa09440278e0b006a03fc05180cd05be014c00a93f30106347c6b2810301fa0214024823505ce1b6407683c104a60474339809108b2015c02ccf011e6a10942dd804d07c6253c34b933f17bd015e51e8d5b2a763bec26d83e501d501560aa80a305be040c07e80ff010a020c01a804f1dd2033400a93f300921b6402a84a080a700d40aa808501fa3ba400a843d04a63dc43ae815e8093093c15589330812012404582531ee101260248172809f055407f80a3006a3ba4066804f05b2020c00a8e0b028e014c12793f30b2e25da029c15501fe015c3ea80a3006a3ba4066804f002603fc00a8a9500a5015e0aa80ff010a028c01a8ee9019a013c16c8013010603f408180151c16))) (q (ReplayFast.packedGroup 6 0x16002827c806f01743cb401d82520004538801d0f8e4a4a01ac001002623dc6f9402180020082018c0010049002e00580b4805f002c099402d801604b2015c00b00e900a60058766804f002c141402580162772010c00b081900160108575000a0004298853700160094acd840d167e1bd46c88e6107ee0482012c01300164b5400085310a6e4e0c01092691c46009424f93710dea39843228013111618ec6b14025800233ac65740218eb2269435b86a5000215d442c841e803f002c00093f8803b002c980401b801600042094017801600045aa4015811e05e40c7400d8002002c2098531001a440400190f107ca3d7a006c0010026002c14f840d20e224cc14180f8800317bc00d8605005600041ff81f3080218a431380130bda179c333800d004a22ec08b898d2c3a11b44b2400d8036181431480150802179c2f68667001a000c009802b00020ffc0f280e701c607cc0f690dd0c4e007401380170386007c4b2864d0c8a0084705822f0e264dfc45d8187005d00863228c570c424dfc0108abb19c600c423d84cc803f0ffc0f994031a49005e00d80130c0a00ac00083ff003a18a40f980270802179c2f68667001a000c00b9403240a004200bc01b00060034151801d0026189c015800121ba18141ff81f301ce18a4013824f0bda18540fa86910b02154c128890b048e005a00ec01b0c0a18a420085e70bda199c174800d002600ac00083ff03ca039c07181f303da43740608063003a31fc3769473003e325200ec0010036004c031800d0c0a00ac1ff81e503da437420086290c4e070c00e864d028a2a5200ec00d00361814015800107fe07940f681c302aa000c2008627002a00740d1802f01ee0b0c037401d805a20c2006c01b000618a40098605005600041ff80e70802189c00a800d1ef2128c25082cf08a6109c45d80451be609f4014802f103e007200bc52b0232192a000c0010036100404d8035005a048c00b4035802600ac0008035006e2f0c15180030c4e28fa01ac0130c4e18a400d8401002a175c01b926907b618142f68667050646d413580a5047200d4000c01b000600dc2eb84010c52189c30283ed0056005430a80130bda00040bd92690506199c00895cf05d10006128802d20b2418c82d85ad10c621ac3b087bd073a000443a8ead04d63fba01bc1550056189c01b8003002605ec04d802b0c4e00dc001801b002600e46f98009005e17b40bd85d7080218a4302850f0c9a12cc4b28a5f112900e6313802b000600dc0d1801302f60a8c25b40378006175c00d84010c4e181400a8013005a17b401b818112da1b04324803b1be649f401c809b0c9a048c55c403b93662bec57a8211167100de0018037104a00e600d802d0c4e0fb4015861500263ab482c906320b61a9c1728563073a3fbc3b082a50ff20e040088a5904c2284201bc5ed005a189c015861500262094756906320b60b948eb8fee8063192c01883b305620f847b740318c960f941ef83b31ed900be4229127077245d200dc01b005e00c4016802b0c2a004c3138bc31be600246b28ff91d72425c17290828063000c017801300362f0c01586150c4e1024661817b03d214c40048845224e0ee4172910a805f006c06a802f006200dc15180d50056189c25b4037805606f2018c02f005a0a8c04d80d5054a00c48b5906707ca359483740318bde3b7a017c0d5054a006c2f385ed002600ac31386250c5210240bd802d20b20ab429a84e3045655aca9f806714be3b3a00dce0b272e0054009801b005e35943ee92d51061006e6b292d5003500be3139397002a1854009802f00620b346b282470fba14ac32581f90b021f340bb81f5025100c600a92d4805f005496a81550bde1a44017803125ee00d600a9269013624f2018c6290c7e0af4538402f8d220054980402b9d3a18140188629006a1f5424381550c4e100470593970b324dd40fd8251002a01845d885ef002600ac2f680270f9a0a6c4378775093a06a41478037032200e47288353201100ae0188e0b272e055431385ef00c200545d885990faa121c31495cd1026181401a802b0dee12741238251002600dc27482290f661eec3dc87d110520c3c43687cd002600c400a8061176200e431487d508f207ec0aa86050c5615342c288cb03ee00bc84f90e30a0e430201bc6f70c521f5424384010c0a17bc01b854d0b0a026c14740378b321f32015c8590c4e181400a8013005620c4016837f006e00ec36a87cc80771b7c4b7877512da1a8201bc6d70f9900d6174848700a100c601880350b324dd430282990d6218a401340358062189c01b40318c0a004c3ea83a322aa18a42f688f0805f0a74358402d80163a7c48c811b0c0e189c2f78013046a1704182802f13a200b43ad840112ae55b41418031006a140c0018644806b1784182835529ae2a02018c0132ae64b5c79e402d8236004c2e085ef046a00bc0168b86805f046c314863e805b0c142f09318804f004c2f385ed1bf234ca00ecedf170e25a470a40179dbe04fa005c00b034e06246568017001615b40d380152a9e0a540a385bd009209d40ff8354802f002c2b6801511ed002e0098031003a0a9413e8ff10016005c566400b803a028c01a8409126600c400982a504fa3fc4005800312d230cc2468026803b002c00980030062007401689691866) (q (ReplayFast.packedGroup 4 0x39d4013869f001d001600380130009001e43e8020800b17a40008755004208e43088e8b000e0012000c00325ae1c1c1a1813b002a00a400b91ab0032000200ec49f000714040018497003e057400e8022803f140400f8c33063a0042000c001173d007e153800100160a9493085f102aa553c01a800102aa004c0058c33004a54745664015853a24cc010400b8026002c019875100f600b4386400b806200cc00d849706ce125400f838523a2002c00a401f8036125c0188033003e05540e491ab002634bc0158eac80671a9401087d902f900560208014805f00044e2402d8026059a013d1550389005602388ce801f004c8cc93b30b324d0417c40098036003c00a8009003b48145db82350039003e00a800127e631440018531001e0022011c003001f004c006c0270021002600080150042002430880e90b92003c8bb92e5053a16bc6ea800c8013005400d80010b92003c0948013004614c465780091ac1003e00a80210002004c12881550b9237cc2bc8299046624cc0078f56802b006c24a8759092e00e401080010026497c3ea80030db200cc0c2896d00ca4f1c29c803b0af200f40748e7525ca260467e88a1077e023c00a818f006e00bc016403d92da017c0a2403b804200049dd83a707fe07b439c4039800200f2019c0010065) (ReplayFast.packedGroup 3 0x6c00485310006001c000800527b64b5c009800b0022127c003800500025734009800b000638fc9024005802a00343c18004801b0004010800f11160e8c005801c800b17c40008021001e157c00380130016000c1ff81e5000a38fc24f40058eaa0004002800b000604ec12492d7002648140064015801e222c3aa8e60801f001c00180010026001400587550aa61b3474586350eea18e4017849f1c7e4a9c2474007800200842f886d106ce001c1fb94a70abd001e0008367000617c42f4804a800b0004001800506ce17a42f880210c22012a002c755000a17a42f880210c22)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38909 : (runProg 6 (evenMask 217) (s38909,get4 s38909 0) p38909).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h26 h32 h38 h76 h83 h86 h88 h90 h96 h100 h102 h104 h108 h118
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u19 := (R u83 Z917 83)
  have u22 := (R u86 Z1076 86)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u83 (R u65 Z853 65) 83) 113)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s38909 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3641,Z7221,(R u1 Z3 1)⟩,⟨(R u15 Z759 15),(R Z4904 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 Z2064 104),Z5823,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z2834 127),Z6555,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z165,Z3849,(R Z7533 u88 88),Z165⟩,⟨(R Z1044 u22 22),(R (R (R Z5105 u26 26) u90 90) u100 100),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u108 Z2217 108),Z6027,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3049 127),Z6740,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4216 u100 100),Z7727,(R u104 Z394 104)⟩,⟨(R u32 Z1399 32),Z5287,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2386,Z6159,Z2386,Z2386⟩,⟨(R u118 Z3217 118),Z6878,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u79 Z647 79),Z4680,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1736,(R (R (R Z5544 u26 26) u90 90) u100 100),Z1736,Z1736⟩,⟨Z2594,(R Z6387 u88 88),Z2594,Z2594⟩,⟨Z3380,Z7026,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3682,Z7249,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4935 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2109,Z5850,Z2109,Z2109⟩,⟨(R (R Z2885 u40 40) u54 54),Z6588,(R (R Z2885 u40 40) u54 54),(R (R Z2885 u40 40) u54 54)⟩⟩,⟨⟨(R u65 Z227 65),Z3880,Z7577,(R u65 Z227 65)⟩,⟨(R u86 Z1119 86),(R Z5154 u100 100),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6055,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R Z3097 u44 44),(R Z6779 u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4376 u26 26) u90 90),Z7772,(R u65 Z452 65)⟩,⟨Z1452,Z5307,Z1452,Z1452⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6195,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3249 127),Z6908,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z689,Z4753,Z689,Z689⟩,⟨Z1791,(R (R Z5570 u26 26) u90 90),Z1791,Z1791⟩,⟨Z2656,Z6435,Z2656,Z2656⟩,⟨Z3452,(R Z7085 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3733,Z7291,(R u65 Z65 65)⟩,⟨(R u83 Z960 83),(R Z4989 u76 76),(R u83 Z960 83),(R u83 Z960 83)⟩,⟨Z2142,Z5960,Z2142,Z2142⟩,⟨(R u113 Z2955 113),Z6663,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z284,Z4024,Z7637,Z284⟩,⟨Z1192,Z5216,Z1192,Z1192⟩,⟨Z2342,Z6088,Z2342,Z2342⟩,⟨Z3124,Z6815,Z3124,Z3124⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4448,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1499,Z5439,Z1499,Z1499⟩,⟨(R u49 Z2514 49),Z6231,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3267 63),Z6961,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z717,Z4783,Z717,Z717⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z5610 u100 100),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2691,Z6472,Z2691,Z2691⟩,⟨Z3517,Z7119,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3774,(R Z7508 u88 88),(R u65 Z118 65)⟩,⟨Z988,(R (R Z5059 u26 26) u90 90),Z988,Z988⟩,⟨Z2172,Z5994,Z2172,Z2172⟩,⟨Z3002,Z6720,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z340 79),(R Z4112 u76 76),Z7674,(R u79 Z340 79)⟩,⟨(R (R Z1285 u81 81) u90 90),Z5243,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2360,Z6124,Z2360,Z2360⟩,⟨Z3177,Z6840,Z3177,Z3177⟩⟩,⟨⟨Z576,(R Z4580 u100 100),Z576,Z576⟩,⟨(R u32 (R Z1627 u31 31) 32),(R (R Z5509 u26 26) u90 90),(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨(R u49 Z2543 49),(R Z6350 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3318,Z6991,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4825 u26 26) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1931 38),(R Z5767 u100 100),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2744 113),Z6511,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3589,Z7151,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3647,Z7228,(R u1 Z9 1)⟩,⟨(R u15 Z763 15),(R Z4914 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),Z5828,(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨(R u127 Z2846 127),Z6560,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3861,(R Z7540 u88 88),(R (R Z189 u76 76) u100 100)⟩,⟨(R u86 Z1052 86),(R (R Z5111 u26 26) u90 90),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u108 Z2224 108),Z6032,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3057 127),Z6747,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4244,Z7735,(R u1 Z411 1)⟩,⟨(R u32 Z1411 32),Z5293,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R Z2395 u102 102),Z6175,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3222,(R Z6887 u88 88),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z658 79),Z4700,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1762 u100 100),(R (R (R Z5548 u26 26) u90 90) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2621 113),(R Z6398 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3399,Z7041,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3697,Z7256,(R u1 Z37 1)⟩,⟨(R Z887 u22 22),(R Z4962 u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2115,Z5859,Z2115,Z2115⟩,⟨(R u118 (R u104 Z2899 104) 118),Z6598,(R u118 (R u104 Z2899 104) 118),(R u118 (R u104 Z2899 104) 118)⟩⟩,⟨⟨(R u65 Z238 65),Z3885,Z7593,(R u65 Z238 65)⟩,⟨(R (R u86 Z1123 86) u88 88),Z5168,(R (R u86 Z1123 86) u88 88),(R (R u86 Z1123 86) u88 88)⟩,⟨Z2312,Z6062,Z2312,Z2312⟩,⟨(R u108 Z3105 108),Z6792,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z470,(R (R Z4396 u26 26) u90 90),Z7793,Z470⟩,⟨Z1479,Z5311,Z1479,Z1479⟩,⟨(R (R Z2475 u40 40) u44 44),Z6200,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3253 127),Z6914,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z695,Z4764,Z695,Z695⟩,⟨(R Z1812 u100 100),(R (R Z5575 u26 26) u90 90),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2664,Z6446,Z2664,Z2664⟩,⟨Z3462,(R Z7092 u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3741,Z7450,(R u65 Z69 65)⟩,⟨(R u83 (R Z965 u81 81) 83),(R (R Z5019 u76 76) u100 100),(R u83 (R Z965 u81 81) 83),(R u83 (R Z965 u81 81) 83)⟩,⟨Z2146,Z5970,Z2146,Z2146⟩,⟨Z2965,Z6690,Z2965,Z2965⟩⟩,⟨⟨(R Z295 u102 102),Z4040,Z7643,(R Z295 u102 102)⟩,⟨(R Z1205 u22 22),(R (R Z5222 u26 26) u90 90),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2347,Z6099,Z2347,Z2347⟩,⟨(R u63 Z3139 63),Z6820,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z512,Z4464,Z512,Z512⟩,⟨Z1510,(R Z5470 u100 100),Z1510,Z1510⟩,⟨(R u113 Z2525 113),Z6310,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 (R u32 Z3271 32) 63),Z6972,(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨Z721,Z4807,Z721,Z721⟩,⟨(R u38 Z1875 38),Z5649,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R Z2698 u100 100),Z6482,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3540,Z7125,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3799,(R Z7513 u88 88),(R u65 Z129 65)⟩,⟨(R u83 Z998 83),Z5067,(R u83 Z998 83),(R u83 Z998 83)⟩,⟨(R u108 Z2176 108),Z5999,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3012,Z6725,Z3012,Z3012⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4136 u26 26) u90 90),Z7686,(R u79 Z346 79)⟩,⟨(R (R Z1363 u19 19) u31 31),Z5252,(R (R Z1363 u19 19) u31 31),(R (R Z1363 u19 19) u31 31)⟩,⟨Z2364,Z6132,Z2364,Z2364⟩,⟨(R Z3198 u54 54),Z6847,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R Z587 u44 44),Z4628,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u32 (R Z1631 u31 31) 32),(R (R Z5517 u26 26) u90 90),(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R u49 Z2550 49),(R Z6356 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3325,Z6998,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z746 79),(R Z4864 u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R (R u38 Z1948 38) u40 40) u54 54),(R Z5773 u100 100),(R (R (R u38 Z1948 38) u40 40) u54 54),(R (R (R u38 Z1948 38) u40 40) u54 54)⟩,⟨(R u118 (R u86 Z2788 86) 118),Z6523,(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩,⟨Z3613,Z7169,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3656,Z7234,(R u65 Z20 65)⟩,⟨(R u15 Z767 15),(R Z4920 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 (R Z2081 u100 100) 104),Z5833,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u127 Z2852 127),Z6570,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z194,Z3868,(R Z7553 u88 88),Z194⟩,⟨Z1063,Z5120,Z1063,Z1063⟩,⟨(R u108 Z2269 108),Z6042,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3071,Z6753,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z434 65),(R Z4332 u100 100),Z7745,(R u65 Z434 65)⟩,⟨Z1429,Z5297,Z1429,Z1429⟩,⟨(R Z2399 u102 102),Z6184,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3233 63),Z6895,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z671,Z4724,Z671,Z671⟩,⟨Z1774,(R (R Z5560 u26 26) u90 90),Z1774,Z1774⟩,⟨(R u113 Z2632 113),Z6410,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3418,Z7047,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3704,Z7268,(R u1 Z41 1)⟩,⟨(R u86 Z903 86),(R (R (R Z4972 u26 26) u76 76) u90 90),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z2125,Z5869,Z2125,Z2125⟩,⟨(R u49 Z2930 49),Z6608,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u38 Z251 38),Z3980,Z7601,(R u38 Z251 38)⟩,⟨(R (R Z1155 u19 19) u31 31),Z5177,(R (R Z1155 u19 19) u31 31),(R (R Z1155 u19 19) u31 31)⟩,⟨Z2327,Z6067,Z2327,Z2327⟩,⟨Z3110,(R Z6796 u88 88),Z3110,Z3110⟩⟩,⟨⟨(R Z482 u26 26),(R (R Z4412 u26 26) u90 90),Z7812,(R Z482 u26 26)⟩,⟨Z1490,(R (R (R Z5421 u26 26) u90 90) u100 100),Z1490,Z1490⟩,⟨(R u108 (R u104 Z2491 104) 108),Z6211,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨(R u127 Z3258 127),(R Z6948 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z703,(R (R Z4770 u26 26) u90 90),Z703,Z703⟩,⟨Z1817,(R (R Z5579 u26 26) u90 90),Z1817,Z1817⟩,⟨Z2668,Z6458,Z2668,Z2668⟩,⟨Z3467,Z7108,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z88,Z3759,(R Z7497 u88 88),Z88⟩,⟨Z970,(R Z5041 u76 76),Z970,Z970⟩,⟨Z2156,Z5982,Z2156,Z2156⟩,⟨(R Z2987 u26 26),Z6700,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4064 u76 76),Z7649,(R u15 Z309 15)⟩,⟨(R Z1259 u26 26),(R (R Z5228 u26 26) u90 90),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2351,Z6104,Z2351,Z2351⟩,⟨(R u127 Z3153 127),Z6828,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4496,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1536,Z5491,Z1536,Z1536⟩,⟨(R u113 Z2530 113),Z6315,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3291 127),Z6978,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z4816 u26 26) u90 90) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1911,Z5681,Z1911,Z1911⟩,⟨(R u49 Z2719 49),Z6494,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3553,Z7133,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z150,Z3828,(R Z7519 u88 88),Z150⟩,⟨(R u83 Z1005 83),Z5071,(R u83 Z1005 83),(R u83 Z1005 83)⟩,⟨Z2180,Z6008,Z2180,Z2180⟩,⟨(R Z3016 u90 90),Z6731,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R Z375 u40 40),Z4172,Z7694,(R Z375 u40 40)⟩,⟨Z1371,(R Z5271 u100 100),Z1371,Z1371⟩,⟨(R u38 Z2368 38),Z6138,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R Z3202 u54 54),Z6855,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨Z618,Z4644,Z618,Z618⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5522 u26 26) u90 90) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2570 113),(R Z6366 u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3352,Z7006,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z750 79),Z4879,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2001 u40 40),(R Z5783 u100 100),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u118 (R u86 Z2797 86) 118),Z6536,(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩,⟨Z3617,(R Z7204 u88 88),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3670,Z7240,(R u65 Z25 65)⟩,⟨(R u79 Z793 79),(R Z4930 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2104,Z5843,Z2104,Z2104⟩,⟨(R Z2881 u54 54),Z6579,(R Z2881 u54 54),(R Z2881 u54 54)⟩⟩,⟨⟨(R u1 Z213 1),Z3876,(R Z7563 u88 88),(R u1 Z213 1)⟩,⟨(R u118 (R u86 Z1109 86) 118),(R Z5150 u100 100),(R u118 (R u86 Z1109 86) 118),(R u118 (R u86 Z1109 86) 118)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z6048 u88 88),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R Z3092 u44 44),Z6758,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z446 65),Z4352,Z7758,(R u65 Z446 65)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5302,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6190,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3239 63),(R Z6903 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z682,(R (R (R Z4737 u26 26) u76 76) u90 90),Z682,Z682⟩,⟨Z1786,(R (R Z5565 u26 26) u90 90),Z1786,Z1786⟩,⟨(R u113 (R u83 Z2636 83) 113),Z6416,(R u113 (R u83 Z2636 83) 113),(R u113 (R u83 Z2636 83) 113)⟩,⟨Z3434,Z7071,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3719,Z7280,(R u1 Z45 1)⟩,⟨(R u83 Z950 83),(R (R (R Z4977 u26 26) u76 76) u90 90),(R u83 Z950 83),(R u83 Z950 83)⟩,⟨Z2134,Z5955,Z2134,Z2134⟩,⟨(R u113 Z2946 113),Z6620,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z3996 u26 26) u90 90),Z7629,(R Z268 u22 22)⟩,⟨(R Z1179 u88 88),Z5190,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2338,Z6072,Z2338,Z2338⟩,⟨(R u108 Z3114 108),(R Z6802 u88 88),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z492,(R (R Z4420 u26 26) u90 90),Z7839,Z492⟩,⟨Z1494,(R (R Z5428 u26 26) u90 90),Z1494,Z1494⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6220,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨(R u127 Z3263 127),(R Z6953 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z712,Z4778,Z712,Z712⟩,⟨Z1834,(R (R Z5583 u26 26) u90 90),Z1834,Z1834⟩,⟨Z2672,Z6463,Z2672,Z2672⟩,⟨Z3493,Z7114,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3763,(R Z7502 u88 88),(R u1 Z103 1)⟩,⟨Z984,(R Z5053 u76 76),Z984,Z984⟩,⟨(R u108 Z2166 108),Z5988,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z2991 u26 26),Z6713,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4092 u76 76),Z7659,(R u79 Z328 79)⟩,⟨Z1277,(R (R Z5232 u26 26) u90 90),Z1277,Z1277⟩,⟨(R u38 Z2356 38),(R Z6116 u88 88),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3164 127),Z6835,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4564 u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5503,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2535 113),Z6335,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3296 127),Z6984,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4821 u26 26) u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1920 u102 102),(R Z5762 u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6499,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3572,Z7142,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z160,Z3832,(R Z7525 u88 88),Z160⟩,⟨Z1012,Z5099,Z1012,Z1012⟩,⟨Z2189,Z6018,Z2189,Z2189⟩,⟨(R u63 Z3024 63),Z6736,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z379 u40 40),Z4196,Z7708,(R Z379 u40 40)⟩,⟨(R u83 Z1382 83),(R Z5275 u100 100),(R u83 Z1382 83),(R u83 Z1382 83)⟩,⟨Z2378,Z6148,Z2378,Z2378⟩,⟨(R u118 Z3211 118),Z6862,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u15 Z633 15),Z4664,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5529 u26 26) u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u118 (R u113 Z2574 113) 118),(R Z6372 u88 88),(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3359,Z7013,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z754 79),Z4891,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 Z2007 104),Z5817,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z2815 63),Z6546,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3632,(R Z7211 u88 88),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,Z7224,(R u1 Z5 1)⟩,⟨(R u15 Z760 15),(R (R (R Z4907 u26 26) u76 76) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z2065 104),Z5824,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z2837 127),Z6556,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z173,Z3854,(R Z7535 u88 88),Z173⟩,⟨(R Z1046 u22 22),(R (R Z5107 u26 26) u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u108 Z2218 108),Z6028,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3050 127),Z6742,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u104 Z397 104),Z4224,Z7729,(R u104 Z397 104)⟩,⟨(R u32 Z1400 32),Z5288,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2387,Z6160,Z2387,Z2387⟩,⟨(R u118 Z3218 118),Z6880,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u79 Z648 79),Z4684,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R (R Z5545 u26 26) u90 90) u100 100),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2595 49),(R Z6388 u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3392,Z7031,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3683,Z7251,(R (R u65 Z34 65) u81 81)⟩,⟨Z864,(R Z4936 u76 76),Z864,Z864⟩,⟨Z2110,Z5851,Z2110,Z2110⟩,⟨(R u118 Z2886 118),Z6590,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u65 Z232 65),Z3881,Z7587,(R u65 Z232 65)⟩,⟨(R u118 (R u86 Z1120 86) 118),(R Z5155 u100 100),(R u118 (R u86 Z1120 86) 118),(R u118 (R u86 Z1120 86) 118)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6056,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3099,Z6783,Z3099,Z3099⟩⟩,⟨⟨Z455,(R (R (R Z4384 u26 26) u90 90) u100 100),Z7773,Z455⟩,⟨(R Z1470 u31 31),Z5308,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6196,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3250 127),Z6909,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z690,(R (R Z4754 u26 26) u90 90),Z690,Z690⟩,⟨Z1808,(R (R Z5571 u26 26) u90 90),Z1808,Z1808⟩,⟨Z2657,Z6436,Z2657,Z2657⟩,⟨Z3456,(R Z7086 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3735,(R Z7401 u88 88),(R u65 Z66 65)⟩,⟨(R u83 Z961 83),(R Z5001 u76 76),(R u83 Z961 83),(R u83 Z961 83)⟩,⟨Z2143,Z5962,Z2143,Z2143⟩,⟨(R u113 Z2956 113),Z6664,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u86 Z285 86),Z4028,Z7639,(R u86 Z285 86)⟩,⟨(R u32 Z1199 32),Z5218,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z2343,Z6090,Z2343,Z2343⟩,⟨(R u63 Z3127 63),Z6817,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4452,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1500,(R Z5466 u100 100),Z1500,Z1500⟩,⟨(R u49 Z2515 49),Z6232,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 (R u32 Z3268 32) 63),Z6965,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨Z718,(R (R Z4799 u26 26) u90 90),Z718,Z718⟩,⟨Z1871,(R Z5615 u100 100),Z1871,Z1871⟩,⟨(R Z2694 u100 100),Z6478,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3521,Z7120,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),Z3793,(R Z7509 u88 88),(R u83 (R u65 Z126 65) 83)⟩,⟨Z989,(R Z5063 u100 100),Z989,Z989⟩,⟨(R u108 Z2173 108),Z5995,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3003,Z6721,Z3003,Z3003⟩⟩,⟨⟨(R u79 Z341 79),(R Z4116 u76 76),Z7677,(R u79 Z341 79)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5245,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2361,Z6128,Z2361,Z2361⟩,⟨Z3184,Z6842,Z3184,Z3184⟩⟩,⟨⟨Z579,(R Z4584 u100 100),Z579,Z579⟩,⟨(R u32 (R Z1628 u31 31) 32),(R (R (R Z5511 u26 26) u90 90) u100 100),(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨(R u49 Z2544 49),(R Z6352 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3320,Z6992,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z743 79),(R Z4860 u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1933 38),(R Z5770 u100 100),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2745 113),Z6519,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3591,Z7159,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3649,Z7229,(R u1 Z12 1)⟩,⟨(R u32 (R u15 Z764 15) 32),(R Z4916 u76 76),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),Z5829,(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R u127 Z2847 127),Z6566,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3863,(R Z7542 u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨(R u86 Z1053 86),(R (R Z5112 u26 26) u90 90),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u108 Z2225 108),Z6034,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3061 127),Z6749,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4316 u26 26) u90 90),Z7737,(R u1 Z414 1)⟩,⟨(R u32 Z1412 32),Z5294,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R Z2396 u102 102),(R Z6178 u88 88),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u118 Z3223 118),Z6889,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨(R u79 Z659 79),Z4704,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1763 u102 102),(R (R (R Z5549 u26 26) u90 90) u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2622 113),(R Z6399 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3412,Z7042,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3699,Z7259,(R u1 Z38 1)⟩,⟨(R Z888 u26 26),(R (R (R Z4966 u26 26) u76 76) u90 90),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2116,Z5863,Z2116,Z2116⟩,⟨Z2912,Z6599,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z239 65),Z3886,Z7594,(R u65 Z239 65)⟩,⟨Z1129,Z5173,Z1129,Z1129⟩,⟨Z2318,Z6063,Z2318,Z2318⟩,⟨(R u108 Z3107 108),(R Z6793 u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z472,(R (R Z4400 u26 26) u90 90),Z7795,Z472⟩,⟨Z1480,Z5312,Z1480,Z1480⟩,⟨(R Z2477 u44 44),Z6202,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3254 127),Z6916,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z696,Z4765,Z696,Z696⟩,⟨(R Z1813 u100 100),(R (R Z5576 u26 26) u90 90),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2665,Z6454,Z2665,Z2665⟩,⟨Z3463,(R Z7094 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3747,Z7458,(R u65 Z70 65)⟩,⟨(R u83 (R Z966 u81 81) 83),(R Z5029 u76 76),(R u83 (R Z966 u81 81) 83),(R u83 (R Z966 u81 81) 83)⟩,⟨Z2153,(R Z5975 u88 88),Z2153,Z2153⟩,⟨Z2966,Z6691,Z2966,Z2966⟩⟩,⟨⟨Z300,Z4044,Z7644,Z300⟩,⟨Z1235,(R (R Z5223 u26 26) u90 90),Z1235,Z1235⟩,⟨Z2348,Z6100,Z2348,Z2348⟩,⟨(R u63 Z3140 63),Z6823,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4476 u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u32 Z1516 32),(R Z5471 u100 100),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2526 113),Z6311,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3272 63),Z6973,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z722,Z4809,Z722,Z722⟩,⟨(R u38 Z1879 38),Z5651,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R Z2699 u100 100),Z6483,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3542,Z7127,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z3800,(R Z7514 u88 88),(R u83 (R u65 Z130 65) 83)⟩,⟨(R u83 Z999 83),Z5068,(R u83 Z999 83),(R u83 Z999 83)⟩,⟨(R u108 Z2177 108),Z6000,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z3013 u90 90),Z6727,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z349,Z4140,Z7688,Z349⟩,⟨(R (R Z1366 u19 19) u31 31),Z5257,(R (R Z1366 u19 19) u31 31),(R (R Z1366 u19 19) u31 31)⟩,⟨(R u38 Z2365 38),Z6134,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R Z3199 u54 54),Z6848,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R Z588 u44 44),Z4632,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1659,(R (R Z5518 u26 26) u90 90),Z1659,Z1659⟩,⟨(R u49 Z2551 49),(R Z6362 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3327,Z7000,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z747 79),(R Z4865 u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R (R u38 Z1950 38) u40 40) u54 54),(R Z5774 u100 100),(R (R (R u38 Z1950 38) u40 40) u54 54),(R (R (R u38 Z1950 38) u40 40) u54 54)⟩,⟨(R u118 Z2790 118),Z6531,(R u118 Z2790 118),(R u118 Z2790 118)⟩,⟨Z3614,Z7171,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3661,Z7235,(R u65 Z21 65)⟩,⟨(R u32 (R u15 Z768 15) 32),(R (R (R Z4923 u26 26) u76 76) u90 90),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),Z5834,(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨Z2855,Z6571,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z200 1),Z3873,(R Z7554 u88 88),(R u1 Z200 1)⟩,⟨(R Z1075 u81 81),Z5124,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u108 Z2271 108),Z6043,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3073,Z6754,Z3073,Z3073⟩⟩,⟨⟨(R u65 Z437 65),Z4340,Z7747,(R u65 Z437 65)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z5298,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R Z2400 u102 102),Z6186,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3234 63),Z6897,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z676,Z4732,Z676,Z676⟩,⟨Z1782,(R (R Z5561 u26 26) u90 90),Z1782,Z1782⟩,⟨(R u113 (R u83 Z2633 83) 113),Z6411,(R u113 (R u83 Z2633 83) 113),(R u113 (R u83 Z2633 83) 113)⟩,⟨Z3420,Z7049,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3706,Z7269,(R u1 Z42 1)⟩,⟨(R (R Z914 u81 81) u90 90),(R (R (R Z4974 u26 26) u76 76) u90 90),(R (R Z914 u81 81) u90 90),(R (R Z914 u81 81) u90 90)⟩,⟨Z2130,Z5870,Z2130,Z2130⟩,⟨(R u49 Z2932 49),Z6615,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u38 Z256 38),Z3984,Z7604,(R u38 Z256 38)⟩,⟨(R u83 Z1167 83),Z5183,(R u83 Z1167 83),(R u83 Z1167 83)⟩,⟨Z2329,Z6068,Z2329,Z2329⟩,⟨(R u108 Z3111 108),(R Z6797 u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4413 u26 26) u90 90),Z7814,(R Z483 u26 26)⟩,⟨Z1491,(R (R Z5424 u26 26) u90 90),Z1491,Z1491⟩,⟨(R u104 Z2494 104),Z6212,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3259 127),(R Z6949 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z706,(R Z4774 u100 100),Z706,Z706⟩,⟨Z1821,(R (R Z5580 u26 26) u90 90),Z1821,Z1821⟩,⟨Z2669,Z6459,Z2669,Z2669⟩,⟨Z3488,Z7109,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3760,(R Z7498 u88 88),(R u1 Z89 1)⟩,⟨Z981,(R Z5047 u76 76),Z981,Z981⟩,⟨(R u108 Z2163 108),Z5983,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R Z2988 u26 26),Z6706,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u15 Z315 15),(R (R (R Z4068 u26 26) u76 76) u90 90),Z7651,(R u15 Z315 15)⟩,⟨(R Z1260 u26 26),(R (R Z5229 u26 26) u90 90),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2352,Z6112,Z2352,Z2352⟩,⟨(R u127 Z3154 127),Z6829,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4500,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u86 Z1546 86),Z5495,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2531 113),Z6318,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3292 127),Z6979,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4818 u26 26) u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1912,Z5683,Z1912,Z1912⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6495,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3557,Z7134,Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z152,Z3829,(R Z7521 u88 88),Z152⟩,⟨(R u83 Z1006 83),Z5072,(R u83 Z1006 83),(R u83 Z1006 83)⟩,⟨Z2181,Z6014,Z2181,Z2181⟩,⟨(R Z3017 u90 90),Z6733,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R Z376 u40 40),Z4176,Z7696,(R Z376 u40 40)⟩,⟨(R u83 Z1375 83),(R Z5272 u100 100),(R u83 Z1375 83),(R u83 Z1375 83)⟩,⟨Z2371,Z6139,Z2371,Z2371⟩,⟨(R Z3203 u54 54),Z6857,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u15 Z621 15),Z4648,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5525 u26 26) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2571 113),(R Z6367 u88 88),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3353,Z7008,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z751 79),Z4883,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2002 u40 40),(R Z5785 u100 100),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u118 (R Z2800 u102 102) 118),Z6538,(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩,⟨Z3618,(R Z7205 u88 88),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3672,Z7244,(R u65 Z27 65)⟩,⟨(R (R Z810 u76 76) u96 96),(R Z4932 u76 76),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z2105,Z5846,Z2105,Z2105⟩,⟨(R (R Z2882 u40 40) u54 54),Z6580,(R (R Z2882 u40 40) u54 54),(R (R Z2882 u40 40) u54 54)⟩⟩,⟨⟨(R u65 Z221 65),Z3877,(R Z7565 u88 88),(R u65 Z221 65)⟩,⟨(R u86 Z1110 86),(R Z5151 u100 100),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6050,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨(R Z3094 u44 44),Z6760,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z447 65),Z4356,Z7763,(R u65 Z447 65)⟩,⟨(R (R Z1445 u76 76) u96 96),Z5303,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6191,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3241 63),Z6905,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z683,(R Z4744 u76 76),Z683,Z683⟩,⟨Z1787,(R (R Z5567 u26 26) u90 90),Z1787,Z1787⟩,⟨Z2647,Z6418,Z2647,Z2647⟩,⟨Z3436,Z7078,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3721,Z7282,(R u65 Z62 65)⟩,⟨(R u83 Z951 83),(R (R (R Z4978 u26 26) u76 76) u90 90),(R u83 Z951 83),(R u83 Z951 83)⟩,⟨Z2135,Z5956,Z2135,Z2135⟩,⟨(R u113 Z2947 113),Z6627,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z275,Z4000,Z7631,Z275⟩,⟨(R u32 Z1187 32),(R (R Z5208 u26 26) u90 90),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2339,Z6079,Z2339,Z2339⟩,⟨(R u108 Z3116 108),(R Z6803 u88 88),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z503,Z4424,Z7841,Z503⟩,⟨Z1495,(R (R Z5429 u26 26) u90 90),Z1495,Z1495⟩,⟨(R u49 Z2509 49),Z6222,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3264,(R Z6955 u88 88),Z3264,Z3264⟩⟩,⟨⟨Z714,Z4779,Z714,Z714⟩,⟨(R (R Z1839 u40 40) u44 44),(R (R Z5584 u26 26) u90 90),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2673,Z6464,Z2673,Z2673⟩,⟨Z3495,Z7115,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3764,(R Z7503 u88 88),(R u65 Z115 65)⟩,⟨Z985,(R Z5054 u76 76),Z985,Z985⟩,⟨Z2167,Z5990,Z2167,Z2167⟩,⟨Z2992,Z6714,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z331 79),(R Z4100 u76 76),Z7663,(R u79 Z331 79)⟩,⟨Z1280,(R (R Z5233 u26 26) u90 90),Z1280,Z1280⟩,⟨(R u38 Z2357 38),Z6119,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3165 127),Z6836,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4568 u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5504,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2537 113),Z6336,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3298 127),Z6986,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4822 u26 26) u90 90),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1922 u102 102),(R Z5763 u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2738 113),Z6500,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3575,Z7144,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z161,Z3842,(R Z7527 u88 88),Z161⟩,⟨Z1016,Z5100,Z1016,Z1016⟩,⟨(R Z2211 u44 44),Z6019,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3025 63),Z6737,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4200 u26 26) u90 90),Z7711,(R u104 Z383 104)⟩,⟨(R u83 Z1387 83),(R Z5276 u100 100),(R u83 Z1387 83),(R u83 Z1387 83)⟩,⟨Z2380,Z6155,Z2380,Z2380⟩,⟨(R u118 Z3212 118),Z6870,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u15 Z634 15),Z4668,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5530 u26 26) u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2575 113),(R Z6379 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3375,Z7015,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z755 79),Z4894,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 Z2009 104),Z5818,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z2820 63),Z6547,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3633,(R Z7212 u88 88),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3644,Z7226,(R u1 Z7 1)⟩,⟨(R u32 (R u15 Z761 15) 32),(R Z4909 u76 76),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u104 Z2066 104),Z5826,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z2840 127),Z6558,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z179,Z3858,(R Z7536 u88 88),Z179⟩,⟨(R Z1048 u22 22),(R (R Z5108 u26 26) u90 90),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u108 Z2219 108),Z6030,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3051 127),Z6744,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z400 u88 88),Z4232,Z7731,(R Z400 u88 88)⟩,⟨(R u32 Z1401 32),Z5291,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2390,Z6166,Z2390,Z2390⟩,⟨(R u118 Z3220 118),Z6882,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u79 Z656 79),Z4688,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R (R Z5546 u26 26) u90 90) u100 100),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2596 49),(R Z6390 u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3395,Z7033,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z35,Z3684,Z7253,Z35⟩,⟨(R (R Z885 u22 22) u26 26),(R (R (R Z4952 u26 26) u76 76) u90 90),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2112,Z5853,Z2112,Z2112⟩,⟨(R u118 (R u104 Z2888 104) 118),Z6591,(R u118 (R u104 Z2888 104) 118),(R u118 (R u104 Z2888 104) 118)⟩⟩,⟨⟨(R u65 Z233 65),Z3882,Z7589,(R u65 Z233 65)⟩,⟨(R u118 (R u86 Z1121 86) 118),(R Z5156 u100 100),(R u118 (R u86 Z1121 86) 118),(R u118 (R u86 Z1121 86) 118)⟩,⟨Z2295,Z6059,Z2295,Z2295⟩,⟨(R u108 Z3100 108),Z6784,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z459,(R (R Z4389 u26 26) u90 90),Z7783,Z459⟩,⟨(R Z1471 u31 31),Z5309,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6198,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3251 127),Z6911,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z691,Z4756,Z691,Z691⟩,⟨Z1809,(R (R Z5572 u26 26) u90 90),Z1809,Z1809⟩,⟨Z2658,Z6438,Z2658,Z2658⟩,⟨Z3458,(R Z7089 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3737,Z7444,(R u65 Z67 65)⟩,⟨(R u83 Z963 83),(R (R Z5014 u76 76) u100 100),(R u83 Z963 83),(R u83 Z963 83)⟩,⟨Z2144,Z5963,Z2144,Z2144⟩,⟨(R u113 Z2958 113),Z6670,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u86 Z287 86),Z4032,Z7640,(R u86 Z287 86)⟩,⟨(R u32 Z1200 32),Z5219,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2344,Z6091,Z2344,Z2344⟩,⟨(R u63 Z3128 63),Z6818,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z510 u90 90),Z4456,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u32 Z1503 32),(R Z5467 u100 100),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u49 Z2518 49),(R Z6295 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3269 63),Z6970,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z719,(R Z4803 u100 100),Z719,Z719⟩,⟨(R u38 Z1873 38),Z5643,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2696 u100 100),Z6479,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3524,Z7122,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3794,(R Z7511 u88 88),(R u65 Z127 65)⟩,⟨Z990,Z5065,Z990,Z990⟩,⟨(R u108 Z2174 108),Z5996,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3005,Z6722,Z3005,Z3005⟩⟩,⟨⟨(R u79 Z343 79),(R Z4120 u76 76),Z7682,(R u79 Z343 79)⟩,⟨(R Z1287 u81 81),(R Z5248 u100 100),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u38 Z2362 38),Z6130,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3190,Z6844,Z3190,Z3190⟩⟩,⟨⟨Z582,(R Z4588 u100 100),Z582,Z582⟩,⟨(R u32 (R Z1629 u31 31) 32),(R (R Z5514 u26 26) u90 90),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u49 Z2545 49),(R Z6354 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3323,Z6995,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z744 79),(R Z4861 u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1942 38),(R Z5771 u100 100),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u118 Z2781 118),Z6520,(R u118 Z2781 118),(R u118 Z2781 118)⟩,⟨Z3595,Z7162,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3651,Z7230,(R u1 Z18 1)⟩,⟨(R u15 Z765 15),(R Z4917 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),Z5830,(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u127 Z2849 127),Z6567,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3864,(R Z7543 u88 88),(R (R Z192 u76 76) u100 100)⟩,⟨(R u86 Z1057 86),(R (R Z5113 u26 26) u90 90),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2229,Z6035,Z2229,Z2229⟩,⟨(R u127 Z3062 127),(R Z6750 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4320,Z7740,(R u1 Z415 1)⟩,⟨(R u32 Z1413 32),Z5295,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2397,(R Z6179 u88 88),Z2397,Z2397⟩,⟨Z3226,Z6890,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z660 79),Z4708,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1765,(R (R (R Z5550 u26 26) u90 90) u100 100),Z1765,Z1765⟩,⟨(R u113 Z2623 113),(R Z6400 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3413,Z7043,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3701,Z7262,(R u1 Z39 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R (R Z4967 u26 26) u76 76) u90 90),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2121,Z5864,Z2121,Z2121⟩,⟨(R u49 Z2920 49),Z6600,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z244,(R (R Z3918 u26 26) u90 90),Z7596,Z244⟩,⟨(R Z1153 u31 31),Z5174,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2319,Z6064,Z2319,Z2319⟩,⟨Z3108,(R Z6794 u88 88),Z3108,Z3108⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4404 u26 26) u90 90),Z7804,(R Z480 u26 26)⟩,⟨Z1482,(R (R Z5418 u26 26) u90 90),Z1482,Z1482⟩,⟨(R Z2478 u40 40),Z6203,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3256 127),Z6940,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z697,Z4767,Z697,Z697⟩,⟨(R Z1814 u100 100),(R (R Z5577 u26 26) u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2666,Z6455,Z2666,Z2666⟩,⟨Z3464,Z7106,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,(R Z7490 u88 88),(R u65 Z71 65)⟩,⟨(R u83 (R Z967 u81 81) 83),(R Z5039 u76 76),(R u83 (R Z967 u81 81) 83),(R u83 (R Z967 u81 81) 83)⟩,⟨Z2154,(R Z5976 u88 88),Z2154,Z2154⟩,⟨Z2976,Z6692,Z2976,Z2976⟩⟩,⟨⟨(R u15 Z302 15),(R Z4052 u76 76),Z7646,(R u15 Z302 15)⟩,⟨Z1254,(R (R (R Z5225 u26 26) u90 90) u100 100),Z1254,Z1254⟩,⟨Z2349,Z6102,Z2349,Z2349⟩,⟨(R u127 Z3151 127),Z6825,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4484,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u86 Z1534 86),(R Z5472 u100 100),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2527 113),Z6312,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 (R u32 Z3273 32) 63),Z6974,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨Z723,Z4810,Z723,Z723⟩,⟨Z1891,(R Z5665 u100 100),Z1891,Z1891⟩,⟨Z2700,Z6490,Z2700,Z2700⟩,⟨Z3546,Z7128,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z141,Z3823,(R Z7516 u88 88),Z141⟩,⟨(R u83 Z1000 83),Z5069,(R u83 Z1000 83),(R u83 Z1000 83)⟩,⟨(R u108 Z2178 108),Z6006,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z3014 u90 90),Z6728,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z353,(R Z4152 u100 100),Z7689,Z353⟩,⟨(R u83 Z1369 83),(R Z5269 u100 100),(R u83 Z1369 83),(R u83 Z1369 83)⟩,⟨(R u38 Z2366 38),Z6135,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3200,Z6852,Z3200,Z3200⟩⟩,⟨⟨(R Z590 u44 44),Z4636,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5519 u26 26) u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z6363 u88 88),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3335,Z7001,Z3335,Z3335⟩⟩,⟨⟨(R u79 Z748 79),Z4876,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1977,(R Z5775 u100 100),Z1977,Z1977⟩,⟨(R u118 (R u86 Z2792 86) 118),Z6534,(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩,⟨Z3615,(R Z7202 u88 88),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3663,Z7237,(R u65 Z23 65)⟩,⟨(R u79 Z786 79),(R Z4924 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2083,Z5839,Z2083,Z2083⟩,⟨Z2859,Z6572,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z201 1),Z3874,(R Z7556 u88 88),(R u1 Z201 1)⟩,⟨(R u86 Z1107 86),Z5131,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u108 Z2274 108),(R Z6046 u88 88),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3082,Z6755,Z3082,Z3082⟩⟩,⟨⟨(R u65 Z440 65),Z4344,Z7755,(R u65 Z440 65)⟩,⟨(R (R Z1442 u90 90) u96 96),Z5299,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2401,Z6187,Z2401,Z2401⟩,⟨(R u63 Z3235 63),Z6898,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z677,(R Z4733 u76 76),Z677,Z677⟩,⟨Z1783,(R (R Z5562 u26 26) u90 90),Z1783,Z1783⟩,⟨(R u113 Z2634 113),Z6412,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3432,Z7050,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3716,Z7271,(R u1 Z43 1)⟩,⟨(R u83 Z948 83),(R (R (R Z4975 u26 26) u76 76) u90 90),(R u83 Z948 83),(R u83 Z948 83)⟩,⟨Z2131,Z5872,Z2131,Z2131⟩,⟨(R u113 Z2940 113),Z6616,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u38 Z260 38),Z3992,Z7606,(R u38 Z260 38)⟩,⟨(R u83 Z1168 83),Z5186,(R u83 Z1168 83),(R u83 Z1168 83)⟩,⟨Z2330,Z6070,Z2330,Z2330⟩,⟨Z3112,(R Z6798 u88 88),Z3112,Z3112⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4415 u26 26) u90 90),Z7816,(R Z484 u26 26)⟩,⟨Z1492,(R (R Z5426 u26 26) u90 90),Z1492,Z1492⟩,⟨(R u104 Z2495 104),Z6218,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3260 127),(R Z6950 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z708,Z4776,Z708,Z708⟩,⟨Z1822,(R (R Z5581 u26 26) u90 90),Z1822,Z1822⟩,⟨Z2670,Z6460,Z2670,Z2670⟩,⟨Z3489,Z7110,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3761,(R Z7500 u88 88),(R u1 Z92 1)⟩,⟨Z982,(R Z5050 u76 76),Z982,Z982⟩,⟨(R u108 Z2164 108),Z5984,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z2989 u26 26),Z6707,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4072 u76 76),Z7656,(R u15 Z318 15)⟩,⟨Z1273,(R (R Z5230 u26 26) u90 90),Z1273,Z1273⟩,⟨(R u38 Z2353 38),(R Z6114 u88 88),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3162 127),Z6830,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4512,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1549 u90 90) u96 96),Z5496,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2532 113),Z6319,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3293 127),Z6981,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4819 u26 26) u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1918 u102 102),Z5692,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6496,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3560,Z7136,Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z158,Z3830,(R Z7522 u88 88),Z158⟩,⟨Z1010,(R (R Z5088 u26 26) u90 90),Z1010,Z1010⟩,⟨Z2182,Z6015,Z2182,Z2182⟩,⟨Z3018,(R Z6734 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R Z377 u40 40),Z4184,Z7701,(R Z377 u40 40)⟩,⟨(R u83 Z1376 83),(R Z5273 u100 100),(R u83 Z1376 83),(R u83 Z1376 83)⟩,⟨Z2375,Z6140,Z2375,Z2375⟩,⟨(R u118 Z3208 118),Z6859,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u15 Z622 15),Z4656,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5526 u26 26) u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6368 u88 88),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3355,Z7010,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z752 79),Z4885,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 Z2004 104),(R Z5786 u100 100),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2806,Z6539,Z2806,Z2806⟩,⟨Z3619,(R Z7206 u88 88),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3675,Z7245,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4933 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2107,Z5847,Z2107,Z2107⟩,⟨(R (R Z2883 u40 40) u54 54),Z6586,(R (R Z2883 u40 40) u54 54),(R (R Z2883 u40 40) u54 54)⟩⟩,⟨⟨(R u65 Z225 65),Z3878,Z7568,(R u65 Z225 65)⟩,⟨(R u118 (R u86 Z1111 86) 118),(R Z5152 u100 100),(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6052,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨(R Z3095 u44 44),Z6761,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u65 Z449 65),Z4360,Z7765,(R u65 Z449 65)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z5304,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6192,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 (R Z3247 u31 31) 63),Z6906,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨Z684,(R Z4747 u76 76),Z684,Z684⟩,⟨Z1788,(R (R Z5568 u26 26) u90 90),Z1788,Z1788⟩,⟨Z2653,Z6426,Z2653,Z2653⟩,⟨Z3437,(R Z7083 u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3722,Z7287,(R u65 Z63 65)⟩,⟨(R u83 Z952 83),(R (R Z4981 u76 76) u100 100),(R u83 Z952 83),(R u83 Z952 83)⟩,⟨Z2136,Z5958,Z2136,Z2136⟩,⟨(R u113 Z2952 113),Z6659,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u86 Z276 86),(R Z4012 u100 100),Z7633,(R u86 Z276 86)⟩,⟨(R u32 Z1190 32),(R Z5212 u100 100),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2340,Z6080,Z2340,Z2340⟩,⟨(R u108 Z3117 108),(R Z6805 u88 88),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4432 u100 100),Z7850,(R (R Z506 u76 76) u90 90)⟩,⟨Z1496,(R (R Z5430 u26 26) u90 90),Z1496,Z1496⟩,⟨(R u49 Z2510 49),Z6223,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3265 63),(R Z6956 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z715,Z4780,Z715,Z715⟩,⟨(R (R Z1840 u40 40) u44 44),(R (R Z5585 u26 26) u90 90),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2682,Z6470,Z2682,Z2682⟩,⟨Z3496,Z7117,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3765,(R Z7504 u88 88),(R u65 Z116 65)⟩,⟨Z986,(R Z5055 u76 76),Z986,Z986⟩,⟨Z2168,Z5991,Z2168,Z2168⟩,⟨Z2994,(R Z6717 u88 88),Z2994,Z2994⟩⟩,⟨⟨(R u79 Z334 79),(R Z4104 u76 76),Z7664,(R u79 Z334 79)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z5234 u26 26) u90 90),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2358,Z6120,Z2358,Z2358⟩,⟨(R u127 Z3166 127),Z6838,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z567,(R Z4572 u100 100),Z567,Z567⟩,⟨(R u32 Z1617 32),Z5505,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6338,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R Z3316 u96 96),Z6988,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4823 u26 26) u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1923,(R Z5764 u100 100),Z1923,Z1923⟩,⟨(R u113 Z2739 113),Z6503,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3578,Z7146,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z162,Z3847,(R Z7528 u88 88),Z162⟩,⟨(R Z1022 u88 88),(R (R Z5102 u26 26) u90 90),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R Z2212 u44 44),Z6020,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3037 63),Z6738,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4213 u100 100),Z7719,(R u104 Z386 104)⟩,⟨Z1390,Z5285,Z1390,Z1390⟩,⟨Z2381,Z6156,Z2381,Z2381⟩,⟨(R u118 Z3214 118),Z6871,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u79 Z645 79),Z4672,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1712,(R (R Z5531 u26 26) u90 90),Z1712,Z1712⟩,⟨(R u113 Z2576 113),(R Z6380 u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3376,Z7023,Z3376,Z3376⟩⟩,⟨⟨(R u79 Z757 79),Z4900,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 Z2010 104),Z5819,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z2824 63),Z6548,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3637,(R Z7214 u88 88),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3645,Z7227,(R u1 Z8 1)⟩,⟨(R u15 Z762 15),(R (R Z4911 u76 76) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z2076 104),Z5827,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z2841 127),Z6559,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z188 u76 76),Z3860,(R Z7538 u88 88),(R Z188 u76 76)⟩,⟨(R u86 Z1051 86),(R (R Z5110 u26 26) u90 90),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u108 Z2223 108),Z6031,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3056 127),Z6745,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z406,Z4240,Z7733,Z406⟩,⟨Z1404,Z5292,Z1404,Z1404⟩,⟨Z2393,Z6168,Z2393,Z2393⟩,⟨(R u118 Z3221 118),Z6884,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R u79 Z657 79),Z4696,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R (R Z5547 u26 26) u90 90) u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2597 49),(R Z6391 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3397,Z7035,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3686,Z7254,(R u1 Z36 1)⟩,⟨(R (R Z886 u22 22) u26 26),(R (R Z4956 u76 76) u100 100),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2113,Z5858,Z2113,Z2113⟩,⟨(R u118 (R u104 Z2897 104) 118),Z6592,(R u118 (R u104 Z2897 104) 118),(R u118 (R u104 Z2897 104) 118)⟩⟩,⟨⟨(R u65 Z237 65),Z3883,Z7591,(R u65 Z237 65)⟩,⟨(R u118 (R u86 Z1122 86) 118),Z5166,(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,⟨Z2300,Z6060,Z2300,Z2300⟩,⟨Z3101,Z6790,Z3101,Z3101⟩⟩,⟨⟨Z460,(R (R Z4392 u26 26) u90 90),Z7791,Z460⟩,⟨Z1478,Z5310,Z1478,Z1478⟩,⟨Z2454,Z6199,Z2454,Z2454⟩,⟨(R u127 Z3252 127),Z6913,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z694,(R Z4758 u100 100),Z694,Z694⟩,⟨Z1810,(R (R Z5573 u26 26) u90 90),Z1810,Z1810⟩,⟨Z2659,Z6440,Z2659,Z2659⟩,⟨Z3460,(R Z7091 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3739,Z7449,(R u65 Z68 65)⟩,⟨(R u83 (R Z964 u81 81) 83),(R (R Z5017 u76 76) u100 100),(R u83 (R Z964 u81 81) 83),(R u83 (R Z964 u81 81) 83)⟩,⟨Z2145,Z5964,Z2145,Z2145⟩,⟨Z2961,Z6671,Z2961,Z2961⟩⟩,⟨⟨(R u86 Z290 86),Z4036,Z7642,(R u86 Z290 86)⟩,⟨(R u32 Z1202 32),Z5221,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2345,Z6092,Z2345,Z2345⟩,⟨(R u63 Z3137 63),Z6819,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4460,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u32 Z1504 32),(R Z5469 u100 100),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2524 49),Z6302,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3270 63),Z6971,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z720,Z4806,Z720,Z720⟩,⟨(R u38 Z1874 38),Z5647,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R Z2697 u100 100),Z6480,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3536,Z7124,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),Z3797,(R Z7512 u88 88),(R u83 (R u65 Z128 65) 83)⟩,⟨Z996,Z5066,Z996,Z996⟩,⟨(R u108 Z2175 108),Z5998,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3008,Z6723,Z3008,Z3008⟩⟩,⟨⟨(R u79 Z344 79),Z4132,Z7684,(R u79 Z344 79)⟩,⟨Z1341,Z5250,Z1341,Z1341⟩,⟨(R u38 Z2363 38),Z6131,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3196,Z6845,Z3196,Z3196⟩⟩,⟨⟨Z586,Z4624,Z586,Z586⟩,⟨(R u32 (R Z1630 u31 31) 32),(R (R Z5516 u26 26) u90 90),(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R u49 Z2549 49),(R Z6355 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3324,Z6997,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z745 79),(R Z4862 u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R (R u38 Z1945 38) u40 40) u54 54),(R Z5772 u100 100),(R (R (R u38 Z1945 38) u40 40) u54 54),(R (R (R u38 Z1945 38) u40 40) u54 54)⟩,⟨(R u118 (R u86 Z2783 86) 118),Z6522,(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩,⟨Z3596,Z7167,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3654,Z7232,(R u65 Z19 65)⟩,⟨(R u32 (R u15 Z766 15) 32),(R Z4918 u76 76),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5831,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u127 Z2850 127),Z6568,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3866,(R Z7545 u88 88),(R (R Z193 u76 76) u100 100)⟩,⟨(R u86 Z1058 86),(R (R Z5114 u26 26) u90 90),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2241,Z6036,Z2241,Z2241⟩,⟨(R u127 Z3063 127),Z6752,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4324,Z7744,(R u1 Z426 1)⟩,⟨Z1414,Z5296,Z1414,Z1414⟩,⟨(R Z2398 u102 102),Z6182,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3232 63),Z6891,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z669,Z4720,Z669,Z669⟩,⟨Z1770,(R (R Z5559 u26 26) u90 90),Z1770,Z1770⟩,⟨(R u113 (R u83 Z2624 83) 113),Z6402,(R u113 (R u83 Z2624 83) 113),(R u113 (R u83 Z2624 83) 113)⟩,⟨Z3417,Z7045,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3703,Z7266,(R u1 Z40 1)⟩,⟨(R u86 Z902 86),(R (R (R (R Z4969 u26 26) u76 76) u90 90) u100 100),(R u86 Z902 86),(R u86 Z902 86)⟩,⟨Z2122,Z5865,Z2122,Z2122⟩,⟨(R u49 Z2921 49),Z6607,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z247,(R Z3976 u76 76),Z7597,Z247⟩,⟨(R (R Z1154 u19 19) u31 31),Z5175,(R (R Z1154 u19 19) u31 31),(R (R Z1154 u19 19) u31 31)⟩,⟨Z2326,Z6066,Z2326,Z2326⟩,⟨(R u108 Z3109 108),(R Z6795 u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z481,(R (R Z4408 u26 26) u90 90),Z7805,Z481⟩,⟨Z1483,(R (R Z5419 u26 26) u90 90),Z1483,Z1483⟩,⟨(R (R Z2479 u40 40) u44 44),Z6204,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3257 127),(R Z6947 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z702,Z4769,Z702,Z702⟩,⟨(R Z1815 u100 100),(R (R Z5578 u26 26) u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2667,Z6456,Z2667,Z2667⟩,⟨Z3465,Z7107,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z87,Z3758,(R Z7491 u88 88),Z87⟩,⟨(R u83 (R Z969 u81 81) 83),(R Z5040 u76 76),(R u83 (R Z969 u81 81) 83),(R u83 (R Z969 u81 81) 83)⟩,⟨Z2155,Z5978,Z2155,Z2155⟩,⟨Z2977,Z6699,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z308 15),(R Z4056 u76 76),Z7648,(R u15 Z308 15)⟩,⟨(R Z1257 u26 26),(R (R Z5227 u26 26) u90 90),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u38 Z2350 38),Z6103,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3152 127),Z6826,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4492,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u86 Z1535 86),Z5490,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2528 113),Z6314,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 (R u32 Z3274 32) 63),Z6976,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4814 u26 26) u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1897,(R Z5668 u100 100),Z1897,Z1897⟩,⟨(R u49 Z2713 49),Z6492,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3547,Z7131,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z146,Z3826,(R Z7518 u88 88),Z146⟩,⟨(R u83 Z1004 83),Z5070,(R u83 Z1004 83),(R u83 Z1004 83)⟩,⟨Z2179,Z6007,Z2179,Z2179⟩,⟨(R Z3015 u90 90),Z6730,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z365,Z4160,Z7693,Z365⟩,⟨Z1370,(R Z5270 u100 100),Z1370,Z1370⟩,⟨Z2367,Z6136,Z2367,Z2367⟩,⟨(R Z3201 u54 54),Z6853,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R Z591 u44 44),Z4640,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5520 u26 26) u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2569 113),(R Z6364 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3351,Z7005,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z749 79),Z4878,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1998 u40 40),(R Z5779 u100 100),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u118 (R u86 Z2794 86) 118),Z6535,(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩,⟨Z3616,(R Z7203 u88 88),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3665,Z7238,(R u65 Z24 65)⟩,⟨(R u79 Z788 79),(R (R Z4927 u76 76) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2084,Z5840,Z2084,Z2084⟩,⟨(R (R Z2880 u40 40) u54 54),Z6578,(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩⟩,⟨⟨(R u1 Z207 1),Z3875,(R Z7561 u88 88),(R u1 Z207 1)⟩,⟨(R u86 Z1108 86),(R Z5149 u100 100),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u108 Z2280 108),(R Z6047 u88 88),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3086,Z6756,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z441 65),Z4348,Z7756,(R u65 Z441 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z5300,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6188,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3238 63),Z6900,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z678,(R Z4734 u76 76),Z678,Z678⟩,⟨Z1785,(R (R Z5564 u26 26) u90 90),Z1785,Z1785⟩,⟨(R u113 (R u83 Z2635 83) 113),Z6414,(R u113 (R u83 Z2635 83) 113),(R u113 (R u83 Z2635 83) 113)⟩,⟨Z3433,Z7052,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3718,Z7279,(R u1 Z44 1)⟩,⟨(R u83 Z949 83),(R (R (R Z4976 u26 26) u76 76) u90 90),(R u83 Z949 83),(R u83 Z949 83)⟩,⟨Z2133,Z5954,Z2133,Z2133⟩,⟨(R u113 Z2943 113),Z6619,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u38 Z262 38),(R (R Z3993 u26 26) u90 90),Z7611,(R u38 Z262 38)⟩,⟨(R u83 Z1174 83),Z5187,(R u83 Z1174 83),(R u83 Z1174 83)⟩,⟨Z2331,Z6071,Z2331,Z2331⟩,⟨(R u108 Z3113 108),(R Z6800 u88 88),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4416 u26 26) u90 90),Z7837,(R Z485 u26 26)⟩,⟨Z1493,(R (R Z5427 u26 26) u90 90),Z1493,Z1493⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6219,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨(R u127 Z3261 127),(R Z6951 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z709,Z4777,Z709,Z709⟩,⟨Z1828,(R (R Z5582 u26 26) u90 90),Z1828,Z1828⟩,⟨Z2671,Z6462,Z2671,Z2671⟩,⟨Z3491,Z7112,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3762,(R Z7501 u88 88),(R u1 Z101 1)⟩,⟨Z983,(R Z5051 u76 76),Z983,Z983⟩,⟨(R u108 Z2165 108),Z5986,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z2990 u26 26),Z6708,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4084 u76 76) u100 100),Z7657,(R u15 Z320 15)⟩,⟨Z1274,(R (R Z5231 u26 26) u90 90),Z1274,Z1274⟩,⟨Z2354,(R Z6115 u88 88),Z2354,Z2354⟩,⟨(R u127 Z3163 127),Z6831,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4560 u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5499,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2534 113),Z6327,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3295 127),Z6982,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4820 u26 26) u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1919 u102 102),(R Z5761 u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6498,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3561,Z7141,Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z159,Z3831,(R Z7523 u88 88),Z159⟩,⟨Z1011,Z5098,Z1011,Z1011⟩,⟨Z2187,Z6016,Z2187,Z2187⟩,⟨(R u63 Z3023 63),Z6735,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z378 u40 40),Z4188,Z7702,(R Z378 u40 40)⟩,⟨(R u83 Z1381 83),(R Z5274 u100 100),(R u83 Z1381 83),(R u83 Z1381 83)⟩,⟨Z2377,Z6147,Z2377,Z2377⟩,⟨Z3209,Z6860,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z631 15),Z4660,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5528 u26 26) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z6371 u88 88),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3357,Z7012,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z753 79),Z4890,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 Z2006 104),(R Z5788 u100 100),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z2814 63),Z6540,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3620,(R Z7207 u88 88),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3680,Z7248,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4934 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2108,Z5849,Z2108,Z2108⟩,⟨(R Z2884 u40 40),Z6587,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u65 Z226 65),Z3879,Z7572,(R u65 Z226 65)⟩,⟨(R u118 (R u86 Z1112 86) 118),(R Z5153 u100 100),(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6054,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R Z3096 u44 44),Z6763,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4372 u26 26) u90 90),Z7767,(R u65 Z450 65)⟩,⟨Z1447,Z5306,Z1447,Z1447⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6194,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3248 127),Z6907,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z688,Z4751,Z688,Z688⟩,⟨Z1789,(R (R Z5569 u26 26) u90 90),Z1789,Z1789⟩,⟨Z2655,Z6434,Z2655,Z2655⟩,⟨Z3451,(R Z7084 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3724,Z7289,(R u65 Z64 65)⟩,⟨(R u83 Z953 83),(R Z4987 u76 76),(R u83 Z953 83),(R u83 Z953 83)⟩,⟨Z2141,Z5959,Z2141,Z2141⟩,⟨(R u113 Z2953 113),Z6660,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u86 Z281 86),Z4020,Z7634,(R u86 Z281 86)⟩,⟨(R u32 Z1191 32),Z5215,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2341,Z6087,Z2341,Z2341⟩,⟨Z3119,Z6814,Z3119,Z3119⟩⟩,⟨⟨(R Z507 u76 76),Z4440,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1497,(R Z5433 u100 100),Z1497,Z1497⟩,⟨(R u49 Z2511 49),Z6230,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3266 63),(R Z6958 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z716,Z4781,Z716,Z716⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R Z5586 u26 26) u90 90),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2688,Z6471,Z2688,Z2688⟩,⟨Z3515,Z7118,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z3773,(R Z7506 u88 88),(R u83 (R u65 Z117 65) 83)⟩,⟨Z987,Z5058,Z987,Z987⟩,⟨Z2169,Z5992,Z2169,Z2169⟩,⟨Z2997,Z6719,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z335 79),(R Z4108 u76 76),Z7666,(R u79 Z335 79)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5237 u100 100),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u38 Z2359 38),Z6122,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3175,Z6839,Z3175,Z3175⟩⟩,⟨⟨Z573,(R Z4576 u100 100),Z573,Z573⟩,⟨(R u32 Z1624 32),Z5508,(R u32 Z1624 32),(R u32 Z1624 32)⟩,⟨Z2541,Z6347,Z2541,Z2541⟩,⟨Z3317,Z6989,Z3317,Z3317⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R (R Z4824 u26 26) u90 90),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u38 Z1929 38),(R Z5766 u100 100),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2743 113),Z6504,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3579,Z7148,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z164,Z3848,(R Z7530 u88 88),Z164⟩,⟨Z1023,(R (R Z5103 u26 26) u90 90),Z1023,Z1023⟩,⟨(R Z2214 u44 44),Z6026,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3045 127),Z6739,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4215 u100 100),Z7720,(R u104 Z392 104)⟩,⟨Z1394,Z5286,Z1394,Z1394⟩,⟨Z2384,Z6158,Z2384,Z2384⟩,⟨Z3215,Z6873,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z646 79),Z4676,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u38 Z1723 38),(R (R (R Z5543 u26 26) u90 90) u100 100),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2577 113),(R Z6386 u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3378,Z7024,Z3378,Z3378⟩⟩,⟨⟨Z758,Z4902,Z758,Z758⟩,⟨Z2029,Z5821,Z2029,Z2029⟩,⟨(R u63 Z2826 63),Z6554,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3639,Z7218,Z3639,Z3639⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38909 ok38909)
