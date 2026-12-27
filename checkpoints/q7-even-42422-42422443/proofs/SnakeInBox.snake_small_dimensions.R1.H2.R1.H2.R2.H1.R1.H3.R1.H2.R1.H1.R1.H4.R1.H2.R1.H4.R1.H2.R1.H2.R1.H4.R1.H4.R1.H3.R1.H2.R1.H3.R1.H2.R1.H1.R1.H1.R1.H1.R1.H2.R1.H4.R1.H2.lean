import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s27931 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359063) (lf 90117) (lf 90117)) (node (lf 1400875) (lf 1080977167783411736) (lf 1400875) (lf 1400875)) (node (lf 8929206034056095482002) (lf 122606687060006) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528305913909) (lf 1098959680724369428) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1138699) (lf 286736) (lf 1138699) (lf 1138699)) (node (lf 64325255864371) (lf 102266795671606) (lf 64325255864371) (lf 64325255864371)) (node (lf 6241869909) (lf 118760544133190) (lf 6241869909) (lf 6241869909)) (node (lf 9445854497302812229816) (lf 1044928579018129450) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 46732801155093) (lf 16912769148) (lf 46732801155093) (lf 46732801155093)) (node (lf 136351858475188) (lf 9298059827641410191404) (lf 136351858475188) (lf 136351858475188)) (node (lf 1597603) (lf 747672308961034248) (lf 1597603) (lf 1597603)) (node (lf 8658067553) (lf 1098979471933669432) (lf 8658067553) (lf 8658067553))) (node (node (lf 14832378013) (lf 1134992876326060048) (lf 14832378013) (lf 14832378013)) (node (lf 7047028745) (lf 747672311309844488) (lf 7047028745) (lf 7047028745)) (node (lf 8389501035) (lf 6272640663966070390804) (lf 8389501035) (lf 8389501035)) (lf 3260711))) (node (node (node (lf 1597575) (lf 3162467) (lf 1597575) (lf 1597575)) (node (lf 8633913991695749628042) (lf 9297933718055750565916) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 135804250415315) (lf 93465736896554) (lf 135804250415315) (lf 135804250415315)) (node (lf 1135043461982863540) (lf 972878685588095012) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 10470113412) (lf 13086916632) (lf 10470113412) (lf 10470113412)) (node (lf 64324987297813) (lf 113263120072776) (lf 64324987297813) (lf 64324987297813)) (node (lf 139103322218715) (lf 1044946171204460618) (lf 139103322218715) (lf 139103322218715)) (node (lf 16846250171) (lf 828760191998033970) (lf 16846250171) (lf 16846250171))) (node (node (lf 1677910023) (lf 1080971125167358006) (lf 1677910023) (lf 1677910023)) (node (lf 33539064438813) (lf 900818887158333492) (lf 33539064438813) (lf 33539064438813)) (node (lf 134155989721252) (lf 828737102253850632) (lf 134155989721252) (lf 134155989721252)) (node (lf 3219847) (lf 120953527566396) (lf 3219847) (lf 3219847))) (node (node (lf 1319055) (lf 1135001672419213328) (lf 1319055) (lf 1319055)) (node (lf 12175328519692063694858) (lf 122604674187272) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16175194343) (lf 7748434233061047418900) (lf 16175194343) (lf 16175194343)) (lf 3326259))) (node (node (node (lf 11074084997) (lf 3482023) (lf 11074084997) (lf 11074084997)) (node (lf 11745452175) (lf 102266124582956) (lf 11745452175) (lf 11745452175)) (node (lf 136904298930377) (lf 1099000916571226162) (lf 136904298930377) (lf 136904298930377)) (node (lf 16577880247) (lf 8117513238520078680100) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892706439) (lf 981891931620196380) (lf 13892706439) (lf 13892706439)) (node (lf 1098977826827436180) (lf 15033172052) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1827031) (lf 14496399455) (lf 1827031) (lf 1827031)) (node (lf 114852675792886373586534460) (lf 8560235103986494619698) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10330428896601853558792) (lf 1008919579315667022) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 17181376672) (lf 8265123229802647207990) (lf 17181376672) (lf 17181376672)) (node (lf 16577781927) (lf 1098953083654209544) (lf 16577781927) (lf 16577781927)) (node (lf 3490065) (lf 9002956974950468698186) (lf 3490065) (lf 3490065))) (node (node (lf 1319069) (lf 11543085080) (lf 1319069) (lf 1319069)) (node (lf 16040714443) (lf 909808494965243924) (lf 16040714443) (lf 16040714443)) (node (lf 1657395039200706664) (lf 909808493555843092) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3350935))) (node (node (node (lf 13355901063) (lf 3219847) (lf 13355901063) (lf 13355901063)) (node (lf 92487031319405306755432466) (lf 119858445107246) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 121510733373595) (lf 111057050353724) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905775554745) (lf 828753598149492774) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 82814444134824463330082835) (lf 13423370312) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135801968320663) (lf 138554572243056) (lf 135801968320663) (lf 135801968320663)) (node (lf 942183) (lf 7305577260705321746440) (lf 942183) (lf 942183)) (node (lf 909407) (lf 7748524324844804292664) (lf 909407) (lf 909407))) (node (node (lf 14698111115) (lf 1117015865977405536) (lf 14698111115) (lf 14698111115)) (node (lf 127007486189767) (lf 1008926169741606996) (lf 127007486189767) (lf 127007486189767)) (node (lf 1080992019110461640) (lf 8560280116893024223240) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3490077) (lf 1044950569519480914) (lf 3490077) (lf 3490077))) (node (node (lf 125906229502117) (lf 900814488306286616) (lf 125906229502117) (lf 125906229502117)) (node (lf 1728595) (lf 1004411579561197604) (lf 1728595) (lf 1728595)) (node (lf 111830139851395719213236274) (lf 909808495837659156) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3293515)))) (node (node (node (node (lf 155655) (lf 3359067) (lf 155655) (lf 155655)) (node (lf 90068884532266470469812234) (lf 94568469331996) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5704933397) (lf 118758396649510) (lf 5704933397) (lf 5704933397)) (node (lf 112434528969722038816768052) (lf 747687705345048612) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1171595) (lf 107214866432016) (lf 1171595) (lf 1171595)) (node (lf 29140480991253) (lf 117659958689846) (lf 29140480991253) (lf 29140480991253)) (node (lf 6241869853) (lf 1044943972181205062) (lf 6241869853) (lf 6241869853)) (node (lf 2056315) (lf 9002902914162754109482) (lf 2056315) (lf 2056315))) (node (node (lf 83418980840614172431630340) (lf 878301994572759086) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 94905178124558541550600218) (lf 1116987273641623596) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852597349) (lf 972870987127537672) (lf 7852597349) (lf 7852597349)) (node (lf 17249050873) (lf 118760812396604) (lf 17249050873) (lf 17249050873))) (node (node (lf 270359) (lf 12214255632) (lf 270359) (lf 270359)) (node (lf 128107668906183) (lf 74773166522376) (lf 128107668906183) (lf 128107668906183)) (node (lf 8389533805) (lf 8117315071340380995604) (lf 8389533805) (lf 8389533805)) (lf 3244331))) (node (node (node (lf 1335443) (lf 3309923) (lf 1335443) (lf 1335443)) (node (lf 59927477723179) (lf 819740899725983772) (lf 59927477723179) (lf 59927477723179)) (node (lf 135804250415255) (lf 122607492366386) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023543) (lf 990882084149493796) (lf 2023543) (lf 2023543))) (node (node (lf 11544002692) (lf 123158389325848) (lf 11544002692) (lf 11544002692)) (node (lf 134702591025331) (lf 123158724870216) (lf 134702591025331) (lf 134702591025331)) (node (lf 138553499295962) (lf 1098989367538212938) (lf 138553499295962) (lf 138553499295962)) (node (lf 68727732084845) (lf 118759201669170) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12282159251) (lf 963877535123947578) (lf 12282159251) (lf 12282159251)) (node (lf 68723570810925) (lf 963869282075836468) (lf 68723570810925) (lf 68723570810925)) (node (lf 7047274567) (lf 972878683709046792) (lf 7047274567) (lf 7047274567)) (node (lf 3293443) (lf 134148204101692) (lf 3293443) (lf 3293443))) (node (node (lf 1826971) (lf 1135007169977434128) (lf 1826971) (lf 1826971)) (node (lf 981897982089117834) (lf 738671709124853780) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943791) (lf 801722104780570644) (lf 16040943791) (lf 16040943791)) (lf 3506487))) (node (node (node (lf 1105927) (lf 3178869) (lf 1105927) (lf 1105927)) (node (lf 16040452239) (lf 117659287601196) (lf 16040452239) (lf 16040452239)) (node (lf 136354006221000) (lf 1004413779926663224) (lf 136354006221000) (lf 136354006221000)) (node (lf 9150697582724241866934) (lf 118758262538276) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 149534722342920) (lf 11543085091) (lf 149534722342920) (lf 149534722342920)) (node (lf 65424633258023) (lf 123159664394326) (lf 65424633258023) (lf 65424633258023)) (node (lf 1585320401457348640) (lf 120953527591004) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 140754468946164) (lf 118759202062386) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 3959660571) (lf 119859854393428) (lf 3959660571) (lf 3959660571)) (node (lf 696393) (lf 9298059835337991585850) (lf 696393) (lf 696393)) (node (lf 66528037642341) (lf 972888579313844232) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277077) (lf 1098997069891141706) (lf 3277077) (lf 3277077))) (node (node (lf 319523) (lf 12482723864) (lf 319523) (lf 319523)) (node (lf 16040714383) (lf 118757188689940) (lf 16040714383) (lf 16040714383)) (node (lf 17248952553) (lf 1044916484390223892) (lf 17248952553) (lf 17248952553)) (lf 3260741))) (node (node (node (lf 13745036271623) (lf 3441021) (lf 13745036271623) (lf 13745036271623)) (node (lf 102816485367955) (lf 138550143057966) (lf 102816485367955) (lf 102816485367955)) (node (lf 138003407855771) (lf 14496292924) (lf 138003407855771) (lf 138003407855771)) (node (lf 141303956283625) (lf 7748542329347709157414) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14161191059) (lf 14362632278) (lf 14161191059) (lf 14161191059)) (node (lf 1107986675685179542) (lf 7379508371979579588652) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1925349) (lf 8559955857719852957704) (lf 1925349) (lf 1925349)) (node (lf 2105583) (lf 972888582535069752) (lf 2105583) (lf 2105583))) (node (node (lf 33537051025429) (lf 95660598820880) (lf 33537051025429) (lf 33537051025429)) (node (lf 118211393151111) (lf 1135043453861691476) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925227) (lf 1098953083654602760) (lf 1925227) (lf 1925227)) (node (lf 3440927) (lf 1098999269853921372) (lf 3440927) (lf 3440927))) (node (node (lf 1026919682161262724) (lf 1116987273641295896) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 50033483997203) (lf 1004418176631062564) (lf 50033483997203) (lf 50033483997203)) (node (lf 16443662515) (lf 8560235087493820203028) (lf 16443662515) (lf 16443662515)) (lf 3408207)))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 1106053) (lf 1106053)) (node (lf 129205167038635) (lf 109961632350236) (lf 129205167038635) (lf 129205167038635)) (node (lf 7852433429) (lf 1044926379995160614) (lf 7852433429) (lf 7852433429)) (node (lf 136905641320629) (lf 8560054952304818077732) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 11476787339) (lf 123158389325840) (lf 11476787339) (lf 11476787339)) (node (lf 33538930286613) (lf 138550679928886) (lf 33538930286613) (lf 33538930286613)) (node (lf 8389402717) (lf 1099000917913403462) (lf 8389402717) (lf 8389402717)) (node (lf 8255135803) (lf 1044953872215113770) (lf 8255135803) (lf 8255135803))) (node (node (lf 99516339626117) (lf 963877534721294388) (lf 99516339626117) (lf 99516339626117)) (node (lf 138001260044443) (lf 9298167914032467279916) (lf 138001260044443) (lf 138001260044443)) (node (lf 893029) (lf 801715504489578504) (lf 893029) (lf 893029)) (node (lf 17249018097) (lf 1098989367538040892) (lf 17249018097) (lf 17249018097))) (node (node (lf 221199) (lf 14630469648) (lf 221199) (lf 221199)) (node (lf 128107668906121) (lf 909801897895477256) (lf 128107668906121) (lf 128107668906121)) (node (lf 1957999) (lf 765693304540315668) (lf 1957999) (lf 1957999)) (lf 3359023))) (node (node (node (lf 1409359877) (lf 3309929) (lf 1409359877) (lf 1409359877)) (node (lf 1417387) (lf 9298059818845317169180) (lf 1417387) (lf 1417387)) (node (lf 9076798002144061571270) (lf 1004413779524010034) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986896951) (lf 972886382169604132) (lf 7986896951) (lf 7986896951))) (node (node (lf 3154255887) (lf 13087506460) (lf 3154255887) (lf 3154255887)) (node (lf 101716973625493) (lf 13825114190) (lf 101716973625493) (lf 101716973625493)) (node (lf 138553297944732) (lf 990907373118521426) (lf 138553297944732) (lf 138553297944732)) (node (lf 68727329366109) (lf 1098976173398392882) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14429905047) (lf 1135014320964337722) (lf 14429905047) (lf 14429905047)) (node (lf 11658900734477227950124) (lf 1135006070466052148) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 6912794663) (lf 9002839845076273135624) (lf 6912794663) (lf 6912794663)) (node (lf 3482023) (lf 118760544239686) (lf 3482023) (lf 3482023))) (node (node (lf 999887088542466190) (lf 136347495596048) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 761931) (lf 765693306889125908) (lf 761931) (lf 761931)) (node (lf 8855513644349823500462) (lf 7453313349478921994260) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3391803))) (node (node (node (lf 4765048839) (lf 3252619) (lf 4765048839) (lf 4765048839)) (node (lf 16174669997) (lf 136350985551916) (lf 16174669997) (lf 16174669997)) (node (lf 51133398278219) (lf 990893079467360312) (lf 51133398278219) (lf 51133398278219)) (node (lf 13872528070710259515496) (lf 1044925280752042020) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1204243) (lf 13087653934) (lf 1204243) (lf 1204243)) (node (lf 101717107957927) (lf 123159932829786) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101305049) (lf 127550597431391) (lf 15101305049) (lf 15101305049)) (node (lf 140754468896988) (lf 1044932977333436466) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 6107389979) (lf 981902377450422358) (lf 6107389979) (lf 6107389979)) (node (lf 1630279) (lf 1008916274136907848) (lf 1630279) (lf 1630279)) (node (lf 13282196222757368004680) (lf 972892977360420872) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3408153) (lf 9003056054142271029322) (lf 3408153) (lf 3408153))) (node (node (lf 1368227) (lf 14362001432) (lf 1368227) (lf 1368227)) (node (lf 16175079631) (lf 1044916484390510612) (lf 16175079631) (lf 16175079631)) (node (lf 1990771) (lf 972886381095862292) (lf 1990771) (lf 1990771)) (lf 3211591))) (node (node (node (lf 9740205138888510980100) (lf 3359103) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8929061901273753084066) (lf 113261777895476) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9224371956933029675162) (lf 7248535612) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905641238713) (lf 118758396756006) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14161240211) (lf 15033720928) (lf 14161240211) (lf 14161240211)) (node (lf 66524279136309) (lf 8043591158634331406380) (lf 66524279136309) (lf 66524279136309)) (node (lf 1925351) (lf 6789140484234552836104) (lf 1925351) (lf 1925351)) (node (lf 2056415) (lf 972892980581646392) (lf 2056415) (lf 2056415))) (node (node (lf 10478164998020239958042) (lf 5637341200) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 7896134315035445444742) (lf 9150593986731289870426) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7181262891) (lf 738671706776043540) (lf 7181262891) (lf 7181262891)) (node (lf 3178789) (lf 9003056064037875679324) (lf 3178789) (lf 3178789))) (node (node (lf 10847144912192639614982) (lf 927837185984806936) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12470404365078758055954) (lf 1004423674189283364) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 16846315699) (lf 1044953870738718740) (lf 16846315699) (lf 16846315699)) (lf 3539279)))) (node (node (node (node (lf 1597573) (lf 3473761) (lf 1597573) (lf 1597573)) (node (lf 6862972516324592599178) (lf 123155772080156) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12618104422856248672278) (lf 93464864194602) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905641205941) (lf 8117369123332002562084) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 13624500363) (lf 94560953065496) (lf 13624500363) (lf 13624500363)) (node (lf 64325255864341) (lf 123157785346106) (lf 64325255864341) (lf 64325255864341)) (node (lf 6241820701) (lf 122610043666506) (lf 6241820701) (lf 6241820701)) (node (lf 16980598971) (lf 9003001993354556440618) (lf 16980598971) (lf 16980598971))) (node (node (lf 98966046916740) (lf 1135014320561684532) (lf 98966046916740) (lf 98966046916740)) (node (lf 137451504222362) (lf 9297978763947629002798) (lf 137451504222362) (lf 137451504222362)) (node (lf 827429) (lf 8117369107938839773192) (lf 827429) (lf 827429)) (node (lf 2105569) (lf 127557845188668) (lf 2105569) (lf 2105569))) (node (node (lf 778255) (lf 16912449552) (lf 778255) (lf 778255)) (node (lf 7181295691) (lf 122610043125768) (lf 7181295691) (lf 7181295691)) (node (lf 7584210991) (lf 765693307761541140) (lf 7584210991) (lf 7584210991)) (lf 3162419))) (node (node (node (lf 172037) (lf 3375473) (lf 172037) (lf 172037)) (node (lf 61026049777679) (lf 9298167905236374257692) (lf 61026049777679) (lf 61026049777679)) (node (lf 9076798001593970114710) (lf 990889780932476978) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130791) (lf 8117477209723059650596) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301985295) (lf 900827138327379996) (lf 5301985295) (lf 5301985295)) (node (lf 828761849185206420) (lf 136353267253326) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 778327) (lf 1098993765584724050) (lf 778327) (lf 778327)) (node (lf 114852675792889672658419804) (lf 8117477217419641045042) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 18143619751945) (lf 981894683016511560) (lf 18143619751945) (lf 18143619751945)) (node (lf 516151) (lf 9298239976024551850036) (lf 516151) (lf 516151)) (node (lf 15638257831) (lf 118756383096840) (lf 15638257831) (lf 15638257831)) (node (lf 3375377) (lf 9003056051943247773766) (lf 3375377) (lf 3375377))) (node (node (lf 6509830173) (lf 783712100156669976) (lf 6509830173) (lf 6509830173)) (node (lf 1695823) (lf 1004403881905946644) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323242088) (lf 8560117993903508357140) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3244349))) (node (node (node (lf 13355786375) (lf 3449251) (lf 13355786375) (lf 13355786375)) (node (lf 1466419) (lf 109962840309806) (lf 1466419) (lf 1466419)) (node (lf 121510733439179) (lf 122607895412792) (lf 121510733439179) (lf 121510733439179)) (node (lf 13872528070710259417144) (lf 765703203366191142) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5570207763) (lf 13087719478) (lf 5570207763) (lf 5570207763)) (node (lf 135802102669479) (lf 131956428636256) (lf 135802102669479) (lf 135802102669479)) (node (lf 17248821465) (lf 6051198663690790535176) (lf 17248821465) (lf 17248821465)) (node (lf 1007735) (lf 990893079265771576) (lf 1007735) (lf 1007735))) (node (node (lf 14698127515) (lf 1008926176385433690) (lf 14698127515) (lf 14698127515)) (node (lf 12027736546106405347334) (lf 9298239987019668127816) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 136904835899593) (lf 990910674404868104) (lf 136904835899593) (lf 136904835899593)) (node (lf 3522841) (lf 1098997070428012626) (lf 3522841) (lf 3522841))) (node (node (lf 10773348927599370608674) (lf 16643981336) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 16107815112) (lf 1004393987374891044) (lf 16107815112) (lf 16107815112)) (node (lf 7852679219) (lf 9002902902068126203924) (lf 7852679219) (lf 7852679219)) (lf 3162443))) (node (node (node (lf 109960357789828) (lf 3506559) (lf 109960357789828) (lf 109960357789828)) (node (lf 1482805) (lf 123157382692916) (lf 1482805) (lf 1482805)) (node (lf 53332555817045) (lf 909835982755938374) (lf 53332555817045) (lf 53332555817045)) (node (lf 141303956054201) (lf 972878685990748202) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 46730922074131) (lf 16107724912) (lf 46730922074131) (lf 46730922074131)) (node (lf 12416639157) (lf 9297978762848117375020) (lf 12416639157) (lf 12416639157)) (node (lf 1990891) (lf 8560027915313891016712) (lf 1990891) (lf 1990891)) (node (lf 1153058960071049438) (lf 118759604715576) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 121506572230805) (lf 10469212176) (lf 121506572230805) (lf 121506572230805)) (node (lf 1646665) (lf 666607518017028104) (lf 1646665) (lf 1646665)) (node (lf 16846250155) (lf 8117306064141126238228) (lf 16846250155) (lf 16846250155)) (lf 3309861)) (node (node (lf 1035927981531652258) (lf 1008905279020367896) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1089990970954113218) (lf 1098968476817285156) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727597867123) (lf 990873289130475540) (lf 68727597867123) (lf 68727597867123)) (lf 3277139))))) (node (node (node (node (node (lf 155653) (lf 3408215) (lf 155653) (lf 155653)) (node (lf 32438747504683) (lf 138546787287064) (lf 32438747504683) (lf 32438747504683)) (node (lf 6241820755) (lf 1004411579695415334) (lf 6241820755) (lf 6241820755)) (node (lf 68727329169461) (lf 6272640672762163413028) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 2885804043) (lf 1335312) (lf 2885804043) (lf 2885804043)) (node (lf 33538661834789) (lf 109963377180726) (lf 33538661834789) (lf 33538661834789)) (node (lf 68725718605909) (lf 122610043633734) (lf 68725718605909) (lf 68725718605909)) (node (lf 9187586568371679461560) (lf 93465736609834) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 46732801187861) (lf 16913031292) (lf 46732801187861) (lf 46732801187861)) (node (lf 1531963) (lf 981879282807242796) (lf 1531963) (lf 1531963)) (node (lf 8929278100447367282850) (lf 765686707470549000) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034801) (lf 1044943972181000252) (lf 8658034801) (lf 8658034801))) (node (node (lf 14832345237) (lf 11543085072) (lf 14832345237) (lf 14832345237)) (node (lf 14564270279) (lf 1004393985495842824) (lf 14564270279) (lf 14564270279)) (node (lf 7315742765) (lf 747678906030800916) (lf 7315742765) (lf 7315742765)) (lf 3309863))) (node (node (node (lf 1204363) (lf 3195235) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 7379508363183486566428) (lf 1417261) (lf 1417261)) (node (lf 119311441748119) (lf 122606955888682) (lf 119311441748119) (lf 119311441748119)) (node (lf 1117027414004498612) (lf 828752498637864996) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 11543855236) (lf 117658683621400) (lf 11543855236) (lf 11543855236)) (node (lf 93091568025198314593337364) (lf 13422461000) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709890977949) (lf 1044957722653294666) (lf 123709890977949) (lf 123709890977949)) (node (lf 16846119099) (lf 972878686527619122) (lf 16846119099) (lf 16846119099))) (node (node (lf 3691192343) (lf 1135014320695902262) (lf 3691192343) (lf 3691192343)) (node (lf 68723570860077) (lf 9298059832039456702516) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892455) (lf 7305739390291907379208) (lf 1892455) (lf 1892455)) (node (lf 3227907) (lf 1098999263142838332) (lf 3227907) (lf 3227907))) (node (node (lf 1826977) (lf 927840484519739408) (lf 1826977) (lf 1826977)) (node (lf 129207314800843) (lf 1098953083654234120) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194319) (lf 972875385979420692) (lf 16175194319) (lf 16175194319)) (lf 3522869))) (node (node (node (lf 1220741) (lf 3506545) (lf 1220741) (lf 1220741)) (node (lf 16040452267) (lf 109962706092076) (lf 16040452267) (lf 16040452267)) (node (lf 1117015867454570696) (lf 122607895019576) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16577781975) (lf 9002956954059747770404) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892968591) (lf 1008913529384468508) (lf 13892968591) (lf 13892968591)) (node (lf 1098979476296204436) (lf 16107044948) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1827023) (lf 14967046252) (lf 1827023) (lf 1827023)) (node (lf 139105067245789) (lf 945853785531105330) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10330428900450345598984) (lf 1080977173353726030) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1630403) (lf 9298239977124063477814) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 972886380290555912) (lf 15503777959) (lf 15503777959)) (node (lf 3522833) (lf 990910678834053194) (lf 3522833) (lf 3522833))) (node (node (lf 15100813469) (lf 11677319192) (lf 15100813469) (lf 15100813469)) (node (lf 13893197967) (lf 1004413777510744084) (lf 13893197967) (lf 13893197967)) (node (lf 16175194345) (lf 945837291111677972) (lf 16175194345) (lf 16175194345)) (lf 3547567))) (node (node (node (lf 13356032135) (lf 3375485) (lf 13356032135) (lf 13356032135)) (node (lf 102816619602099) (lf 123156980039726) (lf 102816619602099) (lf 102816619602099)) (node (lf 138003542139035) (lf 122609103093820) (lf 138003542139035) (lf 138003542139035)) (node (lf 136905775456473) (lf 118758396362790) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10134659219) (lf 13826023502) (lf 10134659219) (lf 10134659219)) (node (lf 828762948696850582) (lf 138555109113976) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 942187) (lf 7748299118475156291592) (lf 942187) (lf 942187)) (node (lf 115457138689183988937637950) (lf 972886383511781432) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698373275) (lf 1117024662070427760) (lf 14698373275) (lf 14698373275)) (node (lf 113812943986823) (lf 1135026961187029076) (lf 113812943986823) (lf 113812943986823)) (node (lf 1117020816129425608) (lf 9003001974662858768392) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3522845) (lf 9003056058540317540434) (lf 3522845) (lf 3522845))) (node (node (lf 810742502000967812) (lf 927836086473162776) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 50033618231379) (lf 909817291058266148) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577896691) (lf 9002920916466635718676) (lf 16577896691) (lf 16577896691)) (lf 3342667)))) (node (node (node (node (lf 286727) (lf 3391835) (lf 286727) (lf 286727)) (node (lf 90068884532267569981440010) (lf 95667980976156) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 64327135158293) (lf 122610043371558) (lf 64327135158293) (lf 64327135158293)) (node (lf 112434676543674628493180980) (lf 6789167521225479897124) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1269899) (lf 13086916624) (lf 1269899) (lf 1269899)) (node (lf 64324987412517) (lf 123157516910646) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510321749) (lf 108858899685446) (lf 6510321749) (lf 6510321749)) (node (lf 8389615707) (lf 909820590465564714) (lf 8389615707) (lf 8389615707))) (node (node (lf 83418980840616371454885892) (lf 878304193596047406) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 102816351084699) (lf 1135001672419541036) (lf 102816351084699) (lf 102816351084699)) (node (lf 860261) (lf 8560054936911655288840) (lf 860261) (lf 860261)) (node (lf 17249050865) (lf 990902974870536252) (lf 17249050865) (lf 17249050865))) (node (node (lf 270351) (lf 12482723856) (lf 270351) (lf 270351)) (node (lf 15638143177) (lf 122604673794056) (lf 15638143177) (lf 15638143177)) (node (lf 68727060930605) (lf 747678909252026388) (lf 68727060930605) (lf 68727060930605)) (lf 3309867))) (node (node (node (lf 1597587) (lf 3342691) (lf 1597587) (lf 1597587)) (node (lf 59927477723173) (lf 7379535384781250838556) (lf 59927477723173) (lf 59927477723173)) (node (lf 135804116164807) (lf 891810587452366898) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147495) (lf 1044925280483246116) (lf 8121147495) (lf 8121147495))) (node (node (lf 1171471) (lf 131954482479128) (lf 1171471) (lf 1171471)) (node (lf 99517816152213) (lf 131954818023496) (lf 99517816152213) (lf 99517816152213)) (node (lf 123160135155868) (lf 1099000918181838922) (lf 123160135155868) (lf 123160135155868)) (node (lf 68727732084797) (lf 990889780730888242) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 14429642899) (lf 981891933633462330) (lf 14429642899) (lf 14429642899)) (node (lf 68723570810909) (lf 981883680853753908) (lf 68723570810909) (lf 68723570810909)) (node (lf 7047274535) (lf 8117396129536604045320) (lf 7047274535) (lf 7047274535)) (node (lf 3318163) (lf 8560199086184591867974) (lf 3318163) (lf 3318163))) (node (node (lf 1237135) (lf 109956800512016) (lf 1237135) (lf 1237135)) (node (lf 1053955576127045770) (lf 1004392886789505044) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040911055) (lf 9002812830075578630164) (lf 16040911055) (lf 16040911055)) (lf 3522871))) (node (node (node (lf 1006706695) (lf 3277173) (lf 1006706695) (lf 1006706695)) (node (lf 131403384938639) (lf 119858310889516) (lf 131403384938639) (lf 131403384938639)) (node (lf 1117015867454570696) (lf 1004418177973239864) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2039929) (lf 1098997067341004836) (lf 2039929) (lf 2039929))) (node (node (lf 149535729000462) (lf 11544059948) (lf 149535729000462) (lf 149535729000462)) (node (lf 93696104730989123407855638) (lf 131955757547606) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12987084341976450695200) (lf 122610311331932) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1153060609606975708) (lf 1098997068280528946) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 6107144219) (lf 123158389325908) (lf 6107144219) (lf 6107144219)) (node (lf 827477) (lf 927851480038883400) (lf 827477) (lf 827477)) (node (lf 66528037642313) (lf 8560199052099731406856) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293461) (lf 8560280153176907939914) (lf 3293461) (lf 3293461))) (node (node (lf 352291) (lf 13422362648) (lf 352291) (lf 352291)) (node (lf 8781650092016033906830) (lf 122610043224084) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17248952553) (lf 81371108704276) (lf 17248952553) (lf 17248952553)) (lf 3293509))) (node (node (node (lf 40133852209159) (lf 3473789) (lf 40133852209159) (lf 40133852209159)) (node (lf 133603213615283) (lf 100067638165556) (lf 133603213615283) (lf 133603213615283)) (node (lf 138003407790235) (lf 14967046204) (lf 138003407790235) (lf 138003407790235)) (node (lf 141303956283609) (lf 8560199068592405823526) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12013723795) (lf 14362894422) (lf 12013723795) (lf 12013723795)) (node (lf 1107986125593821334) (lf 7600869300864496861228) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1990885) (lf 666607518889443336) (lf 1990885) (lf 1990885)) (node (lf 2105567) (lf 8117477220718175928376) (lf 2105567) (lf 2105567))) (node (node (lf 51131384569877) (lf 98959536357392) (lf 51131384569877) (lf 51131384569877)) (node (lf 127007486173319) (lf 8265123247394833252438) (lf 127007486173319) (lf 127007486173319)) (node (lf 7449976939) (lf 6272631656766815633428) (lf 7449976939) (lf 7449976939)) (node (lf 3473695) (lf 127557845221480) (lf 3473695) (lf 3473695))) (node (node (lf 8412526040113556504708) (lf 1135001672419213336) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 63227623530515) (lf 118758262431780) (lf 63227623530515) (lf 63227623530515)) (node (lf 16577880275) (lf 945837292856688660) (lf 16577880275) (lf 16577880275)) (lf 3440975)))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 1138821) (lf 1138821)) (node (lf 129204227498123) (lf 10469670940) (lf 129204227498123) (lf 129204227498123)) (node (lf 12544308438262509879316) (lf 91266713640998) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 139104664576181) (lf 6789203550022498926628) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 13624270987) (lf 107212852920344) (lf 13624270987) (lf 13624270987)) (node (lf 64325524332597) (lf 109963645616186) (lf 64325524332597) (lf 64325524332597)) (node (lf 6510321693) (lf 945866978798223434) (lf 6510321693) (lf 6510321693)) (node (lf 16980599027) (lf 118758665191466) (lf 16980599027) (lf 16980599027))) (node (node (lf 810733704834072708) (lf 981883680853491747) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 102816283967642) (lf 9150666019036560490540) (lf 102816283967642) (lf 102816283967642)) (node (lf 7315693605) (lf 7453286321284087955464) (lf 7315693605) (lf 7315693605)) (node (lf 17249018081) (lf 1044950569250865212) (lf 17249018081) (lf 17249018081))) (node (node (lf 188431) (lf 15033171984) (lf 188431) (lf 188431)) (node (lf 1044953874296258696) (lf 945830694914506760) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7584211051) (lf 7453250299084138692628) (lf 7584211051) (lf 7584211051)) (lf 3440943))) (node (node (node (lf 2483101701) (lf 3342697) (lf 2483101701) (lf 2483101701)) (node (lf 11611234469) (lf 1008892084881096732) (lf 11611234469) (lf 11611234469)) (node (lf 8191327264458147414166) (lf 1004418177570586674) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986798647) (lf 8560181053094384680996) (lf 7986798647) (lf 7986798647))) (node (node (lf 5301739535) (lf 878297595318222876) (lf 5301739535) (lf 5301739535)) (node (lf 134702591025317) (lf 117661569302606) (lf 134702591025317) (lf 134702591025317)) (node (lf 138553499295900) (lf 1044950569250971730) (lf 138553499295900) (lf 138553499295900)) (node (lf 68727329366077) (lf 891810590002561074) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 963870385950048390) (lf 109962102210632) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 95509714816837451367415836) (lf 8043744285419708792884) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16040927463) (lf 891787497708158984) (lf 16040927463) (lf 16040927463)) (node (lf 3211529) (lf 1098997069622706246) (lf 3211529) (lf 3211529))) (node (node (lf 1318945) (lf 138546787287056) (lf 1318945) (lf 1318945)) (node (lf 893003) (lf 1004396185324437524) (lf 893003) (lf 893003)) (node (lf 1974385) (lf 7748461254658811691028) (lf 1974385) (lf 1974385)) (lf 3440955))) (node (node (node (lf 9597689991) (lf 3375481) (lf 9597689991) (lf 9597689991)) (node (lf 1974447) (lf 138550008840236) (lf 1974447) (lf 1974447)) (node (lf 67626072694859) (lf 1004423675531460664) (lf 67626072694859) (lf 67626072694859)) (node (lf 113643749955258445950943288) (lf 1098968476817391652) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1543675923) (lf 12080930868) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957911) (lf 131956025983066) (lf 101717107957911) (lf 101717107957911)) (node (lf 141302345474265) (lf 127558314983528) (lf 141302345474265) (lf 141302345474265)) (node (lf 1056887) (lf 9003056040948131495986) (lf 1056887) (lf 1056887))) (node (node (lf 10537361555) (lf 1008923977362178134) (lf 10537361555) (lf 10537361555)) (node (lf 56630687899719) (lf 1135017065582329928) (lf 56630687899719) (lf 56630687899719)) (node (lf 136905372803303) (lf 8117513223126915891208) (lf 136905372803303) (lf 136905372803303)) (node (lf 3424537) (lf 1098989367538319434) (lf 3424537) (lf 3424537))) (node (node (lf 1400995) (lf 14630469656) (lf 1400995) (lf 1400995)) (node (lf 16175079625) (lf 81371108990996) (lf 16175079625) (lf 16175079625)) (node (lf 7986913395) (lf 8117459186528457113620) (lf 7986913395) (lf 7986913395)) (lf 3260743))) (node (node (node (lf 9740205143286557491204) (lf 3383707) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8929043885775664726162) (lf 12080283700) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9224371956933029609626) (lf 14966161468) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905641107641) (lf 9003001991155533185062) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14161436819) (lf 15033983072) (lf 14161436819) (lf 14161436819)) (node (lf 66524279136281) (lf 8264952087519248678956) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990887) (lf 738665109706276872) (lf 1990887) (lf 1990887)) (node (lf 2023663) (lf 9002956965054864048184) (lf 2023663) (lf 2023663))) (node (node (lf 10478164998020038606868) (lf 119852807421968) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8486430125394151096454) (lf 9298240000213807661152) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943819) (lf 7453223277486374420500) (lf 16040943819) (lf 16040943819)) (node (lf 3195173) (lf 1098999263142969436) (lf 3195173) (lf 3195173))) (node (node (lf 100617059360903) (lf 927840484519739416) (lf 100617059360903) (lf 100617059360903)) (node (lf 12470512451469814947858) (lf 1044925280483532836) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 16309182643) (lf 118757188796436) (lf 16309182643) (lf 16309182643)) (lf 3162451)))) (node (node (node (node (lf 1138823) (lf 3490145) (lf 1138823) (lf 1138823)) (node (lf 8633913991695816810658) (lf 131951865233436) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 12618104422856248573974) (lf 122606955495466) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139104664461493) (lf 8560090981101837107236) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 11611119755) (lf 107214061027352) (lf 11611119755) (lf 11611119755)) (node (lf 33538661720085) (lf 131953878499386) (lf 33538661720085) (lf 33538661720085)) (node (lf 68725718556701) (lf 990902975072010314) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846315739) (lf 1044928579286925354) (lf 16846315739) (lf 16846315739))) (node (node (lf 810733704834072708) (lf 878304194132918326) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 33539064504365) (lf 7600959373956556062766) (lf 33539064504365) (lf 33539064504365)) (node (lf 16443580645) (lf 8560090965708674318344) (lf 16443580645) (lf 16443580645)) (node (lf 3162371) (lf 14496399420) (lf 3162371) (lf 3162371))) (node (node (lf 86441664369572614215221262) (lf 810742494416699408) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 5302214667) (lf 990866691188293640) (lf 5302214667) (lf 5302214667)) (node (lf 7449731119) (lf 9002776801278559600660) (lf 7449731119) (lf 7449731119)) (lf 3227955))) (node (node (node (lf 303109) (lf 3408241) (lf 303109) (lf 303109)) (node (lf 11142328850567594852366) (lf 95669054717996) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 123709622509769) (lf 1004423675128807474) (lf 123709622509769) (lf 123709622509769)) (node (lf 16712130775) (lf 8560199067492894195748) (lf 16712130775) (lf 16712130775))) (node (node (lf 11745222795) (lf 927848736091652124) (lf 11745222795) (lf 11745222795)) (node (lf 1098979476296319140) (lf 138552290541646) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 778319) (lf 1099000918718709842) (lf 778319) (lf 778319)) (node (lf 114852675792889672658419772) (lf 8560199075189475590194) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 31337759285257) (lf 1080973874818842696) (lf 31337759285257) (lf 31337759285257)) (node (lf 516143) (lf 837769591886659638) (lf 516143) (lf 516143)) (node (lf 16040911047) (lf 990866690986704904) (lf 16040911047) (lf 16040911047)) (node (lf 3408145) (lf 972892981789605962) (lf 3408145) (lf 3408145))) (node (node (lf 2214797329) (lf 810733698323546136) (lf 2214797329) (lf 2214797329)) (node (lf 12322920488879339945998) (lf 122605479100436) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1657386792662171752) (lf 828743702544842772) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3277117))) (node (node (node (lf 11208351879) (lf 3506553) (lf 11208351879) (lf 11208351879)) (node (lf 32439284441139) (lf 113261375242286) (lf 32439284441139) (lf 32439284441139)) (node (lf 138003542139091) (lf 1099000916973879352) (lf 138003542139091) (lf 138003542139091)) (node (lf 13872528070710125199416) (lf 801731997163995174) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 3422773267) (lf 12483584058) (lf 3422773267) (lf 3422773267)) (node (lf 135802102669463) (lf 136354475212896) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101272225) (lf 6272559592575707807752) (lf 15101272225) (lf 15101272225)) (node (lf 1007727) (lf 1044936275599523896) (lf 1007727) (lf 1007727))) (node (node (lf 12550627475) (lf 1080983770423492698) (lf 12550627475) (lf 12550627475)) (node (lf 12027736550504451858438) (lf 8265105228598277226574) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 136905372803273) (lf 1044953869933412360) (lf 136905372803273) (lf 136905372803273)) (node (lf 3375389) (lf 8560280157574954451026) (lf 3375389) (lf 3375389))) (node (node (lf 10773348923200854310916) (lf 16912449560) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 16107962574) (lf 1004400584444756004) (lf 16107962574) (lf 16107962574)) (node (lf 7986896947) (lf 972888580119150612) (lf 7986896947) (lf 7986896947)) (lf 3195211))) (node (node (node (lf 109960357789828) (lf 3539327) (lf 109960357789828) (lf 109960357789828)) (node (lf 33538930286643) (lf 131953475846196) (lf 33538930286643) (lf 33538930286643)) (node (lf 6510321755) (lf 1004413780866187334) (lf 6510321755) (lf 6510321755)) (node (lf 136904835801273) (lf 828755797172748330) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 29139004497941) (lf 16643981347) (lf 29139004497941) (lf 29139004497941)) (node (lf 136901614297269) (lf 8265042159511796252716) (lf 136901614297269) (lf 136901614297269)) (node (lf 1925315) (lf 738665112927502344) (lf 1925315) (lf 1925315)) (node (lf 2105473) (lf 1098997068683182136) (lf 2105473) (lf 2105473))) (node (node (lf 14832345243) (lf 810733698323546128) (lf 14832345243) (lf 14832345243)) (node (lf 7047028807) (lf 1004384089891045384) (lf 7047028807) (lf 7047028807)) (node (lf 15772246187) (lf 8560027921910960783380) (lf 15772246187) (lf 15772246187)) (lf 3326245)) (node (node (lf 1035923583015338118) (lf 1080962874132037656) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 981902380672499858) (lf 1099000915631702052) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 68727329415253) (lf 9003001981259928535060) (lf 68727329415253) (lf 68727329415253)) (lf 3293523))))) (node (node (node (node (node (lf 286725) (lf 3424599) (lf 286725) (lf 286725)) (node (lf 58827831894059) (lf 1008926169741606936) (lf 58827831894059) (lf 58827831894059)) (node (lf 64327672045651) (lf 1004413778718703654) (lf 64327672045651) (lf 64327672045651)) (node (lf 112434676557187077582389300) (lf 747687702123823140) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 2885902347) (lf 1597456) (lf 2885902347) (lf 2885902347)) (node (lf 33538661834773) (lf 113261912113206) (lf 33538661834773) (lf 33538661834773)) (node (lf 51133398294557) (lf 990900776048754758) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445854497302006923448) (lf 8560181056392919564330) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 83417800140907063963435012) (lf 878304193461829676) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33539064487979) (lf 1008900880974118956) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876069) (lf 7305676339897124077576) (lf 1876069) (lf 1876069)) (node (lf 8658034785) (lf 108858899480636) (lf 8658034785) (lf 8658034785))) (node (node (lf 990879889489084564) (lf 11677319184) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15638012103) (lf 801715506838388744) (lf 15638012103) (lf 15638012103)) (node (lf 68727060930661) (lf 7748380189865518874644) (lf 68727060930661) (lf 68727060930661)) (lf 3326247))) (node (node (node (lf 1335435) (lf 3228003) (lf 1335435) (lf 1335435)) (node (lf 33538124898341) (lf 810733700471226396) (lf 33538124898341) (lf 33538124898341)) (node (lf 135804250415303) (lf 1099000916034355242) (lf 135804250415303) (lf 135804250415303)) (node (lf 1135041812513980596) (lf 9002839860469435924516) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 11544002698) (lf 117660831105048) (lf 11544002698) (lf 11544002698)) (node (lf 101716973740197) (lf 117661166649416) (lf 101716973740197) (lf 101716973740197)) (node (lf 139103053766813) (lf 111057922941002) (lf 139103053766813) (lf 139103053766813)) (node (lf 9298289549712696230074) (lf 9002839868166017318962) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5838675991) (lf 900827140340645946) (lf 5838675991) (lf 5838675991)) (node (lf 68723570860061) (lf 927840484922605620) (lf 68723570860061) (lf 68723570860061)) (node (lf 7449944167) (lf 7453313342881852227592) (lf 7449944167) (lf 7449944167)) (node (lf 3260675) (lf 127550597431356) (lf 3260675) (lf 3260675))) (node (node (lf 1269911) (lf 98961684070416) (lf 1269911) (lf 1269911)) (node (lf 129206509461643) (lf 1098953083654496264) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175194287) (lf 8117369114535909539860) (lf 16175194287) (lf 16175194287)) (lf 3359031))) (node (node (node (lf 1351813) (lf 3539313) (lf 1351813) (lf 1351813)) (node (lf 11745419407) (lf 113261241024556) (lf 11745419407) (lf 11745419407)) (node (lf 123159866687688) (lf 1004411580903374904) (lf 123159866687688) (lf 123159866687688)) (node (lf 16577781943) (lf 990910676283916324) (lf 16577781943) (lf 16577781943))) (node (node (lf 927837190347636870) (lf 1080971123422527516) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1499191) (lf 16643981396) (lf 1499191) (lf 1499191)) (node (lf 1843297) (lf 134155385634932) (lf 1843297) (lf 1843297)) (node (lf 141304224719069) (lf 9002956961756329164850) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10330428900450345582600) (lf 1135020368882270286) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1663171) (lf 9298276005921082507318) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266164902) (lf 891787500258377736) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522835) (lf 1044953874362597450) (lf 3522835) (lf 3522835))) (node (node (lf 1843361) (lf 12080021528) (lf 1843361) (lf 1843361)) (node (lf 16040714439) (lf 945837291984273428) (lf 16040714439) (lf 16040714439)) (node (lf 16175194345) (lf 118757188403220) (lf 16175194345) (lf 16175194345)) (lf 3178821))) (node (node (node (lf 7305658333200028598407) (lf 3391869) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 100617462112403) (lf 131953073193006) (lf 100617462112403) (lf 100617462112403)) (node (lf 138003407855819) (lf 115455096930364) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905775456441) (lf 91266713354278) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10403094675) (lf 1335380) (lf 10403094675) (lf 10403094675)) (node (lf 1107986675685277862) (lf 6715425585324827770924) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 13060808272824844976162) (lf 972858892499451912) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 2105595) (lf 8560181064089500958776) (lf 2105595) (lf 2105595))) (node (node (lf 8043618171440365453450) (lf 85763786211344) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 127008023060679) (lf 1135030259721961556) (lf 127008023060679) (lf 127008023060679)) (node (lf 1117024664621465800) (lf 1044909887589253128) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3359007) (lf 1098993765584830546) (lf 3359007) (lf 3359007))) (node (node (lf 1026919682631049378) (lf 963864884028997656) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 63227757764691) (lf 1004413778584485924) (lf 63227757764691) (lf 63227757764691)) (node (lf 16846332147) (lf 972892978165727252) (lf 16846332147) (lf 16846332147)) (lf 3391821)))) (node (node (node (node (lf 155659) (lf 3490139) (lf 155659) (lf 155659)) (node (lf 102816082665643) (lf 98966515908636) (lf 102816082665643) (lf 102816082665643)) (node (lf 7852499029) (lf 990883183862710310) (lf 7852499029) (lf 7852499029)) (node (lf 112434676557187076642734132) (lf 972870989006585892) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1400971) (lf 117660831105040) (lf 1400971) (lf 1400971)) (node (lf 64324987412501) (lf 131953610063926) (lf 64324987412501) (lf 64324987412501)) (node (lf 68725987057749) (lf 122608834936902) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389615675) (lf 9002920928561263624234) (lf 8389615675) (lf 8389615675))) (node (node (lf 83418980840616371656237060) (lf 107214061338670) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 138001260109995) (lf 8265123224305089069100) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047258149) (lf 765686710691774472) (lf 7047258149) (lf 7047258149)) (node (lf 17249050849) (lf 1044946171204288572) (lf 17249050849) (lf 17249050849))) (node (node (lf 778273) (lf 13422362640) (lf 778273) (lf 778273)) (node (lf 14564270217) (lf 891787499385962504) (lf 14564270217) (lf 14564270217)) (node (lf 7584194605) (lf 9002758786880050085908) (lf 7584194605) (lf 7584194605)) (lf 3326251))) (node (node (node (lf 7158066364012550996100) (lf 3178857) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351139264859291684) (lf 900805693018800156) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 135804116164759) (lf 891810589130145842) (lf 135804116164759) (lf 135804116164759)) (node (lf 8121147479) (lf 90167201726500) (lf 8121147479) (lf 8121147479))) (node (node (lf 1140973579) (lf 138551552344088) (lf 1140973579) (lf 1140973579)) (node (lf 134702322573477) (lf 136352864600136) (lf 134702322573477) (lf 134702322573477)) (node (lf 1135030266232520860) (lf 118761349439570) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 68727732019261) (lf 1044932977064640562) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12282159239) (lf 1008913531397734458) (lf 12282159239) (lf 12282159239)) (node (lf 68723570745373) (lf 1008905279020630068) (lf 68723570745373) (lf 68723570745373)) (node (lf 7449927719) (lf 8560117987306438590472) (lf 7449927719) (lf 7449927719)) (node (lf 3326211) (lf 8117513257211776352326) (lf 3326211) (lf 3326211))) (node (node (lf 1826967) (lf 117653516222480) (lf 1826967) (lf 1826967)) (node (lf 1053962173196812426) (lf 747678908379611156) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040911023) (lf 828743699323617300) (lf 16040911023) (lf 16040911023)) (lf 3277113))) (node (node (node (lf 2617319431) (lf 3309941) (lf 2617319431) (lf 2617319431)) (node (lf 1071952929991475342) (lf 123156845821996) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 136354476007624) (lf 118759604609080) (lf 136354476007624) (lf 136354476007624)) (node (lf 70926621122665) (lf 990882085223497764) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1224996691971784712) (lf 13087637548) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 93696104730989123407757334) (lf 136353804124246) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12987084341976450695200) (lf 1098999263142862940) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 140754468946140) (lf 990889781804892210) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 3959644179) (lf 131954482479188) (lf 3959644179) (lf 3959644179)) (node (lf 696325) (lf 963880277192114248) (lf 696325) (lf 696325)) (node (lf 108807751488355205487820872) (lf 909801898767892488) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3326229) (lf 990902975944425546) (lf 3326229) (lf 3326229))) (node (node (lf 417827) (lf 13825064984) (lf 417827) (lf 417827)) (node (lf 15101190345) (lf 990873288258060308) (lf 15101190345) (lf 15101190345)) (node (lf 1974505) (lf 1098959680723976212) (lf 1974505) (lf 1974505)) (lf 3342661))) (node (node (node (lf 13745036271621) (lf 3506557) (lf 13745036271621) (lf 13745036271621)) (node (lf 133603213598867) (lf 102266661453876) (lf 133603213598867) (lf 133603213598867)) (node (lf 9224371956933029675210) (lf 120952655151164) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141303956283577) (lf 9002956955159259398182) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14161207443) (lf 14631067738) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 810742496564248620) (lf 1515577) (lf 1515577)) (node (lf 1876163) (lf 9002677715489687502856) (lf 1876163) (lf 1876163)) (node (lf 2056439) (lf 8560199078488010473528) (lf 2056439) (lf 2056439))) (node (node (lf 10478164982626875818004) (lf 102258473893904) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 127008023044231) (lf 8855446079352376918102) (lf 127008023044231) (lf 127008023044231)) (node (lf 7315742795) (lf 6567779561946705330196) (lf 7315742795) (lf 7315742795)) (node (lf 3490079) (lf 1099005866923688040) (lf 3490079) (lf 3490079))) (node (node (lf 1368103) (lf 810743593928343576) (lf 1368103) (lf 1368103)) (node (lf 63228026183699) (lf 122610043355172) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577880243) (lf 9002956945263654748180) (lf 16577880243) (lf 16577880243)) (lf 3457359)))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 1204357) (lf 1204357)) (node (lf 102816082649227) (lf 117658213859356) (lf 102816082649227) (lf 102816082649227)) (node (lf 1761367) (lf 122606687453222) (lf 1761367) (lf 1761367)) (node (lf 139104933028069) (lf 801730897652367396) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11476885643) (lf 1335320) (lf 11476885643) (lf 11476885643)) (node (lf 31339638464533) (lf 12482936890) (lf 31339638464533) (lf 31339638464533)) (node (lf 68725987057693) (lf 1004418179181199434) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599019) (lf 1098997067743658026) (lf 16980599019) (lf 16980599019))) (node (node (lf 85771907383428) (lf 981891933230809140) (lf 85771907383428) (lf 85771907383428)) (node (lf 137451504287914) (lf 9298239971626505338924) (lf 137451504287914) (lf 137451504287914)) (node (lf 958565) (lf 7748434226463977652232) (lf 958565) (lf 958565)) (node (lf 2105593) (lf 1098993765584617532) (lf 2105593) (lf 2105593))) (node (node (lf 778263) (lf 16107044880) (lf 778263) (lf 778263)) (node (lf 1663051) (lf 1004418174752014344) (lf 1663051) (lf 1663051)) (node (lf 7584211047) (lf 8117333085738890510356) (lf 7584211047) (lf 7584211047)) (lf 3457327))) (node (node (node (lf 73733) (lf 3211631) (lf 73733) (lf 73733)) (node (lf 1417381) (lf 1080949679992766492) (lf 1417381) (lf 1417381)) (node (lf 9076798002144061571222) (lf 118759201955890) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986667575) (lf 891802893421166628) (lf 7986667575) (lf 7986667575))) (node (node (lf 5301723147) (lf 878300893853155356) (lf 5301723147) (lf 5301723147)) (node (lf 134702591025301) (lf 123159127523406) (lf 134702591025301) (lf 134702591025301)) (node (lf 794719) (lf 115455969452114) (lf 794719) (lf 794719)) (node (lf 68727329235005) (lf 9002902918560800620594) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 13745439023113) (lf 109964249694280) (lf 13745439023113) (lf 13745439023113)) (node (lf 11658900734476825231388) (lf 8265123228703135580212) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 16577798375) (lf 909801896486076424) (lf 16577798375) (lf 16577798375)) (node (lf 3293449) (lf 9003002008747719229510) (lf 3293449) (lf 3293449))) (node (node (lf 2214830105) (lf 1135030259721961488) (lf 2214830105) (lf 2214830105)) (node (lf 893021) (lf 801722103908155412) (lf 893021) (lf 893021)) (node (lf 62129856946281) (lf 972878684514353172) (lf 62129856946281) (lf 62129856946281)) (lf 3506491))) (node (node (node (lf 10134560903) (lf 3408249) (lf 10134560903) (lf 10134560903)) (node (lf 1974445) (lf 98967723868206) (lf 1974445) (lf 1974445)) (node (lf 104576584825608357357961242) (lf 1044936275599810616) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 13872528070710259515448) (lf 765703200144965670) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1812111379) (lf 13087703092) (lf 1812111379) (lf 1812111379)) (node (lf 135802102669491) (lf 136354072559706) (lf 135802102669491) (lf 135802102669491)) (node (lf 17248821469) (lf 134148204101727) (lf 17248821469) (lf 17248821469)) (node (lf 1056879) (lf 1098976173398786098) (lf 1056879) (lf 1056879))) (node (node (lf 10537361547) (lf 1080981571400237142) (lf 10537361547) (lf 10537361547)) (node (lf 12027736550504854519879) (lf 8265105225299742343240) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 136904835915977) (lf 8560235080896750436360) (lf 136904835915977) (lf 136904835915977)) (node (lf 3473689) (lf 990910679370924114) (lf 3473689) (lf 3473689))) (node (node (lf 1466531) (lf 15033171992) (lf 1466531) (lf 1466531)) (node (lf 131956429406408) (lf 122605479493652) (lf 131956429406408) (lf 131956429406408)) (node (lf 8255348851) (lf 8560181044298291658772) (lf 8255348851) (lf 8255348851)) (lf 3293511))) (node (node (node (lf 9195012228) (lf 3408255) (lf 9195012228) (lf 9195012228)) (node (lf 8929061900174174208146) (lf 117659824472116) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9224371956382669815962) (lf 134148203995196) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141303956185305) (lf 801734196187250730) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 7748434236364146507923) (lf 16107044899) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279119897) (lf 8855247897879028072492) (lf 66524279119897) (lf 66524279119897)) (node (lf 1892547) (lf 7305649318299359805448) (lf 1892547) (lf 1892547)) (node (lf 2023647) (lf 990910677626093624) (lf 2023647) (lf 2023647))) (node (node (lf 10478164998020239958036) (lf 123151744958480) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 8486466154191170060422) (lf 9298276029010826690656) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943787) (lf 7748371182666264117268) (lf 16040943787) (lf 16040943787)) (node (lf 3227941) (lf 1099005860212736104) (lf 3227941) (lf 3227941))) (node (node (lf 127005338427527) (lf 98961684070424) (lf 127005338427527) (lf 127005338427527)) (node (lf 12470512453668838203410) (lf 90167202013220) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 9224480056519836713138) (lf 1098997066267262996) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3195219)))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (node (lf 8633859947400709554314) (lf 136349911810076) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 103367511432038389123694614) (lf 945849386612178986) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1135043461982863588) (lf 9002812838871671652388) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 11611119749) (lf 107214866432024) (lf 11611119749) (lf 11611119749)) (node (lf 64325524299813) (lf 136351925076026) (lf 64325524299813) (lf 64325524299813)) (node (lf 8389369885) (lf 1004423676739420234) (lf 8389369885) (lf 8389369885)) (node (lf 16846315707) (lf 9003056036550084984874) (lf 16846315707) (lf 16846315707))) (node (node (lf 98966516703364) (lf 107214598209590) (lf 98966516703364) (lf 98966516703364)) (node (lf 33539064504349) (lf 819754093865517108) (lf 33539064504349) (lf 33539064504349)) (node (lf 15638241445) (lf 801715507710803976) (lf 15638241445) (lf 15638241445)) (node (lf 3187075) (lf 134154915053628) (lf 3187075) (lf 3187075))) (node (node (lf 1319067) (lf 900814488306286608) (lf 1319067) (lf 1319067)) (node (lf 7181393995) (lf 1044909887320743944) (lf 7181393995) (lf 7181393995)) (node (lf 110620845065368920025317422) (lf 801722101559345172) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3277107))) (node (node (node (lf 1122437) (lf 3441009) (lf 1122437) (lf 1122437)) (node (lf 11142328850567594819598) (lf 98967589650476) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 136904298930391) (lf 1044932977064927282) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712130743) (lf 909817291930681380) (lf 16712130743) (lf 16712130743))) (node (node (lf 13892706443) (lf 107212853379100) (lf 13892706443) (lf 13892706443)) (node (lf 1098979476296319124) (lf 14362001492) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1843423) (lf 120960775348316) (lf 1843423) (lf 1843423)) (node (lf 114852675792889672658288700) (lf 909824988512075826) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10330320810210796666888) (lf 1135017070347386952) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1515681) (lf 900819986669961270) (lf 1515681) (lf 1515681)) (node (lf 16040911015) (lf 1044909887320457224) (lf 16040911015) (lf 16040911015)) (node (lf 3440913) (lf 8117513259410799607882) (lf 3440913) (lf 3440913))) (node (node (lf 6509830169) (lf 1008892084880637976) (lf 6509830169) (lf 6509830169)) (node (lf 12322920488879339913230) (lf 891794096455729172) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1657395039200723052) (lf 9002839851673342902292) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3309885))) (node (node (node (lf 13355835527) (lf 3539321) (lf 13355835527) (lf 13355835527)) (node (lf 63225878437907) (lf 11677630510) (lf 63225878437907) (lf 63225878437907)) (node (lf 121510733439131) (lf 108858027065404) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905775554793) (lf 7453286337776762372134) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5570256915) (lf 13087752250) (lf 5570256915) (lf 5570256915)) (node (lf 100617327796375) (lf 138553498501216) (lf 100617327796375) (lf 100617327796375)) (node (lf 9445746397716005191840) (lf 6789068426640514777096) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 974959) (lf 101162318004280) (lf 974959) (lf 974959))) (node (node (lf 14698111123) (lf 1135026965952036954) (lf 14698111123) (lf 14698111123)) (node (lf 12027736550504854511622) (lf 9150593980134220103758) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 9150666052579048063176) (lf 118756383490056) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3391773) (lf 990907373990936658) (lf 3391773) (lf 3391773))) (node (node (lf 10773348927598900822020) (lf 783720896249823256) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 131956429406408) (lf 1004403882979688484) (lf 131956429406408) (lf 131956429406408)) (node (lf 8255332403) (lf 8117477200926966628372) (lf 8255332403) (lf 8255332403)) (lf 3244363))) (node (node (node (lf 13422895238) (lf 13086425104) (lf 13422895238) (lf 13422895238)) (node (lf 31339638579237) (lf 136351522422836) (lf 31339638579237) (lf 31339638579237)) (node (lf 68725987057755) (lf 945864779774967878) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445854497302812360920) (lf 118758664798250) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 46731190542357) (lf 16644333688) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711622839) (lf 8855337969871575646252) (lf 16711622839) (lf 16711622839)) (node (lf 1990851) (lf 9002749773083725561864) (lf 1990851) (lf 1990851)) (node (lf 8658067577) (lf 990893080339775544) (lf 8658067577) (lf 8658067577))) (node (node (lf 10805813397) (lf 85767544340496) (lf 10805813397) (lf 10805813397)) (node (lf 4899528713) (lf 738665112055087112) (lf 4899528713) (lf 4899528713)) (node (lf 1126030764498567338) (lf 738671709997269012) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3162407)) (node (node (lf 1035927981061849222) (lf 1117002666804314136) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1089988771729391762) (lf 1004400584578973734) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727597867093) (lf 1044916484659019796) (lf 68727597867093) (lf 68727597867093)) (lf 3342675))))) (node (node (node (node (node (lf 90119) (lf 3490135) (lf 90119) (lf 90119)) (node (lf 90068884478223274941366282) (lf 1080987063388209176) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7852433491) (lf 1004418176765280294) (lf 7852433491) (lf 7852433491)) (node (lf 112434676557187077582258228) (lf 972868789983297572) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 5033517067) (lf 107214061027344) (lf 5033517067) (lf 5033517067)) (node (lf 64325524299827) (lf 12214501430) (lf 64325524299827) (lf 64325524299827)) (node (lf 8389369947) (lf 1004423676470984774) (lf 8389369947) (lf 8389369947)) (node (lf 9445854496202495295672) (lf 891806191956049962) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 83418980840616371656237074) (lf 1135014320024813612) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 94905178124558541550665754) (lf 1080958476085788716) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315726437) (lf 7453250292487068925960) (lf 7315726437) (lf 7315726437)) (node (lf 8657969249) (lf 945866977925742652) (lf 8657969249) (lf 8657969249))) (node (node (lf 270363) (lf 12080021520) (lf 270363) (lf 270363)) (node (lf 13490512009) (lf 1004403881100640264) (lf 13490512009) (lf 13490512009)) (node (lf 7584194661) (lf 972868788909555732) (lf 7584194661) (lf 7584194661)) (lf 3162411))) (node (node (node (lf 1597579) (lf 3260771) (lf 1597579) (lf 1597579)) (node (lf 59926403964965) (lf 8855247889082935050268) (lf 59926403964965) (lf 59926403964965)) (node (lf 119311441649815) (lf 1004403883919212594) (lf 119311441649815) (lf 119311441649815)) (node (lf 1135043461982748852) (lf 118758262145060) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 94568470102148) (lf 119859854393368) (lf 94568470102148) (lf 94568470102148)) (node (lf 101716973740181) (lf 119860189937736) (lf 101716973740181) (lf 101716973740181)) (node (lf 139103322218653) (lf 122609103372362) (lf 139103322218653) (lf 139103322218653)) (node (lf 2072701) (lf 891810587452342322) (lf 2072701) (lf 2072701))) (node (node (lf 5838921751) (lf 927848738104918074) (lf 5838921751) (lf 5838921751)) (node (lf 33538661785629) (lf 8043708256622689763380) (lf 33538661785629) (lf 33538661785629)) (node (lf 7986815079) (lf 7748461248061741924360) (lf 7986815079) (lf 7986815079)) (node (lf 3285391) (lf 1099005860212703292) (lf 3285391) (lf 3285391))) (node (node (lf 1269903) (lf 981883680853491728) (lf 1269903) (lf 1269903)) (node (lf 1053962173398212802) (lf 1099000913752653832) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040943823) (lf 8560090972305744085012) (lf 16040943823) (lf 16040943823)) (lf 3424567))) (node (node (node (lf 11074183301) (lf 3424627) (lf 11074183301) (lf 11074183301)) (node (lf 16040452263) (lf 11543412780) (lf 16040452263) (lf 16040452263)) (node (lf 136354476007638) (lf 909828286174543928) (lf 136354476007638) (lf 136354476007638)) (node (lf 16577650871) (lf 1044953871812460580) (lf 16577650871) (lf 16577650871))) (node (node (lf 1224996691971784712) (lf 1135014318951071772) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 31339772796967) (lf 16912449620) (lf 31339772796967) (lf 31339772796967)) (node (lf 1585337444088922204) (lf 1044956066809110620) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 1153060609606975708) (lf 990910677223440434) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1269787) (lf 117660831105108) (lf 1269787) (lf 1269787)) (node (lf 1728707) (lf 900822185693216826) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 9002902895471056437256) (lf 1908841) (lf 1908841)) (node (lf 3178773) (lf 118760812675146) (lf 3178773) (lf 3178773))) (node (node (lf 303139) (lf 12214255640) (lf 303139) (lf 303139)) (node (lf 13893165199) (lf 1004418175557320724) (lf 13893165199) (lf 13893165199)) (node (lf 1974511) (lf 990873288056471572) (lf 1974511) (lf 1974511)) (lf 3195205))) (node (node (node (lf 1122313) (lf 3416479) (lf 1122313) (lf 1122313)) (node (lf 133602945179827) (lf 136351119769646) (lf 133602945179827) (lf 133602945179827)) (node (lf 120410684874907) (lf 122609640030268) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905775325369) (lf 972886382303821862) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12013707411) (lf 1597524) (lf 12013707411) (lf 12013707411)) (node (lf 1107986675685277846) (lf 6862999537914772619308) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1892581) (lf 8117233999950018412552) (lf 1892581) (lf 1892581)) (node (lf 2105591) (lf 891813888537444408) (lf 2105591) (lf 2105591))) (node (node (lf 1286173) (lf 196624) (lf 1286173) (lf 1286173)) (node (lf 127008023109831) (lf 1135039055815114836) (lf 127008023109831) (lf 127008023109831)) (node (lf 1117024664621449416) (lf 9003056017858387312648) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3408159) (lf 120960775454812) (lf 3408159) (lf 3408159))) (node (node (lf 1026915284114751620) (lf 981879282806915096) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 63228026200147) (lf 945846088077295652) (lf 63228026200147) (lf 63228026200147)) (node (lf 16443662547) (lf 8117513229723985657876) (lf 16443662547) (lf 16443662547)) (lf 3359055)))) (node (node (node (node (lf 9518673074317735018500) (lf 3342685) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 102815948431499) (lf 102265050841116) (lf 102815948431499) (lf 102815948431499)) (node (lf 6241820693) (lf 1004423674323501094) (lf 6241820693) (lf 6241820693)) (node (lf 139104933028083) (lf 8117333094534983532580) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1663115) (lf 119859854393360) (lf 1663115) (lf 1663115)) (node (lf 33538930286629) (lf 136351656640566) (lf 33538930286629) (lf 33538930286629)) (node (lf 53332555767837) (lf 1098987168514752575) (lf 53332555767837) (lf 53332555767837)) (node (lf 8255332411) (lf 990910676686569514) (lf 8255332411) (lf 8255332411))) (node (node (lf 99516339626131) (lf 878301994975412276) (lf 99516339626131) (lf 99516339626131)) (node (lf 138001260109979) (lf 9298140892434703007788) (lf 138001260109979) (lf 138001260109979)) (node (lf 7852630117) (lf 9002776794681489833992) (lf 7852630117) (lf 7852630117)) (node (lf 2105597) (lf 111057922768956) (lf 2105597) (lf 2105597))) (node (node (lf 221207) (lf 688144) (lf 221207) (lf 221207)) (node (lf 15638012041) (lf 1004411577682149384) (lf 15638012041) (lf 15638012041)) (node (lf 8389500973) (lf 6567806583544469602324) (lf 8389500973) (lf 8389500973)) (lf 3391789))) (node (node (node (lf 1089541) (lf 3211625) (lf 1089541) (lf 1089541)) (node (lf 11611234469) (lf 8043681221830785957916) (lf 11611234469) (lf 11611234469)) (node (lf 135804116066455) (lf 1004411580500721714) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147447) (lf 1098968476816998436) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140973575) (lf 10940022812) (lf 1140973575) (lf 1140973575)) (node (lf 134702322573461) (lf 138551887888456) (lf 134702322573461) (lf 134702322573461)) (node (lf 1135030266232520860) (lf 122610043732050) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 70926889558125) (lf 97863783120946) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14429642887) (lf 1080971125435793466) (lf 14429642887) (lf 14429642887)) (node (lf 11658617006051033448476) (lf 1080962874132299828) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 7986798631) (lf 828737105475076104) (lf 7986798631) (lf 7986798631)) (node (lf 3350935) (lf 1044953874094161990) (lf 3350935) (lf 3350935))) (node (node (lf 1826959) (lf 123151745450000) (lf 1826959) (lf 1826959)) (node (lf 8634058124478159274122) (lf 1004393986301149204) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040714415) (lf 7305739396888977145876) (lf 16040714415) (lf 16040714415)) (lf 3359035))) (node (node (node (lf 4764803079) (lf 3342709) (lf 4764803079) (lf 4764803079)) (node (lf 1433773) (lf 131952938975276) (lf 1433773) (lf 1433773)) (node (lf 1794139) (lf 122610043519032) (lf 1794139) (lf 1794139)) (node (lf 66528306077753) (lf 9003001990056021557284) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 149535729000456) (lf 11678277678) (lf 149535729000456) (lf 149535729000456)) (node (lf 93696104730988573316399126) (lf 138552827412566) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1585337444088922144) (lf 1099000919389798492) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 139105000128732) (lf 9003001997752602951730) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 6107127819) (lf 138551552344148) (lf 6107127819) (lf 6107127819)) (node (lf 1459221260487163908) (lf 981894675970031688) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 13282160193960349040712) (lf 9002920909869565952008) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3375385) (lf 9003002010946742485066) (lf 3375385) (lf 3375385))) (node (node (lf 1351843) (lf 688152) (lf 1351843) (lf 1351843)) (node (lf 16174932169) (lf 1004423673115541524) (lf 16174932169) (lf 16174932169)) (node (lf 2105585) (lf 7748524305053594992660) (lf 2105585) (lf 2105585)) (lf 3162439))) (node (node (node (lf 40133852274697) (lf 3539325) (lf 40133852274697) (lf 40133852274697)) (node (lf 6863008549520194945170) (lf 109963242962996) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8191345281055680184474) (lf 122610311200828) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905641238745) (lf 990910676418134054) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12013756563) (lf 14631329882) (lf 12013756563) (lf 12013756563)) (node (lf 31339772813337) (lf 7896017206044386557996) (lf 31339772813337) (lf 31339772813337)) (node (lf 1876131) (lf 6272631650169745866760) (lf 1876131) (lf 1876131)) (node (lf 2056431) (lf 909828287046959160) (lf 2056431) (lf 2056431))) (node (node (lf 85837127663781805736280084) (lf 113254932348944) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8486466157489772093634) (lf 9298167937122211463254) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7315742763) (lf 6789140490831622602772) (lf 7315742763) (lf 7315742763)) (node (lf 3522847) (lf 134154915053676) (lf 3522847) (lf 3522847))) (node (node (lf 10847144907794593103878) (lf 900815587817930776) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12470512453668972429395) (lf 990882084351082532) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 16846315731) (lf 990910675210174484) (lf 16846315731) (lf 16846315731)) (lf 3490127)))) (node (node (node (node (lf 1335429) (lf 3440993) (lf 1335429) (lf 1335429)) (node (lf 129205167055019) (lf 119857237147676) (lf 129205167055019) (lf 129205167055019)) (node (lf 12617996332616565440534) (lf 1099000915765919782) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 139104933028021) (lf 972875387053162532) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 13624369291) (lf 1597464) (lf 13624369291) (lf 13624369291)) (node (lf 64325255864357) (lf 119859250413626) (lf 64325255864357) (lf 64325255864357)) (node (lf 8389369941) (lf 118760812568650) (lf 8389369941) (lf 8389369941)) (node (lf 16980599003) (lf 990885383758381098) (lf 16980599003) (lf 16980599003))) (node (node (lf 98966516703378) (lf 1008913530995081268) (lf 98966516703378) (lf 98966516703378)) (node (lf 137451504287898) (lf 9298276000423524368428) (lf 137451504287898) (lf 137451504287898)) (node (lf 7852564517) (lf 972875385174114312) (lf 7852564517) (lf 7852564517)) (node (lf 2105585) (lf 120960775323708) (lf 2105585) (lf 2105585))) (node (node (lf 516111) (lf 16643981328) (lf 516111) (lf 516111)) (node (lf 6107553867) (lf 118756383383560) (lf 6107553867) (lf 6107553867)) (node (lf 7584211023) (lf 8560054943508725055508) (lf 7584211023) (lf 7584211023)) (lf 3506479))) (node (node (node (lf 2483200005) (lf 3285391) (lf 2483200005) (lf 2483200005)) (node (lf 1433647) (lf 1134992876326518812) (lf 1433647) (lf 1433647)) (node (lf 9076798002144061472918) (lf 122610043469874) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130803) (lf 972888581192892452) (lf 16712130803) (lf 16712130803))) (node (node (lf 5301723143) (lf 878301993364799516) (lf 5301723143) (lf 5301723143)) (node (lf 134702322458773) (lf 131955220676686) (lf 134702322458773) (lf 134702322458773)) (node (lf 778331) (lf 122609640243282) (lf 778331) (lf 778331)) (node (lf 68726792364093) (lf 972888582132416562) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 31337759301641) (lf 963880284506996808) (lf 31337759301641) (lf 31337759301641)) (node (lf 516155) (lf 9298167918430513791028) (lf 516155) (lf 516155)) (node (lf 15638257863) (lf 945830694041911304) (lf 15638257863) (lf 15638257863)) (node (lf 3326217) (lf 1044943972449714246) (lf 3326217) (lf 3326217))) (node (node (lf 2214830097) (lf 10469212184) (lf 2214830097) (lf 2214830097)) (node (lf 182526178721866) (lf 1004400583371014164) (lf 182526178721866) (lf 182526178721866)) (node (lf 70926084186217) (lf 8117396136133673811988) (lf 70926084186217) (lf 70926084186217)) (lf 3178813))) (node (node (node (lf 11208302727) (lf 3424633) (lf 11208302727) (lf 11208302727)) (node (lf 16107552940) (lf 100067235512366) (lf 16107552940) (lf 16107552940)) (node (lf 104576584825608357357895706) (lf 101162318291000) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 13872496543863466164280) (lf 7453250308979743342630) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3422724115) (lf 12215148598) (lf 3422724115) (lf 3422724115)) (node (lf 101717107859607) (lf 138553095848026) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101304993) (lf 134155384815724) (lf 15101304993) (lf 15101304993)) (node (lf 1056863) (lf 118759604322360) (lf 1056863) (lf 1056863))) (node (node (lf 12550643867) (lf 1135024766928781398) (lf 12550643867) (lf 12550643867)) (node (lf 12027664488512367419398) (lf 8265123239698251857992) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 136905372803301) (lf 9002956938666584981512) (lf 136905372803301) (lf 136905372803301)) (node (lf 3490073) (lf 118761349546066) (lf 3490073) (lf 3490073))) (node (node (lf 1351717) (lf 16107044888) (lf 1351717) (lf 1351717)) (node (lf 15034073288) (lf 1099000914557960212) (lf 15034073288) (lf 15034073288)) (node (lf 7852679251) (lf 891794097328144404) (lf 7852679251) (lf 7852679251)) (lf 3342663))) (node (node (node (lf 109960357789828) (lf 3441023) (lf 109960357789828) (lf 109960357789828)) (node (lf 8929061901273685835922) (lf 119858847760436) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1810525) (lf 134155384815676) (lf 1810525) (lf 1810525)) (node (lf 141303956185273) (lf 828755793951522858) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1220629) (lf 16107462768) (lf 1220629) (lf 1220629)) (node (lf 11511308765289750364184) (lf 9297969755648862617644) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1892515) (lf 972867688592605192) (lf 1892515) (lf 1892515)) (node (lf 1958111) (lf 1044953873154637880) (lf 1958111) (lf 1958111))) (node (node (lf 10537361557) (lf 131948911722512) (lf 10537361557) (lf 10537361557)) (node (lf 8486466157489704943750) (lf 9298276037806919712880) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250187) (lf 972867689397911572) (lf 16846250187) (lf 16846250187)) (lf 3260709)) (node (node (lf 819750800901554310) (lf 981883680853491736) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12470512453668972421138) (lf 122606553235492) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 2007157) (lf 8560280123490093989908) (lf 2007157) (lf 2007157)) (lf 3227987)))) (node (node (node (node (lf 1335431) (lf 3539297) (lf 1335431) (lf 1335431)) (node (lf 8633913990596238000266) (lf 138548935098396) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 119311441748167) (lf 1004423674591936554) (lf 119311441748167) (lf 119311441748167)) (node (lf 9298276040563618513076) (lf 828752495416639524) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 94568470102148) (lf 109964249595928) (lf 94568470102148) (lf 94568470102148)) (node (lf 64325524299797) (lf 138550948364346) (lf 64325524299797) (lf 64325524299797)) (node (lf 105181121531399715726983196) (lf 1044946171204288575) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 16846250203) (lf 1098971775352274986) (lf 16846250203) (lf 16846250203))) (node (node (lf 1237015) (lf 1008913531129298998) (lf 1237015) (lf 1237015)) (node (lf 68723570860085) (lf 7379535397975390371892) (lf 68723570860085) (lf 68723570860085)) (node (lf 16443547813) (lf 9002812823478508863496) (lf 16443547813) (lf 16443547813)) (node (lf 3195139) (lf 1044956066809086012) (lf 3195139) (lf 3195139))) (node (node (lf 1319063) (lf 94563637493776) (lf 1319063) (lf 1319063)) (node (lf 6107521035) (lf 74774039224328) (lf 6107521035) (lf 6107521035)) (node (lf 16175194347) (lf 7453286327881157722132) (lf 16175194347) (lf 16175194347)) (lf 3309875))) (node (node (node (lf 10000343173) (lf 3457393) (lf 10000343173) (lf 10000343173)) (node (lf 11745452199) (lf 100067101294636) (lf 11745452199) (lf 11745452199)) (node (lf 136903762043081) (lf 122607492759602) (lf 136903762043081) (lf 136903762043081)) (node (lf 16577880279) (lf 972892979239469092) (lf 16577880279) (lf 16577880279))) (node (node (lf 11745222791) (lf 963877533110681628) (lf 11745222791) (lf 11745222791)) (node (lf 9002839869819446395028) (lf 14630469716) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1827035) (lf 127557845188703) (lf 1827035) (lf 1827035)) (node (lf 114852675792889672121417788) (lf 9002920932959310135346) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10330428900450345598996) (lf 113262784577614) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 2105529) (lf 8265069186607118663734) (lf 2105529) (lf 2105529)) (node (lf 16577781959) (lf 74774038937608) (lf 16577781959) (lf 16577781959)) (node (lf 3457297) (lf 8560235117180634153034) (lf 3457297) (lf 3457297))) (node (node (lf 6509830161) (lf 1080949679992307736) (lf 6509830161) (lf 6509830161)) (node (lf 13893198023) (lf 1004411578487455764) (lf 13893198023) (lf 13893198023)) (node (lf 1657395039200723048) (lf 891794094777925652) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3326269))) (node (node (node (lf 11208417415) (lf 3187075) (lf 11208417415) (lf 11208417415)) (node (lf 92487031301390908245950482) (lf 117659421818926) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 138003542139083) (lf 122608834625596) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905775554777) (lf 972878685722312742) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 5570453523) (lf 13422362659) (lf 5570453523) (lf 5570453523)) (node (lf 135801968418983) (lf 136355548954736) (lf 135801968418983) (lf 135801968418983)) (node (lf 942181) (lf 666607515668217864) (lf 942181) (lf 942181)) (node (lf 974943) (lf 1098979471933276216) (lf 974943) (lf 974943))) (node (node (lf 12550627467) (lf 1080987068958376032) (lf 12550627467) (lf 12550627467)) (node (lf 118211393167559) (lf 1008923970718318676) (lf 118211393167559) (lf 118211393167559)) (node (lf 1117024664621465828) (lf 1098997065461956616) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3473693) (lf 9003002015344788996178) (lf 3473693) (lf 3473693))) (node (node (lf 88255274414894044026257412) (lf 810742494416699416) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 16107962568) (lf 122606552842276) (lf 16107962568) (lf 16107962568)) (node (lf 7718199347) (lf 8560199058696801173524) (lf 7718199347) (lf 7718199347)) (lf 3260747))) (node (node (node (lf 13422895236) (lf 107212852920336) (lf 13422895236) (lf 13422895236)) (node (lf 31339638579221) (lf 138550545711156) (lf 31339638579221) (lf 31339638579221)) (node (lf 53332555816989) (lf 1004418178912763974) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445854497302812360888) (lf 990885382684377130) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 46730922074117) (lf 16644595832) (lf 46730922074117) (lf 46730922074117)) (node (lf 16711622837) (lf 9150485875051465343020) (lf 16711622837) (lf 16711622837)) (node (lf 1990819) (lf 6789149491433807593480) (lf 1990819) (lf 1990819)) (node (lf 8658067569) (lf 9003002001051137835064) (lf 8658067569) (lf 8658067569))) (node (node (lf 121506840682645) (lf 1008892084880637968) (lf 121506840682645) (lf 121506840682645)) (node (lf 57729259986953) (lf 1004392885984198664) (lf 57729259986953) (lf 57729259986953)) (node (lf 68727060930667) (lf 9002749779680795328532) (lf 68727060930667) (lf 68727060930667)) (lf 3211559)) (node (node (lf 8486322024707295297670) (lf 1008919572671741976) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1089990970752647314) (lf 1004403883113906214) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 68727597867061) (lf 9003056024455457079316) (lf 68727597867061) (lf 68727597867061)) (lf 3424597))))))
set_option maxRecDepth 524288 in
private def p27931 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cd6418872f90221cd22edc1d10a7207e2297c0b104790b2629785db059213940f8872f1055413634c8318a09715ec04c821ea093129c1ef50478dfa17fc35e50458a1615422d4c5ad0b52140a821c393078a0dda797c38106fa3cba820c3810a160d3a81fc6ed0dca1a1281ec6ff0d7940ee0e5808704111f2e40887ca8e9720443a550398b96171437c41e3808a078a81bc7cd0e9b1f043a650359aa6101c6b146a589e213cc3524f838a863e0a819c719038a0d02818c70f0d9940be0df902d81621cc2815c599067602c411d5029896a1c1c26646d181361b4402d802ca037073c15b901a8e57143c019872aa04f1e643a3502581521c2437c50238686130c26083768cef199433b86f8a043093404980c307551e6642f8798a03f16342c48b10a03b073c158901b808e07a280cc0f308010b2e19c82ca8e4f1c9c3e350178a3a40561198ff4a027023c1d4501182b205541d4479190e61e42807c4b5099a05b4806c8152017219c3ae40a98d2a1a4c28140a5814a004c05441fb83a207ea804c08f07553e0e0e88f82a00f15dc1d583a7004a1a6c28150058a3619c42af50038322032a800c697094a1b327ffc14b08ad3ff604783ac9ff71294367481b903a206a7fcc51d1fef08d47fac04503cd3fce38a86930c1e1b227f6c69102a20c1a7f5c6a11fd3167c37c4fe3897e1a8c37c4fdf8be603cc1394fd9851a104406b810a9f9f14340ee4fcb8a6201441ad4fc79d4a1f3e03887338ee61c9e4308732800b14140028ef70a3a388477c851b1df600ec3938ed70e57071c14e822b03bd1c9e76b87770e4e212c0028ef70a363bec77c851d1c42141427684e907663f7c1da8ee91dea1cac1d68fe908b2175c778471d807a0282343ce211f963bea341c6990df1076e34386e70d0500160028d29006a076c3be8ee883b7076c77d8fe3000a34a41c08fc70f8a1c743e784ed09d23f62395c411081a101c6da8ef51de203a43954fc78a0a13b4274834f081a101c7e783ac8f0f3eac3e2477d87663be2002c0051df11cae27684eb080e3f1a002cfdf03b63bec002877d1c421cac27784ed05420a2c6da8ea3007e039c016472b807a3fac3bc872b0f961df4710803b000a076c77d850509de13b401687871b6a10441a7837900ed1e1e06887790e561f2c3b8871d0fe6076c77d850501ce03a47518ef10bb2101c1f9834f082a1e1a7f5c77d1c4200ec0e3850503b939e601e80a28f0f13b4273837906f60dd4771477d800a010403a40059df23b5c7f58e791fda0164771852900ae397c02a8053009200740088c4f000a388401c8db5046a3fba002c2290ade00040e481db1df6141427784eb053a07643b8871d0efa1e1c3cc81f104120014162830304ee3a8a7f5cfeb1fda01540298011189e00e46da82331fdf027c0bb817d03613fb67f68fef1c4208d400880a29fe316cc12b4fef80ae397c0e481db1df614147e581dc9fdb01647718049003a1de439587cb0ee21c743e7852903b63bec28284ed09d60dec1ad834f082a101c1fe8ef09fd7076c2a385209fd30a747f3c6b30c153f966da829b1dad3f467108fe51df1076e7f1851f1c4200ec0e38ef90a0a3f440ed8fe584563b5a7f1cfdf1df13f863e5872b0ef23a927efc3b3011e3ba27e8cfd11b6a0ed477a8fdd83063f6e02180a09fb30eac1dc83bf1dc614a47ebc04f06b13f463bc872b0f963f447eac3b31dd13f4e01e80769fa313b42748fd31fa20eb27e9c51f1c4200ec28d8ef70a0a13b4273834f06f20dec1c08ee31a520efc02c83729fa310242078fcf9dea11647784fcd8e4e212c3054fcb853a3b5a7e4c64702620b9a7e3cef108b20ffa7e2c01b002601da7e1c40b01b2042a7e0c5170542077a7dfc647026210d27dec1b90336132c3b2887310253eee3bb8749906e1d227dcc65d0cd21be27dbc6590ceb1d5c40e885a823b14740f24117823a005408b407f811a027a03ec07f002201f2331c6630cea1be27d8c3451f613ed629c82d700be07f27d9c0e502253ec62bd809907553e9e046823f0439039607280e303613dfe7d3877c9ef3130c2d783ca9c1f08a470746d182ee05f404d81b101c63de2367c6cf0dca1b427bcc1d1014200b40bb817d1ef11e160ea82af1efd1cbe39787849f5f1e0c3eac8110fa93eb637185bf10e221cc41c47d990be1f627d5c71d0f9d3e7e0738118800b001400182871f3d3ea63e78fa790be20b27d2c85f0f0d1f6e3e887da8ff31c9c3fc482f8a520d62390c721105d3e8e07481149f43008c08a4f9f860a1764130479d8e4e1e723e8c7210fa13e760e782b103c51dfe430877e9f3717342b04f99839e078a7cbc0e702351f8639587e09f2b1c0c32a41e7839e079a7c9c85f0ef93e463cd878990a21e220f5c1cf03d53e3e29585509f1b033c7c5c8190e7f210439f4f89825604bc0164f87825a04a40164f858d2e05642384f8380c607f20cbc19703221a3418486bf0f5e21cc4314f818e0e12dc05881bf099a1cc640c86278e621cfc06546218c4e13ac3104f7f81ce17a41394f7b82aa05641d64d4386f60e046a14ea5838e076a140cea51ef60a04717827d1d613a96752829304f60a3c70e4f7d8dca055c18b428185020a5c70a4f7b9ef63a967528287053a384a752ce2505063a927bdce1f1d420a2c76f4f7980be06c27bbc0430235) (q (ReplayFast.packedGroup 6 0x1a8c23a46278372424486288190322189a870c635024e106a861c5972185437e27582728ecf402c3b350dd8d7e1d8e3b1886ea1b705c43af80caa1b3015c0fd50d78a7207ea86ac1250285434e0ac8472a1a3165c1dd50cf8a860dd2866c68b08ad43160dc90c4a1971bfc8659090832f1a3435f819710c61e4411d45c181fa05ba2ddc5c10daa16ea865c815103220d441b86bf0db616f2864c81b099d431e02081e8a18b42448068170a18702cc1dd50c18e7e033285fc08f014d42f634b8472a177402c3a850b9a16a133a85bc14b0d160f8c22a50b59036210a7eccfd9019942ce3f38738a163166c11e475f8e7e1d7a857c7f90f9142b685386bf215720d440a50a99f16033284dc81b214d421e3e58768a09f011c28e81e8a0831cb44094f8d837e3e34853502180a601540d8500f8e521da2803c1930199400e80181709fff3e348484fef8336209a7f4c0cb0b7a3f663a188449f9f00f404f8fc7803601d27e0c51521353ef61af84369f4f02cc0664f8180823e6243dc701092a429a43cc0f30be609d243bc011003a046a43ac6bd0a1e1afa10ac1d504291b4602186d090e7010c7f74871896a3ef2433c47b1f010b260e482c890cb0dfc82748618372403a42fc345204121660198fc689971c142654851896e421a425c0352081211e34a8fe88a5f0cec2974841896e3ffa41fc0371f8120760e38fce90230d14803480d80723f623e1c1d31f4d08ee19d823a8413072c104420b8396082a103c1cb040d0b3619c82cc83e307240f841ef839207ba11ec33b04790b3e19c82ce83bb071c0ee41d9838e07620efc1c703bd09860e6826088af12dc22b43bb89760eea3aec7c30eb903863e180e08f571f0c3d547a38f861e8a3acc7c30eb11d0e3e18742833720740cd4761903a1d823f7c81d0fdd1f0640e880c8e8320743a04757903a1d5a007c7c1001d1efe3e087be8ef71f043bd47378f821cda3d0c7c10f411ca640887288ff720443fd4837908220fa3f6c8410fd91e5642087948bc321642f047ff90b21ffa402c859100920d643388649017219c40547e590ce1f923d8c8670f611e3e433878e904721cc411472d90e61cb2404c8731011200643988008fcf21cc3f347af90e61eba3d2c8730f4920ae41b884a8f7720dc3dd47ad906e1eb23eec8510fb91ee642887b88b3b21842ce476d90be1db238dc85f0e351fce42f87f28dc721ec371482990ea1b8a413c8790dc5209643b86e2904721c437145e1908e17822cec8350b39139641384e490432094272476f904613923b6c82109c91dae41584e48ed320a4272419b8eda066a3b2c76b03351d763b7819a8e8b1da40cd472d8eca066a070c74501c1003e396800e8e531ca400747258e4a003a391c723001d1c7e38f800e8e371c6c00744cd837212d4266881510ce1d740a4816f10ca1a3435e881310e61ebc1468307866e0c1a184c3370611115625b8454883312e420c441d8972107220bc4b9082d106e25c841a877b12ec1de50a7896a132a263c4b5098d132625a84c8a12b074c84a505d83a24172832c34720c9078e0e781e2a12306fc814503b8ae240ea808c3452021404e1a29012a03317cc80c4ffd868a3ff27f6c3371fd904760e7811ca0130d148044f85894a3e127cec0471f3907a60e781e883cb073c0f243cb89860f2a10cc1d3043108760e9821c8437074c10d446d897e11b21d7c345075d0ea61a283a8874f0d141d343f9868e0fe20fec1d103f907e60e881f883ff07440ff421f83a6087a137c1d504dd09ce0ea827288030d1c20043fb868e0fea0fbc1d103ed0dd61a183748873130421c4437898210da21ac4c1086909de0ea827684e30754138427583aa09d2110c1d304410dde1a1837686e70d0c1b9436f86860dba1b8c34306e10eae1a283aa875b0d141d643ff868e0ffa218c4c1086110ce260843289bb12f426e4475897e11d2238c4bf08e111be25f846e88e712fc2394f7b868a3dea834c3432121416e1a3905aa097074c82545018a0241a280dc51f20353efe2608fbe9fbf07547ef4fb583a23ed2813c0d704be409c08550a5827e428e40b875390b21d4a3b3c7670335428601c834ea13f41c408548078f52207440347a790b21e9a84ec20d0625426e3049099869e425e3e5884c9cdb035c8394d859b0a39b284ac24101220872849c74b1099092e37c824b03614246031854306ed02fe0ea86990d2609da05dc0bf017600b2847c4f5004207ea846c407082237921fec34707f9361620384111b09422e0a4816ea1131c1424790790372207c0b787638f861d8a843c1510d220f8c22a50858d320c52267c4b5099d420e26084bd0885420629c8562a0ff073c11f822f03f6006c10c507d8b42167c281507b902e215e42c8856a0f312d40dc848f099541de29c855ea0eb37ec2048f5ea0e700e40849071a06e0d3a1fec5f307f941be38586c89cdb36342048e6ca0db2f5c2048cba9e2b37342048f1487fb03cc1fe506b808608c403f506989ea00840fe50678082015c03a478d8f821e32832c0e907fd418e00c802100e9418600e8074a0bf130425e8446842b09dc016821502be0c6282ec05703f9416e25f84c107f141662a0853d0df1097e0e6825ea0af0d1c07483fca0ab1a6418b4fe98e163fa2829c70f068141461a383fca09f14a4027855100e6) (ReplayFast.packedGroup 6 0x4a3e26084bf24e5424e849860aa51b17a4312528b83724a2694190a6a50f08d47ce5285897e130c8095283a16a16fa940c057007e01d293fc4c1097e49e293ec64b20bd49ee2f3905aa4f303a41fd52778c96111a93ac673088d49ce1a39018a4e30a840ee526f80b20dc2936c7010d8149ae38684a7231d49a63518163063117762ee868d04c1433e03190cea4cf12d424685fd0996499683d8654a4c71c4434246838e161a0a930c05103dd497e33d8562a4bb14dc1b9525b8d2e11b292cc3d30965495e2bd83aca4ab43f47525253895205642595251895212cc927c15908e949362e786f9089a18ec222524b8a5601340f74fd78a520dfc7eb524985a207f2923c6990d9149162959160a48714a41bf8550a48313447b9523f85a209ca91ec6ed0dce186c36451798c8e45e23bac01b0755083e3dc877482bf083c0af8312a467037c14182612466077a8b3c2af22cd48ee01180a68eff1dfc3b9523984c22034192860aa46f008c05152358a2e17640ee825f24671e643b842f7858e0bda918c00d04c148be3398622a45b19cc31051b98bbe46e2915c2610f421daa914c3792389489e27484f90c3948961c6807ca4470efc1ec5221870a1572257c4d1095d487e7c981eea43b006c051521b89e613ac2b151db807a476a7f3c40b0bae3f9a90cc5891fd1485e02c8076a42b13441c683dea427005401180a08e6b01c439a854ea3870c148e152118a52153a907c05723f148362f39050a41713e411052098cde1572903c18301411c9e01a834f0e4e01c2902c7d50ed1480e01a87cd0f8e1cdc390807305e64112900c51f056e07aa8ffc01103cd47f61c09044a3f713441ed51f9807e0e3403b51f7824a45cc8fac675027d47ce2d9854e9cdb104473651eb807647ac0ee51f1809e01ca8f7c4f90c3d47b6008801d023147ae3b98721235547a687381dca3cf013c09d8072a3cb13c4291900907720d6287ac4d107bd20be01a83b30a520dfc02787710ef21dcc7d5872f0e4220bc03980710a9e06ec05985b521e9478e3b78550a3c315bc3b650c989e20eaa3d4d0c90f51477e28690ff10391cce3998ea48e3f1f4438f47fb8ff61de28d9c037052a04ec8d951dd8ab619f28edc07723b3006c05051d78a363e6a1eac5cd07a9475630b844ca3a70efc7d843558a520d528e8c4591ff9473e2688444a39b134425951cb8f521d5c09f51c98bce18728e3c0f30be609da8e2c4d10899470e000800304123e4413051c18a3e079a8dfc23503c946f62f48270a37708bc0f551b9860a09828dbc1831eed201e4039188a36b023410c51b382123eec40e51b186fe14a4027835aa35f00dc8d6c1091f7607728d5c37b0a5241128d4c41f071214dc1ba51a78bbe037c1f951a5802a07a28d1c5d90c112c8e403841a963f179c8324a23866e1a3441145f194462c8c1928b1e8bdb17c42f651a18d1a1afa882c0b92209467e0198517052e01cc39981dca33b0494382919b837a466609f8753102e133a8cbc1630d4611c28abc70122ad4656389918ea32705243468306a3231914175518f838613728c6c1bf2241462e0df84cea31318d409382cca30f04943168418a30b1e9c3d950dd893a43728c1c2590bee0b028c0c9db0b16275a8bfc519069d42ae85586c0a1bb0c9486e517d8b2e16f28bdc2f3024618bc1665179826210e28bbc68b215945d60de8142a2e718b432a517181e203b40d8516f8b1a162458b4a378922124c2458a36a1d71c140de90eaa2db055c0d8516b82ae0c6288ac06f2229453e093914ea2030aac880516982ae41528b3c5e90c4545960d39095063144760db88398dfe44722b3c823107115962b284e70acd400e0db87410ec2400a43dc1b70e6221ea88fc707037e447a8b1c1270c6a066c3d482caa227444c06550e5837e43940665041896a049482084cea2c301340f8515f80de050a8aec18f0611456e0dc887a8fdb1fb440c4fed84b63fb2437c48d037a455a3d1c7a310dd45660988436a2af429c8aad0ab0d79065e1018196a15b1c048565153868e0d14237515182ae06128a7c635059545368a38142a297180c0818dfaa293162c7f4475f819a1d7c0b750dd82921a3486e8170a28f1d4c3a250cb8b16432a8a2c7630d79133624a84cc8edf1c843b75143829a0c1a8a0c5510e421f1a89fc6a104220c6289ec03f204200b289dcf1d0822371289cc03f226f408403a5135a156429a899c53f06e942ee85d816ca26313a427c8622a25f147c0f2512d9f320794009912b89d20872894c805102d43d687a83baa24f146c311512581fa05b2891c80b1029448605980caa1cf439c1a7511f8b2e02cc7f4511d8b1243da88dc04703d144664008813099d445e28e856282ab054c0aa802ca22b048c0a142dd83620b7412651138e7e1d92888c1ed05d11fa640587e8907320e42de50e9a1d20332887c1572099443637386ed0d99442e34c86cca21303a408c463f8c7e1be2883c397220b166c1dd51038d3a0c5c2f6c5ed0df1440602381eaa1ff154487ec7210ee53dee7bd83caa1f71a8418c50f98d2e128436650f7816216647f450f5a166032a879c0b1019543c638090a6a1df01bc06650b9a17216f2876c1bf00de43ae26790a3028543a63a9873ca1cf1dec3e650e59f16133a22bc691072e115a871c0b90779189e24a8626a18b))) (q (q (ReplayFast.packedGroup 6 0xed408d435b84f20dec28591010de21bac01d83e5069e1f1c39085510c961b34310400b87e60e64201839d06b6002c08d83e518a60a3c63743e584f2010c0c18f97164d046e13c804317ba2fc40c18bdf023609ec0738bda86b712f425f803b17e2417c0c184ad0c2e045a005c40306f6142c88084bf0ad22c8c7d583e50eda002c0e381cd06b62f6c1f182af12250f9628584c1097e0f941f385df16660abc2808bda964712f425f877103ba31fc5f845698a1615a42b68bb317ca140693e91ea880b44040d686f50a8e302c5c787c3073a2f6493f81c70a1a301c5d78b83080a2efc174878517fa177c59181dd182a1dc4280876c880b305c2029293181d2ebe5d78c17053a30025d7c1ad0dea2efc5ff82e904fa4aba5c7c39917070fcc1bd85471646142c1a787c70e42302c82f864b23552c8e01c803b0f862f6220bc1f7047e0c621cccb230732105c14d927b0812319a20bc39916460fcc5c1927b006e143425e84c1081232bc93a841697070e6493d8b230a1a0fcc25e84c1081232bc95691ea87332c8c28681d7038e03dc88084c1097e130c208906d182e0d1c80c83fb20b631040688023003a13cc2e884f905120ebc655839904be0b140fe43998f3a139416083989647151c5918b8308222fea5c1c0f7097a130425f8b83082241b460b8cc507f6416c00a801d09e613ac93781e89707104486f8cc49647102493d92c317d1105e62584171729219628f82b3245d105e82f813b0c962192200c03123cd0fce2a383f308021f0c8f48c83175e2e0c42587c70e4212f42608417088d201e15981e8882f2ebc5c183812202192c82244018982130c95943f387e60e74200927f171d10065d78b83006614340e39101080232442eb841716461db43b88806964715a45d98c7a882f13042619069082d201e95d81dc882f100464885d7175e2e0c019850d038e440460a85010eda1dc420b92b48a0315a42b68bb3180910061f98401073a2ebc5c180330a1a212c3e6877b03ba4ad420b92a11ffd105e60a822b1ffd10061ce84bd098212fc261927f171e1004834840318fe321a200c39d24fe2e3c25e84bf080631fc60743f3a3d210046418baf170600cc28692c503ba1dc43bb87990fe620ac8d991ad18063e7409a8501185e0fcc5c78807082e48d493d8c90900f130455e4417900e105a1f9c5df04be0fcc8c48635164514061688501177e3244938927d0c11100606c80d708022e3c2f98c2e9807300c1a18baf170600cc28681dd0eee20ac3bc87cb097a13048d98f9d069e0de4225864b0ce632449388608a58b0a6c7ff4baf975e4b12950c283051e30bc9508f9c8803130425f80d101b210045c74baf870e2eba938c4c1097e175c2ec8b8f203230ba646c03724e131ee63d856d19194b1660192c180ae00f403a52bf846a44ba95dc29d1ffd30be26084c3185d4abe3c28bfca4df07f417d8446a3d3104420491e91921480601c834f0f8a1e6406b825f22f641ca8f4d27b171d47860c1811698ff060c2554c2f985e41a45fe4b8f8982130c603906918fd2e0e26084c3171e41a45c15101a57612fc26183b320264aba86fc6eb097a130437a867f088d3ffe62f84c1098641a46004f9d8982130c622906917fd333e1538f9e99770a9c624c0e71877010c08c4c1f807647a25e7c08d04392f1e93f8bbf18960a3c6334bbf8ce6417a5d7c4c1098649ba593cb2704fa0a3c6144b2798860a0c613439d975e2f521ccc4bf09860e741cc8b26976712fc26183a6975f0ecc9428bc28f872dd405b87c317aa142c93d8bc70a3e2ebc02284bf0986404c5e1856d03d2147c13c82ad17762edc0e685df01be48ac182901517651f0e94987c296eb1f0c5b4c183177d2d160df8ffe9443072c28391e08f871bc437586cd14421f0c11a804724022d1466b92c1199d2d165a286b10d6a31ca5a2cccb0d6631ba3e1ca21008e02dc37586f5046a48047ce867f16d2332c6678c530c9e2c5c5a28ff709d21f0c60f822918dd2d1662981ad0dea0ba46078b45058e30ec07382ab21be44025b4c6eb0dea011c11a92011f3a19fc05b84bd179e49fc62492bf19762dd423c8b68a57f114405b92bf250a32aa95fc64f080a2da2624cc4b250a11446244bcf897e2b5a510cbcf17aa4b0c5eb86b10de21bac3638045046a2f3c5ea81a3035206145dd8a21045201fc5d94a21897a12fc95f8a20a587011428f823503cd4b0635b8c76a5771304261852b0a524aea95fcb1108fe2c3a2a6c54d0f8d1d7e0db875ea57b00fc8308118a37746ec18c52bb991a41a460a52b98dd6068c1a052038702480a95bc2e904e532ee65d864f18954ad62868ea4a5672f648348be087db1c6c1f6876c977f12f425f84aa975f1304261852b0a522ebc8348bbea56312f42608444a55f1304261852b0a5230148348c7aa55b192c1c6844a990713042618c0b20d2320a648c4c10986305c8348c90a5571c1c95284c8a55312f4260838d08894a9e1bc8444a54b42d42de454d8e421532951c5e901ce0abc13a52a185a21e1294fc51903b1209642b8824a53b207c264529b80a214c41ac52998bae424c7e15297a0f6196294ad0a5214d408e02c9022a5271bc437584bd097e1b242544fcd9f9a1f22948c4f90801334e2f48274994712f425f84a8816f334c94283b3194502d605a80b70e35) (ReplayFast.packedGroup 6 0x4d362498860a11342940c780fd21114a563809294a697039c8db534982961cb29a3c3d308914d1625386cca66313cc27c85b088af12ec22b869126614d0e091862f23e94d0617382e5025a07ea88cc31522320c5a96dc70101f6125496e4745a5b61d1299fc38308714cde37e81b9266d4a560de8101091a4a5299ec35f086140660de9018a2af11f48ab533b82ae098c18b533983a20754172533786564cda96ec1b5214e205c40a875320164b7409f5337892a17fc823d047214d4cd637786e90d914cce1a88392a663202c414532f8a66157a996c5330ab92ff62d58bfca6571bf42fe8654827b123c07e84c9214604f2994c1010c0247d2993c04302294c9621a8431025e0dca991c347068610c2990c17b014d099e13382e6a3330a7c72550a5837a03f48529078a2e70494591917308164662719c37d1c6535ce2a58a4e8da73e2421b465b9ae60ecc6be46578cb61b4c32b531f82b20ffa98dc70126354c7606281b0a4cb1c14300848b24c94c6e24884c6a63318042ff8ac6a08f205c40a8857106a195436c9046a5eb10dc97a8430a62f06f4245841125b14c5622b87e919854c4e23a81a508714c460808a128ec706f409192d882df1d8c0b7530f8bfe17f45395265a4ca131a986c491037a42aa985c4d10cf9051607e8144a61312948695307a5da19528fad1f50ca944d607d9134a60b1c1426753038046007406252d9a14a1322936c13105d544d619592d8a15744d49364127824e106251ac49522b60cac8554a27a60628d4513530381f603f45974a35820228d2980c123024a2a2297fc2fd0cfd4bf60de81bb13254bee3828adea5f34a5c0c352f78e021234853467582460bcc33a922e8b731c0c2dc52f582560ffa979c26320a94bc609187ec8f531c143d452ef8c5a106a976c83510a91ea60de87a8a5d71c1c26752e9824604fa8bdc707098d3cbe3d382cc8f531ea48bd4d439e5e350a973c62f05e619628a3d147027d19d633a8142a5cb1adc3598efea5c71aa4411435d8a620d72970c1430cea195296fc13105d1487e90f8770a55f007403b52618bfa196a79bcd6506fa3cda0c3c53124c105d633d92ae82e719ec2b2414582e6061c0ba4141828a06240a052dd831e05ba96dc7a70fd94b6624a915b201a05d2266c70109994b5e02f81fca5ab39441c08cfaa5a721e417552d180aa10e271eca6f139603ec5084e399c7238f41d88e4ca527018c0fd4fb780be4a4a7c2c62f1f6e3e12967c52b24964b367bf854ea59718bc80c4d439a86356a6a3cd4706f6359a964c061084e0dd2963c1bd0c5e048c38284cf102e1d4c3d388570fda04fc1468654980f301c6ff52c58dfa17fc32a52bb8c5e4ace0918feea55f19cc29052ad8e0a4a860de84cea5330bd451e52978f061f547e5529385ae07f293ec2f3147d49c62c48af6a4df040409f5267947e294417989c0a493193c7b75235a52e133a919c673089948be31786589c730ecc1da8e38a3d70e3c03e507ba0f6133a412c8250cb116e62dc865923d3215c41e51e7811a028a8dcc0eb04e546ce527858f15c146b61e09008a35700e420885d91f81464e02c8372a2ef0ad408b51638bb2035c1305159860a290212fc0d704bd452e00d821ca233025410e511589d6139c1689249003a09da368c1d10da1441e2059298a16f177c919505b8972458a820c1bd20813f9e14f8fe6a0331bf4933482f8a2220ba7ffc47d22ed3e7628591ea90df1c044374f8583764452785c49b2295133618f84cc97ef06fc5fb49138a16244a661c0b9220d115e0a884568c4f0cb43134cab890a42da265c4b50995326601992b499230c948c9483f838e20fa5bac0f716e9321e25f8f84990711641d64c7b8a1631be01d81dc98b3191c8ac4c538a3619bc1c89080987f14cc29a86f885ef09f417b47ed8c5e0b2a1ded0a70fda0ef2619c023002a06040504c2f82b211c2611c06106e1305629d8372981f01740d84c0b9816368c1418d7698170a6c1428e16980f10342088df6980b0a9c0c24c038bda09d2452c1d10686150c05448a3914622942814c01876a0ecc7854bff87c612146f342a384b60a8a5fec5a70a052fde058873121212fc62c586ff0b792f96059859707792f660e2871909b92f1e04b846107592ece046821e975f1c2433e4b8f83820d025c1c1b902dd2cce382917284bf176412f4b238e0a06f488c918692270dec850400b8016201e6619285076632622b4c28f18d514061548272880b17a430f43998a3e0acc0f2411b845e0c62005c3f306f6142c93d800b0a020e6401c834f0f9a1dec08d92c317d20a540ee411b87e6002c280803906f6142c1cc834f0f9a1dec202927b18964b0c5f481dd04f20a2408d8c328a03142c25e84c10a8e1f0c1ce927f17d22f1c2b4400b87e6002c2808bbf17ee3164403828f18e5201e28584bd09822fdc2b4d27723d5140600583f306f6142c2a387c30a3e0e6401c80d9069e1f143cc92bf04f20ab480a8c3f18e646e461144178a3e201a005cbbf0015046e37881a90bd20b441398271003a105a005d2c307e60dec28584bd0986002c08d839d00720d3c3e687370ef614045ee83d7071a479c5bf450183ba0f9614d829518850d6e046823f0431046e1bd850b0236307c1ad803525522dfa1adc37b0a1644041a787c70e4249f42a8411b86b6)) (q (ReplayFast.packedGroup 6 0xfd26d0d44f1b56101c6d0544f8822102476250fd8a1a326487e9242a43f487c752544d944e275a9cec2f104b618bc346939d10a64b12a25c1c103094e763d287af2739512691580c300c5511e0ac81c309460612a22c48310a131268b4815718920612889c0b12225202e31d84309007202c401544385fe0d029a4d349027d16b62d686f882c314dc1b7415d82c20572a0bc03d282d47d607e91f4a883024c1d5543f85fa2e3aa1ec2ed206550ee17c9032985f17942f38c2ea873058c35183169f7b18ec21f8fbca86f13bc27f861ca28b126c8a285c0a86b146c30e415d82ba00b27c2c2f31f0950ce01f8fa2a86306ac21c542f834e11d2a16c69708e943160b190c48d371a6c34f8502a15f1454857542b802e00a408a5429847e48aaa13c045013d50962068cbca8470aac7cf5421897612dc04385710741507e388941d8c7619f2a0dc41f192542be203834f215e506625b84b90bae0fbaa0bc08f00590d5625d84b906a95056857928b896e12e406c83f0a4af3eac8d8414d809e0d5a042cfa5010a08240a6871aa40714ac02687c524063e4c8b051298b2e123c9454745a5d644a420d40d381aa034c06b8744a46f183c30a8bfc8aaf18f437c45438132495a031c0630a85154e2ab85530a0538ce00a9236804b005c01280a299eb33d41c08e32a827261c03789c48a87150c1b94cf599f20dec67a44378c8610daa08c4f109d2158aa07c5ed04e137e66fc83b11bc117ae2f785eb0df139062038e40a81b14e40fe540b8bca178c37c5409836e0cb40b854078d16120c35c5405821e044405d51558e021234301868d22aa131a858c0b92161313e62781b0a8071b7432c54018c7218dc28153ff8e2a0bfc5c753fd8ab6498a977c12525dd457e0dd915ea7f315549fc4baf8d2e1a4c376843f175e185497a836501514fee0238f98a3171c1c8c553f98ab202a290bc387242d4fde381918b102e206442b88370ca21b742df53f58c7610da849c515101a1764849532589ce13ac99292f507fe00741b953e5a7ca2a8a9f9c53f0df14c6698c93f29e673ccc6af4f63880610347b14c07a78e104460353f394fa2b143018ae2a7e3152c53d53efa096093232bc54b0cae4ec29f6c59927631c0c9d84fbb806e07747dd8104a7d7179c1fc53e989e61572708ce11045238aa9f3c1a703094f96562854b15850e9e2bb83a6a5a704c462c8fbf24564b4a9f1c6170d9d46be00580b6821b146420480d9235d041e0868003020d4a2e383928aa41306441dd45338a6648229e1c41121cd3f9e2878fe69ca3146472853bf83064f0a133c64104cd4bc617992f0a1c7166c87153098066207296fc69726114a4e32392dea457150c94951ad8ae646b2821c1cd24551afe35f9042a5a31bbc3748533277e1b2202cc05925a14efe30d93bea5074a0c9754c15878a30524a6c95512b60f8c4a653e18ae60e9a9efc35f18b14f1e7b184091bfd35d66ba93c71afd35d620384111ae94a9628a8039082242643064a978296052454b517b8e0e4a948bd53dd8a7a07e29edc6170d914d760dc80fd26b916c629d83c50b613ce61c0837d1e714f6618290b6a7af10342018d56a1cf4a7c28c803b21cd4f566de84071b6541ce06c840920e54f4e16182d105813f062038fc09ca314442858e50a7a314f40fd53cf8a7a091c0fd4ef38822102477941c980a20724043900ea79b175c2ec8d14a797035c06c8d14a7934f24671840719d94f2620884091aad4f1e2048e42a78b176430553c380863e8a91dc01524754f062eb860aa77f185c2b152898e0e4a229decd77027638823e7c0330f9e07729ddc2251e354ee601c84111f814e2e2f9938a88af0cdc22b53b78dde1ba436652838e0e4a0a9dac0fd036a4d0e17993428def1bdc9d9d17107f54ec62a585bea75f1bcc29d932526e14eb62038de69b4b0b1c6d24b83829611fc5c153a9a752111a9d5d17b216b42d42dd53a9a62612aa85cc70721714e9e0da9124a74b185c33f53a38c2e1a0235fc343072505be346814902de1afa9d0c3b70fca2052599c70520f62cca9cfc57307820e9a9cec7ed031e0c1a9cdc87922f14e6602881f08b83126c2e0539785ea4b6a9cac35f08714e4e2439314a1a7128c8695241a4823dba209c48b08253a866d68ea10512387a9c8c44707254e3e41a86b8a71b04043018412a46b1c143169234a71703cc1ff536384c64d8c18b435d80a20d721dec70107794e261b48064a70f1c149c2c06f21da43960c990e49e670df479947338e6601ca9c1c017004a02821b1c36300c9476600891d894570c7c5155381833e0ba2989c6ef0de64c4a9bfc37b24214df6771837b1ded4d1637786e926894dee2c48f72a6f314ec1bb53778bd209ca733c04f009a399a9bacf19070234e29b9c82f19314dc629d836e8da74c8c3695043a08614ec1c9536f8ae60eaa9b6c08b011206c29b5c05d06e54da62ba821ca6cf02540d853658812212a9b1c1a505cd4d862b99008a6bf004400d80a69f43010c7d080a6a6a70bcc9a952dd81fa126c38092dc90df1a34191886ea6934d243a7535d891e4b62823c5ff0e0a411a9adc47f029621c28f4c347232e257232bd1e90cad4d66092862d26530bd499453578bee1b229a9c6fd26a54d5607d810114514d4e0da80fd26a317f49a1534f81fa29ca03fc04500fd) (ReplayFast.packedGroup 6 0xd1c37686ef29e554260d583caa10f142c4898529210d428e85184caa8cb02cc05888bb29a222ca904c1b5037621fa866c1bf28c91fbe38b8b8e8f831fbc3e0839724124332845c3252115541e1a183470c5a18bca6f538fa71e205284dd09b10855416055890caa070bb41a054c98c7a1a028a9c1a90df140ee15a811288a3114420794c888db0ad408c4451868a0d1c6ed8de51bde1144201846c98df146463742e58c7a0b927c8c30504c23e4481d50d182ae0c4a1fbc4b9096e0fda17bc64b05ed252600787e3074111b61a283471292496c8a994c308da253c0ce86e509ba4342854c1bf21521322a80c4fd09da1894a7b54ff853a0a6c6fa54fd9d460a2c77d535b8e024d6a903c0270032481aa7dd06310fb21f427684f5068653ec7cd8d42a8e7098c17282e30dda51caa7dc87d11c135266a483b31ab953e628c8ea4a8bb0d141a384071e754e8e37686e50d014e0638493a290fb0d0c1c98021004e173443e84bd079a538c06281c50e325174a6a943d29f2238c44288d1097602cc9c0833b068223ac015802105fe0bf446a8897026623640dd81250362051c82d8289228d53e6276801929ba07a29c0c3451c6e0ecc7244887a7020d0243ec3430726173447c88f30e0e221c8c584cf037a21f2443c70706860e4c2a385cd10321cfc41b85bf0b2216641a1834507b653441e58887015653ba9ccc531273153de1a3908da11a37d42048f58a9eb1bb4364490986720cec48454f3a8620f2aa16c345068e50b2a78c0b129df06fc0655481837e448e39890a6832f0c8c0cb4cab892a06e43808cab2246429a892c4a124b536aea408daa92a70b640fe4941837e4aaa492c25307b5247e2cb921891530d141a38925218a24e23b3c1b7128224b4454894b097602cc19b8149123e1d9c892491f86860d1c0918125123e45e44a954ed82ce53ae0138019014146862c591a0a9d306741a0496388822f624b0d4e912c21c1c4b154e98e061c144af54e78382414aa72c2b50d9d538e12794e18032009c05154df916e45e445f54dd85fe40ca92dc345068e496a868d0d1093612544a550d1917a12344614d53917a354c45c47e9a1a21fa44205323887e18ec99154db90321cfc8c654d98bfa501aa6bc4a32985535631d843d2645534e19291a0a9a316bc1a1834501860f2aa67c345068e23bc47588e307c60e5c79e54cd834a067c0c254cb868e39fa796c343068e37dc1bd8f2d0812374a6fbcf5b081237da74bc343068a168c1e54e7f9eaa101c7b44e4d9c1e3c8473f82271c51383e74b8e0f1c9953261a38f55081237ba74bc22504563a5a6a9c89306f2008400c887f00ee01bc67184030812339a671c34719c6103c6a954c78cde449aa62c019004e095405154c382b2454a4aec49709022572a60c93f139d24361a18345016202cc4865457855e1b2a49fc343068e048c092893e9ef3030c7bc53cf86320c4c3728c05171d251e1319456927f24748bc8946921b24fc7bc890c9c2f0a7470b412d85fa18f417382e5035a04b49e786f8a97f054c0878184a97b17bc1fc54bb8b124aaaa5ccdcb1c5a0a8479454b7a96e0a746d554b7a96e35fc1438d6ca96f0a1414f8e1ca96b1be4232948ca96712540dc90aca9631c242228684a95f12442458ac6a2eb048c1799174a63b4db498e539786564e5a7f0c5191fc152ae30194aaa95b0a5c1478f1ca957123485554a9a93e275a30cc6190a4147be27491eea94f03cc7df4e3f9c7e10246bb54938256524aa52c5e707fd024e04880930af9528e37986e90d09528630786150a053f8601d8fe1069d49269248f6aa8cf1c54a33549f95be0bd453d549d8c76191c180549b8e1e491aa4ccdf308223dbaa4bc21d043215e418b54958a7e18ec1bb5099a132182aa49c63b0869386e6bd82851c354c161198bce82d305a406a810aa4630c149188208983f146460f5071837e4c12083d071020d49b6521898300de27028c2c64724d9453e22c938a9fdb0c7c12d8fed230a453aa48d17108b24ecca41842309f2524280ec51d203952465e381b088bf15dc22f83aca91f0efc031548d8bd60ffaa45c09307860ea22aec4f309d615721d3c45f074d05e62308179095552262e68564a90f0efc1b954858b9a0f7aa41c45907fd5206145829d054236726d5cdab05120a6c7584dab9b9a0a0c6d5531984f24c62360c32b0bfe1b020b8c149064a05c29cdd39b1f9151fe27484f90c4951f629591e2a8f7023c050463f898218faa3cc5ed04ed486637f9218a8ef09140fd40cf885e0dda064c0c90316033aa3ac33902461d72a39c1a5062d51c639f8819099151be1c183caa8db1a6481854438e2a510aa35c4e709e618928a5c1f903ee13c48a554698652432aa1fc715171d42d685a9090a73b0c7c9ce53678e2a50fa84dc7072135457610c809126cd0b368ae82cca8cf0bf431e8684a8cb40b48c553d588b60fe2779cef327a9518e27884f904ea4d02987d30f14fd51869c59178a2df144428585151ee93bc677884091b692d9e2c6858f16cd2c4e8b78b130b1e2ddaa2fc4f109d2157aa2ec4f509da157aa2dc4f109d21572a2ccc5924564a4aa2bc63d05cd5156295854ea8a71f2c1bc834e9eaf37cc2048f569997023c73c4c9d897e130c8098c9d0766332aa28c5cd07b542ae38090aaa89f036420583f58bae)))) (q (q (q (ReplayFast.packedGroup 6 0x3b923abc02706860d1c770837d1a4d049e31a8126804f225c83180268b0f4c8c0a34027804e21f21a2c7092749009e176802700ef051c38a94e3068901460cf8340804f0bb40a394e3287e01440138147088210fc90488dd110a23ac47388f311b2234445884b90162052424794752539009e2c3802700a213eca7182210042006403b834304ae237444288e111a2233403782031a0a0dec2e68d0a8b0f538c176853184aa221447088d111f206ec03780b1019a1cfc40c918b206623ca256c3811d0912160a88149127222e4a6b844488a316248bd405185da538c2288051110a02c44684451828e1c541a2c341033e423c20c405185da538c29881470e2a2e3c0289033117a242448e812311e60d1c1a290c512064d6c47744198c7a0ba2028c2ed0a62051c38a94e3068e0d14862864b0056008427a8019068604542c3827920660d0424284ad033e114420c80fd1bce374c20390750cde37dc796850b0a52251c0ff8d8900a215447ce882d1af23e4c1568da503e110660158019022a14c41a38345218a40cc2568451028e1c541a081b329c6231c45988c11186114c43f92f7087e205c40988bf100a1e441f1812508321b7431a852f116e07b4a3945878056006408a82ed0a620d1c1a290c509fa13b41a186250b0e45e43ab810110c6231c46088bf0c060f8c6f648638056006408a950109fa13b43128903095e3c2a3abc919116a24544888cab2066245a2c3c4fd05da14c427686250056006408a94e3004213d41a3827303fe36142c382c71b41161e27e802b05da14c42768625003204541a38923116e243c301832b1e2914c60a3871529c613f40158699068206740cf831729f6423c364865f0c2e4ada269c4b709a512162428479091e2302242c8c3090a2562269c0fd2691114e0158019022a354a1a6c62f129d051ea62814683931c2c923414791fe239c0e4834d12c2257c1a38345028e24bc8628453129a256c24084d288a707241a3845312aa0d344af896111ce0d140a3892f218a256c24088ff09a7131c40b885706860d1c8bc89210c5e22ac09182f3262e1952229c1c9069a257c47f8b2311550d360e484531286239c1e6834c88a753ac0e48347068a051c49790c512b6239c27e84ed072e134c4a6845324d6517430e8f4889a7239c0e48347068a051c49790c512b6120479e84d11e75114e21d834d869224ea0e4c34d0392051c23b80270032538411880a1094e443c49683db11122fdca68890a869b072447388ff09fa13b41a3861d069a17f42c48f650812481c700434d89fa13b430e81c911ce051c1a2834712624314254890d0961072647388ff09fa13b40e4861d0a620d34269858d120e08c41a1834711ce14c42298147126247a41f1895722f213f4015834529d6055c8b583130dda1b94a798273087225140cf83972a06301477545319122125c44988c6839351b492d88e7028e24ac240845303921b3a229c345068e3cf41d98f5c839317dc1a288e7028e496c495848111fe1c0c1a1834707c624a429883390c5e07242c68587120a21c48868235087238e408f889d05e6195442d88530eae1e9416590b701fe00cc0a041c9868a3d3425b8453072e249ca6881c9121514c61a18347125245e448d44d3868e54321a6c5fd26f507262cc8566828f239c45d84fd09da051c30e830311fe00ac010802709f613d41a18345068e17f424b84d304ee538c11081ff0392134c1a68303005613f413b84ed028e1874259853109da3fdc0c182c08a63051c45d88ff0bfa13f4276861d18010d3645d849709fa13b40a3861d29d60d3443194ca869b23fc0a388bb09a60c0c01584fd04ee125c2fe84ed0c3a008401384fb09ea0d0c1a2834729c608840ff84d103933d3c7af8f351d9e3a6473985df01be0d2c1a685310ae20722600c02b068e46dc78a831f11a9134e45d849711fe17f427e84ed028e18740158019068e134c60094c3022a41d2600d50b06860d1c8bc84fd09da051c30e84b3088e218e0c194f689a722ec24b88ff0bfa13f427681470c3a0d142698f4f07663dca269c343068e45e445d88ff0bfa1bf427e84ed028e187425884a9030653dc78a84d3063e2e3c17c8911122a125c3468345068e0f8ca228f4110120ecc43186b892bb06ec9a1494f85e640624a5c12710065112486c18309a253da45dc1471205224e23b94c312b9224624e8499129d21c61a2876798023c3c1d88f20828f22ec92d8477285a051c1a38c87224a0cdc47f8767118621fc38281bf214e207ca328893096a0d0c1a3904128ea537a3b3c8bb24b611dca1681a7224a0c0c47f88710e0a258474b876690e30d1c45d8c8710e2496c23b942d034e067434b9125097e0c0c47f8343068a1c3c1a082ed20c621f49d483cb0df21d9c3149079102e215c9ab86548ecf1d9c44848719176496c23b942d034e051c892833711fe252c445890d0e0a530443848c58e06152c7c248bba9da23bc45d848111cd22ee4778691096e543c19b88ff11ce538ca67950711664c5445d83d1079a231445c87030a9616647d654cf838a539c25384fd09da0d0c1a28347268a44343678623056a0614a6681a708720f2ca67550f91e623fca7188d1110a490e0df902d20e1049e1f181269f533ea492153cf8382055c9e7550d9eba101c7b9550b89a253eaa79c343068a) (ReplayFast.packedGroup 6 0x487403c491b824a466a48cc1bd05ea2cca1f9c04d009e0fca48bc0112439245694283b50762329a488c23123cd1b2e1ff85e70d261b2a3aac70121d9014617c875526c60b9c3728050921f004c7e3490d807a44da485d22b18b1242607382af0231241e2ec850f0d6615bc30588491f4a1e6491849059f5246c2481c5190076101c84c49018b3223322dfc7070b7d23fe1d683ca91fb204c8c548f989262fda47bc62d05ea4b12479c123024a230a478d00b281123be28d862491db018460748eb8ab2155428148e982c61a8c8cb83fd062d026604c857b0439009699d826311520092473c709200123961d685770d99238e33f838b08892386717828d1c292376060802c91b71c249ed48d9813a026c4534359a40a0d6227bc4f70a7214dc032802c91af1a5c36447c1890e165c3e048d5a736018c94948d18de61ba433f48cf854a44540f448cd892252ea463c1bb00de3f649d848c3a52e4e62460d1a519a514ee29d93f2917f3ebc0c348038d2e1c34a2b9446824f200c09340198032528245ec019282d1a6e00c869a82bb00640ae41558032055245dc01927f122e600c8bae916f0064a0048b580325012459c019246d22c600c8bfc8b5300642d448af803244f2456c01920f9085600c82148da3006436848ab80324092054c019015122a600c8f86914f00647c4402d803200b2281c0190a05228e24385970b121bfc34587c110da1ae2450c3890ac121f6191887c825b1c5409645338a3614ca44dc03b29f1033e29f80ce8bdf17bc9ea40bb803208dc42880ba912f0ce495d4883837a45ca0b7c32502dd04f60da813c8fdb1c0498645c1836a17023d5c70521111b8e19592da8d2306d489a44ef8e0228d2276c6fd24c10d8e0608362860f0bd496340258dda0baa00bc0170446009200bc8cb04aa005a0c4c1252299005e00b84ee805316347f44017802e4e0c387900100521d5c44d88f711ae21442cc833b110623f4476889501621c0c31788a702a21a440dd92b2805323dc4419383002e539c387900111a600a432583010e0621440588599067607540e89185060e22540dd88ed11d2054434884ec80534e0c00b870f200200a442880b1002e4e0ca7382ed0676096c0c486e311fa23b40a8886720b623c444b88e88dc706ec44a418990a2166419d87030c5e228c45388a10dc606243d587ec914f12dc47648a38d2223b2450c62f0e062144058859906761b8c3a180ca913f4ab41798751102d222e1c5926a805323f401488d689ff1c3487c44ef83aa074c00b908511b513b631681251fdd0c1e25c84b712a10816183820506110b962ef91c3216d00a60ea81d10051005e0128255002e23c4428888311ee2404164c49117ed00a617e82e4803f1c0426740179202007c00b802900ea0b22014c02504aa13fc819802909de13dc00b855f200a226c33d811922762392164c02504aa13fc9c188f70dfe21442cc833b03aa073c0e881d31116236c34684ed18e23abc7328f251a7e3a0c7168567009a1434102c205059113fe27f81d503a6232c1968323113d13fe12a84ff11fa2394a1b84ed0bfa125c920489f91b6434445744ff9136234c0ea8029039e005c27f489d84a20f6a44dd3ff03aa073c17f942b0571225e21e926a912746142244851919e093c01244ff89fe0464a5b480390062142448c63512951fa61cb87e8911f3c8c714828b1d55223634b86ca89ff13fc2778624911707540e990d0910b1bfc2c586ba90ff17342af487d8dfe46823abc2f9171d1d5637686e729d20c5a3a8c62f02461d4c3d38857027e4bc432a80f7230519ae20f90ce8b0f0c5c18985538af22f3a298c65f0cd61be227ec18309f7023c7ed44f58a5614342a844ed91ee162448044858de61ba433e43dd8c7215121a3cb4f168e2d4c5a68fed16790d0e0d093e6828f006434e86a10aa501ee9e68d1f0bbe355a03bc47508de1a5c259402b889a3162013c37d06f634f200cd4e129c6006446a814710fa0bfc2988896804314541a74019a9f601dc013814700420064220807a804f53ec03b814709a21104a6a83dd29ae0d0c00c802b04f204640138147068e24dc44f8935127204041f18db31bce19cc229c40d1bd90d0e00c802b04f2046422988e702020d0c242806f111a0f8c44744858806339a1a1c343068e338c1be8dce88a7051c27e84ed09f613d41a388a11146229c1f1875719c619ec3398381180d0f7600c8147005609e408c84d10882535427e84ed09f613d41a3845307ba121445088a302062ffc45391250c4a3c2c4564485804e482407d8349127e222c09f806f2a0a43a21eec1470882114c00c802b04f20464a6a8027068e24dc44f8935024a482407d8bff027e24e44548751224a121418e900b0b8224f203bc8f307ba161c03b8707004e225c47588e7024a04048cd43dd91c201dc2d9837907ba534443f888500ee1c1c013918b037e206439f8755019a02c444d487f86f221fa3aac1bf00de401c8764077912201dc47c88d9110a21f44708897004e048c8af81bb0eaa1cfc0668fa701563a5c471487da0c621f2448c067112221f643e8147088201dc013889711b2239c4798123037a122c96c810101fa23549ff88b0912323841a488e690ff21fc44b48898e22477203bc14705fa01da43fc8e100de2212438cd2306f634b2431c37d0702)) (q (ReplayFast.packedGroup 6 0x18f497f493d927a2bf42c48b00927f0a849e1493d8b1a163c5ac447187560ea42bb847091db18ec21f8684908f4ef467b45e58c3a23b42f185e5108d23b69f4861c8017002c476493b801644da486c00b121914ee005853a8a63002c29849318016503a497c00b263924ae00594b49247002ca4646638016198a48ac00b22b9240e005947891c7002ca4845ad801616b2467c00b276523060058c02915f002c9b645eb801617aa455c00b2815155e005855690e7002c61f4847801640e2341c00b0d05201e005924c8bdb002c2f6476b801645b237cc00b22e11bd600588ae8dd7002c89c42dd80160b72368c00b220519de00590208497002c12544c3801621ca260c00b108d12fe0059058897b002c3684417801619da1f9c00b11550e760058fb88363002c7f540e5801603920d7c00b0df1068e00581b082c3002c0bb8fb28237002c4768372816f1c4c21e941c8017201c95481a3001612f405b816105da1bac26086f511c6417a05bc00b05da058405b811b122a327425e84bf095212ac66281af02ce145c1ce892b1796467c0048fba873b1a9c08d927f195e175c4814161922a327425e84bf18fe245464e927b001602dc08d84bd097e14642558167250a230409d89311f7502de1f98bed07e62dfc005905f073a04ec325811b098602dc0b0866f17c22fec1be892f27710e761f9876b1755002e00581a3882e1dac5bd81a307e62dfc08d8b8b073a1de494f822b17410e7601d84bd09821f2c953917e834710442048ba724f62e52005c3f30016105c0d180b72202046c25e84c10ed624ec1ce88cf088a111c1bc864b23bd233e1c0811b122a327425e84c1097e111c254864b0ce61a9c9528bfa8ed724545b48c9c8987046c285838120e62fa493d928f17f61bc45ed41a38716068a20bc1af17320fcc5f684bd0986105ca2880b6882f146408d84bd0986440498487730e4247cc1ed43d58ee61c8490841af973206bc1c080b6835f0de40d141ad89d6157a0d4c03323bd068e25e84c307a9002e0d781ad034606a400583792562313a005c1a3035a1dac08d81af098206a425f8c4f0016248c62d905f0c96105a005c0b70016437a3b5c3f317ba2e1c0d781ad097a13040d181a9189e111c5dc927f189600cc08d864b0ed619bc0b08c5b188a175c1be8fc08ed700cc08d80b722020e048ef46f18a2a24f220bd3b90ba2175c1fc8c4a87e7105c95c400b8016440493d84bd098200e428583f3172a2e642048445088e0de43b543f38072440425e84c107e60e0437884470c964114418872f0f9601cc425813b0812312a378c1af035a068c0d48c4f195e480c9b244178de21bac0228417119d24c606b80d912620ecc65b4939846a078a467c6c9122a328c64e48c197860ecc5ea487f871615923e1c4f30c451dae3259141069d046e3e1811b10fe09e448a8c9d0ed623041ce8bbf269630da460c7c3023612f4260829b24ea31aa3b5c7c30ed6046c25e84c124ea2fb23e1c76b0f862fec63b829b10fe31044608bd68f871f0c43f8c290ed62f7c1508bbb1183039c13c8915236e32723e1c76b10fe09e448a8c9d053a0a7c5ed934b17551dae43f876b0f8649ec9478c408f871dac43f87c31882147c13c91be8f8709e40f482790f8608d47c047c38de206a44a183190ed602dc880811b127209e43e18c25174e41b4022884b119e335c3e28c171f2628848b085d1058a09c23e1c2790a3e23023b5c93f0f860a7c4a18c1b03961daa4a1c2790466078a3b5c4bf0982046c49c894324e624fc3e1829f18ce03642eb80b70a1244044a3876b12962e2c01883f3001e021c9428c62929712fc260811b1272250c939893f0f860a7c633840b0bae02dc13c90c709ce421c8118c5e928f15bc639494390fe30a414f8bb6927f09e40f4c51d237d046e0f482790236316c621829d053e2f745dc904f0f850f96011821e823707a443f8c27035a1bd449f91af03da0ba43c283e503d221fc61385e904f21bd40d6893f235e07b41748273002a09c428f811b03d524fe0f481af035a068c0d48923189d046e37881a9023521fe13c887f050a245464e91e1073921fe0f4887f051a310c63b8bbf18d521fe13c8bbb122a478464e45698ce2146c89384f310fd07a62b48943203607a413f827b177507a613c8569127e14740f4801512861bc40d481e5045e0c64669901b18520a445db49438ad209e449f894305320a4c8278bba928715a449f8279209e2f5c1488c76927f15a43e18299052224fc8d78c76927f15a43e18291053231dc2b487c304fe0a4413c81ed05da30a428f86f5035a0ba437881a90bd209cc1388015237515a64a1893f235e248c2b48bec927f0bb449f83e4928b146c946493f85da1bd40d681ed05d224fc4a1c94317f60a4c5ef4943852e0a3c63b493f85da1e145938bdb04f62f7a49ec28d1cd924ee01c803516f50f9649d83e517720a3c5dd493b97ba2eac1488bde925706bc0d681a3035224aa29cc5390ac124e680e8b7485cb0c1417243afa5220eba49bc23f0462095a083c039020d058626084c30712058249ac51705164f12497c5d70bb224bc5f44931898212fc6189273192924be9478bda925b0a34849492b989e2e6409d8bca92531c1c2de49278166165c8a449238cde0e2c8414921961611f4581491d891a11e45874079807a) (ReplayFast.packedGroup 6 0x2302827c039213d41061b280a8988b039408c445388a6311281cc63d0cf940de53782f51395409628690ff1d49320e64184f9290511a62348ec4a0474ddc075c0ef01d6068a810ca7d27e229ba80dcc0f075940661778a8ea00f294494c89c08ae715cc2bb841728bd39b63878e6ca00b4cc44554c0f8ae6303a0a0c0fb02813fbe27a85ad8a1a4952125c5ad1f6e092a7f6c6c31f5d3fae00b83f29fd30efc86491929fb31c4c9854543a872150a34fd36f07560ea434f866c9f8f41448464fc188ba0ffa7ddc30b241609da7dcc4471f92453c8bc4fb389e213a42b04faf8dda1b9433e45f58de61bbc2fa88b0835b13cc0d64f5988063d620b7c1b501fa126c0b74fa98d4a12fa7d3cfbf2716242a7c7c01520c1369e7c7829b0506369a7c7cead051237222a6c50b0a9a0d3a7c4c2630629256600d8958920f0a1c4834f87837a49ba7a6c6fd1e993c862c69270929b124c790492d80722532401c4a7100522e645d88b88d3b1044496426b8d3a09aa03fc23300fd2dce3818b72986f08cc61b4bed84662fb2599c5a7166514062f485009f0b00ec8bf40cf80c2033a7afc0170a053d762a081ae89a706d42694f53836a45127a7c1b523e93d361799350810b072c04240d38672034a441c70511051b0637e86c09e8f0c7c8aa4f418c8e4b4a51ccf21092e28e2519ca371e4228ca79ec29b053a36f270cc0c5034509b60ad826c85cf0a741438e1885c70b9c0e882e29e6f1c6c3e2834e9e6b13c400d81fa9e5b3f847104eeb87663baa136c01704da0c62135c26b06293c8624c849d16c93c3e13483129e133c241d98f1a9817302c6e28e2705123aa2785c6cf11ae12aa77fca7915ba0cac50c426d842209b418b4ee5914e10d2770c09504413b1637c89229d571c049c790a69d3327045288a4d0f5228fa31fc63f035d3a5e38586cc9b0b07e46c281f68c8b33d4322829b17753a1604b83a89d0306c413b4e7b80be07ea73bc76b043d39ce45591269cdb1a5c0d74e65892227aa088c10f022200b272ad185245645e20a3c7110b8a19940a3490b92164612586c4831619049e5498a83154e2a940938aa282bb05742374e4797fe068a716ce2d1c5f124c2458a129c5b2b442448a188c87190c2a243658c860d92714cd4119be46ac6884e11802e00643644e059c2208ac70882271d0137566ea8cfa9b5736ac7044e038a564b349224dcf9b9e089c1158e549bab37546864df79cee387c1138edc9bdb004400d912b03cd00ae015844a99df37b4677822919e537b6113822b1a05379e27384f30c3937561128d3e85b710a416d81329ba74eec7494dcf9c0608a47024db39cf6089476e4dab9cb208947324da58af206ba64ec30b1939362669f83811e49361627391fe9af312ac46b84b29aa7018c1b78c23232135168c2806318b1342e53f89db05ea2b8a320c8ab0bda0b02173c64105cd341604a821e99cf1a8434e88ea99c721cc8024ce195321a3456e4cd78a3a3fd25b9c7050dfa2dca662c5150a3214447294cb7811e0f2a086c13b021932be1d88f46994f1bcc37486809887529c7e444378a6e10da0d8c1af0362310a651c6ed0afa190264ec1a301d62e1a64ac98905de259a5ffc01b17fd32362f5905098ff06f48234c778a76046a639c1232395250e38a894298d7002c1ba4c6780be07da631cd5d07023daa62fc7090aad316e91d8f76989f12fc0fe4c4b85b206ba229c40f08a53116229841120e903d607a802c98871a74281463f8c7e190c2814c4189f2087a1b2c3650a8930fe0de94aa986f01148f348d180322342618cbdd1ab930a66fe838119d5309e2f58c258df2414260dc40f08223bfa60bc40d1b6d19163228ce906fa3752322c38106f63382320c6450c82140a607c577035d301e27c8648980b13a45d9466d8cc219b40d74c039ea60ec47b94c0199ee0e047234bff804604ca5fec42902652fee3338679035d2fb698284e91fe92d4e0308b5297d30e046844be19e6e0e041bd8d44895b2f842568d0497c30dec1be8d0a9777009c5dd48db88520e4a1a2c8db0dda0d125efc08d292d027e045809e92a715044a94bdd827637ca5edc08b264101de03b84aa97af1c243644bd583fa055445481a28cff1bb4372867e979706040bd81a297871a0c7f184a8977f10542234bbb9e060e046994bb988220a8460f4bb79dbe0a846d6426d84da140a5d7c8ab0a051cd6026852b0e692eae14c8e2e974f22bc0514ba1897e07fa4bec08f014525ee073802c92e325c44bd896b020625924bdc0fd020225ea4b8c971134a03ec4be4b9981521b1a5cac0eb0265145e28b8c8c97170a8478e4b878bda09ca5bfc29d05063b12234c46922a511ce34d847296f70c441104b758d2e05920a3c147035d2da614482951d452d660ad802c96a710bc8994b3da4d24e2a470cdab11c235c2599c3a30d3e50bc1e5405184c60142593c70d09421372587c42b08b61174355c1af00163052329c6fd0db21aac3294b038176093257ec23f013119ae1c1866a80bf017c02d81a2946b03cc2f9923e92c30e0460f495b809e0dfc4ad495f8a123e3a4adc13b006201ca4acc05500a6130a4abc67309ce188a4aad29307f9254602091c0929f1454850425f851a097a4a6c411101a40dc010494b804604624a3c1770345114e4a3840308a5251e9d68dfa9287))) (q (q (ReplayFast.packedGroup 6 0x69c12643f381d609da183d3810e12185ca7a42f1a4d245ac25542e38c1a137c303412d825a0fcc80382f11a520b8c2d9908906f2294451e8a4d13824bf41838ef7193214343b987210a9e18ac9328fe0860f151c1c28307246a28fc62c8a4887e70fcc171812d211227644ea870512ce06fc1e784cf29b62732202c25324550fce171812d2112437c97e83cf07e60bd453c898714e2536c95643f395b6265c55c918d0e7e2064264931b09260fcc68543bd81660ef2171c2e313820b8c527812d05c6401c844837905e2294451e8a4d080a292418392ad147e205c7df87ff1fc20f843008101082510160de870326b2291a190d06907250bc600281e51c410b8e096908905c652a41788a7d14f2271482f81bd080a0c842fb847d14ea18b409289870e8a4fdc1a8854707250c86a738a0d09de0c84a4d8a6c89df539c50689c514e6045c07e8dc4880b52a468586210b163c6c7b78a7d0c9e1ad49d542f1825a0b8c17884f529ce26dc1938405225e13bc14a8e2688fb1c3ca2c864725263f246218cd30d32091c0d74405a9ce26dc4ec84050206273a202c47d080a37d49fd8e4a880b193c2028f99023a011c6f8447d852e11f227ad09f1a150bc609682e305ea0bc4a738a1d064e03ec277c1171b8911f608b8df4880b0a5c08b8d7685e30bc417a8d0b0652162c61f8ac485c704b427782e3138a339ca738a0d14e603f427a42e385c61014a7389b7064e3b5a202c9d7128a276a171c2e315be1014a738a1b064e1eac561440595be06f40028ae106524cdc2ff904714363bec23b847d0c3e30bc56942e38c4a00140f282e30e1e10143239459252631641238687914a06ba202d4e7080a1a1c2fb84f501f6246450a4687a9ce388477d82a109e910163838acd143a04943f642e3800a079471086870e0e00148f7840505c62da408f919a8c4b189456f8705151a18bc0de812326522b0a312c00503ca388431294e70d0e211c3c28fe4908f2da427a46258e0e06f400281e51c42211c31285ff05160a845488c7325e1211e4a28ae28fdb429456246259df6101477c8b692686424a277ca7913aa13bca738a1901f613d608b8db489df2b644a28adc87e7539c50e42f195b60bd44ea42c7858e276417889c6858f0bd480c412da1120de4325812d03b6528c81f912f058e428477b8d291c42326487e87731dc61c8427a88951cbd0b1e09681db058e0fcc53c89c509de43a453f44ef8b1e23bc19687ef14190fce844812d058e4ff431e81db0bee0fcc27790e9192a06fc312832706521fbc50f46258c4a276c2c78491215518961778a910b1e1fb21f9d3fd0c6e076c8978e2103b60fcc0028624858f04b40ed912f21120b1c53c8a7b11a627140ed8a6b14fe539c5398a0d022e03f44238dc5045630c2535c58b11de0cb4a1f8a0c91df06f42fb90ab091a29ca469c1db225e192c1bc8ef71a5238840d481ef0a52397c7718895a8ce3e0a163c12d03b644bc81f94a3058e2254a73811711a6273c4db832702063712469cc5f29ce045c177884726aa0a3c6e24895858e04b40ed85f728ce4264277889513ae276c1948c95231606fc8624895a25e43b2277c9d505de42da163c12d03b644bc71082c707e7539c08b8fe4858f41f477c412da112151c2ac855b0aaa04b484d84ef14f2234c4e28a7b037a225432e82c707e6130e2c89282858f156c44a89c50ab629ec53f858b1862234c2aa82c721f243fa163ca6b0f0a3b241638e71281a176c96b82450036130a44ad3a30e2a1b2453d89c514fe162c618943f022d13be84d90890aaa156c2ac811d0a8e387c32e84ef29ce045c477889513aa275c4db89cf07e644a445989cc91df211c14782951b8913be844812d2136387c2fb87150ab613bc32e85590ab6155408e90ed267223bc87cc65d267215642ad90f8a1db42647248c3104fa1e14764509f8652162c78d4e1f823a387a84dc12d023a3f42673ca7b14fe25162c58ef891970234371c24326d11a0684d85ba89df27544eb89db0b1613bc876412da11215542ad85590a8e232c51e8a4d1382293c0de86e3213e1c5431e868122061c5431e86810bee28f45298ce7128a04b2673c8cb0aaa15643448ce70d362904525831f22ad1b8e52689c12112156c5278a3d119615542ac811d0a8e3884880865d0dc6440ea7383f31166291c504912914891b8e52986e3287e2822880ca3d2746329c77d94fd054236d407387150aae2e1a706ce0d0452389a87fc5550ab223ba87cc6ef025a17a42d48256a1af435c00e94629237246c59648ef8cd2197447750ed971e26da874d4e70149437e00281e51fa120c652a8a7d14f2490c4c344339f7e3e0c21884330a824b5a0f7c03309ea0134295882d10623e4c39781ef219a01c25f8cd2906fa3b8a477c3f3115623ba442c329110a2fc2864c58b0b75431640a90b9106a221636d8884a16f519c5455037a06e2ab2856c5370ac1428638a8557147a427e4e082ef147d426684982ef2301424e546858b1521423e690822b1a5d387ea568e270526392a5dbcbb71c3d42260528b8f0e2e0f7a843c0eb04e9420ea1f80a4a0fb16348d94fc183461be47e05075864642b2470d4b711c141ce6d38e2aa0db1c1c37f8b64a0c700f448780a2a0c30a6c94f4ca38de6328a82fca7d14d60bcc4e2505ba8c2111a82cc2752662) (ReplayFast.packedGroup 6 0x193e21184210c9d3c06317812325c122f600b921311793bf602e80c49ddf1b6c9554eeb9dd63c746fa82851d95227e0de889e9dd73bac14f828d1d513bae6d182871b893a661fc908c8b7b1c0c2de4e938e0a1952517ca2f169e12245164a2f8902126451742a7854e50e2748c0350072336273fc09b013a00b270cd0050c4511ce82b927909e611ca5a4c05f05ae3862518d46f07b528ae1e38392861f0b4c16a830f22a6068a2f8c5f1169228ac5184b4986560c745a44b7786562dda190c3cd064139f691581f727ba016c1e54b77863e283a5b9c599104d23765b987010e0e2dda05ec0bd11b9393e07589029127224c180436786ce190a725c5990b2e296a721cc2f053a33d22d0cbc70b41390617e844c9297004c4a54935905624d271bc2c1167a4232187c1a3061e421a718c8a905d5388e34b94bc9c3f1bbc8204df79f5207ea6d2cda51bed385e5638a13065629ca706c5eb20ad382e69d83811e3d381e24c8497143d37566ea8e7e9bef39047274ded9ee2101c7ad4de988f62caa6eac40d1eb132de3738cb688270564237426b802e09ac18985a90825374e64a83da9b7b1a644984541a45607e463393dd0a8206940d3846908712cd62458481166936ce1c58172911f0b9c4474b7f88062dfa6d2c40d0806390a6a3c33b2225342e1c684dc99df1ddc3dd833499cf3f7c47042e785ce393c1418ece85170a2c67382871c2d339e76582831c950a2e78e8ea90516389a65bc6ed0de618fa64ac62b1f063de259ecb3d238d31ce2428b8711c1191e09886470c9e45e2631c6a11f11310e0c0817b00be2dd22bbc577201130fe0be8ba696eb06040bd892e803707e425f869903f207dc63384bf003600745ba4c31a78e10442038de8985f3ce46a343e58af20c341f2890288eb1a6c23a4c239486306e2c78aae982f4c649878a7c8da30ecc6e084091e0d189611b92ce84231b44108862497d3163c3054bdd874612aa438c0a90d91046e00581a3023602f401646258da218923bac36f06e213c43ba486390c621c2495c4211255224651f8a531482291c525889114912da600e80c501d523465458a7905de2752341cbe1095a089c67a459f8b3e1a0a2d0c3c30345167e00b859f0b4223423aac1230ea92d4e1b0836708892c8e9728f010d6a3bf2566d439095129ae9ff895f84aa02924a2ccef1ba924de6078ffc818304bc0604919811232da477c3b31a4903060609388917f22fc94d48d39836305c6de48c99b4a2eca44ac4911d55086e12a821a90bf41349348e84836315140d84847808e508a3eac7d5076a3baa3f6c6ed0a891f5677e83b11ddd1e160db89748eff0cb41918a0e8c0f00d401d8cf088fb11f43038df68e632fa4748468589923e2ca77918d0162296a328c5eb07f116fe45594348423084428142c7858e417a25ec10f0979084e04782130af9106e527858914a50d663598b0a840f12fc73d41cf8306029209ec063039d04b60758272800f40cc003412596a60f2a012cbe104562eea003c12d004a001c0928a4d040e291c4e0946727fe28fc504812324da04f2103c9c103b6291c0de861714a64bdc40b880528ce1c5451f868511da048c3148a492666106a092c125000e00945278a51040e290c2a5926d1ab50ba62d78f7901864fba103c025149a049452789832316205c40289c1000e0e4c1a892ef07b60d7c5244125825a001c09281db0c2e009412993ff149a260c5298a3b141207b6058887a824b094c0128a4d1382260c97e8a51147602c44c187312559001ea428547004a04b4003855b149a27045278707037a133c40c88370b7616241838a52800f07b41bc8547004a04b417482190b9a41dc2828a51119229344e08a49149e4ab43828b23037a0494316881710321d1442b88370ca216fc2eb85970b2a164c2cc882106b21e24003804f040e3422174c1ed004a151c0968a51149a270452481bd0b9a517c527838525d648d440c927d106e01442df85910b2e16645228a3b1ef2412c42f41ed83da04b431d9381004a156c2a38a4d1382293c52981bd25d6206441b85890b7507b601282e903da0e1462c8e988c9f11a40d142e98a8e00949498a51149a270451f8705037a49f483d922e83ff21cc2814025a10600920e7d29306de308c29f82e8804b1dfc7fa80050c1a193c01281cf18c6492455640258efe3fd4002860d0c9e04b41c9802503fe3e0c02881cf1aba3a4c78d924913b22a745ee830505563b220ffc21b0c9e1dfc1bc8257046e3fd4002860d039e3dac6ae8e7124923dbc9258f7f12bd073e10d87d4804b3fd427484e7008a073c0ff808d00fe42545d98b8f03821dac0128f7d00c2229c5ca477f8c9e04b43c2821b04ae08dc09682790faa3dac6ae8e711c924c243bf924a8fab0294a73907c8c9f335c096821b0faa193c0d691e7014a010ca73943505851f5610d8e490faa1922315c5af0c551f5612b82370aca0de4a2f8937011a381c1c28e31030e1e0c3ea929b07660ee41d58e368f570ecc7a1478584321926324864f9ba608ac1138e7c8c933834724462b81860932312d0fb0a05086e2e78b8f0149086611f862500a2086c79a82188c4b08fc8a5461f835e14ec324460d8a3e3fd2303c2290456382a27ac03500723372277c8eb0aea15e41ce41ffa0fe08fc0288ded03fd11f66d98e228827)) (q (ReplayFast.packedGroup 6 0xdcc80492df294a45e4180821a86d7095400c41f58032094400c85a507a6005c071926b09b61c342538ae71c6607d430d9447299a0614366910d0d96245c0d38cab0d2a1a1c12641f580322b9c897926b0b4a038c26d870d094e511c0c2910d11ca32ac6cf87671c722c0c14d8a3c812b1c34253910a8033025400b83cd01c649ac26d870d094e2b9c0fa9001268a02740c286cd11ca069c0aa869507960dac1b48019089107d625393b7012a038ca23870d11ca49ac26d8185034e0f2ca668ba7008a22bc73c86cd0d2644346558e3315ce0f341ff82570c563b1c452843d0c36146c0fa8d9f0ece38e4581829b15d907d63b38b0324da35cc6aa409581c649ac26d870d094e1a9c0b383d9111610ec1c18017012a2e646439013030a1b3c366910d276e1d9c0ab86950a0a09e430d80a90a8a07d40aa802f013a01146828e511c721b1e5818cee8a0b129c38686cd0d2a038c93584db030a055c3b38d9f002e11042828e390536093c6828b030d8d2e6638684a71c461b32282c6cf0d9a1f0c28f80a8841f13c42749131173102561ec888b0a0a038ca239013094e44349db870d0d9e038c93584db030a0254353820f0566539a107cd9f0ece09e40b38e511c722c0c1074cef99de077a282c3d924d6110438680e3094e1a9c0b382570446400480986cf1c32141428f8d9f0ece38e414d820f866a00dc10781de9b3f37746fc4c498766367a581ce391c1e089411583b11d152bc6581825695d730940d140e381c6539a343c449196e10e460a868681c749ac2538aeb15de49ac26d84a702ee010c367910d0f8604647cf80e301ca0c0417582451cf52bbe33986ce827b04f48bc4aeb894e5392573c4a70d9d1b1e576926b09b6129c1e983cd0876110457a8aeb18922bbc53e859715ce18b4381845715e2321c3638e332419115e24084568d8f129434b870d0d8d04960d58124861f41446ea412d861e04b2889c38707bd440e0dd892692a325440034ec588b63b12861c3972185430640c81932181440609182ef1f0d439638290e521d5231e0588599118d43fe3828701162d43e687c870725f543e656c870315b5428e0de90a3027d0c4648a8311012a15d488c50ed91762f5a86fc56f0411436e03e8006a19f14dc1c29486a18b128c8c7473380661cca85bc4d107ad1796337838b0bc92cf62e6887e92ab255459e428d851a458a855c23f043244b257cc42720f507e616c81f895073f6c7ee918e913f2aa44e58aad15061c1444f48c5918a2be2852cf43070237b2850c1b702d941f602f8952883741f420d509b889a4cfc2235099947e29444e0889f1499424e6a083811e4d3e267c494968caf166432b50898af208725d0c1af05b22e82651cca305d521c600b870d10e136f638493351b7a2f5a83fcbdf02ae46d283dc06102650c2e169830b034541d622984d1211930962118c2483d700540f55073a66a1fb2834c4d11af1417e59785891661415e0d69126959b45a45664d559ac2100c6aa504d8d32411e38686c896f714ec1ba43ad802e148443840978782025c1d69152812b02548a9857916f50afe1fe82bea0831f0c0fd4cab9956454a81ac6c50d86454a655c3111191312e54b8a128757025c1d5446b9956292a1d6c46b07591f0e27387c29883091c625430b812a0c2c62090869f9b32dc21c4f558536439a723ce47147932be1da8cae9c37218c67a8297185d369e6d38e1b20e511862308e849d8f433c126862b26e13a3e28a8fcc875f03c404b8467075d394e28685090a0e394a172ce8f1e2e3b1c7b38e451eaa15bc1724d7394a235cc5215019955616245574bd5834603ac5ea50078b6a4b8a802c9950b1226627f4ca53092a29323c2c1b50f093f9618d8329153d3eee7f182d52871351e0dd8d468fdb1b243f688708d0b06fc3424d199a3a0ed468c4ddd876a0ecc6ee4fb1814a06045d34ce799ce114a0cbc59b032d30fe0528043187d3d8e238846e9ebb02240624ee18d1a41d2723ca4114a628fc9ce8a5096b728ec5208a45262a292a4c0c4b5097212ec5ad497f92fe12444c046118c2223aa5acc6fd0d7103d60aa80f49473379c8e48474946f0c4c0af8b58844307e49ee86a51eb902461108ee10122391a519ca33146e28e259bc1af0a8a1a6a596cf63165a125c59b4f63891612445984ded9ec637b26d9c8b307b52d8e23d849116c5249e37f892698ff0bd463f42e5844a0b9245ed1d91179217e7d8885e97ab02547dd4907870e3fa22d5c229120d0d9e2d5836691bb131446e497b8b9a36ca36cc1d512f5081636c820483a307445ea475185e61d427d4c1b721b5179628d85e482c306740b048e5811e2392172c28305c938463848e109f131b8c7ac447388e613ac82b4541867e093c2a04f7f9f92111a7b8cadb15160bcc4ea442f885e068a7acc3e5035d37a61c18f7881df09cc13880ef2099223638684a111192cd659a8de916593cf60218e330231389624593a1099d2ede20393c0975702f41ed4293976e3d641498bab1ae10a4e14982911afd2ede5db8f3d1c4a0a7c6b74b7796ee2a7c18e8a1e9eb70e141e54f59852a0a3c14b8dcc9e874f5c81a426d84e609b41384f3987260f341bb4e2781d609ba5c5cb8b29fe46646bb4b8b9b8a2e2c7134f358686028273ecf831ef239f2239d27902b211ca783c015255d) (ReplayFast.packedGroup 6 0xe428884d101563d442f18d4b020e0d242048c8d1e7e179c1fe85f31c7608ac83087710ef23eac3a580d5088e414433980d11dda04ec08240d59e96178c6a581ab082a107c795804f01a917ce2f38181008a08d42eb43fd85360a4471d88651dd9041e7a585e31a9613447868167002e041c1fe8bcb11b2108c2138f3f1e5603641be904f04f20a6c8978e3a820f111422383790ce63bb4148813b020d178e1c68e1c87fb06ac7a584d11e1a059c01c83fd0be6539c79f80d90ce648cc84d83790bc6413c432829b1c7517ce26892510dda273c676909a87fb10540d58f4b083e3cac027837d069e1f147d580d586ae3f2c1dc8e6b048a310a055c3b51e9613447868167184a377c01c8511193e3284208829f0d66441c34e8f3f1d7603cc2f983ff07fa2fa496f841f015626cc5018b651e5606ec26490a906fa204c09a904f01aa1cb2676c13b0ce63bb2646c41108123d147a88f3f0bce383c7e04c258086060c909811497d306046128bca8baf028c7d880891849102e150850f0bae102ca2787fd0fe61dec4248be9107d320e285937e96c7122c5b143e58dca0f92420c48d108131ce3798c8292a30e644a8405b80b651da092c6f30249056e0ad8f0e8f0b06e43c2494782fa251a619c27918e5176e86b85da925724ac6464211802e0842234c19d08d10f9637783e48ebb204c3c8881f06761d7411e811f222121060de90f08eb702cc0a5839721421d6c3f3880907761b6c4204957a18243aa279c4f312ad2fb61189094913742343b9d1d108b213e4a4583ff18661be21bfcdf51c020dfc1d983b51bc637ec8d6808f09a2485422f8ced0e5e37643b98dff0716198c22647739c0210146bf8dcd04564dca397c383077e42da202c045046a25f2117c22f21550dfe1bf8d7f046a0dfc6bf8e01008a3ac21bfce0106fe366c2888eb519da16cc113889b0ee617343908dff26fe1014397437f9c023ad467685b30b9a37fc5f68d7f0e5e50a46ec8e8d06fd2fb675a8ced0b9a37fc1c08e010a2216cc11790ab1b1a4b3c11b8bec880b10146ec4ebf807a485a75aceb500f9216602780330e663a9442c90fd06fe06ec3b8870323ee495a75ac38d1be93ac61d9897d1bc53a6611a895d808a028a397cd8d1d3207c6295804d00664ad43b88f9303e21dcc39087790e5e14341c091fd00e25154107870312b93a667008e8d84563732745c367016e0f5a38fc04f0e3e46c2403c5a3100d39ee989924f07961bb4a184e1d9fa6476c02980551795386615a9233022e00649164e0f8bce30926fcd03307bd37762fa83ca855708d47d08939056208d40bb817d0556243400342ab92720ac411a82ab0fde095a45ac21b04ad0aae11a80430146023400b893902fa05dc45a81a305560ac46ee824d1fee139c96b8fc927fe40cc2234ddd811a24e408782b1046a010c1238af09ae7426c591ca2b07bd2c460c186ce961b05f40bb890c95e32e3c3f786e915e11ac65918edf1db21ac476e491d923a2c345884d559d9a47ec764468f8d1e09748a14d1f9e0e3f4c226932700aa014c0e189469a0b11ec2438adc885f10bc0d745ed8a2a182a096c5ed025933be6779311141933be07d934e83f31bb437384bf03f132ae4c38a7914f62fdc52a4c838dce0b545c34ba78e2a0bf4a644b998c2e14141a24b758e123c2a573c23f046202624a7c91716ea0292218ccb70861238e208894e821b0a54086487784361592008c8770022004c00a803d0086347c57388e31d7d2b9e5738e1d00763b542898b990ef21f2c5d3834f076a36846418ece974f0e041be8ed3219e3ad2471c3b31da921de76a88771daa2b9c70e803b0a262e643bc87cb011e028c05083b51d9e13f40c08ba706f20d3c6d08ecb08b2522c4714ba784aa0f7c2688eca97332e647588ae71c3a08ac76a4b9995ce226c70e405780ae3f4a5a4c8e114790f561c1948e86ff143464c837f07a92bde29b8f9a95e7147429b838924bd2b9e76a8235008a028c047887787663afa0b0c87700a600440b0817d0ced2b962b7856d1d19277e1c08f6c9337017ca06475595ca2ba457b8af313361d544ef4a318a3619bc0ff943491ab09541ef48bba52648ac9cd489d877e0e4a445ca3107bd1eae3d58f6690ff10d4401c01711b11b1e204904e83e707cc13b44f79ef222720fac1f50b9a13dc00c86c720ae0ad4a7341f58b9a13dc00c81f50d8f005c32e870907be0f6c45d88b3035d07d62e6809d09ee146c04d801728be1594997855f03fe53341c781f528951a1e37394f489ef3fec2e684f70a0a517c7fe85cd09ee14140d683790d9e08d466281831ff64cd404e8017044600640b383db10fe0e141e580bd0e1e034436486ed06d62e2c82790e71aed141600b90ec89ef173400c83de894f1b14361861710e6157a0ffc6c50d8622ac0ff436ba5ea3a62107c04d0e6507d60d3815309ed04f65a48c66803349ac00c8ae701c719cca734019894e0064367409596061d9a00cc36b003249ac0fa809501c6136c38684a70d4e059c09e94e7060209e41599447299a239448a85cd174e39440178e390d8e1d9a09ec01907a649ac224809507a2083c46a8fc9027a200c9c5420f80320f4c9358449094e038c1b58e3303ea1c3410782a9288e1b2c72a420f80320dac48b83d324d611242538e33002e0f4438687c3041e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10442ec81cd02ce06040bd80db101a1d1c3f9876d234e148c20a835318d634ca0c4c1e1020a02d41da87731a75041605a805b002207841598c37020a0ecc2028d4e820b1acc208869d0b56059c02283b328f6341a05ac01103c2016c1598d69020a343405a880d0e8e1e64119828c820b0acc0f08d6900b6104400885d91a7e09e4182828d0f3e1e64022874b109220342f68167065a0414a3d8d4c80f700440f0805b05660de403d8d691a7e06246868305051a0c243cf418983c201ec1bc82a505660ac464f80b582ce01fa03dc2b303c201ec6a0850f002217645c48379039a016c15282b104f20bb406d8e2911c60ed40b481670c961f143e687c90f8e34ec353874d105602d428e90171a0615bc3b6852324b2157a03dc3790022016c13c807b0bb21acc0b4c0390822029a041c6ef1d8901ee03d805b0022078415980450106059c1d9947b1a9d020e288837901ae09e4827840f1ac60ecc3b98d4e80f7078415282b3056201ec9e483351aae07841598ba3174a016c00880d7054a09e417683f504c21e843fe91a70106343c2a183b31a9d020e06b82610f361e243cf874b045215bc8e190df0212042c0b48083036a06221fac01103c20acc1818305180a343a19ac2b1056607849e486b30a1e0acc0f082a500f60de402d82790c162134184c7cb11c500467fc801082d747942af414382d60cd2008c2a50566078402d827902860c247688d1d1d920044284841110961f143f987cd0e9a1f2441583f51d863eac1c084d11af6113c06890510ba249dc9dc444fa09e059c6bc8679088d0fd601880d907ea3f0c9e0844f02ce1a9c2578ec886130a9415983090286078402d8279098e346c01880110d66143c02280ab011e02840b38773220e3b022a6c72f0155131e15282b30612050c0f0805b04f2131c022803900221acc28783b31a26023c05081670ee6441c68a452b82ce149611a80a4898f0a940a184c709a21492263c2a5098e14961d984051d6d131e18482a50566004402d8411006209e41c0850f069e1f1c39086b30b0613843e28fab254a19342e985d5028611dc2a785b30b6a0f7c1ed838307723f5c6168c2b1046204c2638ac086130a94159801103c2016c7578ead1a220c24292854d0a5614a472d8cdb1d4d15362fc8411070200c4757850f069e1f145108c371ce9149613c8411070200c4287834f0f9220ac30484e10b121532184c05b03c20a94688803105660044757850f1d5a050c13c841107020d3c95287c50c963eac75484d1089a0e0c7538bbf2361050e15281431d9a0ec42028ebc82870ed41d984051d7102d620885d90bda1aa48d186fd0f32097c31786f1024624b40da828d029215c411c8d3d016a050c184874f19da288211cc92d0de206d43cc828d0292097c2ec80d7039a104401c80b5061215bc3b6804b1852149444b404b8096020c38d40b58c5e0ce409180d7039a00e43d987b50f621e9c42b819b1052480497380b50a4a16d42b582390b3935ee20a841f23623aca043c229060a021c86f4571882215c2119c23306062ecc274901499db14945114c4988223c522f7c5ef211930a6a3a885d25cd272638394808baf10442078f6883c3418c0f08ff68ae3145406b85d92471036e6a0892d1a21029e747802080b708d402281e709ce0ac402d82b3189225f46f080a706fe37f428482a51b5217640e68bd31b9609e46768c37014a028c08f8fb71b3243440408d8b060a15c429590431042272406d87891a8e082a053c2b30562016c62480a7008a0dfc6fe8ceb1fee08d420284eb1852175a676cfb11b3d175e284898d1be60e0c6eb804f0e4e101c6cf8deb067a175a053d225014d301680a8233180931264bd80a780b60ac46f9405b880a011415982b106fe33b4359805b054a31246bd8233011a405405384e9176645a45294d7b8d6609e41d98d930ade0c146bd87b7066135ee7d287990bb248c26a5c235217d33b6158857b876610146e04543846615ec2a18bb280b730dc02d45838c16425c425405b8562088c159837f0a1e0a9466b8ff519da13a402d81cb045215bc6ce85d920c6337c1da8dc70b06212c3e2876d0a5614a46c18dbf19b70be47c1458386fe101c6e191d10766370202dc2230562016c8318cda80b70acc158837f04463fd42738cd719da143c2c183b5046e36542c68381259e36047db805b0edf2f2c05245838562088c66b8ced07020acc1bf82a51b1e17640e6850f1a9614ac12b85b328aa160c3b74d4b8562360417c8d8499db37241148d96993f33ac68e892d1ad132361158d7a98870b5c6334b65865a4b724d9c18f102a402c9d347939e5e1e4a403c20124d11b361a48ac48be704741cc867c89ef0bbc3b143fd888e302a171c0a90d99083e11880a4820f484c99340ab876602aa082c29f01ae17647c840d58b8e0f7a055c3b51e9630946ef85110156029490991d91e8a13442f18d4b020e03547a884b30d8a1b0c78682351c760a6c0828379216e201c1ef41058446439c20480fd1e7e083c2f390511cd6107c25f84f703f503561da8f4b01563d140528223184a377c786810501a9041e7868c251bbe029411a8e3b09a2088c830829b0eee1eec25986a706690416830877710560a6c20886b3127e0b8c1bc864b2389035611a8e3a81573d141da8f4b1e1a06040b38c251bbe) (ReplayFast.packedGroup 6 0x19662d584b500422d441c580ab19a1116626885ab177a31f464584110c4a0ecc63c41138b56044c5cb80350de22f2432c86a9215e238c65687c508b23eac8098357077e3202354c37906fa0e0464086a9197d1bc666083b309fa325a357c03500722de2354c3bf219e11841eb84d70015044e089869d86f2387232cccc10766325a089c5ab0226101c2088cad277e2f22089ccc10b56044c5e48039215e0ecc656864d8ee6325a089c03d03060aac0e7921302262fac111827921cd189625b84b508b22d821aec4bb09720d721d7c41f077e0dc44c083af09b6002a304c45d15d517ae2f58e0d20ca108422d81ae8bf312e425a90af28362d5212fc383083e097a010c37b004217b63c383548bab1dec40745d3881a10445e645b186f60d522d5ccd50b562fe41d9840519510d5e25d84b9009e0df41ab45ab8b560ecc654808f076a33347ee877318ea0dfc65c906108121dc43f9928a8b5708ac63a459da822486c00b94350a36449c96881fe8b0738cc05290c512451606128892e8a5f1e4c297457b871e0f7a2b8cf2115ea163c59c456b9ffa13c47fe8c07126d0f26467865107920f642d2856a88df11bc1e18f628adf1bbc8d690d28ad71bdc98183fa8a9b00643104545864e057a2a1c73b20164282296c00b24b914ae37f90dc8a070e5c6ed44ef8b164aaa272c3cd1561131e2e686710ac912be886854505c512b600c8116889f09546fc414181f605040da90ba87eb05dc088817d00150f161578f9683a7074c277435384b217dc07b82388453103c1144335a66217aa199d05900462da2184caef06810b360dd90ee85832d8c6828ad0857b47b40628c4485670a14143837e8563243c38e42a5836a4ba2146c6130c36140a12fc3bf0ee908262f3886480030c1414185130d6e15bc19987b70f763e943bb82090002077a11cc2c100220af20f0c011218d057e0af8cdf244a37120afc15f1ae215ec6e5415f9b96057c1138d91044607846e483810a220ecc2c68dc115ce02643128d8282bf07846e48dcb19323714417815f1b7d07860f08dc48467019c0034229881a0dfa0f0cdcb076a371c26885cd02d30e2c1ef415f9b960ed41d98dc70e5e370209cc28f04f60a446b6411d89121fa2084c33b16e504162e385b0820700440f140b5939e029e4db81031389021e3178e9280ef13441c18445070642dc1e383c50e5e134420f8427084a021c03b81c10345021e81a92528103107c906407b80f608ac1128d9880f735f41148d6a80d70bf40fb405b80220472026c33d1275012e00881e880630ce4317882480233fe402d808704f201ec00885d9009600c435980a70096021c01886b3002217640f0805b04f210440b4869d009a16ac0b3807f0e610136025808700621acc02280110bb2078402d82b104f210440b4869d0b56059c055807f059a12b2018c045010e004402d82b322de00c4040804d051a1e7c3a5880d02ce0282026c011010e1764025807b00b609e41818305180a3a6c1c080a7064a24b2018c08700b61044025807b0062004406b81cd04f202d4082804d00d61e6412f828d058a0c141198e871f063962035c41100621d1c3e2810900d6238a082c0d7039a1c6c392874710921e742b840b5809e0df479b40a7870205a2043c2350566029c05a852b010e011402d807b0022035c13c80a30112335c7fa8f7522de13ac1c0904f0812103c7b28be91ee502d602580110566029c03f8e9f060a14ac02282a5014202940af8a0e814f0ac40538045046a028c052808b2895029e043897b0096016c03d80310022035c0e682a50566011461b823517b6028c7198fb10626020417c8af9016a2ffc20a80a6816b08a48ac40a79d3a1c7c744408785663dbc03d81e10566021c1bc89df1e66147457b408780b6004415882b300f6012c13c80870bae226c1d98f48810f144401880d7209e0d3c0b387c51f4a011403f8e95010e352c7a4404b80960acc0f080a721263ca4288805b0022035c1588279076a0ecc7918f11008a023c05081670ee63c5482740a78566012c4bd8f1c809702d400885d900b601ec0f082790a2a10440258f251b12160c425892d0de24ee437e87c502721e6486e828c809702d4638807b0022016c13c8547202e3a0c025837d1e362bcc782404b8822176401880d7039a24b437888e32772029c09c87c50dfa1e64025825f051a052461440b59ff2016c20880b502ce004403d805b04f208e41bc85d900620ed405381050d4e31b48e68c688473004402d807b03c209e418483b504720e049ba854d1c150c265dd82398bb20ed49dc81050c9631b48e28c68820b143c2ec8031014e238c9dc86af0d521f1411c87c6816b02d42b78104859b0e0c04783bf01420f5ca2383a883130efc80441058a1e00442ec805b00f6073413c8411076a203449687470e960de41c0837d0eda213429191a30c96445c78c8f1f01561cbc78140b58022176402d807b006209e41768411125a409c1be8339076602d460c8c6123a6317205ac50f0bb200c40e684110d3a203449690270d5e1aa43a387490e960e042c0879909ca213414686332346209432c852d10a61e943d782cc80f7078415280b5020a01ec2a180db876634d203dc0b5020a0784681856f00f60acc6a0805b00220ed469d8515054a0ecc69a8045011e062469b80a11a82)) (q (ReplayFast.packedGroup 6 0x30ec5e241158cde2cf2038c8b10bd9015e0fa85e4809748940388021022a09e402b804b173a1f5c39b877b029a31bc62a820917e5015e010805700e2045413c816123920e2c25b84b5155213fc5534161804219cc3378c5500962e743eb87370ef605362008c6f0bf1045603880570042179c31186730cde31540258b9d0fae1cdc2008bd100864422038c0570042179c28585290b623eac416922500e2188c325855080e301c413c85b10fae1dec08a8c7b16f9045603882790b623eac3e287d70ef6212c98481151752103c5f7877317c60ecc5fa411584f216c43eb877b261201c461281e080e309e42d88fab105a1f143eb87bf0e6e142c02b80210dc206340cc86d70972082415b82ad244a1abc08a834f009e05340af8bb5120a192c0388c83239200a43538c3706620c145d8414d8b621f5c39b895b081e31443b98c470766315a08acb79029a103c5cd877317220ecc5cf4057822a16c43ed8056822b008428d8cd101560ed43b98cc680af008428f84e90bce16c43eb8fab0ef61f1408a8bf51f0a0584652808f1ffa402402b84670786103c5758bd302fa3f6a0b0c3b1284233246108c25011a31c45e990610536088c9848e79173d04562d887d70ef6008428f83b3076a015c64d8be3184a31845e0822b20c1015e2d88fab105a1f143eb877b0e6e14a4010851f09d2179c36f818d032a1b5c8d687731ffa40245f7846508ce0f0c01d8f850a622bac26d805708164c248fe932923e1015e1c6844c807349145d640038006102420180391792309465e40398006100c20483e10072037c3fa87d1072100e6370818d03321b5c01c803506fa0d5c02787d71f561cdc3bd882d00ae04545da8bcd03aa05840228ba91932320c014807082c313441be8351097612d40b0917908b2137c1ae90b70ba62cfa26fc0210bee12dc0c686d7096a2d5c5a0843f0b551166a3d86a886bb2ccc0c08e7b0b42023c453416189a212dc25c84b508b226045b583cf16da2f4c3548589011e2dbc64380a0822b00840218c25121230e202bc057184a00846638c390a3619bc8b3405780422f445e6838b0cde471201cc05700720e34783811480af2de46128b9a8073178c5e6400380061f147d587f306ae0d742d8928b0c7d000e01084b70972015c94580df07e20fbc00180d109be17441a7837906f60df40b0803916f22e145ce82af298d00e608a8e1d0071045601e8b0d022905860108bc9172e30d40218fc5055e058436c40578fea1f441ab835d00ae16c431fc69d072316c41ae80210c7e1bd4337839118a6347c5d646f597a2483c608463f86ba0d5c5c0863f173a0dec025463f8c7e008202bc7f50fa20d741ab8021029a1a7402b8b9d170218fe28d838b0cde420202bc14d0fea1f441ae838d0c7e015c608463f871a0d7402b8c13076a387431f469d972e302465f838f00ad198e33788768c7f00841ab835d1736314c60645ed884206ba2eac37b19a1174e01085f70976063436b84b5087e27fc9a18b5c8b572dc49a18a04893f005c31f4459897212d45aa84b9096a0d245af440d8a3617241ce88730ac5101e1e684a307510d561df8aa080970d540258b9c87ef14dc1c291d70041037e2ef80df07ed05361bd85ed1225044e03b8020809712ec25c814c8043012c01081130b56103420385d3284a332465882ab17de11643b88fab06ae0ecc34e8c8488b31cac636404b8226012c15581e108b20ed437b80430b5612dc25a897d09f6088c0b38c710d6a0a7424f85d5253d1166089802100960aac0f080430b5633241d98c9b12fa088c636872b053a1dc487387f306fa198a025c113004216ac01c804b08b21fcc331c66328321bd41da8cc1196a097c37bc3b119491bd66648cbd19620ecc34ec25f1935012e0898021006a16ac28a87710f8a212c1a7837906fa145c0f086630096332465e8cc707662bcc34e8c9a80970ed41d88cd10096329434ec21b2445198e6428625876a322a0f0c62517dd00e65e683b517a5008608985ab0042103420385d3284a2e6c65891f92866015402989468043005c08985ab0cc633245cd8021179a0aac5f783b31936023c27d817702fa1b3c63686f50d660a740878b308043044c66485ab096e00e41d98c9b011e332c45e89070446059c6428021198e0e3c02b8c0d06ba1f5c3e9874d0ef61fe4406883f289e30e45f78cb10a3a30dc0f089548cc70ed45cf9225198119661da8cd08c4b0ed45fa45f997a20aac5f9445986fa0d5c3c388e288172e6c1da8b9e8227309408985f90cb21a74047872f08be102c5bc837d1779102e8d6837909a216ac25b84110c4a11641bd837d173a2e7c5c98663289e102c3fa8b7d0fa214741ae90811701116639785ab096e322c22c944f0fe621247f38c5c8d3b044c32c85f909a216ac25b869d07662e445e0837d0702104463c8ca10dee324c2058ff917c51bde25c84b5083e2d7a34ec6590bf20de485b8bd3194a2e7c1be8381191633441e3853725922f2c2d584b723b202948d48223196a513c3fe87f70ef61f7441f942117ea30dc61046598d3a17e62f184d10b5612e425a86af215e196422c83830e5e2d542fc841f0de30ecc65a46598b561abc85784d10cb21bc43b98bc48de3104447186250de21f1232cc5ab0d5e134435484110cb11bc67d5835717251aa65e983b31781) (ReplayFast.packedGroup 6 0x100c4a18255170e109604a8b48881719ec10d43718b9a086c388841f08863054212840105f600443398f830c32190411c840b1d1611141e88370884b1734388841f088610042124443883e0e141c183cf292a109617f9262883f095448b440b802e22b47404403981e0622200c6ed0c762dea006c37326d604bc00643f7835e1a6c80d43f192fe124c24e89b482ab055449743ef87663cea1e2c66f0a66516c2ae8a308763261c4e281bb076229ec129825514aa28f405883c514e2166c87987390f221f9c11d8cc30402080c53b926914d90f161d883d114f50ec600c8a7f0dfe16241d8917d14e20f34537834914e50ec600c8a7f130e27140dd88430e820ec451e824f107229521d8c01914fe261c4e281bb124e0324538806f079a29ba1d7ca79076229dc1e288e714fe12441d743c594f229ec52a8a0d11f2261a1d8ca7914f629544338986875f29ec52a859908a10e46154830b20450d766e78daa85ab0b4c0034275884a187a138c51b10e615820a9c4bf03f504a61ae851b0c360e442f4827104ea04a40a9801d0046005443c92a301c600640e0870f0682061484382d5009a1b0c0d78e33049209546b980c487231a64887835d0c3613a407194e7060240c41698bed17950dd67c5918a86bb038c2f486230552539a1abc01711590d56005949485ef08dc42885a881c7038c17b910f0d3208c40468e790dc619b400342f7a9ce19c43308709002e183c30a82f700ae0d542d481af11921b0c384900111ca00649b38dd286ab19c402b825705ef19cc33886610e12400400b860f0c2a185c00c809d013646fc02b835505ee3b948de8b1f049e302c59a8caa86ab19c402b801700320d546d9866c86ab1c2480093eb0ce2185c30a91bf1ca2026c1188057013a19cc00c86c3049e07049b391bd05ca2cd460592bd188a2c8c15e42f7a5ea04c47a08fbf0b524e2c0d788a505d5042688588c88007000c08442b780061d72018c00300610a0e0018d4684fb000c803425f8006159a114c003228d089e0018fac81a7000c06942098006288a0f0c0030ec9066e001819a83ab000c39641998006209a0cac00310450636309861b11610586459866c82bb3ff480d86612261053602f81fc82370f1c0d1411383aa1882079c5d7045237ba06fc3d7078e1c4448b8c15014a3afc02b825321060cf49b3855305da04b43b380951c7249b43aa82831a31020660586491479015e30a8711002e183c02b86730cc222b43368fed0d2e01ce49b8071995e1eaa02bc25521d1012e02180a2807335642078ce4805304cc4a74021825a2382006cbcb23b1002628d8bae8007000c1fb80088007000c0048021190219bc1c5800d0b3a3212006c0030c4900260018009191206540068c85184a2ef408d8c7d0ee60632006c0030c4a002601c8195029a00840258009197e31345f58cad021a2f24021800d197a060c8f083c504f230d463787fb01bd00366568381080600a2004c04b0976044c0048cc71966100c1d88ca1077e2ac2004c05702260e0c0258039032a12ec1c083550012326c1d98cc880130e0401a84bb096e12e40b08403109625843e287cd0f8e1f643f987370e420fc41f7800d0012138c27080730742411417a8c4680af044c1c1804b032a053425d84b709722fcc5f38bef0702046c2018ba900862d2c4998b4d169e0da41df815c809706540a684b900962fac0408bf28097015c025819500ae12e41c18113083e01c466340578072065425c8057189a3154040c383083e01c61c08aa480af008402b8081076a330202bc19501d203cc0cc8c6f00e21ddc1c087ad197e2f4461e866b00ae04ec17b8c1083330a5413e8bb480e3307c20783b11792097c5e0405782260e0c01085e7083e02041d783f9003a03c485e8de706e900e60ca814d004200e465f8beb00ae32b408d8bc9056a01c420191e1197901c61c0802880af008402b8bc9008601c202bc057109625843e2827905123e4c61a8fdf146a0b149228c088073044c01c8659198d00e601083831c32044c33981950332078408d8bcd080600e20f0c195070205345e28be71962103c7f08cb50766089c64991d3183906661c1841f089106560ca8ebf000648946404195972e000c5c681130815063663c83b319150536961802082371024a0a884a8073008425b84b910961f147c987f307e2037c0688bb50a020b1416880388143146c29b922080c3018400e804302ee05f408d40298a1600d41a787c70e421f343bd87c50fe61b8425b818d03321b5c25c8c9901420fc41f7800909c21c9c014854e814331941158cb480e303a42364057881e012e02b83b31981000e001804b1981000e1d983b50096000c656804b00af193465e404b8042012c1bc814d032a146c33785e506fa01c42058021007a3f140518057014101c601085e709a242dc36186c50886005c038419580961754025819506f602aa0cac14d00960de4912819506f60df45ce4195804217943378195014a075600c844c832b00842f285e7235a015c90983ff125613fc2e483de829b012c001802106f60df46598b93007a32d41d98c93117a015c4be404b8006012c0a681618de2324a0a6c003009605345c9838d1c3a32d41da8cb0829b000c025840517ce00ec28c83570fae3eac39b877b0f8a3e148f88ea503ba088c13c81011c66))) (q (q (ReplayFast.packedGroup 6 0xe9c26b84d518ed11662c4852a8887032c0a48542885713441e38d42880f15d42bc8416873b26844f58b01162a231458b437d8d9212ca1bbc5c500110dce1b9843f06ed0c4619a83fe85c74c0c37c42d98b4a168c98142958c360b8a09ec6fd260e1af2015c02b034e48ac08192c1067e0cf416b82d905a20a5417e82570b8e17340d7813d07a6191c9c8413d827a0f442bb894f012904f67208648805748ac19f833d05ae0b641688295020622bc17e813d04ae0f3c1e8802b0c910a5611f831117bd09fe0088f808467057c750829504fe38520f0c15f191a37f2076c1e10f2a08ea068cbfb088d001677c82331a52001401e897d1fa900160028e21046634a401e8ef90a2603442d980ed242e17349be92c11dee001471082231cbe16b4a2a4005800a3fda076c03b06f903460688ef9046634a41d983b51dd23bd404788bd080e3872068c017046634a42bd911307b63bdc9be850b1df20ecc1da803d1dd23bd41e1808f117a13f40bd81811796059c0278ed70cee229c4548133172a03b40688ea31de20a14827437d846a3882119c4431dee3fe40338fd106fa110c77b8ff9046600142e68ef91c420ecc1da839d07be3ba477a8563265a1354047845f0a6a06ba1cec4431dee0ecc1da8ee91dea023c8d684fd08be013c1ce893f1df508ce1bc823304463be41d983b5046a3ba477a842b1e591146030839288871df477c8ee90702019c202800704463cb41da8ef508571dcc27e8ef086fb0de4694821b000a0df41c08ee3215a3bda212d4472025107e0558dfc875300ec748409390223a141d493e10126068a206ca27022e057a205c6ff044d0f16078931e85a7022479a402184f2008414940eb858608e407582d304ed0e3ea578add092e2b021bdc8dd099d0d2e48e8921160908867b38f690a1e0b920b5cc6702b2088203cc9db0b12275a027cdbb00f2337427a804f1b720e0420587cd0ef605ac6b78e99011e0ecc6d8416b878a4ad2027c4250b9a0dec2128dad1ff235bc11585cd076636c4047845f235a0d2c03c84f519ba0de41c2840b21ce36bc3e28293009e3eac28d839d02d50dee87a8db480f3109403c8db9071e387203cc547081a0dec11a807886f736e401e92171b5e0dec20f44259b6e0ed46dd441f9b7635bc1a5891108fa3f82206c38d1b69102e288834b069d100e0e091508697100c1a543c5845636b21a5c37f06960ecc1da83491b6236dc047845f235a1dcc77880770bc636bc66e80171b5a0f146dc84051ade08ac42c43c5871610341e244038bee3bcc46983b30ee636c2200c2790c424c6408b837e85ab14dc450421da68e111a0f1c4d124a1070e17694e68363038c36741898d861b140d7417586be030c2d786468133094c04c414f829e066a06fc7071392064443040d599ca10246a840b586a23de2035c80b0bce4bd2014c2550051015e71e815e805b33bc05a40298b9a0354014806b1c66245c016871101be3f4c1eb80071232028c0218d4302ea015c45586610cda062440593f525ea1194a8441899c6648345518c231ead05d6388867d283e18dc7e38aa281bf01ac01680de81ab00a4035802d0b86035406fd063072500a60358e33014a1c441e983d1218a463c86d80df0b861214a52802881bf02941e9806b21b61c448c783d10b0600a6016880b1c66245c12982fd005101ae53580a50e22086c339806b07a2070c2688f3d0b8e2fec129857703c6245c2a98f5d025a1092035ca6b043600b40c483cf0b8e3cf40f181750cce19ec3398bfb04a61c440f18e33122e005c2a9806b128606c459b9073170e12a44708b2d01bd062653581e3043600b40ba86670cf619cc05289170e22005c1eb80d51232028c02181891ef20f2c0358343166e41cc25441898cce19ec388801707ee0f74129806a81cb060c706936108e503162b78e0c80c3257c12a821b0b9e03140818060818b245c1e78189011e404420184f1019e0ddc215847104a6253a030c2530436173c2e3806107a60f3c1c18387005a0b5471980c501ca1002062c917018a38cc10e8401929e01c21b8c2f91e81087619e81a5019e53340988f89085e0c04324821c85ab086c2e785c71c6601841e983cf07060e1c016808d01160cf40c28649115e033c0d780e502620c0410ecbc3120608e452690990d8643fa072d07b05aa0be4040cc0b106101861e78383020e05f402180611296028c12882bc80c3060c00b83f5011e01c2016c02d008601841c183cf010247649099495111240ec9fe408180c20f3c1c1802d008605f40bb8355001622249fe82b5010206ac62240df9c9a2d6a040c581187d018601680610436095479e8e33187e0bec57c40618b9a1c44016806108060aac00b867d24c60ad48f0811702fa05dc8ca86ab00160f5c1e380e51cfe037a030c0170c72100403091d8805b00b412a8e32805b173410e895f079e107c1b8840b292a222400b8e7f225e00b4040421d802e107c4af8e7f06e2102c0168711080219f449c8081a8ce4ddc040402d841e005c046802d013a110c1e794951112015ca3f82530439110e00b808d005a02743888c150802110c0d7440b883e1c441c18c15080206bc20582310887094c2a9440b86e21c441c18939043619cc2059069216e05ec0c083c7239e109c0d1440b86e2107c1c18c150e221004205821b0ce6) (ReplayFast.packedGroup 6 0x60c5ec82ab0092005c0bb817d00861734a2f808505f222a40d18bed187603a4073905703062c44110828b16590216a4485cd035a002c0c18bd9009205f40bb890d002e03dc176830113360ad4087811116220f6c5ec83630182047c18789cf010a26b44d8919d135d02160dd813f0ea6205c1bd8ac0809305f445780491f6a023404d800b030617340688bd907b50126024817d02ee24340058451010903463158256810b02141ed808d011e026c4a582f9192a095a042c00b03062f62024c09b055602340be8177121a002c0c181670086333c000c64924da357467b8d591a2e34240008d38801704ac00580290439002e095817d0086002c22484470092311408c8085049e0f3498140859e7a0126005812b08920de42238043199e005c17682b507060e2c26c838d079a0394a1d804901462ffc61f404980862444868943b0556331408782790032005c0c1817701ee088c04d8e7f049e11c47b1804903b202140c780d103161bf47a18da50bfa1ccc3e791f701662aca0ecc18f159e2b8454f8abb15ae2b1c31687031c96115a042ccc5031e03440428da481a32ac455f8a9527262972042c1d90ee23d0c6f685fd00661ccc3e78c0310b24c040dd8ae51d12323c0428228818b0e0c1e383d8801719cc33d82ab05f6148404d86670cf2010c667812b002e002c22083d901a2043c25e83f5017a0f7406283fa81a30bec005844102fa060c33c83d902ee1bac339867b0556148404d8b110cce010c667812b002e0bb48848c4523da17d423783c3078e030c068821103f638c415e8e390ece390c1738b7f068d0af65378be1214a417a068c043199e19cc17d800b088205f40c183d9002e19ec1558521221217d45fd8c4502ee026c23791ed16220d64352400b82ee05f433982ab05f6026c5888043199e04ac00b8183075e0fd40059109188a0d2c9bc8f6306e60af4068909d0d490ebe09586730cf60aac17d85210136199c33c8043199e005c0c183db075e043c25e80bd07ba38341e0847287bb17d46ee83dd07ed0ebe0be83db055619cc5888043199e060c622834b81860d2a1acc231096d0d2e1c7888f075d0bee09580431e7a028c61f82fb17fd04ae00b80430aa2229c047842702563de41ac89248257010c21f81830aa2333c00b88a7011a4344211808f082604ac61d82b506b24a1c2a98b1104ae0f3c2ae834b16b515761c78e4c8aa74ffc2264551887e30fa1acc43f02fa010c1ac8c45035630fa1acc43b1c320064943843f030605f42a88fc5011e02344578427084625ec1ac8aa31e860254936435997c22eec3418c2f214a0d622a8c017122e044221fc01702ee05f402188d9034610fc65d85530aba10f42b1810f017a15422b1c301112651248bc455d887e23522a9c01711b205f40bb81a3008603a405e8551087f010c21d817d02ee005c46c81a304aa154c0218ccf087e10ec0be8177002e23640d18255049e3954180810f1755154e0748baa8aa309541ec45439bce07f21f9c5e907e5150638790008a674924002452b814a24e400887ee840f41f4103451f834a310a041c6e5010511a60d3846889fb004449c44f5856a045c91686730032111ca4e830102621c3c8008b1f21350e2634393350d9e17ac223843907121b2429088a489df005c3f644e3a07230ca270c27919cd09f62db827c89bf50dc51c424b867a1502103c24b040d133e64e8e4e897712243ad41ff8a3607fa04bcc0f012d12de00b8a368927193c61342cf8356383a164c3f30471063e0c786cd1559063e1648a51031e2b6c2498a6704a62b7c25b8ae3132e27640dd8927059d12de0c78adb059200640524493831e2b6c24983d315bd124e11b82c91fe10e7e0dd8838859327644cb81bb049e299c12a8adf059220e457142c9831e2b6c00c8a1d158a0b240c78adb003228744cb81b7049e299c05880cb0e76402c562849909fe42840a58ad4859f0f3455c42c981fa27620f7c87b22b606444788814831f063c50e84b703de2b7c0c78a1d0372265c84888151032402c39f80cb13b206449d38ac484070bb400341ef932e063c50e81b90926132440c873f04a643cc533418f83de2b8c38782c914a2063c56f858d11f6265c80081bf04062b549559029168a42d436d85950b26204c40a881910121f9439f83b729de0e04822850b006a0e7c0c880af105a0fb422a41ef831e2b7c1648a5111f61c042c784bb06520c8c53e8a9d00a22a3c0f7801105da27640de8123119a007c36e86db0b2a164c40b8819112a1e9c41b85f7059616ec72989970bb24e148f141ef8592294425d8323153a0ca453e8051151e055c248858f0e02063c0e083410dca3df48b5825904022b7c528899704ae3e3484890b51282090440b88150dba068c3d3878f023e08b4167838103dd12ee248818f15be0b2452890cb132d0b2625d8ae304aa2b7c12789970592299a25dc18f0e1e093c56f89972002299c4338ad48407122c562418f932e06fc12a871704a6294453380b121e61ce439f87911032007c571900115aa11ec85386d504760804101910f153905b640b88150ea6402c09f818f02d912e6247935d1366132225bc48f158912d64eb89d90a96272a236c9d7132a01bc5554467a82629ba232c32d037212542c584ef0db652ca0e4d16902520722230c91907b50e9e1df83d708c2)) (q (ReplayFast.packedGroup 6 0x537450989cf05c603ec53942e3822e0afc70b815e857f07144e780c70032510c08b82bf05fa0b8c5238ff309fe093c52e8cef02be263c0dd80b101961ce43c8902b040203bc84282e70246312c14142e794522cec18e8b1c85c7006416cc22301490afe0e29052857b18bc1798e92856f12447c6428b8e02124489141ef8016316a0d8cc17005a0dfa0c5c00b022d05f6459933482db172c1bb4161805241240d841519546053e4c7806f139d05160d38f7a8283293451e8a4714a63d1c520413d8052031a07fc1c102a9034e1458930818f265456189d7037605b40638a7b0202034c546812305de3d3494a818f15b203fc19583291436293c1278a6506922aac4b183cd09462adc5698cc30fe21d0c0b040ff82da275c56180d3151a048c0638a7b05de4a5456c8995037604047a6818f0e260d24555844102be252c54140d381a603fc09bc2fd206503fe06389d7158629ec080816d0c061a9c310837f257a26540dd818f0dfa4d6456580ff01a63c740be8d4081ff034c0b68ac3018e29ec30189d702021a9c1958a1b26ce40cc310800b06fd034e0b68ac3018e29ec4eb8101132a06ec56c8841091a1c0440b87ff10ae4e341f080d30656286c9b3818f293e4b149ac90a30c522b2c08f909b1f7d034e4eb816d018e29ec561848d18fe10349b3818e818f05b44eb8ac3018e293c06980ff031e17f409b8ad910de014454d4137a876034a07fc0d301fe50ec56c40ff81a6031c527816d13ae2b0c420881520164ffc0288a1b0efe0512069c0c7149e05b44eb8ac301a6063c07f82ed20664ffc56c8a1b10820cb4806814481ff034c0c780c7149e05b44eb8ac327fe537450d8b6515b1034e54680c702da1a9c4eb8ac30dfa17f49a9862f05e6286c32a80ff10aa2b4c41a84830d16106c35c40c782da275c56181411436034c0638a8d026e063c2fe862f01fe0bcc56980c10d1604f209bc14127fe286a063c051018e2a6a069c141143605b44ca89d703762b0c9ff818f01a62a6c19b814f018e2a3409182f30c5e4cac42d824f057a066a063c14f02da0cdc4eb8ac30282286c9ff818f132a06ec3ab82f928761b9c1278ad914ca210405888171026206415b885703aa1cfc36e932b026e031a0a7c16d0282286c9ff818f0dfa26540c8815115a6030407f8a8d2876520456c40ff82da26544eb81bb15863d3417992cb01ee511c56c40d393ae2b0c0a08a1b27fe063c0b685fd0dfa088c13c8995037623d4181824f00a20cbc5328a8d0f720cec0588f4d02460bcc31792cb01a6062c07b80ff26562b64034944710b61c8c0a78ad2828305b44eb8ac302822b6442088190e7e07ba0bec43b08d9051624d814482db275c5618ae1057e286c07e89950376050456c848f05b206740b682e3031e132c40b88150ea6402c0be8a8d25e62a6c0a493a685c70afc50d8ac302822b64247899513ae06ec17f8b9908da13247c580c882db2b8416c819f033a0afc50d8ac302822b6424789d701fa29ec2068327063a293c54d8699227e05b417184f715190b8e17e8c5f083214f4708416d95c20afc08b89d71586286c07e818f293e05b402742d995c20afc50d8ac302822b64247870f13ae03f41a082ed02da063c17e8763151905b61768ae1057e286c561814115b2123c4eb80fd132a06ec0b684ca857f26544eb81bb158600640e18ad90e1e400456984790992205c40c87530e7e0afc53d8f87032653ba15fc99513ae06ec00c8ac315b20704387900115a611e4264881720a6510c17c8011031e43e415f41ef932a093ca788a64830b12540f7414182ce05040524161932a0f348908ab68283059c0a094dd14f6275c0b0818515c105860a094dd02ce51344eb8a7b2066265400b840d09fe0c745698a9b09761a648268161156d05064ca824f14ca02c419d903305da063c0a08a7b28762a344eb812315864d4c2698ae109fe2b4a0a0c279132a40cc176816713ae513416c80c109fe2b4c25d814b156e05041e6846c85b329ec07d816708010afe3a88a8c857b02c453242a581521c3c364428b84de0b64713422997661922110d20d057d087629981db031d076666c841119f9029e67780a68237128c08d418b85e63c020c2c32b081905f617982a482ab002c8a8413f96ce2c1c095cb670b122c2a08cc2e3062104260db8458818304fc095847701820464a7380e50e1e239488686cf276e1d9c1cc8109160504fe095847701820464a7380e50032292c23d8a4c825711dc060811929ce0394387801904aa4edc00588e5195e0d0c4454119823203041c7847702370394819411982322b1c2408ad68233125c2438abe81d30bd40c740e5838205640058184818303047038a13093a2b1a060ce2f0182126456080c10912126427f8abe8183284c2408a171c5e13fc50c4085941229340dc84771306291c04280c101960644058934d14761c1c1298a4e818306e4a38408581fa2702025c0b104a628ea024c01702a9002e00582550092012a005c00b03062f64042804902fa05dc486800b002e010c1ed83df072628ac1fa8c44810b0124005801702ee05f402180850cca030436988a7070a046c29640c1810a00a40058183232a03041ef40d19ef2095a060c00b0ce20aac0218ccf051600a40c1919505da141417f80f722123754597906d1652246c4fa40858016) (ReplayFast.packedGroup 6 0x38ac3b985e30e5e3c4c69e82ef081209bc3e4882b01b23c9c15082e70b1e2eda06cc10d1db60b9411f815f1e4a0ed478f87731e26102439782ef0bc613f471580d91c0a3f8211fc00b09f507fe005906a820f002c083410d9e4a07fc0af83b501563c7c0478e991c563c643b985e31e26043469e41ff984a030478f403f807e256403a41f992fa1d9a0ebc23f03f204f206cc9110086057c17a8231014a059c28c81d700ee19cc5dd81ff1e260364204904f04f2369c094922c83ff08c4052818102f638cc2f3877303fe529484a84a509d2137a17acd3d1db6043479283b51e263c7c3b980aa85cf0b9c49f8e2a85df0de470e8bba85cf1014172c0ab1e490b561c6800483c3078470284091ec10a6e20885170eee163c49a42958e1a0a5436740ed867603b2142c4912742007a119c0b101662c6a09cc2330272013c14d82851c250ace16a82b31b410b7e00c883085ab31240af42c9867e0cf424941738b9a05ca157ceef1d550ab6846867b1861025e04b83aa84e30de41d38d4284df00d41a742658b1a1a02108ce3525f23822035c63b00d507fe30483fe83d3152c0c741d9a1c6230c858419d8852068a0b4c00b028e0e0ca1f844c828f002c819413d811a08c44659089067e06ba079c61d0d8a1b0c5bd40d3927a152c589405ba38e524c137404780b6034c127804721b6094c819816881a7016c45a804700b6113a023c38b00b6156c38a8009008e50fc81993a306fa03ca02dc05b05fe034c1278009008e19ec2ad850505fa07a40ce8147130e271417f81bb027a29fc5388e4b14aa02e490c414781a6156c00b814711d615cc00480470cf603cc13285a70356105c7de85ef01f5051e00480470cf60bf417f80d30ab607a40ce805b049e03cc23b8147079a32aa0a3c715066a051a079c0f301f5016e069855b01f60024023867b05fa0bfc069855b00b606742828571293106764708fdf028f423407d40d385fe0bf433d804700121c5400b819d00b607644708fdf067a423407d814701a50766004819d00b601f417f867b008e119c0ff9499227607641a48ae883b308ac0ec41ff85fe119c0ce805b00fa2bb407d894504a6101c5e7419d85fe0bf433d8047001206747ef908d04aa03ea0cec22300fa0bfc33d80470012192c12a823101f6526489d8eeb08ce345c6af850f0d661764302884f0f7e0cc41828d08808f011c17f818a808f011c0048715287e0d0408b819d23d60aec07381ff071615542ac8007174e329c108890283ff40cca4240478a3a407488d85cd0e2a0d040cf943f2066011c00480171f4603ec0ff8307096637520ffc38b05aa11147d98fcc83a7090c7ac41b1849e0cf44974145822e06c2050c599117d002600481450012146c2e6855f0002414c29a932f1cda40cc0d081d3014211820e9c0090b9a517c28d932f014223fc1ed41b382ca2432004c5cd000240cc00489d50012053c0ff825703a606cc334800106820674819943f002e17dc06388d11432185c3088add01f644fc37f8a9919c205241928f52836700240a7866900020d040cf903303fe074c08a851b0a8e158413884370d12031c4688a8b14c62b2430b83390b3218d42058adc8013000481983df0aaa19a40008341034206cc0ff80170cba151c06382ad09860022156c547181e0994725928284cb169c7ad42218b12031a0e9c1ff0cba000499c82c90aaa4d042f488eb03a619740008669110e19743348001022a43642ed80070682067489f41d38cd219740009339059207fc2aa93410bd223ac60781d3022a516428d82ad0c2e318c13282af044250fc1a0819d033e11d420c91d91bed0b26000865d0cd2146c29c888683ff47ac0008115049e001a0a7c14f000307fc00083d3098d07fe08a800117b2146c338945f00024cbc00b84d503fe16fa000c6710002004402d825520ad06b65e78648800317340004091a36a1922000c6710a36157c6f3833f19c615a417c86710a36157c29b85350a46517c99781ad20ee0aa4000833d022a129c736869925ea0fe48f58e2d1ab23c5c7228f671cde399c019822b0a260b9490f8237012105b60dd9120828b005c0b640018ad219c40a2859d0592051403e867128220ad4154801102ce045412a840317660002164c6710aca05162e686710a36157c0a280191bcd0516338945f0a364cbc2af8385056a0f6c0a2944b094e379a0b6c51b1bce489c0b6855e80f701ec0af42bf85be0ae212dd10d0981053e0a7838b0009053e331800482570be416440fb81922b044c780c701f6433452e40fb849e291c07d8a1302560bfc4c780c70c4e053c5a2815117322b1a0a7c12b01f6032423b93e3146504ae0648ac101f6284c4c780c7025623e452e412b81f6093c08b8a47005a151453940fb931e273c06380fb0256031c4e781bb27fe1c54a1f9367148e29cc0a78ac70b160ca48658fff08ee039455f414f94e62a1c07192471b7a2a5418d825b0b1a3aba095c1bb0e2a093c52e8901158e40044338abe81f72b04064c2bf158e273c06386ff0192093c52e8589131e06ec87b40c9829e031c07d82bf0256032452342e38f82210c8be40c9939e06ec9ff892709ca01f40a880c90e761d0479e8939106a210c6758cfb07620a84442414f81f64ffc06389a5133e162c194814f1356110478d414f86f2053c03e8d3e81f7)))) (q (q (q (ReplayFast.packedGroup 6 0x12941ff801d078a200c5e58039000200640198b23036100ce00d80170552184c15a9063007a243c4018033078a0132019c03d01ea01640298bcb2219006e15880170c26484c03b84ff07fe1c3400880a5041e00cc8ec82a90c2e186c15a80010bee00e417680d10d8603ac0ec833d03f2031c0c781c90e063d7c00d8153079a0624109857d0c5205941e182710346272c5088aa3023e3d3a00dc0a5049e0ea41118e51202615f43798435023e07ec71f80d5003602aa0fdc98f139e284c52e8a97050507e603b84d101a103ae00880eb03e3310462741d9802e0294309921300ee13fc1ff82b501a200cc2688fbf1eae263c5438a95139e284c127812302920a0c52e401b8da20ecc00d81f108120fba0e4c70d09e214ec26881f881a3005c03b80a5000200e414682f917b2092c21d836707b101de00b80a5041e476430d800100720be412781f700ee034481881d907bd034601c8189031a0f6a03bc0390dda1bcc88681c9095615f41d183da8067005c1548032802f005c34c9031002e00cc09492130bd209cc052823124d204c463994a51f7e01dc21c40338d320c548b4820e8037397473493d91cad005e387829901a207ec9098cd3022e47641118001007213f419e82b1293a0a84485801b060203ec15280170066529459383da8067192c40580d51c7e4ebc0198379005a37c47f78d86854b18540008feb03120d9c26e83da854352743398301230a39549e88e6d29490a6612780d083f7093c0718301025246144858e550a8213cca52801d03f5034601c80a500320a6425282951ffa0f6c824835f01a10a6614c829ba76e02940058343003200e414d83cb06be0f7a14dc0a5067e039447242998072029414bc01907b50a56071913082fb023c34f91ef2011005e00b817c851b005c14a40f5802e03d2144c017051909be00b82a484b7005c73f4233802e12ba0c6c0170319044600b81108443005c7e641f9802e10c20edc017194502f600b80bc83b3005c70f41c9802e32da0d6c0171171061600b88b682a7005c45840a9802e02a2084c017114d041e5d985751191036e7be8b8e81a7031c53f8987141a0424536403b8cda062422d84b0804f34e469f80270446041c679803b06f2034c0af81d91a760ecc69a87731a6e10247f040d39a7e30940d6403b9a7e061412a8027804e072469f81070076054c06c80a507be0064069893d149e036c4a240278072054c0e48d3f1846009c0a9937507660ed469a872f1a75036e0a980271a7e474c06d41c982a603640838cf30a1a0de40e485b3007201840528d330a52076c2a788330ef631ba0edc10719e6076c6a082a1052e057c0058d2083b709e401d8620839302940e48043030607e20e4c379020e33cc0af822103922ee46a041c982be02940b38e3302a603640838cf30a1a07242528129294a344469b93cb05121b1a0e4c41b1a7d041e69f840501b500ee01d84fd0392057c083803a839333cc0e48223128a232c69c8223007634fc33986670cf22fec6a088c905360c3468841c999e600ec69f80291a7219cc6a0893f06f2061201dc0290c96054c06c8d21007635040ed81c919e60a5c7ce8d33070643d4110cd3b03b30ed469f41c98556057c69f8d210076350414c8153035a076c014864b21ea0de411092a4807700ec679823500761834679403b839200ec1bc80291bf107261119082807700a4325815301b200ec7f790251a0214a46998d39070643d41ea876682a7054c69c8d3f0b9a06120d6c3b51a7506161da90f51a75054e1c58d38804f009c69940eb82a607dc36193d28073095401c80a481233f3c0034039807205ec0c0890d04aa00a42e394e704a60bb401c852b003207242e680eb03120614226809105ca063c5268983270e27020c2ce33122e0f3c030839305b6253a075c0390e16072412989170a56060c0c0906f0d2606141e7894f1eba008407582de830b00e483786951c661c2c80089230a5600640c1823f211a06b452e899f1612490c58240dd8a4213ba01cce9704b61a5c7fe803912be070c3ea403992be095400594cd0d9e04a400c85cd00523a5c34b825b0d3244343858e331766418c06e80390d96426c22840dd84a6245c180904105d500e68ea807d00220ad4324825524da00e4523402b80560f4455089cb131a00ac81982fd05da094c1e882c5046606ec46f818f14b20614034806d04de1ce43f390e3220a0e6c19d8791100242c4461939911e6461c3c181d501ba1ca20c2c1bb019a1cf439c87530f221f9c86a81d8805700ac17687ef04aa0b9c4c68a111552061452142e784aa00ac1768aaf05ce40dc31e85cd0b3e094c45d94b085cf0bb486d91d520a61b3c0cf81a10edd00ae12a82f505ce1fbc172802b089a3efc38b82530b8e0dc44858fbb271500ae3f7807d0e2e1d5c22582fb08ce00ac194831b155e0724549402b858a16cc78d82530b9a3c64283802b1e32380c73142fb85f634e2172c2e515f50bee6ae822b0a5633da17ac2e705fa1fba173c02915520b9c50842ef92ae4ab2173c98d03720b9c4fe907110321cfc879825313dd0b9e0c792ad10321cfc879825314b10b964ce89e115fe49b4872426f8466032a11dc8070475015e08b8056847f00640b0844c81b3036478c410d879a109206cc10d1db60b9411f815f1e4a14441da84fd1e3e) (ReplayFast.packedGroup 6 0xe45268983009643fca4040fb9dce061c73040f385aa01f200acd2f01e6309407d8cf1002a08ac0134015809e00540798cf1022234c449f83b306f23494a47886317e2173487a411199e2053c1d98d250ee6349c204800507aa218c7aa8026802b33c400a814f1a62086c027893f076a0de41d98d2b1a4a0e9c87a8bf0802b33fc10d8d2d023a054c6788607002a088c95a87711f560ed4695800509a243d41ed837907060ee494d8d22802b054c00380151f42060c079c3b51a550056027811101e6102420780151a4e34aca5280a5094a106a0a9c2ab046a013c30684111a61047607d8cf1023a088c1da8fe1076634ac1bc8863074e349208ec0fb19e2423c52341119a6233c40278bb9076a0de487a8d2a81f7101447740f3809e00142088409081e34c46938d2b01e63ec2077c05f0221038e5e385a12882068a06fc54b0e06037c422885d28064ec206fc7430eb20b340c9915e816702cc08e40b98166247a054c62d0e8a064c06840a7892a424440a900b02e1018e03180a7008e0d12053c2ff00c700e403180fb00362f5c282867f067a06b471186990d9e1c2446b80a70152045c9e48f8f121e06ca054cb1102f624349e440a7815200e403180fb00362f5c0d68e230a0a19fc1bc870912720eb429180a70c960ab40d48d748153006c0318bd70a0a250c0d68e231b7a00e407d82b3014f2c4408b406380c6006c0b08b7480c7006c5eb8063008e3eba031c01b09a21b3a00dc0090036018c05c801b0c2e018ca369467237a2f640cf80a9031a038c33093b71cda302c0538a7714f2283423f8dee817340fc81840638cbe1c2430a80df0ce640cc7f580b916a6006c03181a11cda24dc1e540b98ce640cc05c40df8dde006c81840b980720f6a054c6150c2e46fa00dc6170036038c08b80a880af015c03e93748037069c0c280df0036185c07181170c2a183c0a984a127c20634080835705ee185c384864b008e40cc0e2867305fa03bc08c8df31be2376c9ee8da31bca141c1ec856d1b0e07342ef837928f9006e06f860f0c2a06141ab82f702a6164423b80e3003625944b4896f12ee0c7405c896d035625d43c284c92172204c3f383b3077506ae4b7861701c625c408b84a12066217c4b986730a05006e071860f0c2a06141ab81530362011c819867307b2006c0d541b18c1e18540c2835705ee11dc07181b1137a26fc5fb89b88363183c30a818506ae0bdc0a981b113fe27c48668a00836306dc3078615030a0d5c23b81b1140e132440c873f02c906c63078615030a0bdc4e1847717ee275206fc60f0c2a06141ab82f702a611dc30b80e301be26ec4b589fb13da27cc0d88bf713f106c64b584a113ee05948598cc281bf185c0718a0d0c2e038c08b860f0c2a06141ab8153031a03f406f83db134612849f089a7072e13446ed40df81be185c30a860f030a054c0c680fd094206c206fc60f0c2a06141ab80c70c2e063423b8a7901fa037a0d8ca77097629c2077c0ef04e646e49818bd48357476415886be834f0614307861506ae054c1ed41858d8619b42988005034e038c38486c3007218540d781850cda40cc1ed83a3041e15f20d3c61701c6045c38486c3035e18ec31c85310aae183c30a81a705220a3c13d8da31aee09cc13681ea834f4fac30b80e3022e06340168a751bca0f8c53b419f8c2e038c08b418d807203ea0b2c1b72241025e607809682bf14545db415d8e020ada093c19f0a3d03d611888ca81e7067c16740f1837212e2075c275035d018e3848308804700442f9400d801a0dba00ec63b161e52949c58023003a03c437c8c150d560f1c9b58efd03121a9435083d900c64c94a358251212a09aa068c37529dd02f64308191290102a6016815e810f4ab440b88570f4e1c14179812325e2021c1a9919a80ef12a47fe8295095501ce250870d00ee01cc047815c80ef006490984a10e1a413499a90471246230434a8ffd09a2476c9098f77211a01dc77589f5134a01bc6a4407780ae28b4590831d168d01ce00c91db014a088c9098f7723b21c3401986c3000213445bd92bf1a86394400c85f71c7a107c32d903305da352442c8dd080bb3ff449b91310cc240ca02cc0490c2e00cc223805380324764052805305f2093c0fb4053800200cc02486170c3611241c1870d09a24edc11940498092006415880490e1a13fc30b803300a60be42b54053809213fc00c8059079a0004019861b0c26185c8ec805d1a8628bc01c80530e1a0aa41e58f79034e06840d5905509ba1b0c5d0820f03b6049a02ec3cd077e03cc03840598092006401984ff23b21c34000803907b20e4c79c853b0a7e1b0c03940538d7e06341ec40498c26186c0008049007a00e41ed911302a6246438e92c1009a0cfc0bd8232809300cc309861b000200e41ef83db113a0e4c0a983610152185c30980710d8a0be430f40338066005c00d80190c26186c00080390092095c38781c105ee014c14d80c302f61b0c0c48bcb07be10bc46d405380720a5a024c01b002e0aa4309861b056a200c04e809b0462012464380f5003a014c02e836906da2f2c80980a91ebe4edc2be4053990e088421c86950de644342be8bcb017a404a024c01b002e184c15a83c52896006c04e80171006184c0c084a517960ffc00e805308420624124818d0091014e00b86130036)) (q (ReplayFast.packedGroup 6 0xe844a487d90fc21f143b483eb069d01560e381cb0459014e1f687c5069e0fa41f3900e801f142c1c080530ef60124984822d03960c14007805507421f7c3ec882b0f8a057c47180e080ab11541f6884902bd014e3f1884f0742057c22a40498f1a1dec1059309045900f653c858b130e06fc01e90912196250485a82af102a40b419185950b2614243c7815d051602b401a8381009208b40d485fd12c101260e5820b0f161e243e588210bf60d3a01ec6a7165900ee32586a702890076819800d85fa00340238963007a11041c982ff031624e41d483cd06f20bb43258019019200740be803b1eae38fc055807901ba024c0638223049e16d42c490251fde2a445348633024614ba01dc2ff003200341e6844112c6062c023803d07260074a3f81c50e3200ec08d94a50232093c719403b8cc2029401d824f0209007606481c50e323f6405b848520ea0d5422e8650801b04dc17f807d0192011c0e287190032062c00684d1009200742588057041e49a42f88d43161e03545bb8466803b18ec02380b709a203240e287190032046c035801d10fe013606e8f568093134427e818b00fa071438c80190092046c0bd83c9211a3d5c06a946b08ce31ac030813c8093134403b807d038a1c6400c84b100ae4764909820f026649a42f8842b1a86068c2318b7a801b04dc17f80c909fa062c0e2871900322f64916843d08a613847ef83c9023650e4006401980a6309402984d1009a40cc024804d0e1a0064a1d82390d92484c05f404da0660154029804d09421c34000907500e61bcca4e865080e7014c250804d00aa000483a84d109ae1c3436493350d26020c234836b070a0f1c296405580a60134250870d003240cc0008063293652241e6852500a90136029804d00e640ca026d03300c6014c2688019014a4764158804d0f86005c79c40558d921a2499a80c7242623044708a25134a2cac0598b2480a71c340298055003213fc8868937005a367a029c6cf00a640ca02ad0330d9e0ad42564041846a3f3c13f804103ce13a4833890f1f1e01d406f80bb15e201540e08e768037056400d85410e1e23920acc70f0a821a1c49b40a18b2e02820aac1e9018d034e11180de801b003406940c9801a0322063c00d018d04fe006813e82a700342304119801a0462062c00d0189053e00684b4827b003480c412b801a0e7203cc00d00f1049e0068332824b00346aa4111801a43d2077c00d1115038e00690f881bb003420d40cf801a4f92049c00d200901de00683d880bb00345a1401b80ee006c25086c500a6017203bd03300370034004809301ba006c1ed83bf00ee033ca7380e3088e3ee43218289022e0b1c016804e819f003403b80cf07b60f0c06e8189003603ba03bc00d07b60efc1ef81250222129402c8076824b00341ed83bf07be539c088c009117a0e4a077c33d033a111a06fc00d04ad033e0068bc7034a0f6c1e18bcb01c5024e00686c50d8612fc06f8289012604a400c83db074a033c0778059057103be0bc817f01dd033e0088b8e8127037c36286c3097e0a240718093002240ca049c6c50d8612fc06f828901c6024c1d280dd031247647ed8059057e07f2049c00d09a2135c250801b01be03740c4923d20ee1b1436184bf05120f6404982e1019e41741c940e3801a2f741ed40df801a1b14071900101be0f6c1df83df0036037473986c3097e0624573921323b222f41c982f11182254c7bf81fc81c701dc06fc01b226203740c486c50d8612fc26b80e305c24b5a06ec00d07824e7c25083da809b013411a85210e1a1b2400c82b1114a0034446870d0d921a547fe86930d0e4cd4367801920d24bd419083d91cfa24641688fdb047201ca026c6cf001a08d429093350222018c17680c7031e0134386801909fe411c43880dd2426248c3448125211a263c5098abf139e02cc55880df06c22a8a092c4d1009b018c11a8521266a00f40928447089a0d94137403d807a0ac40bd804c824b04741c9808106c209ba08ec00d07bd0446612800b22ee1b3a04cc00d0896302c23390211ab5020600683da80c3191470c8d4280970e4c1eb4039a0660f5a006c00d121e095473c402b8c8204aa006c5cd001900a60f8824c801b0184228821b0052094c0158301002200341e8833d04aa047405284770096192404c813d20fe04945ea83c71a86227a006c21b005200ac180801104a61c5c030845100720f5c12a8bd9014a38cc0e7817b0946171c2128923010214049138de70b0e00346a182291485020683a81511a9100ae1298717043600a4030845105f200ac0c58d4309fa171c12a833d122e02040888f5d025902061e883c7025a0202088cd451aa5018610d811100c20f4c1e78379005200e42d9871704a6095429580a5122e394400581c11eba0ea42e3815302b203940d18477024e0b24223864708520c0409e8fe3031e053c4a2835d02aa1a144c7873503c1055656e8a63156a2a6437e858f032d054e08883d300720b0401c811104aa094c052821b07a612a407f81c10016533448a852b005239340254111805204442264025804a33d208ec25304360be40528029023a00e40728155236a0b04726814f831e294c37e90988223044408ec2550a55044626884db04360f444af800b06861094a2394cd0ed6094c12a91b50ece03045818b5a8097) (ReplayFast.packedGroup 6 0xbb4022864b001a03ac1748025018e3e5442d874113962a840b6898c80e30114325800d044640cc2259293007200bc5d9807500e20fcc27c81c1247609da015c00d0055012e15d8281001d011608e801d031d00ae31583d68053088c0208006801b00ac03981d70c9201cc111800d05f20bfc02280290032245c2a140298446037c1228247005203ba006c073008a4b04004802900ee3e0c73e8301001a19cc0254077844601cc06f82450056075c01482d7014a2f2c04a4073844600bc1ad807280eb0ae409c800e80e700ac9608223007201ec23e8073128901364a283811c0a036474d822525a90116015822301be00e40178247048a00fe038833f067a0082015c22300560704052402b8446037c122802f1fee13ac27392c312720114155803f0056022c04f94bf047207cc0e8402b84460aac49c80df048a091c7fb84e7258608bc015814c807f088c06f8245048e3fdc27392c312720114155822f122e2f6c0fe802b85ba08e2010c0210056003a014c22315fa037c1238245007e0cfc04780a5122e254c014804d203500fe111803f15fa1834111847d199600e44a2807b00e704ec00f40538446014a01fc22300a600fa02fc0e9001d014e047895c809b117c072403f807e088c04780a30086245c0528071299a0d0c19f833d12a6025c0d1403f8446023c0518043014a05ec22f818100e20cfc103403da9ce00e4a1f893900e500e679e8fa1001650fc5c7810f0dd2037c0bb81470016070402180bb007e068c003844702d2054c084402f800200bc7d080430382002ca1f80db028e060c22380df01ce3e7c9e780bb011a04243b5402f805e3fd4022893909ce014401c935f00fe509c04f81fd06320224377824d01bd00e601789390c1a08e41348103206601447fa84eb09d20114000840327fe2e3c37280df22ca08545e5812f088d00be00080a50806134401780a50806037c02a80011c66245c01c84a8805f0294201815703820004017838d07520de402a943f206601c45c780db00ea037c08a86210df61b942f482371ca2379c13c933b04d24594575814d1796111c57c841503c603741ca821103ba1dc43bc8f930f9603ec7c28f71003e06f47124039867a0cfc01e402f800202940888402804b00e40b98024800300040ab80a480030004003802f03822432017c091000302940008939001e00bc00581c100ee0c04026830b1815013612080de800300bc06f8241005e037c10b81c101fe2f2c48682f9001601dc02a8e33122e04cc0299439062e08e43768001294a013402f813f019e05446b2405fa67a273c063898f15622b1c0dd80b880a738cc17c8917026603d419f80df023e0044176825907ca074c154849f0c5210b4290908d027e151c06385bb107a1e9c1658a86805f002c07f81c1060643448b590fb0dde037c27e805305f2056c154890d005e093402f8083012500be324827902ce030c05d9009005e331471b8f091a920cbc93694530f79024e5e5824d08662e52029d16b0dca13f406f86ef21a2002c0e08077025a030c0078b8b00a6020203bc01d0e2a01dc17e82ff127207bc05381c101fe02ac71980928157037c07a8241099e2b32053c07705fe07bc49c800f05fa1c5491d809301be0cf407a8241099e302a049c2ff001e0bf438a80470626140427140778e2a2e3c0484075a44e01c2039c62100e30a4c161800e80ab1a6438786c9014a04a48b4403da4d21a8c0b180f5048206bc7dd8bfd0345007e06380a5007a007c00c89da80a70064310401f803e275201ec01f007a046c4ea403d938200f44e98053139900f600f89d50e3227040e0803d0c960d0417683cd029e432441e885709da273a01ec03d031d014e37f858d05c500f600f801d13a9007e06f84c50102007c2c680a512ce06fc01e807306be3de41ca801b050a259c02a80532121015640a87e5076e014e2458a02807b27444b38073007a200447e403d92ce007c0528379006a11dc248848b007a006c501403d818616bc262803c806b163488f81bf0e0e42441328f8d2902250440a8193015a02bc01a86dd0b2a164c3c787e500aa0edc2858053072a02d420e401f92ce06fc44c807113d639942c4801f1072205c40a89dd100a1f941db839500e60de403a83b91ef20d441af89e505160abc4668193015a02bc28a86dd0b2a164c20e8b45006a014a03ac967037e01c44f5801f103220dc2c4870722fa278a039c4c5023901c60528967037e1314040811d0a82006c4f3847b17ee27747bc806306a20d7c4f480a913c901b68ad8815106a402c40987af092a1a3419284cd1922422c81e8353001d01ae13c92bf002e0ff2030c01d003218840a2403b8656400c2c4886d0d81003e007801914fe0184007801d0032188401d8a7c80c30ec4007c00f14e5012602487a880af06fc05340498c5e0ce48488815106a205c42b87a70ea6204c38382f325e245d43b182bd25ce176406b806d0a92492c3c187810e9620ac3ce810b0c16098413e94d2801f003c51e824f14aa29e424580c714f22fdc4c3403d81de01c2007c0c70b1a030453c803d130e1c1c0df9091128242d47c688171026205440f902d0dba1b6c2cb85950b2652043d788090f1e1f940c88193015a02bc01a83b70702142c02a805308aa0e844a487e30fc201243b4825d0d1e003c2f0405380a6))) (q (q (ReplayFast.packedGroup 6 0x3f48fb8a88804b031c3818a91276a2b1a00cd033002a0044a1d80c7003a063c3818005003e00642c480c68033266454881bb0ea2163439e90f300a5005600e8719000a01842a68c17002a026c00c802d06fe0094541402d801e001400f80c70202012a00cc061003a001460b800b0a9a11dc92040158002018400e8005182e153406f80dd00723dba005c001079a2f6401c81c50e320074002903301be002c0078061004a188407f8127046a2382005c00117b200e406f903300620f341c18005038a1c64685801d031e007ca1d8011002a006407f94bf013a05ac005825b05a653340324019818e25e41cf8a1e802b031c3818005003e00f400a899915222aec3a8873d02c90056063911d0b1200aa000c11d000a007c063801d003206ec00a8aaf00020086127801b907200c200cc01d0085005e1e68aba80270804106902b0061001600f802100c6017c0c7801901c6004c38792fd005a3c2c00285f7006647dc5648a1501e22af2009c021001e539c0098017003608d40058b8b0252302a00dc0630032111a00bc24f03ea539c03183010e1e003c00d8025047e08d400b9335075a23841688364803715047d34013a9ce00840318301031e006402285410e1e007c000801b01be070497e80c7002629344c18a4b255a204c3f390c3148a05d47bc8a4906a202a2009c0df0382004c081800f0c920904185800b1815008600c801f0e1e018c071805d29ce07043ab801100ce037c84c80130c92090c120800b00aa01640104067a9ce0044387875700c6063c00c80e325fa093c018806713262a2c05887510e7a032a033c031255a021c817898880bb018c0c7801f014a01749568087102a2064805873f049e00c406094f112f22624028898b02924e9c4c7405d803e0294031818f0032038c38792fd13262864060823524264c9c7858ac10bee016407e9343049e01d4545803104c602c42218a988093093c01840018002290a00fc049049e007a027c16705b10126024803112ce02c406380d113a901264b3801d003200c4063807913b6063c2cc85bd223a1bfc41d89b7106a046c4e994d9139d00160028025009d00ee1a68048806300c4531803b1416006453480c7003a063c00a811b14b2298452e85fd11460f3452d403b8062298c00c8a690076126c52e403b8062298c00e818f130a006453480c70076003ca1d89c314ae4d4c52e403194ba270c4c280c70e0e00c4505848f01fa02f2018c985037e031c38384c501be07044e18a5d2542017440b881314d2215c3f3806320a61c3c0fa81c32002063c00a82ef1106298452c806714be430c52d835f072600c404382f914ad00c68008063001e00c418081010c020dfc82d806a80bb270c4c281bf018e210424688170ea601740c785fd0b120aba02ec9c327fe4d9c007910114ad012e2c48ac6804f00bc1144025804e00940138383022e009c00e8449084e03144a34043802a2632013c11700160aac0188117287e188401340318062539c08b4031803200c415584f5022e3fec0318301088e0cfc82d813107124612018c117001600c4a1f9488806301f402181830556003c70d8031287e40da021c4f5287e044a018c6cf0d62218c557402780863e7c02540258706047200ac04506f252240398015018e07a40c780c70e060de4000926d0032093c81980d928760bb4012899913122614317859900621ab42dc4025818e1c0c03789db1386271c19d93ed0b3218bc41e822710ae194a00ac18f004a0de4a44807d00e200546b280771ace01cc022801900020be401386b30256093c4ed805d0376266202ec02500ba19d438180c680bb01744d488c7163101de022943d004a01cc13c837900fa5224000801500220ad46b28cf9004e33a4289803703be1ddc3dd8d5b2452358435b814280e70de403e8045003252240078073031e009403b8027053a0a7c1438cf919d2211c68d40778c42359a039c18f018e0de4000926d00e2003c0228019049e01dc037898500e6266203bc18f018e00644ed89c300e717fc32b4071a87a0112029ca53049e29a2026c0c7130629345298a470bfa4fda022c379023900e621d8029049e00e45238045014a511c71983fb20e90116127802f007240cc220843b003200a431082f9014a511c448403f867218d40cc403d836e06d44b3402b8dfa263c9a9816f131201444c5402980260b62000c2230002037a009c223005200f4069802f002600e4007802b044603747f2922d297100a601493ff01a6004c111802f007200ac1208243011a087c913803e8053034c0098001044600bc01480390102043426880948057088c11f801b0032037c6f480808053000400682230c56412c6f440138002004c0298de909fa40cc040401389fa00a2000c001008a192ca44802b00fa01c400984fd009901c60228001004a00ac03e864b2912036411181031ed608ac600402b808a192ca448223206600ac00990da800300040388c1a80030004038c019023900065578001131a01143259489018e0034009862b1396440c550400184463c6c191800115250096325815480270114325844d004a088c81980111f32079400984e9005e087a012c08d048201f403881ff04860114325800d04460cfc19e802f007e041c10f83910c521bb401282f9230a47bc00c8098804b088c19f88ab0bee) (ReplayFast.packedGroup 5 0x2848c44019a87e001c93380f2802f28fc0058a09003e005c0c780870601005e9ff871500b618ec0078023181500560638c5927be0d445f28a448027031c8488819106e205441a802928d2162c43e902d2192003c15785470bee087417f82f9031e00ec0178a8080230024000800515ba03040088013005e2a7a009ca5301be00344cc80c72122206439f8817100a0de4181918d15760ba41af8035159d0046002800915ba03044cc80c717ee0122005c005001600244cc804f018e2b7447c80528017059c00f800925fa00041bc8005018e002c4c983f1002201b44c5824f00620cec2cc92892556004c06385850afe456c40988810dfe0cac356800f032a01442938989010e18c48f14013818e007c004800b0022263c07e800502ce0fc497e89930dfe41e440a900b2116262c12780310b32204c3c885c11706064411d89908023264c06384651305002e0b380090002001400f80c7009e002c52680851fd2015c0f68a410022063c0098691001d004e38a82ff008e23b45238a4911d211aa008c0c7272e00ec0078051147d002e0638167003e002497e80050016093c018894d0022004c568868b002a2a6400b8eff00a22a2c0918282802f02c47d440158162166419d86ff064a005406687390e761e443d7820903aa20d411e8121002d004e05892fd018e004c54c8ce1064a00543af80fd1581005619280b10b320cec37f8069002a1e5c3da886d000608f400bc875040900563b0819b026a422a009c0b1018e16640b392fd24d2080400980ed0f2e048c3b08a8b1582014477f85c0802302c4004801f25fa031c0a5814915a22a6493480130f2e1d04065400b83da0122004c001000a007c063801500320094015800914262b1c08d8abf11461392004c01f002a50ec00c8025000a000401580170022002c23b8008802340cc17680c7003a063c38189791312046c317899126564bb4a034009803a063c8198011287609e406387030376490415a82a900120f34092801b007239246f98f6b006e207407c87710f3217745ac886910d61d4441b917d1509005e81980112876031c00e818f0e06005a015d033002250ec063801d031e1c0c01585fd002f26645488a1f0376046c3a88ad70fd6430c00b402ba876031c00e818f0e06284c5638a8702360ce43178abf0d16097c2cb84e4804b006400a800b0002001400f80c7007a0094015898f00662b1a015d033002250ec063801d031e1c0c2fe8a910ea220f48be8016804b059ca1d903305da031c00e818f0e060094015816f276a03f40168a81087612c41538df2805700740c7802b018e00ce1e680b9156100b60638703276a)) (q (ReplayFast.packedGroup 4 0xa40018007031e17f47b78951244e009a003c003001200045268029018e001480f800b1432004437f801f27fe011c00794670652180c0808a8b11a200bc54c8ce105461e8c35d400380122b04000c0110016000c2468a13018e0044001848d00020de400f800727fe063c95688171032215c41b8a47001a00a42c589291e3639c436e80a10d6a3cc474983870405001e0088003091a291c0078011018e00a484f40038022007c00492fd018e000c4c1858b1dc200bc4c540038016007c00492fd0022004c5048005005e000c00393ff0281001e51f818f010e391a001c01f00124bf40088013001628240178a4126ce063c00182f9001e0c7c63f40038016007c000800925fa00440098a0926ce063c0178a410d1a07040639091102a20d40028b8f01be1b9c374800302624a4c7e48a47028201341338219048a0b742fe83c516b24e548bc85b5148a0d441de40038012111c008801f0002002497e8013001628240178a410d1a0cdc063909110261f9c40b8857100a206c37f8005002e4d9c00a818f14924bbc31688f706a20654001800f0b2e00c417c8a45000e0ba4020928127a603742fb82ae802f004400f800100124bf4009800b141200bc520868d018e424440b87a7100a206c37f8379147e0064176876301ee005c52490e1007e) (ReplayFast.packedGroup 1 0x180010022007c00492fd018e093c4808030800700040048011003e264c97e8021018d00060088009000a031c0008a4d203e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27931 : (runProg 6 (evenMask 217) (s27931,get4 s27931 0) p27931).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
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
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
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
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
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
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6413 := (m.poolC false [24, 34] [30] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 51] [30] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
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
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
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
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h34 h38 h44 h70 h76 h84 h88 h94 h96 h98 h102 h104 h106 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u104 (R u88 (R u70 Z395 70) 88) 104)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s27931 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3716,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1023,(R Z5033 u76 76),Z1023,Z1023⟩,⟨Z2135,(R Z6252 u94 94),Z2135,Z2135⟩,⟨Z2981,(R Z7172 u118 118),Z2981,Z2981⟩⟩,⟨⟨Z194,(R (R (R Z3981 u20 20) u72 72) u84 84),Z194,Z194⟩,⟨Z1292,(R (R Z5235 u20 20) u84 84),Z1292,Z1292⟩,⟨(R u38 Z2353 38),(R Z6583 u44 44),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3120,(R Z7441 u94 94),Z3120,Z3120⟩⟩,⟨⟨Z475,(R (R Z4250 u20 20) u84 84),Z475,Z475⟩,⟨(R (R Z1444 u76 76) u84 84),Z5381,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2539 113),(R Z6768 u94 94),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3267 63),(R Z7687 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u70 Z712 70),(R Z4767 u72 72),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R u34 Z1834 34),Z5967,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u38 Z2761 38),Z7053,(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3765,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1075,Z5087,Z1075,Z1075⟩,⟨Z2218,(R Z6343 u118 118),Z2218,Z2218⟩,⟨(R Z3014 u106 106),(R Z7233 u44 44),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R (R (R u70 Z295 70) u72 72) u102 102),(R (R Z4096 u76 76) u106 106),(R (R (R u70 Z295 70) u72 72) u102 102),(R (R (R u70 Z295 70) u72 72) u102 102)⟩,⟨Z1308,(R (R Z5269 u20 20) u84 84),Z1308,Z1308⟩,⟨Z2377,Z6619,Z2377,Z2377⟩,⟨(R u127 Z3165 127),(R Z7567 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4460,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1508,(R Z5544 u106 106),Z1508,Z1508⟩,⟨(R (R Z2593 u98 98) u118 118),(R Z6818 u94 94),(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,⟨Z3320,(R (R Z7728 u94 94) u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z744 79),(R Z4798 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1897 u33 33),(R Z6024 u118 118),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u127 Z2837 127),Z7101,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1158 88),(R (R Z5196 u20 20) u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2285,Z6448,Z2285,Z2285⟩,⟨(R u127 Z3057 127),Z7279,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4172,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1339 u94 94),(R (R (R Z5294 u20 20) u84 84) u106 106),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6683 u44 44) u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3203,Z7620,Z3203,Z3203⟩⟩,⟨⟨(R Z589 u44 44),Z4636,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),Z5643,(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R u113 Z2635 113),(R Z6838 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3397,Z7807,Z3397,Z3397⟩⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R (R (R Z4921 u20 20) u76 76) u84 84),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u104 Z2006 104),Z6139,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7120 u94 94),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3868,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1260,(R (R Z5217 u20 20) u84 84),Z1260,Z1260⟩,⟨Z2330,(R Z6503 u94 94),Z2330,Z2330⟩,⟨Z3101,(R Z7341 u118 118),Z3101,Z3101⟩⟩,⟨⟨Z429,(R (R Z4216 u20 20) u84 84),Z429,Z429⟩,⟨Z1387,(R (R Z5311 u20 20) u84 84),Z1387,Z1387⟩,⟨(R u49 Z2515 49),Z6739,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3244 63),Z7654,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4716,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1797,(R Z5843 u106 106),Z1797,Z1797⟩,⟨(R Z2696 u84 84),Z6878,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3456,(R Z7840 u118 118),Z3456,Z3456⟩⟩,⟨⟨Z908,(R Z4942 u76 76),Z908,Z908⟩,⟨Z2083,Z6200,Z2083,Z2083⟩,⟨Z2935,(R Z7150 u118 118),Z2935,Z2935⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3733,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1048,(R (R Z5057 u20 20) u84 84),Z1048,Z1048⟩,⟨(R u34 Z2145 34),(R Z6275 u44 44),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z2989,(R Z7186 u118 118),Z2989,Z2989⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R Z4004 u72 72),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1296,(R (R Z5241 u20 20) u84 84),Z1296,Z1296⟩,⟨(R u38 Z2357 38),Z6591,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3124,Z7460,Z3124,Z3124⟩⟩,⟨⟨Z483,Z4320,Z483,Z483⟩,⟨Z1471,(R Z5401 u106 106),Z1471,Z1471⟩,⟨(R u49 Z2543 49),(R Z6788 u44 44),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3291 127),(R (R Z7707 u44 44) u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z4771 u20 20) u72 72) u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1852,(R Z5987 u94 94),Z1852,Z1852⟩,⟨(R u38 Z2767 38),Z7064,(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3773,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1085,(R Z5120 u106 106),Z1085,Z1085⟩,⟨Z2225,(R Z6408 u94 94),Z2225,Z2225⟩,⟨Z3018,(R Z7244 u94 94),Z3018,Z3018⟩⟩,⟨⟨(R (R (R u70 Z299 70) u72 72) u102 102),(R Z4108 u76 76),(R (R (R u70 Z299 70) u72 72) u102 102),(R (R (R u70 Z299 70) u72 72) u102 102)⟩,⟨Z1318,(R (R Z5273 u20 20) u84 84),Z1318,Z1318⟩,⟨(R (R Z2395 u102 102) u106 106),Z6627,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3182,(R (R Z7583 u44 44) u94 94),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z550 79),Z4492,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1518,(R Z5566 u106 106),Z1518,Z1518⟩,⟨(R u49 Z2597 49),(R Z6824 u44 44),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3325,(R (R Z7732 u94 94) u118 118),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z750 79),(R Z4837 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1919 u102 102),Z6103,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2847 127),(R Z7105 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3578⟩⟩,⟨⟨⟨Z88,Z3842,Z88,Z88⟩,⟨(R u88 Z1165 88),(R (R Z5202 u20 20) u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R (R Z2292 u76 76) u106 106),Z6464,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3068,(R (R Z7285 u44 44) u118 118),Z3068,Z3068⟩⟩,⟨⟨(R (R (R Z376 u6 6) u24 24) u40 40),(R (R Z4189 u20 20) u84 84),(R (R (R Z376 u6 6) u24 24) u40 40),(R (R (R Z376 u6 6) u24 24) u40 40)⟩,⟨Z1356,(R (R Z5299 u20 20) u84 84),Z1356,Z1356⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6695 u118 118),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R (R Z3225 u94 94) u118 118),(R (R Z7625 u44 44) u118 118),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4656 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u38 (R u34 Z1723 34) 38),Z5671,(R u38 (R u34 Z1723 34) 38),(R u38 (R u34 Z1723 34) 38)⟩,⟨Z2658,(R Z6858 u44 44),Z2658,Z2658⟩,⟨Z3417,(R Z7811 u44 44),Z3417,Z3417⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4925 u20 20) u76 76) u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2013 104),(R Z6151 u44 44),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u104 Z2902 104),(R Z7125 u94 94),(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z3637⟩⟩,⟨⟨⟨Z146,Z3876,Z146,Z146⟩,⟨Z1267,(R (R Z5221 u20 20) u84 84),Z1267,Z1267⟩,⟨Z2340,(R (R Z6515 u44 44) u94 94),Z2340,Z2340⟩,⟨Z3108,Z7371,Z3108,Z3108⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4230 u20 20) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1392 u95 95),Z5330,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u113 Z2526 113),Z6745,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3250 127),(R Z7662 u44 44),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z677,(R (R Z4736 u72 72) u76 76),Z677,Z677⟩,⟨Z1809,(R Z5852 u106 106),Z1809,Z1809⟩,⟨Z2700,(R Z6883 u118 118),Z2700,Z2700⟩,⟨Z3463,(R Z7845 u44 44),Z3463,Z3463⟩⟩,⟨⟨(R Z914 u84 84),(R Z4950 u76 76),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z2090,Z6212,Z2090,Z2090⟩,⟨(R u113 Z2947 113),Z7160,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1058,(R (R Z5063 u20 20) u84 84),Z1058,Z1058⟩,⟨(R u34 Z2156 34),Z6283,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z2995,Z7199,Z2995,Z2995⟩⟩,⟨⟨(R u65 Z232 65),(R Z4036 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1300,(R (R Z5246 u20 20) u84 84),Z1300,Z1300⟩,⟨(R u38 Z2362 38),Z6600,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3140 63),(R Z7480 u44 44),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z502,Z4400,Z502,Z502⟩,⟨Z1493,Z5414,Z1493,Z1493⟩,⟨(R u49 (R u34 Z2547 34) 49),(R Z6807 u94 94),(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨(R u127 Z3295 127),(R Z7711 u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z4779 u20 20) u72 72) u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1864,Z5999,Z1864,Z1864⟩,⟨Z2806,(R Z7071 u94 94),Z2806,Z2806⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3799,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u70 Z1105 70) 88),Z5156,(R u88 (R u70 Z1105 70) 88),(R u88 (R u70 Z1105 70) 88)⟩,⟨Z2236,Z6420,Z2236,Z2236⟩,⟨(R u63 Z3031 63),(R Z7260 u44 44),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4124 u20 20) u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1328,(R (R (R Z5285 u20 20) u84 84) u106 106),Z1328,Z1328⟩,⟨(R (R Z2399 u102 102) u106 106),Z6659,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3194,(R Z7587 u94 94),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z557 79),Z4512,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1522 u32 32),(R Z5571 u106 106),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u49 Z2610 49),Z6828,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3335,(R (R Z7789 u44 44) u118 118),Z3335,Z3335⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R Z4887 u72 72) u106 106),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u38 (R u34 Z1929 34) 38),Z6111,(R u38 (R u34 Z1929 34) 38),(R u38 (R u34 Z1929 34) 38)⟩,⟨Z2855,Z7110,Z2855,Z2855⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3854,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1212 88),(R (R Z5206 u20 20) u84 84),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2300,Z6479,Z2300,Z2300⟩,⟨(R Z3092 u44 44),(R Z7290 u118 118),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z406,(R (R Z4196 u20 20) u84 84),Z406,Z406⟩,⟨Z1369,(R (R Z5303 u20 20) u84 84),Z1369,Z1369⟩,⟨(R u104 Z2491 104),(R Z6703 u118 118),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z7630 u118 118),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z634 15),Z4674,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1765,(R Z5770 u106 106),Z1765,Z1765⟩,⟨(R Z2671 u20 20),(R Z6869 u44 44),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3433,Z7816,Z3433,Z3433⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4931 u20 20) u76 76) u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2064 104),Z6159,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2912,(R Z7140 u44 44),Z2912,Z2912⟩,Z3644⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3880,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1283,(R (R Z5227 u20 20) u84 84),Z1283,Z1283⟩,⟨Z2344,(R (R Z6527 u94 94) u118 118),Z2344,Z2344⟩,⟨Z3112,(R (R Z7390 u44 44) u118 118),Z3112,Z3112⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4238 u20 20) u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1398,Z5335,Z1398,Z1398⟩,⟨(R u113 Z2530 113),Z6752,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3255 127),(R Z7673 u44 44),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z695 u6 6),(R (R (R Z4744 u72 72) u76 76) u106 106),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1813,Z5864,Z1813,Z1813⟩,⟨(R u49 Z2719 49),(R Z7042 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3488,Z7850,Z3488,Z3488⟩⟩,⟨⟨(R Z941 u20 20),(R Z4958 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2105 u33 33),Z6220,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u113 Z2956 113),(R Z7164 u44 44),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3761,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1070,(R (R Z5069 u20 20) u84 84),Z1070,Z1070⟩,⟨(R Z2212 u44 44),(R Z6307 u94 94),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3006,Z7223,Z3006,Z3006⟩⟩,⟨⟨(R u65 Z239 65),(R Z4057 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1304,(R (R Z5254 u20 20) u84 84),Z1304,Z1304⟩,⟨(R u38 Z2366 38),(R Z6612 u44 44),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3154 127),Z7485,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4420,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R (R Z1497 u94 94) u95 95),Z5442,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u49 (R u34 Z2551 34) 49),Z6814,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R (R Z7724 u44 44) u94 94),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R u15 Z739 15),(R (R (R Z4783 u20 20) u72 72) u84 84),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u38 Z1874 38),(R Z6012 u44 44),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u63 Z2815 63),(R Z7080 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3553⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3826,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1148,Z5189,Z1148,Z1148⟩,⟨Z2241,Z6435,Z2241,Z2241⟩,⟨(R u127 Z3049 127),Z7268,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4152,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1335 u94 94),(R (R Z5290 u20 20) u84 84),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6671,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3198,Z7608,Z3198,Z3198⟩⟩,⟨⟨Z576,Z4572,Z576,Z576⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5585,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2624 113),(R (R Z6834 u44 44) u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3392,Z7795,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z762 15),(R Z4906 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1977,Z6124,Z1977,Z1977⟩,⟨(R Z2880 u40 40),Z7115,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3601⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3861,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1235,(R (R Z5212 u20 20) u84 84),Z1235,Z1235⟩,⟨Z2326,(R Z6488 u118 118),Z2326,Z2326⟩,⟨(R Z3096 u44 44),(R Z7305 u118 118),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4204 u20 20) u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1376,(R (R Z5307 u20 20) u84 84),Z1376,Z1376⟩,⟨(R u104 Z2497 104),Z6731,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u63 Z3237 63),(R Z7639 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4696,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1788 u33 33),Z5787,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨Z2687,(R Z6874 u44 44),Z2687,Z2687⟩,⟨Z3439,(R Z7836 u44 44),Z3439,Z3439⟩⟩,⟨⟨(R Z886 u20 20),(R (R (R Z4935 u20 20) u76 76) u84 84),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u104 (R (R Z2079 u72 72) u102 102) 104),Z6172,(R u104 (R (R Z2079 u72 72) u102 102) 104),(R u104 (R (R Z2079 u72 72) u102 102) 104)⟩,⟨(R u49 Z2921 49),Z7144,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3661⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3885,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1288,(R (R Z5231 u20 20) u84 84),Z1288,Z1288⟩,⟨Z2349,Z6571,Z2349,Z2349⟩,⟨Z3116,(R Z7429 u44 44),Z3116,Z3116⟩⟩,⟨⟨Z463,(R (R Z4244 u20 20) u84 84),Z463,Z463⟩,⟨(R u96 Z1421 96),Z5351,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u113 Z2534 113),Z6761,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R (R Z7680 u44 44) u118 118),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z704,(R (R (R Z4751 u20 20) u72 72) u84 84),Z704,Z704⟩,⟨Z1818,Z5959,Z1818,Z1818⟩,⟨(R u113 Z2744 113),Z7049,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3495⟩,⟨⟨(R Z965 u84 84),(R Z4975 u76 76),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2130 u106 106),Z6231,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2966,(R Z7168 u118 118),Z2966,Z2966⟩,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3718,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1025,(R (R Z5041 u76 76) u106 106),Z1025,Z1025⟩,⟨(R u34 Z2141 34),Z6260,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z2984,Z7173,Z2984,Z2984⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R Z3982 u20 20) u72 72) u84 84),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1293,(R (R Z5237 u20 20) u84 84),Z1293,Z1293⟩,⟨Z2354,(R Z6584 u44 44),Z2354,Z2354⟩,⟨Z3121,(R (R Z7442 u94 94) u118 118),Z3121,Z3121⟩⟩,⟨⟨Z478,(R (R Z4252 u20 20) u84 84),Z478,Z478⟩,⟨Z1447,(R Z5398 u106 106),Z1447,Z1447⟩,⟨(R u113 Z2540 113),(R Z6782 u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3269 63),(R Z7702 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u70 Z715 70),(R (R (R Z4768 u20 20) u72 72) u84 84),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u104 Z1849 104),Z5968,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u38 Z2763 38),(R Z7057 u94 94),(R u38 Z2763 38),(R u38 Z2763 38)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3767,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1076,Z5105,Z1076,Z1076⟩,⟨Z2219,(R Z6344 u118 118),Z2219,Z2219⟩,⟨(R Z3015 u106 106),(R Z7236 u118 118),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u102 102),(R Z4098 u76 76),(R (R (R u70 Z296 70) u72 72) u102 102),(R (R (R u70 Z296 70) u72 72) u102 102)⟩,⟨Z1311,(R (R (R Z5270 u20 20) u84 84) u106 106),Z1311,Z1311⟩,⟨Z2378,Z6620,Z2378,Z2378⟩,⟨(R u127 Z3166 127),(R Z7573 u44 44),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4468,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1509,Z5550,Z1509,Z1509⟩,⟨Z2594,Z6820,Z2594,Z2594⟩,⟨Z3321,(R Z7729 u94 94),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z746 79),(R Z4818 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1911,Z6025,Z1911,Z1911⟩,⟨(R u127 Z2840 127),(R Z7102 u44 44),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3570⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3831,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u88 Z1159 88),(R (R Z5198 u20 20) u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2289 u106 106),(R Z6452 u94 94),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u127 Z3061 127),Z7282,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4176,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1340 u94 94),(R (R (R Z5295 u20 20) u84 84) u106 106),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6684 u44 44) u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3209,(R Z7621 u118 118),Z3209,Z3209⟩⟩,⟨⟨(R Z590 u44 44),Z4640,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5651,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2636 113),(R Z6851 u44 44),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3399,(R Z7808 u44 44),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z788 79),(R (R (R Z4922 u20 20) u76 76) u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 Z2007 104),Z6140,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u104 Z2891 104),(R Z7122 u94 94),(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3873,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1262,(R (R Z5218 u20 20) u84 84),Z1262,Z1262⟩,⟨Z2331,(R Z6504 u94 94),Z2331,Z2331⟩,⟨Z3105,(R (R Z7348 u44 44) u94 94),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4224 u20 20) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1388 u95 95),(R (R Z5312 u20 20) u84 84),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u49 Z2518 49),Z6742,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3247 63),(R Z7655 u44 44),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4724,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1798,(R Z5846 u106 106),Z1798,Z1798⟩,⟨(R Z2697 u84 84),Z6880,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3458,Z7841,Z3458,Z3458⟩⟩,⟨⟨(R Z911 u84 84),(R Z4944 u76 76),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z2084,Z6203,Z2084,Z2084⟩,⟨(R u113 Z2940 113),Z7151,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3735,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1049,(R (R Z5058 u20 20) u84 84),Z1049,Z1049⟩,⟨Z2146,(R Z6276 u44 44),Z2146,Z2146⟩,⟨Z2990,Z7190,Z2990,Z2990⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R (R Z4024 u72 72) u106 106),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1297,(R (R Z5243 u20 20) u84 84),Z1297,Z1297⟩,⟨(R u38 Z2359 38),(R Z6595 u118 118),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3127 63),(R Z7466 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z484,Z4324,Z484,Z484⟩,⟨Z1490,(R Z5402 u106 106),Z1490,Z1490⟩,⟨(R u49 (R u34 Z2544 34) 49),Z6790,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨(R u127 Z3292 127),(R Z7708 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4772 u20 20) u72 72) u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 Z1861 104),(R Z5988 u94 94),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2768,(R Z7066 u118 118),Z2768,Z2768⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3774,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1094,Z5128,Z1094,Z1094⟩,⟨Z2229,Z6413,Z2229,Z2229⟩,⟨(R u63 Z3023 63),(R Z7245 u94 94),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z300,(R Z4112 u76 76),Z300,Z300⟩,⟨Z1322,(R (R Z5274 u20 20) u84 84),Z1322,Z1322⟩,⟨(R (R Z2396 u102 102) u106 106),Z6628,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3184,(R Z7584 u94 94),Z3184,Z3184⟩⟩,⟨⟨(R u79 Z551 79),Z4496,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1519,(R Z5567 u106 106),Z1519,Z1519⟩,⟨(R u49 Z2598 49),Z6825,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3326,Z7773,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4861 u72 72) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1920 u102 102),Z6104,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2849 127),Z7106,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3847,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1174,(R (R Z5203 u20 20) u84 84),Z1174,Z1174⟩,⟨(R Z2293 u76 76),Z6472,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3071,(R Z7286 u44 44),Z3071,Z3071⟩⟩,⟨⟨(R (R (R Z377 u6 6) u24 24) u40 40),(R (R Z4190 u20 20) u84 84),(R (R (R Z377 u6 6) u24 24) u40 40),(R (R (R Z377 u6 6) u24 24) u40 40)⟩,⟨Z1364,(R (R Z5300 u20 20) u84 84),Z1364,Z1364⟩,⟨(R Z2477 u44 44),(R Z6696 u118 118),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R Z3226 u94 94),(R Z7626 u44 44),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4660 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u38 (R u34 Z1729 34) 38),(R Z5761 u106 106),(R u38 (R u34 Z1729 34) 38),(R u38 (R u34 Z1729 34) 38)⟩,⟨Z2664,Z6860,Z2664,Z2664⟩,⟨Z3418,Z7812,Z3418,Z3418⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4927 u20 20) u76 76) u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2029,(R Z6152 u44 44),Z2029,Z2029⟩,⟨(R u88 Z2903 88),(R (R Z7126 u94 94) u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3639⟩⟩,⟨⟨⟨Z150,Z3877,Z150,Z150⟩,⟨Z1268,(R (R Z5222 u20 20) u84 84),Z1268,Z1268⟩,⟨Z2341,(R (R Z6516 u44 44) u94 94),Z2341,Z2341⟩,⟨Z3109,Z7374,Z3109,Z3109⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4232 u20 20) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1393 u95 95),Z5332,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u113 Z2527 113),(R Z6746 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3251 127),Z7663,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z690,(R (R Z4737 u72 72) u76 76),Z690,Z690⟩,⟨Z1810,Z5853,Z1810,Z1810⟩,⟨(R u49 Z2701 49),Z7038,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3464,(R (R Z7846 u44 44) u118 118),Z3464,Z3464⟩⟩,⟨⟨Z915,(R Z4951 u76 76),Z915,Z915⟩,⟨Z2093,(R Z6215 u44 44),Z2093,Z2093⟩,⟨(R u113 Z2952 113),(R Z7161 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1059,(R (R (R Z5066 u20 20) u84 84) u106 106),Z1059,Z1059⟩,⟨(R Z2159 u44 44),(R Z6287 u118 118),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2998,Z7215,Z2998,Z2998⟩⟩,⟨⟨(R u65 Z233 65),(R Z4052 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1301,(R (R Z5248 u20 20) u84 84),Z1301,Z1301⟩,⟨(R u38 Z2363 38),Z6607,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3151 127),(R (R Z7481 u44 44) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z506 u76 76),Z4401,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R (R Z1494 u94 94) u95 95),Z5415,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u49 Z2548 49),Z6810,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3296 127),(R Z7720 u94 94),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z4780 u20 20) u72 72) u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1868 u98 98),Z6007,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u63 Z2808 63),Z7074,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3539⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3800,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u70 Z1108 70),(R Z5174 u106 106),(R u70 Z1108 70),(R u70 Z1108 70)⟩,⟨Z2237,Z6428,Z2237,Z2237⟩,⟨(R u63 Z3036 63),Z7262,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4132,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1329,(R (R Z5286 u20 20) u84 84),Z1329,Z1329⟩,⟨(R (R Z2400 u102 102) u106 106),Z6663,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3195,(R Z7603 u118 118),Z3195,Z3195⟩⟩,⟨⟨(R Z562 u76 76),(R Z4562 u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1525,Z5572,Z1525,Z1525⟩,⟨(R u113 Z2621 113),(R Z6830 u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3352,(R Z7790 u44 44),Z3352,Z3352⟩⟩,⟨⟨Z758,(R (R Z4888 u72 72) u106 106),Z758,Z758⟩,⟨(R u38 (R u34 Z1930 34) 38),Z6112,(R u38 (R u34 Z1930 34) 38),(R u38 (R u34 Z1930 34) 38)⟩,⟨Z2859,Z7112,Z2859,Z2859⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3858,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R (R Z5207 u20 20) u84 84),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2312,Z6480,Z2312,Z2312⟩,⟨Z3093,(R Z7292 u118 118),Z3093,Z3093⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4198 u20 20) u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1370,(R (R Z5304 u20 20) u84 84),Z1370,Z1370⟩,⟨Z2492,(R Z6704 u118 118),Z2492,Z2492⟩,⟨(R u63 Z3233 63),Z7631,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4680,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1773,(R Z5773 u106 106),Z1773,Z1773⟩,⟨Z2678,Z6870,Z2678,Z2678⟩,⟨Z3434,(R Z7817 u118 118),Z3434,Z3434⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z4932 u20 20) u76 76) u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2073 104),(R Z6163 u118 118),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u49 Z2914 49),Z7141,(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3647⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3881,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1285,(R (R (R Z5228 u20 20) u84 84) u106 106),Z1285,Z1285⟩,⟨Z2345,(R (R Z6528 u94 94) u118 118),Z2345,Z2345⟩,⟨Z3113,Z7394,Z3113,Z3113⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4240 u20 20) u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1404,Z5336,Z1404,Z1404⟩,⟨(R u113 Z2531 113),(R Z6753 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3257 127),Z7677,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z696 u6 6),(R (R Z4746 u72 72) u76 76),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1814,Z5870,Z1814,Z1814⟩,⟨(R u113 Z2738 113),Z7045,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3489,(R Z7851 u118 118),Z3489,Z3489⟩⟩,⟨⟨Z960,(R Z4971 u76 76),Z960,Z960⟩,⟨(R Z2107 u33 33),Z6223,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u113 Z2958 113),(R (R Z7165 u44 44) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3762,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1071,(R (R Z5070 u20 20) u84 84),Z1071,Z1071⟩,⟨(R Z2214 u44 44),(R Z6308 u94 94),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3009,Z7224,Z3009,Z3009⟩⟩,⟨⟨(R u70 Z281 70),(R Z4064 u76 76),(R u70 Z281 70),(R u70 Z281 70)⟩,⟨Z1305,(R (R Z5255 u20 20) u84 84),Z1305,Z1305⟩,⟨Z2367,Z6615,Z2367,Z2367⟩,⟨(R u127 Z3162 127),(R Z7486 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z510 u106 106),Z4424,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1505,Z5465,Z1505,Z1505⟩,⟨(R u113 Z2569 113),Z6815,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3317,(R (R (R Z7725 u44 44) u94 94) u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z741 15),(R Z4785 u72 72),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u38 Z1875 38),Z6015,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u63 Z2826 63),Z7081,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3557⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3827,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R Z1153 u24 24),(R (R Z5193 u20 20) u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2273,Z6436,Z2273,Z2273⟩,⟨(R u127 Z3050 127),Z7269,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4160,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1336 u94 94),(R (R Z5291 u20 20) u84 84),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6672,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3199,Z7609,Z3199,Z3199⟩⟩,⟨⟨Z579,Z4580,Z579,Z579⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5591 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2632 113),(R Z6835 u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3393,(R Z7803 u44 44),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z763 15),(R Z4907 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2001 u40 40),(R Z6128 u94 94),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7116 u118 118),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3863,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1236,(R (R Z5214 u20 20) u84 84),Z1236,Z1236⟩,⟨Z2327,Z6492,Z2327,Z2327⟩,⟨(R Z3097 u44 44),(R Z7321 u94 94),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4206 u20 20) u84 84),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1377,(R (R Z5308 u20 20) u84 84),Z1377,Z1377⟩,⟨(R u104 Z2498 104),Z6733,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u63 Z3238 63),(R Z7640 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4700,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1789 u33 33),Z5824,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2690,(R Z6875 u44 44),Z2690,Z2690⟩,⟨Z3451,Z7837,Z3451,Z3451⟩⟩,⟨⟨(R Z887 u20 20),(R (R (R Z4936 u20 20) u76 76) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u104 (R (R Z2080 u72 72) u102 102) 104),Z6184,(R u104 (R (R Z2080 u72 72) u102 102) 104),(R u104 (R (R Z2080 u72 72) u102 102) 104)⟩,⟨(R u49 Z2927 49),(R Z7147 u44 44),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3663⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3886,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1289,(R (R Z5232 u20 20) u84 84),Z1289,Z1289⟩,⟨(R u38 Z2350 38),Z6572,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3117,(R Z7432 u118 118),Z3117,Z3117⟩⟩,⟨⟨Z471,(R (R Z4245 u20 20) u84 84),Z471,Z471⟩,⟨Z1424,Z5378,Z1424,Z1424⟩,⟨(R u113 Z2535 113),(R Z6762 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3264,(R Z7681 u44 44),Z3264,Z3264⟩⟩,⟨⟨(R u70 Z706 70),(R Z4754 u72 72),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u34 Z1821 34),Z5960,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u113 Z2745 113),Z7050,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3496⟩,⟨⟨(R Z966 u84 84),(R Z4976 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2131 u106 106),Z6232,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2971,Z7169,Z2971,Z2971⟩,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3719,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1038,(R Z5047 u76 76),Z1038,Z1038⟩,⟨Z2142,Z6264,Z2142,Z2142⟩,⟨Z2987,(R Z7177 u94 94),Z2987,Z2987⟩⟩,⟨⟨(R u1 Z211 1),(R (R (R Z3984 u20 20) u72 72) u84 84),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1294,(R (R Z5239 u20 20) u84 84),Z1294,Z1294⟩,⟨Z2355,Z6587,Z2355,Z2355⟩,⟨Z3122,Z7458,Z3122,Z3122⟩⟩,⟨⟨Z480,Z4268,Z480,Z480⟩,⟨Z1452,(R Z5399 u106 106),Z1452,Z1452⟩,⟨Z2541,Z6784,Z2541,Z2541⟩,⟨(R u63 Z3270 63),(R (R Z7703 u94 94) u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z720 u94 94),(R (R (R Z4769 u20 20) u72 72) u84 84),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u104 Z1850 104),Z5979,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2764,Z7062,Z2764,Z2764⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3769,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1081,(R Z5108 u106 106),Z1081,Z1081⟩,⟨Z2223,Z6348,Z2223,Z2223⟩,⟨(R Z3016 u106 106),Z7237,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R (R (R u70 Z297 70) u72 72) u102 102),(R Z4100 u76 76),(R (R (R u70 Z297 70) u72 72) u102 102),(R (R (R u70 Z297 70) u72 72) u102 102)⟩,⟨Z1316,(R (R Z5271 u20 20) u84 84),Z1316,Z1316⟩,⟨Z2384,(R Z6623 u118 118),Z2384,Z2384⟩,⟨Z3175,Z7577,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z519 15),Z4476,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1510,(R Z5559 u106 106),Z1510,Z1510⟩,⟨(R u49 Z2595 49),Z6821,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3323,(R (R Z7730 u94 94) u118 118),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4819 u72 72) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1913,Z6027,Z1913,Z1913⟩,⟨(R u127 Z2841 127),Z7103,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3572⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3832,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u88 Z1161 88),(R (R Z5200 u20 20) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R Z2290 u76 76) u106 106),Z6460,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u127 Z3062 127),(R Z7283 u44 44),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z349 u72 72),Z4180,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1341,(R (R (R Z5296 u20 20) u84 84) u106 106),Z1341,Z1341⟩,⟨Z2454,(R Z6688 u44 44),Z2454,Z2454⟩,⟨Z3215,Z7622,Z3215,Z3215⟩⟩,⟨⟨(R Z591 u44 44),Z4648,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5652,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2645,(R Z6854 u118 118),Z2645,Z2645⟩,⟨Z3410,(R Z7809 u44 44),Z3410,Z3410⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R (R (R Z4923 u20 20) u76 76) u84 84),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u104 Z2009 104),Z6147,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u88 Z2892 88),(R (R Z7123 u44 44) u94 94),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3632⟩⟩,⟨⟨⟨Z139,Z3874,Z139,Z139⟩,⟨Z1264,(R (R Z5219 u20 20) u84 84),Z1264,Z1264⟩,⟨Z2338,(R Z6511 u94 94),Z2338,Z2338⟩,⟨Z3106,(R (R Z7351 u94 94) u118 118),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4226 u20 20) u84 84) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1389 u95 95),Z5327,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u49 (R Z2524 u33 33) 49),(R Z6743 u44 44),(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨(R u127 Z3248 127),Z7657,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z669,(R (R Z4733 u72 72) u76 76),Z669,Z669⟩,⟨Z1799,(R Z5849 u106 106),Z1799,Z1799⟩,⟨(R Z2698 u84 84),(R Z6881 u118 118),(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3460,(R Z7842 u118 118),Z3460,Z3460⟩⟩,⟨⟨(R Z912 u84 84),(R Z4946 u76 76),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z2086,Z6204,Z2086,Z2086⟩,⟨(R u113 Z2943 113),(R Z7158 u44 44),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3739,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1051,(R (R Z5059 u20 20) u84 84),Z1051,Z1051⟩,⟨(R u34 Z2153 34),Z6279,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨Z2991,(R Z7197 u44 44),Z2991,Z2991⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4028 u72 72),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1298,(R (R Z5244 u20 20) u84 84),Z1298,Z1298⟩,⟨Z2360,(R Z6596 u118 118),Z2360,Z2360⟩,⟨(R u63 Z3128 63),Z7467,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z485,(R Z4344 u106 106),Z485,Z485⟩,⟨Z1491,Z5408,Z1491,Z1491⟩,⟨(R u49 Z2545 49),(R Z6791 u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3293 127),(R Z7709 u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z4774 u20 20) u72 72) u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u104 Z1862 104),Z5995,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u38 Z2769 38),Z7067,(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3793,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1099 u6 6) u24 24),(R Z5150 u106 106),(R (R Z1099 u6 6) u24 24),(R (R Z1099 u6 6) u24 24)⟩,⟨Z2231,Z6415,Z2231,Z2231⟩,⟨(R u63 Z3024 63),(R (R Z7246 u94 94) u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4120 u76 76),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1323,(R (R Z5275 u20 20) u84 84),Z1323,Z1323⟩,⟨(R Z2397 u106 106),(R Z6655 u44 44),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3186,(R Z7585 u94 94),Z3186,Z3186⟩⟩,⟨⟨(R u79 Z555 79),Z4500,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1520,(R Z5568 u106 106),Z1520,Z1520⟩,⟨(R u49 Z2607 49),Z6826,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3327,Z7783,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4883 u72 72) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1922 u102 102),Z6107,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2850 127),(R Z7107 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3848,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1181 u95 95),(R (R Z5204 u20 20) u84 84),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z6475 u44 44),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3082,(R Z7288 u118 118),Z3082,Z3082⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4192 u20 20) u84 84),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1366,(R (R Z5301 u20 20) u84 84),Z1366,Z1366⟩,⟨(R Z2478 u40 40),Z6699,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z7628 u118 118),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4664 u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u38 (R u34 Z1730 34) 38),(R Z5768 u106 106),(R u38 (R u34 Z1730 34) 38),(R u38 (R u34 Z1730 34) 38)⟩,⟨Z2668,(R Z6861 u118 118),Z2668,Z2668⟩,⟨Z3420,(R Z7813 u118 118),Z3420,Z3420⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4929 u20 20) u76 76) u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2061 104),Z6155,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z7127 u94 94),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3641⟩⟩,⟨⟨⟨Z152,Z3878,Z152,Z152⟩,⟨Z1280,(R (R Z5223 u20 20) u84 84),Z1280,Z1280⟩,⟨Z2342,(R Z6519 u94 94),Z2342,Z2342⟩,⟨Z3110,Z7387,Z3110,Z3110⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4234 u20 20) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1394,(R Z5333 u106 106),Z1394,Z1394⟩,⟨(R u113 Z2528 113),Z6747,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3253 127),Z7664,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z693 u6 6),(R (R Z4739 u72 72) u76 76),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z1811,Z5857,Z1811,Z1811⟩,⟨(R u49 Z2706 49),Z7040,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3465,(R Z7847 u44 44),Z3465,Z3465⟩⟩,⟨⟨Z917,(R Z4952 u76 76),Z917,Z917⟩,⟨Z2102,(R Z6216 u44 44),Z2102,Z2102⟩,⟨(R u113 Z2953 113),Z7162,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1063,(R (R Z5067 u20 20) u84 84),Z1063,Z1063⟩,⟨Z2189,(R Z6288 u118 118),Z2189,Z2189⟩,⟨Z3002,(R Z7216 u94 94),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4054 u20 20) u76 76) u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1302,(R (R (R Z5251 u20 20) u84 84) u106 106),Z1302,Z1302⟩,⟨Z2364,Z6608,Z2364,Z2364⟩,⟨(R u127 Z3152 127),(R Z7482 u44 44),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4404,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R (R Z1495 u94 94) u95 95),Z5416,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u49 (R u34 Z2549 34) 49),Z6812,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z7722 u94 94),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u15 Z737 15),(R (R (R Z4781 u20 20) u72 72) u84 84),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1871,Z6008,Z1871,Z1871⟩,⟨(R u63 Z2811 63),Z7078,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3540⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3820,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u88 (R u70 Z1114 70) 88),(R Z5175 u106 106),(R u88 (R u70 Z1114 70) 88),(R u88 (R u70 Z1114 70) 88)⟩,⟨Z2238,(R Z6431 u44 44),Z2238,Z2238⟩,⟨(R u63 Z3037 63),(R Z7263 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z315 15),Z4136,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1330,(R (R Z5288 u20 20) u84 84),Z1330,Z1330⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6667 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3196,Z7604,Z3196,Z3196⟩⟩,⟨⟨Z567,(R Z4564 u106 106),Z567,Z567⟩,⟨(R Z1526 u32 32),Z5577,(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u113 Z2622 113),(R Z6831 u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3357,Z7793,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z759 15),(R Z4900 u72 72),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 (R u34 Z1941 34) 38),Z6119,(R u38 (R u34 Z1941 34) 38),(R u38 (R u34 Z1941 34) 38)⟩,⟨Z2860,(R Z7113 u44 44),Z2860,Z2860⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3859,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u96 (R u88 Z1223 88) 96),(R (R Z5208 u20 20) u84 84),(R u96 (R u88 Z1223 88) 96),(R u96 (R u88 Z1223 88) 96)⟩,⟨Z2318,Z6483,Z2318,Z2318⟩,⟨(R Z3094 u44 44),(R Z7296 u94 94),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4200 u20 20) u84 84),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1371,(R (R Z5305 u20 20) u84 84),Z1371,Z1371⟩,⟨(R u104 Z2494 104),(R Z6711 u118 118),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3234 63),(R Z7632 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4684,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1786 u33 33),Z5775,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨Z2681,Z6871,Z2681,Z2681⟩,⟨Z3436,(R Z7833 u44 44),Z3436,Z3436⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4933 u20 20) u76 76) u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R Z2077 u102 102) 104),(R Z6164 u118 118),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u49 Z2917 49),Z7142,(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3649⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3882,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1286,(R (R Z5229 u20 20) u84 84),Z1286,Z1286⟩,⟨Z2347,(R Z6531 u94 94),Z2347,Z2347⟩,⟨Z3114,(R Z7412 u94 94),Z3114,Z3114⟩⟩,⟨⟨Z455,(R (R Z4241 u20 20) u84 84),Z455,Z455⟩,⟨Z1410,Z5337,Z1410,Z1410⟩,⟨(R u113 Z2532 113),Z6755,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3258 127),(R Z7678 u44 44),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z697 u6 6),(R (R Z4747 u72 72) u76 76),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1815,Z5871,Z1815,Z1815⟩,⟨(R u113 Z2739 113),Z7047,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3491,(R Z7852 u118 118),Z3491,Z3491⟩⟩,⟨⟨Z962,(R (R Z4972 u76 76) u106 106),Z962,Z962⟩,⟨(R Z2108 u33 33),(R Z6227 u118 118),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨Z2961,(R Z7166 u44 44),Z2961,Z2961⟩,Z3699⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1072,(R (R Z5071 u20 20) u84 84),Z1072,Z1072⟩,⟨Z2215,Z6327,Z2215,Z2215⟩,⟨(R Z3012 u106 106),Z7226,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u70 Z290 70),(R Z4076 u76 76),(R u70 Z290 70),(R u70 Z290 70)⟩,⟨Z1306,(R (R Z5256 u20 20) u84 84),Z1306,Z1306⟩,⟨(R u38 Z2368 38),Z6616,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3163 127),Z7487,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4444 u106 106),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1506,(R Z5514 u106 106),Z1506,Z1506⟩,⟨(R u113 Z2571 113),(R Z6816 u118 118),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3318,(R (R Z7726 u44 44) u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z742 79),(R Z4789 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1879 38),Z6019,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2829,(R Z7096 u94 94),Z2829,Z2829⟩,Z3559⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3828,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1154 u24 24),(R (R Z5194 u20 20) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2274,Z6439,Z2274,Z2274⟩,⟨(R u127 Z3051 127),(R Z7270 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4164 u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1337 u94 94),(R (R (R Z5292 u20 20) u84 84) u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6675 u44 44),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3200,(R Z7610 u118 118),Z3200,Z3200⟩⟩,⟨⟨(R Z587 u44 44),Z4588,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u96 (R u88 Z1649 88) 96),(R Z5610 u106 106),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u113 Z2633 113),(R Z6836 u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3394,Z7804,Z3394,Z3394⟩⟩,⟨⟨(R u15 Z765 15),(R Z4917 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2002 u40 40),Z6135,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2883 u24 24) u40 40),Z7117,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3864,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1254,(R (R (R Z5215 u20 20) u84 84) u106 106),Z1254,Z1254⟩,⟨Z2328,(R Z6499 u94 94),Z2328,Z2328⟩,⟨Z3099,Z7324,Z3099,Z3099⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4208 u20 20) u84 84),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1381,(R (R Z5309 u20 20) u84 84),Z1381,Z1381⟩,⟨Z2503,Z6736,Z2503,Z2503⟩,⟨(R u63 Z3241 63),(R (R Z7641 u94 94) u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4708,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1791 u33 33),Z5833,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2694,(R (R Z6876 u44 44) u118 118),Z2694,Z2694⟩,⟨Z3452,(R Z7838 u118 118),Z3452,Z3452⟩⟩,⟨⟨(R Z888 u20 20),(R Z4937 u76 76),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u104 (R Z2081 u72 72) 104),Z6188,(R u104 (R Z2081 u72 72) 104),(R u104 (R Z2081 u72 72) 104)⟩,⟨(R u49 Z2930 49),Z7148,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3665⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (R Z3976 u72 72) u76 76),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1290,(R (R Z5233 u20 20) u84 84),Z1290,Z1290⟩,⟨Z2351,Z6579,Z2351,Z2351⟩,⟨Z3118,(R (R Z7439 u44 44) u94 94),Z3118,Z3118⟩⟩,⟨⟨Z472,(R (R Z4246 u20 20) u84 84),Z472,Z472⟩,⟨(R u96 Z1427 96),Z5379,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u113 Z2537 113),Z6763,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3265 63),(R Z7683 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u70 Z708 70),(R (R Z4761 u72 72) u106 106),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R u34 Z1822 34),Z5963,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R Z2750 u118 118),(R Z7051 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3498⟩,⟨⟨(R Z967 u84 84),(R Z5019 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2133 u106 106),Z6244,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2977,(R Z7170 u118 118),Z2977,Z2977⟩,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3722,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1046,(R Z5051 u76 76),Z1046,Z1046⟩,⟨(R u34 Z2144 34),Z6272,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z2988,(R Z7183 u44 44),Z2988,Z2988⟩⟩,⟨⟨(R u1 Z213 1),(R Z3992 u72 72),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1295,(R (R (R Z5240 u20 20) u84 84) u106 106),Z1295,Z1295⟩,⟨(R u38 Z2356 38),Z6588,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3123,(R Z7459 u118 118),Z3123,Z3123⟩⟩,⟨⟨Z482,Z4312,Z482,Z482⟩,⟨Z1470,(R Z5400 u106 106),Z1470,Z1470⟩,⟨(R u49 Z2542 49),Z6785,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3272 63),(R Z7706 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4770 u20 20) u72 72) u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 Z1851 104),Z5984,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u38 Z2765 38),(R Z7063 u44 44),(R u38 Z2765 38),(R u38 Z2765 38)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3771,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1083,Z5112,Z1083,Z1083⟩,⟨Z2224,Z6404,Z2224,Z2224⟩,⟨(R Z3017 u106 106),(R (R Z7243 u44 44) u94 94),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R (R u70 Z298 70) u102 102),(R Z4104 u76 76),(R (R u70 Z298 70) u102 102),(R (R u70 Z298 70) u102 102)⟩,⟨Z1317,(R (R Z5272 u20 20) u84 84),Z1317,Z1317⟩,⟨Z2390,(R Z6624 u118 118),Z2390,Z2390⟩,⟨Z3177,(R Z7579 u94 94),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z531 15),Z4484,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1517,Z5561,Z1517,Z1517⟩,⟨(R u49 Z2596 49),Z6823,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3324,(R Z7731 u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z748 79),(R Z4821 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1918 u102 102),Z6028,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2846 127),Z7104,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3837,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1162 88),(R (R (R Z5201 u20 20) u84 84) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R Z2291 u76 76) u106 106),Z6463,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u127 Z3063 127),(R Z7284 u44 44),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z4188,(R (R Z374 u6 6) u24 24),(R (R Z374 u6 6) u24 24)⟩,⟨Z1343,(R (R (R Z5297 u20 20) u84 84) u106 106),Z1343,Z1343⟩,⟨(R (R Z2475 u40 40) u44 44),Z6691,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R Z3224 u118 118),(R Z7623 u44 44),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z618,(R Z4652 u106 106),Z618,Z618⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5665 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2647,Z6855,Z2647,Z2647⟩,⟨Z3412,(R (R Z7810 u44 44) u118 118),Z3412,Z3412⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z4924 u20 20) u76 76) u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z2010 104),Z6148,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z7124 u94 94),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3633⟩⟩,⟨⟨⟨Z141,Z3875,Z141,Z141⟩,⟨Z1265,(R (R Z5220 u20 20) u84 84),Z1265,Z1265⟩,⟨Z2339,(R Z6512 u94 94),Z2339,Z2339⟩,⟨Z3107,(R Z7365 u44 44),Z3107,Z3107⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4228 u20 20) u84 84) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1390 u95 95),Z5328,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u113 Z2525 113),Z6744,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3249 127),(R Z7658 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z671,(R (R (R (R Z4734 u20 20) u72 72) u76 76) u84 84),Z671,Z671⟩,⟨Z1808,(R Z5851 u106 106),Z1808,Z1808⟩,⟨(R Z2699 u84 84),Z6882,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3462,(R (R Z7844 u44 44) u118 118),Z3462,Z3462⟩⟩,⟨⟨(R Z913 u84 84),(R Z4947 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2089,Z6211,Z2089,Z2089⟩,⟨(R u113 Z2946 113),Z7159,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3749,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z1057,(R (R Z5061 u20 20) u84 84),Z1057,Z1057⟩,⟨(R u34 Z2154 34),Z6280,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z2992,Z7198,Z2992,Z2992⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4032 u72 72),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1299,(R (R Z5245 u20 20) u84 84),Z1299,Z1299⟩,⟨Z2361,Z6597,Z2361,Z2361⟩,⟨(R u63 Z3137 63),(R Z7479 u44 44),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z491,Z4372,Z491,Z491⟩,⟨Z1492,Z5411,Z1492,Z1492⟩,⟨(R u49 Z2546 49),Z6792,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R (R Z7710 u94 94) u118 118),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R (R Z4777 u20 20) u72 72) u84 84) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 Z1863 104),Z5996,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u38 Z2773 38),Z7069,(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3528⟩⟩,⟨⟨⟨Z35,Z3794,Z35,Z35⟩,⟨(R u88 Z1103 88),Z5152,(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2235,Z6416,Z2235,Z2235⟩,⟨(R u63 Z3025 63),(R Z7247 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4122 u20 20) u84 84),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1324,(R (R Z5276 u20 20) u84 84),Z1324,Z1324⟩,⟨(R Z2398 u102 102),(R Z6656 u44 44),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3188,(R (R Z7586 u94 94) u118 118),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z556 79),Z4504,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1521 u32 32),(R Z5569 u106 106),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u49 Z2609 49),(R Z6827 u118 118),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3328,(R Z7788 u44 44),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4885 u72 72) u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1923,Z6108,Z1923,Z1923⟩,⟨(R u127 Z2852 127),Z7109,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3849,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u96 (R u88 Z1210 88) 96),(R (R Z5205 u20 20) u84 84),(R u96 (R u88 Z1210 88) 96),(R u96 (R u88 Z1210 88) 96)⟩,⟨Z2295,(R Z6476 u44 44),Z2295,Z2295⟩,⟨Z3086,Z7289,Z3086,Z3086⟩⟩,⟨⟨(R (R (R Z379 u6 6) u24 24) u40 40),(R (R Z4194 u20 20) u84 84),(R (R (R Z379 u6 6) u24 24) u40 40),(R (R (R Z379 u6 6) u24 24) u40 40)⟩,⟨Z1367,(R (R Z5302 u20 20) u84 84),Z1367,Z1367⟩,⟨(R (R Z2479 u40 40) u44 44),Z6700,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R (R Z3228 u94 94) u118 118),Z7629,(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4672 u106 106),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u34 (R Z1736 u33 33) 34),(R Z5769 u106 106),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R Z2670 u20 20),Z6862,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3432,Z7814,Z3432,Z3432⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R (R (R Z4930 u20 20) u76 76) u84 84) u106 106),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 Z2062 104),Z6156,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z7139,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3642⟩⟩,⟨⟨⟨Z159,Z3879,Z159,Z159⟩,⟨Z1282,(R (R Z5225 u20 20) u84 84),Z1282,Z1282⟩,⟨Z2343,(R Z6520 u94 94),Z2343,Z2343⟩,⟨Z3111,(R Z7388 u44 44),Z3111,Z3111⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4236 u20 20) u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1397,Z5334,Z1397,Z1397⟩,⟨(R u113 Z2529 113),Z6749,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3254 127),(R Z7665 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z694,(R (R Z4743 u72 72) u76 76),Z694,Z694⟩,⟨Z1812,Z5859,Z1812,Z1812⟩,⟨(R u49 Z2707 49),Z7041,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3467,(R (R Z7848 u44 44) u118 118),Z3467,Z3467⟩⟩,⟨⟨(R Z940 u20 20),(R Z4956 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2104 u33 33),Z6219,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u113 Z2955 113),(R Z7163 u44 44),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3760,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1064,(R (R Z5068 u20 20) u84 84),Z1064,Z1064⟩,⟨(R Z2211 u44 44),Z6292,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3004,(R Z7222 u44 44),Z3004,Z3004⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z4056 u20 20) u76 76) u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1303,(R (R Z5253 u20 20) u84 84),Z1303,Z1303⟩,⟨(R u38 Z2365 38),(R Z6611 u44 44),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3153 127),(R Z7484 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4408,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R (R Z1496 u94 94) u95 95),Z5417,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u49 Z2550 49),(R Z6813 u44 44),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R (R Z7723 u44 44) u94 94),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨(R u15 Z738 15),(R (R (R Z4782 u20 20) u72 72) u84 84),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u38 Z1873 38),(R Z6011 u44 44),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u63 Z2814 63),Z7079,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1129,(R Z5177 u106 106),Z1129,Z1129⟩,⟨Z2240,(R Z6432 u44 44),Z2240,Z2240⟩,⟨(R u127 Z3045 127),(R Z7267 u44 44),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4140,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1334,(R (R Z5289 u20 20) u84 84),Z1334,Z1334⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6668 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3197,(R Z7607 u44 44),Z3197,Z3197⟩⟩,⟨⟨Z573,Z4568,Z573,Z573⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5583,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2623 113),(R Z6833 u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3359,(R Z7794 u118 118),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z4904 u20 20) u76 76) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u38 (R Z1948 u6 6) 38) u40 40),Z6120,(R (R u38 (R Z1948 u6 6) 38) u40 40),(R (R u38 (R Z1948 u6 6) 38) u40 40)⟩,⟨Z2870,Z7114,Z2870,Z2870⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3860,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R (R Z1231 u72 72) u84 84) 88),(R (R Z5209 u20 20) u84 84),(R u88 (R (R Z1231 u72 72) u84 84) 88),(R u88 (R (R Z1231 u72 72) u84 84) 88)⟩,⟨Z2319,(R Z6487 u118 118),Z2319,Z2319⟩,⟨(R Z3095 u44 44),Z7299,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4202 u20 20) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1375,(R (R Z5306 u20 20) u84 84),Z1375,Z1375⟩,⟨(R u104 Z2495 104),(R Z6712 u118 118),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3235 63),(R (R Z7638 u44 44) u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4692,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1787 u33 33),Z5779,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2684,Z6873,Z2684,Z2684⟩,⟨Z3437,(R (R Z7835 u44 44) u118 118),Z3437,Z3437⟩⟩,⟨⟨Z864,(R (R (R Z4934 u20 20) u76 76) u84 84),Z864,Z864⟩,⟨(R u104 (R (R Z2078 u72 72) u102 102) 104),Z6168,(R u104 (R (R Z2078 u72 72) u102 102) 104),(R u104 (R (R Z2078 u72 72) u102 102) 104)⟩,⟨(R u49 Z2920 49),(R Z7143 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3651⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3883,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1287,(R (R Z5230 u20 20) u84 84),Z1287,Z1287⟩,⟨Z2348,(R Z6532 u94 94),Z2348,Z2348⟩,⟨Z3115,(R Z7423 u94 94),Z3115,Z3115⟩⟩,⟨⟨Z459,(R (R Z4242 u20 20) u84 84),Z459,Z459⟩,⟨(R Z1418 u20 20),Z5339,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u113 Z2533 113),(R Z6759 u44 44),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3260 127),(R Z7679 u44 44),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u70 Z702 70),(R (R Z4748 u72 72) u76 76),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1817,Z5872,Z1817,Z1817⟩,⟨(R u113 Z2743 113),(R Z7048 u44 44),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3493⟩,⟨⟨(R Z964 u84 84),(R Z4974 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2109 u33 33),(R Z6228 u118 118),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨Z2965,Z7167,Z2965,Z2965⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3764,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1074,(R (R Z5072 u20 20) u84 84),Z1074,Z1074⟩,⟨Z2217,Z6336,Z2217,Z2217⟩,⟨Z3013,(R Z7227 u94 94),Z3013,Z3013⟩⟩,⟨⟨(R (R u70 Z294 70) u72 72),(R Z4084 u76 76),(R (R u70 Z294 70) u72 72),(R (R u70 Z294 70) u72 72)⟩,⟨Z1307,(R (R Z5257 u20 20) u84 84),Z1307,Z1307⟩,⟨Z2371,Z6617,Z2371,Z2371⟩,⟨(R u127 Z3164 127),(R Z7488 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z512,Z4456,Z512,Z512⟩,⟨Z1507,Z5522,Z1507,Z1507⟩,⟨(R u113 Z2576 113),Z6817,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3319,(R Z7727 u94 94),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4792 u72 72) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1880 38),(R Z6023 u118 118),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u127 Z2834 127),Z7099,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3829,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1156 88),(R (R Z5195 u20 20) u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2276,(R Z6444 u118 118),Z2276,Z2276⟩,⟨(R u127 Z3056 127),(R Z7278 u44 44),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4168,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1338,(R (R (R Z5293 u20 20) u84 84) u106 106),Z1338,Z1338⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6679 u44 44),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3201,Z7611,Z3201,Z3201⟩⟩,⟨⟨(R Z588 u44 44),(R Z4624 u106 106),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u96 (R u88 Z1650 88) 96),Z5628,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u113 Z2634 113),(R (R Z6837 u94 94) u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3395,Z7805,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z767 15),(R Z4918 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z2004 104),Z6136,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7119 u94 94),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3604⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1259,(R (R Z5216 u20 20) u84 84),Z1259,Z1259⟩,⟨Z2329,(R Z6500 u94 94),Z2329,Z2329⟩,⟨Z3100,(R Z7338 u44 44),Z3100,Z3100⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4213 u20 20) u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1382,(R (R Z5310 u20 20) u84 84),Z1382,Z1382⟩,⟨(R u49 Z2511 49),(R Z6737 u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3242 63),(R Z7642 u94 94),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4712,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1796,(R Z5839 u106 106),Z1796,Z1796⟩,⟨(R Z2695 u84 84),(R Z6877 u44 44),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3455,Z7839,Z3455,Z3455⟩⟩,⟨⟨Z889,(R Z4938 u76 76),Z889,Z889⟩,⟨(R u104 (R (R Z2082 u72 72) u102 102) 104),(R Z6192 u94 94),(R u104 (R (R Z2082 u72 72) u102 102) 104),(R u104 (R (R Z2082 u72 72) u102 102) 104)⟩,⟨(R u49 Z2932 49),Z7149,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3666⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z3980 u72 72),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1291,(R (R Z5234 u20 20) u84 84),Z1291,Z1291⟩,⟨Z2352,Z6580,Z2352,Z2352⟩,⟨Z3119,(R Z7440 u94 94),Z3119,Z3119⟩⟩,⟨⟨Z474,(R (R Z4248 u20 20) u84 84),Z474,Z474⟩,⟨(R u96 Z1433 96),Z5380,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u113 Z2538 113),Z6767,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3266 63),Z7684,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z710,(R Z4764 u72 72),Z710,Z710⟩,⟨Z1828,Z5964,Z1828,Z1828⟩,⟨Z2755,Z7052,Z2755,Z2755⟩,Z3500⟩,⟨⟨Z969,(R Z5032 u76 76),Z969,Z969⟩,⟨(R Z2134 u106 106),Z6248,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2978,Z7171,Z2978,Z2978⟩,Z3710⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27931 ok27931)
