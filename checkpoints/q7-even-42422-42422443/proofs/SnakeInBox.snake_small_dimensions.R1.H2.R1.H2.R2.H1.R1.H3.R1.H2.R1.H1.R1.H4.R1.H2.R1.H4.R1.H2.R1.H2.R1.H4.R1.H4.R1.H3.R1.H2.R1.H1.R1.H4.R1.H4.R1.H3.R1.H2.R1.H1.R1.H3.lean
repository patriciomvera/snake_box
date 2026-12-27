import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s26859 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506559) (lf 57349) (lf 57349)) (node (lf 12953329821) (lf 954846689523761176) (lf 12953329821) (lf 12953329821)) (node (lf 133605361377491) (lf 12819005460) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104933028083) (lf 1099008059235991608) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10268778629) (lf 1116982328255512604) (lf 10268778629) (lf 10268778629)) (node (lf 59926403964941) (lf 9150539909450900865052) (lf 59926403964941) (lf 59926403964941)) (node (lf 794715) (lf 13289119814) (lf 794715) (lf 794715)) (lf 17249050861)) (node (node (lf 79724190736521) (lf 954868679756505152) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339772698647) (lf 1135043453861691436) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443613413) (lf 1098955282677366796) (lf 16443613413) (lf 16443613413)) (lf 3195157)) (node (node (lf 10330428900450345582600) (lf 837748699420786704) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1663171) (lf 8265123235300205346880) (lf 1663171) (lf 1663171)) (node (lf 110016824881924623630630956) (lf 6567806593440074252326) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3293509))) (node (node (node (lf 1597579) (lf 864780748316999696) (lf 1597579) (lf 1597579)) (node (lf 1400995) (lf 8264961083723387158552) (lf 1400995) (lf 1400995)) (node (lf 64327135043605) (lf 765703202493775910) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147447) (lf 134154512400466) (lf 8121147447) (lf 8121147447))) (node (node (lf 11476787339) (lf 119857706909740) (lf 11476787339) (lf 11476787339)) (node (lf 96218744414351) (lf 963865983540641836) (lf 96218744414351) (lf 96218744414351)) (node (lf 696349) (lf 15839518828) (lf 696349) (lf 696349)) (lf 2023663)) (node (node (lf 12013723795) (lf 1135020366734786638) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023577) (lf 9298023799943902789678) (lf 66524816023577) (lf 66524816023577)) (node (lf 16040911015) (lf 129751768203276) (lf 16040911015) (lf 16040911015)) (lf 3178789)) (node (node (lf 10537361555) (lf 8264925050528321617936) (lf 10537361555) (lf 10537361555)) (node (lf 1630345) (lf 9150666041026793046100) (lf 1630345) (lf 1630345)) (node (lf 16175194347) (lf 945849385739485226) (lf 16175194347) (lf 16175194347)) (lf 3359063))) (node (node (node (lf 10000343173) (lf 878287699444989976) (lf 10000343173) (lf 10000343173)) (node (lf 11745419399) (lf 9150566928849641881624) (lf 11745419399) (lf 11745419399)) (node (lf 14430036119) (lf 108864469516336) (lf 14430036119) (lf 14430036119)) (lf 70926621024313)) (node (node (lf 702640716170477700) (lf 954858789453594670) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 62125695672337) (lf 864793387331960876) (lf 62125695672337) (lf 62125695672337)) (node (lf 876647) (lf 9127198728) (lf 876647) (lf 876647)) (lf 17249050873)) (node (node (lf 10537312403) (lf 1080987066810892384) (lf 10537312403) (lf 10537312403)) (node (lf 1581243) (lf 7084387493895012302902) (lf 1581243) (lf 1581243)) (node (lf 136905372803301) (lf 1098959680723877908) (lf 136905372803301) (lf 136905372803301)) (lf 3408175)) (node (node (lf 10805813397) (lf 8855301925681393827856) (lf 10805813397) (lf 10805813397)) (node (lf 8634058124478159274122) (lf 860285394489851912) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577312605488510992432) (lf 11945787440) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3178857))) (node (node (node (lf 11208302727) (lf 783715955829489692) (lf 11208302727) (lf 11208302727)) (node (lf 32438747504683) (lf 1134992876326191132) (lf 32438747504683) (lf 32438747504683)) (node (lf 1843353) (lf 1564728) (lf 1843353) (lf 1843353)) (lf 16980599019)) (node (node (lf 13892722831) (lf 1008913531129298998) (lf 13892722831) (lf 13892722831)) (node (lf 133603213598867) (lf 1008922871206674476) (lf 133603213598867) (lf 133603213598867)) (node (lf 1990819) (lf 738667308461096972) (lf 1990819) (lf 1990819)) (lf 3318163)) (node (node (lf 14429659287) (lf 8855121781696298680336) (lf 14429659287) (lf 14429659287)) (node (lf 1564859) (lf 8855446061760190873654) (lf 1564859) (lf 1564859)) (node (lf 16040960235) (lf 765702099828031524) (lf 16040960235) (lf 16040960235)) (lf 3359035)) (node (node (lf 1564823) (lf 9298275985030361579536) (lf 1564823) (lf 1564823)) (node (lf 1071978770998051014) (lf 882810539720867852) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577896691) (lf 15570108464) (lf 16577896691) (lf 16577896691)) (lf 3252619)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878285499884830736) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15100813465) (lf 1080947480969183256) (lf 15100813465) (lf 15100813465)) (node (lf 8929188018558074372242) (lf 1062954525352886292) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662549) (lf 115461874925636) (lf 16443662549) (lf 16443662549))) (node (node (lf 1187977) (lf 107214061027372) (lf 1187977) (lf 1187977)) (node (lf 59926403915789) (lf 9150566931048665137180) (lf 59926403915789) (lf 59926403915789)) (node (lf 8389353557) (lf 13557555274) (lf 8389353557) (lf 8389353557)) (lf 1056879)) (node (node (lf 79724123619464) (lf 981891934036115520) (lf 79724123619464) (lf 79724123619464)) (node (lf 93696104730989123407855638) (lf 8855256906177794457646) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16443547813) (lf 9395699724) (lf 16443547813) (lf 16443547813)) (lf 3375385)) (node (node (lf 88520954912905) (lf 963849490866208784) (lf 88520954912905) (lf 88520954912905)) (node (lf 15369674949) (lf 8855446067257749012544) (lf 15369674949) (lf 15369674949)) (node (lf 1135039063399416036) (lf 91263223595046) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3260743))) (node (node (node (lf 1089541) (lf 963859940119330832) (lf 1089541) (lf 1089541)) (node (lf 1315106069726666786) (lf 8043645190834743672856) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 134704470319301) (lf 105014769418282) (lf 134704470319301) (lf 134704470319301)) (lf 16712130791)) (node (node (lf 13624500363) (lf 123151745310764) (lf 13624500363) (lf 13624500363)) (node (lf 1071961176664260774) (lf 1116988373152940076) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 778331) (lf 1098993770618060882) (lf 778331) (lf 778331)) (lf 9445859000902036996286)) (node (node (lf 14161436819) (lf 1080980471888609364) (lf 14161436819) (lf 14161436819)) (node (lf 32439015923739) (lf 7896161322331974303790) (lf 32439015923739) (lf 32439015923739)) (node (lf 1908841) (lf 6272631656766815633428) (lf 1908841) (lf 1908841)) (lf 3309861)) (node (node (lf 14698111123) (lf 7084369458605781860368) (lf 14698111123) (lf 14698111123)) (node (lf 1908873) (lf 8855446081551400173658) (lf 1908873) (lf 1908873)) (node (lf 16040943823) (lf 801734195918815274) (lf 16040943823) (lf 16040943823)) (lf 3490139))) (node (node (node (lf 11074117765) (lf 837759151089598488) (lf 11074117765) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 9298167903037351002136) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430150809) (lf 127556167467056) (lf 14430150809) (lf 14430150809)) (lf 16712130793)) (node (node (lf 85771571798148) (lf 981880387217866798) (lf 85771571798148) (lf 85771571798148)) (node (lf 11216124826914795126800) (lf 927847081589604396) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1925349) (lf 107761266884616) (lf 1925349) (lf 1925349)) (lf 17249018097)) (node (node (lf 10537312389) (lf 1135030264486920288) (lf 10537312389) (lf 10537312389)) (node (lf 2072763) (lf 7896071254737473241142) (lf 2072763) (lf 2072763)) (node (lf 16712016101) (lf 7748515297854340235284) (lf 16712016101) (lf 16712016101)) (lf 3244337)) (node (node (lf 270359) (lf 8265096187314162008080) (lf 270359) (lf 270359)) (node (lf 893003) (lf 909832137216704520) (lf 893003) (lf 893003)) (node (lf 132507192107241) (lf 458800) (lf 132507192107241) (lf 132507192107241)) (lf 3244397))) (node (node (node (lf 13356032135) (lf 864776894657355804) (lf 13356032135) (lf 13356032135)) (node (lf 129205167055019) (lf 8264925057125391384604) (lf 129205167055019) (lf 129205167055019)) (node (lf 1794139) (lf 127556167467064) (lf 1794139) (lf 1794139)) (lf 16846315707)) (node (node (lf 13892706439) (lf 864793393975787578) (lf 13892706439) (lf 13892706439)) (node (lf 2007219) (lf 1008923970718318636) (lf 2007219) (lf 2007219)) (node (lf 7852597349) (lf 91268860657676) (lf 7852597349) (lf 7852597349)) (lf 3211529)) (node (node (lf 14429642887) (lf 6420169578360718196752) (lf 14429642887) (lf 14429642887)) (node (lf 11806208975238511067168) (lf 8855301948771138011194) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 16040943819) (lf 90163711967268) (lf 16040943819) (lf 16040943819)) (lf 3506491)) (node (node (lf 2214830105) (lf 7084252369413516525592) (lf 2214830105) (lf 2214830105)) (node (lf 8781650092016033906830) (lf 9396019212) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880275) (lf 1062977062656868400) (lf 16577880275) (lf 16577880275)) (lf 3506553)))) (node (node (node (node (lf 1335429) (lf 79169333854224) (lf 1335429) (lf 1335429)) (node (lf 8265006124671490523280) (lf 7084333434206809341976) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 7852433491) (lf 882810541331480612) (lf 7852433491) (lf 7852433491)) (node (lf 16712114405) (lf 9002956971651933814852) (lf 16712114405) (lf 16712114405))) (node (node (lf 5033271307) (lf 105564055535660) (lf 5033271307) (lf 5033271307)) (node (lf 11068532859376786243596) (lf 9298167905236374257692) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 8389353501) (lf 1098989372571549770) (lf 8389353501) (lf 8389353501)) (lf 115457138689183988937637950)) (node (node (lf 1204243) (lf 1080971125838446656) (lf 1204243) (lf 1204243)) (node (lf 855784546461073558) (lf 8264979110216524578862) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 7986815079) (lf 107761535320076) (lf 7986815079) (lf 7986815079)) (lf 3490073)) (node (node (lf 720660063086346376) (lf 1116971880478507024) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12027736546106338197510) (lf 9298239982621621616704) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 138554573168868) (lf 111061815083046) (lf 138554573168868) (lf 138554573168868)) (lf 3457359))) (node (node (node (lf 4630585349) (lf 1008895936393117712) (lf 4630585349) (lf 4630585349)) (node (lf 1351813) (lf 8855364980474223640600) (lf 1351813) (lf 1351813)) (node (lf 134704470204565) (lf 909832139498405930) (lf 134704470204565) (lf 134704470204565)) (lf 16577880247)) (node (node (lf 1946296333) (lf 131954482479148) (lf 1946296333) (lf 1946296333)) (node (lf 35737416622125) (lf 927841584031383596) (lf 35737416622125) (lf 35737416622125)) (node (lf 1827035) (lf 6272523563778688778248) (lf 1827035) (lf 1827035)) (lf 8658067553)) (node (node (lf 46730922074131) (lf 1080981571400237142) (lf 46730922074131) (lf 46730922074131)) (node (lf 11585104751532957909018) (lf 9298113871936450363438) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1621357445551800420) (lf 8560054943508725055508) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3260711)) (node (node (lf 8043618171440365453450) (lf 9297978747454954586128) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 5302214667) (lf 9298276025712291807322) (lf 5302214667) (lf 5302214667)) (node (lf 16040714415) (lf 107763548586026) (lf 16040714415) (lf 16040714415)) (lf 3440993))) (node (node (node (lf 13221798021) (lf 981891931351760920) (lf 13221798021) (lf 13221798021)) (node (lf 15637717129) (lf 819740897712635932) (lf 15637717129) (lf 15637717129)) (node (lf 1761433) (lf 909832140035276850) (lf 1761433) (lf 1761433)) (lf 1153058410315284712)) (node (node (lf 3154239499) (lf 1080959579020197934) (lf 3154239499) (lf 3154239499)) (node (lf 11289920813158002606098) (lf 1008911876090232876) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1925351) (lf 134149546344456) (lf 1925351) (lf 1925351)) (lf 17248952513)) (node (node (lf 1237015) (lf 1135043458626453624) (lf 1237015) (lf 1237015)) (node (lf 16980123805) (lf 9298023804341949300790) (lf 16980123805) (lf 16980123805)) (node (lf 2040041) (lf 111060607123476) (lf 2040041) (lf 2040041)) (lf 3309875)) (node (node (lf 1319067) (lf 8855401004873196158992) (lf 1319067) (lf 1319067)) (node (lf 565261) (lf 1098983321566609416) (lf 565261) (lf 565261)) (node (lf 140753663541480) (lf 909834881834975280) (lf 140753663541480) (lf 140753663541480)) (lf 3457393))) (node (node (node (lf 1188959098322862084) (lf 927831143905607708) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1053937981793255562) (lf 8855256896282189807644) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 67626072629275) (lf 909834889686761540) (lf 67626072629275) (lf 67626072629275)) (lf 2072701)) (node (node (lf 26939175854093) (lf 1008908582051905594) (lf 26939175854093) (lf 26939175854093)) (node (lf 1351829) (lf 1080983764853276716) (lf 1351829) (lf 1351829)) (node (lf 7315693605) (lf 93467883945996) (lf 7315693605) (lf 7315693605)) (lf 3326217)) (node (node (lf 13745439023113) (lf 7822122127965194256400) (lf 13745439023113) (lf 13745439023113)) (node (lf 140750441922720) (lf 9150512907644345892928) (lf 140750441922720) (lf 140750441922720)) (node (lf 15772246187) (lf 1098968476816900132) (lf 15772246187) (lf 15772246187)) (lf 3440961)) (node (node (lf 2214797329) (lf 8855139800492854706200) (lf 2214797329) (lf 2214797329)) (node (lf 63228026216531) (lf 860277698713649172) (lf 63228026216531) (lf 63228026216531)) (node (lf 16309182643) (lf 134152364916786) (lf 16309182643) (lf 16309182643)) (lf 3375485)))) (node (node (node (node (lf 1335431) (lf 819744752043212816) (lf 1335431) (lf 1335431)) (node (lf 352291) (lf 9297942723055982067736) (lf 352291) (lf 352291)) (node (lf 64327135158293) (lf 945860936114782244) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443547861) (lf 134153707094086) (lf 16443547861) (lf 16443547861))) (node (node (lf 9597722763) (lf 116559171977260) (lf 9597722763) (lf 9597722763)) (node (lf 91276186993368266130636814) (lf 837765192095219756) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1024097) (lf 15571083368) (lf 1024097) (lf 1024097)) (lf 2105535)) (node (node (lf 10134659219) (lf 1135014321366990912) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 8043645202929371578414) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16040927463) (lf 8707754992490189996044) (lf 16040927463) (lf 16040927463)) (lf 3440927)) (node (node (lf 6107144219) (lf 7084333429808762830864) (lf 6107144219) (lf 6107144219)) (node (lf 8486466157489704943750) (lf 9298140914424935563348) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211023) (lf 93462246850602) (lf 7584211023) (lf 7584211023)) (lf 3195219))) (node (node (node (lf 2483200005) (lf 1116982327450206224) (lf 2483200005) (lf 2483200005)) (node (lf 10847144912193109418018) (lf 9150539907251877609496) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12618104422856248573974) (lf 1098983323848310826) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 9150697582724241866934)) (node (node (lf 80999653353768227677749252) (lf 138551552344108) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 62126769446959) (lf 1008906378532012076) (lf 62126769446959) (lf 62126769446959)) (node (lf 1585337444088922144) (lf 6272631650169745866760) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 8658034753)) (node (node (lf 10182981044251920580612) (lf 1080983770423492698) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12550758555) (lf 9150593962542034059310) (lf 12550758555) (lf 12550758555)) (node (lf 136905372803303) (lf 882786895388868628) (lf 136905372803303) (lf 136905372803303)) (lf 3375405)) (node (node (lf 86322065875085) (lf 7822284257551779889168) (lf 86322065875085) (lf 86322065875085)) (node (lf 1053962173398212802) (lf 860264503768612872) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 62129722695729) (lf 129753781469226) (lf 62129722695729) (lf 62129722695729)) (lf 3539297))) (node (node (node (lf 4764803079) (lf 85764860043292) (lf 4764803079) (lf 4764803079)) (node (lf 127554490237064) (lf 963856087935975452) (lf 127554490237064) (lf 127554490237064)) (node (lf 2040021) (lf 1098983324385181746) (lf 2040021) (lf 2040021)) (lf 8389615675)) (node (node (lf 5301985295) (lf 864791194952532022) (lf 5301985295) (lf 5301985295)) (node (lf 16308953267) (lf 1008919572671741996) (lf 16308953267) (lf 16308953267)) (node (lf 1990891) (lf 8707529812508821061644) (lf 1990891) (lf 1990891)) (lf 3187075)) (node (node (lf 5838921751) (lf 6715299469142098378768) (lf 5838921751) (lf 5838921751)) (node (lf 516155) (lf 9150539923744552026166) (lf 516155) (lf 516155)) (node (lf 7315742763) (lf 129752305074196) (lf 7315742763) (lf 7315742763)) (lf 3506487)) (node (node (lf 1269911) (lf 9150593946049359642640) (lf 1269911) (lf 1269911)) (node (lf 61028197556295) (lf 765688908842614796) (lf 61028197556295) (lf 61028197556295)) (node (lf 7852679251) (lf 13288128560) (lf 7852679251) (lf 7852679251)) (lf 3178869))) (node (node (node (lf 9731907719) (lf 1008895937198424092) (lf 9731907719) (lf 9731907719)) (node (lf 26941055131661) (lf 9150449837458353291292) (lf 26941055131661) (lf 26941055131661)) (node (lf 1126021967331868826) (lf 1044942878508122180) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 14020102025499227619436)) (node (node (lf 10035244958226898321416) (lf 1135009371618508858) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 134152365310100) (lf 1117015860944044076) (lf 134152365310100) (lf 134152365310100)) (node (lf 15906709733) (lf 882782497342357516) (lf 15906709733) (lf 15906709733)) (lf 3457297)) (node (node (lf 10330320810210796666888) (lf 9150287701274697891856) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 614467) (lf 9150539929242110165056) (lf 614467) (lf 614467)) (node (lf 8389533805) (lf 108862657576996) (lf 8389533805) (lf 8389533805)) (lf 3547567)) (node (node (lf 6509830161) (lf 819738698689380376) (lf 6509830161) (lf 6509830161)) (node (lf 118211795902611) (lf 105013293023252) (lf 118211795902611) (lf 118211795902611)) (node (lf 68727597867109) (lf 14093533240) (lf 68727597867109) (lf 68727597867109)) (lf 3383707))))) (node (node (node (node (node (lf 155653) (lf 89619861889040) (lf 155653) (lf 155653)) (node (lf 15100813469) (lf 963853888912719896) (lf 15100813469) (lf 15100813469)) (node (lf 120410953375891) (lf 14966489108) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712114419) (lf 108864805060676) (lf 16712114419) (lf 16712114419))) (node (node (lf 1122437) (lf 1134996726765027356) (lf 1122437) (lf 1122437)) (node (lf 26941055082509) (lf 9298113862040845713436) (lf 26941055082509) (lf 26941055082509)) (node (lf 8389402715) (lf 1044943978019749958) (lf 8389402715) (lf 8389402715)) (lf 16980549869)) (node (node (lf 88520417976457) (lf 954870336271843392) (lf 88520417976457) (lf 88520417976457)) (node (lf 30239992635415) (lf 7084369475098456277038) (lf 30239992635415) (lf 30239992635415)) (node (lf 15906676933) (lf 97865930522636) (lf 15906676933) (lf 15906676933)) (lf 3277077)) (node (node (lf 84122774184073) (lf 864770297587662864) (lf 84122774184073) (lf 84122774184073)) (node (lf 1728707) (lf 8855419045659984740416) (lf 1728707) (lf 1728707)) (node (lf 139104396091627) (lf 765703199876530214) (lf 139104396091627) (lf 139104396091627)) (lf 3342661))) (node (node (node (lf 1335443) (lf 878307490117713936) (lf 1335443) (lf 1335443)) (node (lf 1466531) (lf 8855256894083166552088) (lf 1466531) (lf 1466531)) (node (lf 14295916741) (lf 12819152934) (lf 14295916741) (lf 14295916741)) (node (lf 7986896951) (lf 129757942218856) (lf 7986896951) (lf 7986896951))) (node (node (lf 13624270987) (lf 119859854393388) (lf 13624270987) (lf 13624270987)) (node (lf 131403384971431) (lf 981880382318559276) (lf 131403384971431) (lf 131403384971431)) (node (lf 8389304349) (lf 16376127604) (lf 8389304349) (lf 8389304349)) (lf 2023615)) (node (node (lf 14161207443) (lf 1135020368882270286) (lf 14161207443) (lf 14161207443)) (node (lf 1405158271937331224) (lf 7822347324439237607470) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 16577781959) (lf 134149814779916) (lf 16577781959) (lf 16577781959)) (lf 3195173)) (node (node (lf 10537361547) (lf 8855220860888101011472) (lf 10537361547) (lf 10537361547)) (node (lf 15637995657) (lf 9298276022413756923988) (lf 15637995657) (lf 15637995657)) (node (lf 16175194343) (lf 1044928579018031146) (lf 16175194343) (lf 16175194343)) (lf 3424599))) (node (node (node (lf 11074084997) (lf 89620398571544) (lf 11074084997) (lf 11074084997)) (node (lf 15503581351) (lf 9298140881439586730008) (lf 15503581351) (lf 15503581351)) (node (lf 9076798001593970114710) (lf 1564720) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 13872528070710259515448)) (node (node (lf 79174300680324) (lf 954870335063883822) (lf 79174300680324) (lf 79174300680324)) (node (lf 62126769446929) (lf 1008908577555300396) (lf 62126769446929) (lf 62126769446929)) (node (lf 942183) (lf 1044909887320358920) (lf 942183) (lf 942183)) (lf 17249050865)) (node (node (lf 14295408787) (lf 1080987068958376032) (lf 14295408787) (lf 14295408787)) (node (lf 12953542813) (lf 7822257256844736544822) (lf 12953542813) (lf 12953542813)) (node (lf 16175145189) (lf 9932570644) (lf 16175145189) (lf 16175145189)) (lf 3457327)) (node (node (lf 10805813389) (lf 9150449830861283524624) (lf 10805813389) (lf 10805813389)) (node (lf 614469) (lf 105012487716872) (lf 614469) (lf 614469)) (node (lf 13577380161132323242032) (lf 1044932977064558640) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3211625))) (node (node (node (lf 11208351879) (lf 878297595318222876) (lf 11208351879) (lf 11208351879)) (node (lf 90068884478223274941366282) (lf 6715398554930970476572) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16711950489) (lf 778296) (lf 16711950489) (lf 16711950489)) (lf 16980599003)) (node (node (lf 11745222795) (lf 1080963977066709046) (lf 11745222795) (lf 11745222795)) (node (lf 8929061901273685835922) (lf 1080980466318344236) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8929278100447367282850) (lf 90169349013516) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326211)) (node (node (lf 12282159251) (lf 9150269686876188377104) (lf 12282159251) (lf 12282159251)) (node (lf 1564855) (lf 9150593966940080570422) (lf 1564855) (lf 1564855)) (node (lf 16846266603) (lf 765702100364902436) (lf 16846266603) (lf 16846266603)) (lf 3391803)) (node (node (lf 1564815) (lf 702645107706527768) (lf 1564815) (lf 1564815)) (node (lf 999912930287337614) (lf 891817738975625228) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846332147) (lf 15838576688) (lf 16846332147) (lf 16846332147)) (lf 3375481)))) (node (node (node (node (lf 1106053) (lf 734172510832263184) (lf 1106053) (lf 1106053)) (node (lf 12953329809) (lf 1116976278525018136) (lf 12953329809) (lf 12953329809)) (node (lf 8929206034056095482002) (lf 1098983322371915796) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028069) (lf 127556503011396) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1253513) (lf 100066497314860) (lf 1253513) (lf 1253513)) (node (lf 11068262641749675245580) (lf 9298140883638609985564) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6107602973) (lf 14966931530) (lf 6107602973) (lf 6107602973)) (lf 1007735)) (node (node (lf 87970662170764) (lf 1008911880586788928) (lf 87970662170764) (lf 87970662170764)) (node (lf 93696104730989123407757334) (lf 9150404811357684154414) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15369543845) (lf 1044912086343680012) (lf 15369543845) (lf 15369543845)) (lf 3408153)) (node (node (lf 10805780629) (lf 981863889644126224) (lf 10805780629) (lf 10805780629)) (node (lf 14295801989) (lf 9150593972437638709312) (lf 14295801989) (lf 14295801989)) (node (lf 131957302051044) (lf 11140464678) (lf 131957302051044) (lf 131957302051044)) (lf 3293511))) (node (node (node (lf 872488965) (lf 963877532305375248) (lf 872488965) (lf 872488965)) (node (lf 10773348923200854310916) (lf 8265006119719660945432) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 16443416773) (lf 93464864161834) (lf 16443416773) (lf 16443416773)) (lf 16712130775)) (node (node (lf 7453250302387237781643) (lf 123158389325868) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176664260750) (lf 1135002771930857516) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 778327) (lf 1062977068226936936) (lf 778327) (lf 778327)) (lf 2105473)) (node (node (lf 7748434236364146507923) (lf 1135023667417153620) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 67623924949035) (lf 8265096203806836424750) (lf 67623924949035) (lf 67623924949035)) (node (lf 66528037642343) (lf 90169885884436) (lf 66528037642343) (lf 66528037642343)) (lf 3326245)) (node (node (lf 12550627467) (lf 8264961079325340647440) (lf 12550627467) (lf 12550627467)) (node (lf 127556637982856) (lf 9150593986731289870426) (lf 127556637982856) (lf 127556637982856)) (node (lf 16040943791) (lf 97867943788586) (lf 16040943791) (lf 16040943791)) (lf 3318163))) (node (node (node (lf 13221601413) (lf 864780748853870616) (lf 13221601413) (lf 13221601413)) (node (lf 11208532105) (lf 9150666008041444212760) (lf 11208532105) (lf 11208532105)) (node (lf 1843415) (lf 134153237332016) (lf 1843415) (lf 1843415)) (lf 17249018101)) (node (node (lf 1171471) (lf 981891932828155950) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 954868679756480556) (lf 1466419) (lf 1466419)) (node (lf 1990885) (lf 111059801817096) (lf 1990885) (lf 1990885)) (lf 17249018081)) (node (node (lf 14295474325) (lf 1117024662070427760) (lf 14295474325) (lf 14295474325)) (node (lf 16980074653) (lf 8043645207327418089526) (lf 16980074653) (lf 16980074653)) (node (lf 1908965) (lf 8560172037099036901396) (lf 1908965) (lf 1908965)) (lf 3162419)) (node (node (lf 270351) (lf 8855391997673941401616) (lf 270351) (lf 270351)) (node (lf 614413) (lf 12818907144) (lf 614413) (lf 614413)) (node (lf 1153054011731837160) (lf 115454224302128) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3211631))) (node (node (node (lf 1122313) (lf 864780749122306076) (lf 1122313) (lf 1122313)) (node (lf 129204361715851) (lf 8855220867485170778140) (lf 129204361715851) (lf 129204361715851)) (node (lf 6107586635) (lf 129755190755384) (lf 6107586635) (lf 6107586635)) (lf 16846250203)) (node (node (lf 13892968591) (lf 927843788759089210) (lf 13892968591) (lf 13892968591)) (node (lf 12013838485) (lf 1080981565829988396) (lf 12013838485) (lf 12013838485)) (node (lf 7047258181) (lf 765688905688498188) (lf 7047258181) (lf 7047258181)) (lf 3227913)) (node (node (lf 14429905047) (lf 6715317483540607893520) (lf 14429905047) (lf 14429905047)) (node (lf 11806492703664705568800) (lf 8855446063959214129210) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040943787) (lf 11006246948) (lf 16040943787) (lf 16040943787)) (lf 3350935)) (node (node (lf 2214830097) (lf 7822122132363240767512) (lf 2214830097) (lf 2214830097)) (node (lf 1728595) (lf 14966423564) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 1099005860212703280) (lf 16577880243) (lf 16577880243)) (lf 3539321)))) (node (node (node (node (lf 1597573) (lf 107212047745040) (lf 1597573) (lf 1597573)) (node (lf 1335331) (lf 7822203197156533583896) (lf 1335331) (lf 1335331)) (node (lf 5704933397) (lf 891817740586237988) (lf 5704933397) (lf 5704933397)) (node (lf 139104664461525) (lf 111063962566726) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 2885804043) (lf 105557613084716) (lf 2885804043) (lf 2885804043)) (node (lf 1433647) (lf 9150666010240467468316) (lf 1433647) (lf 1433647)) (node (lf 794709) (lf 14094426194) (lf 794709) (lf 794709)) (lf 2105595)) (node (node (lf 3422724115) (lf 1116998271643877440) (lf 3422724115) (lf 3422724115)) (node (lf 1107989974220161190) (lf 7600923345159537033262) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 7047274567) (lf 8560172032700990390284) (lf 7047274567) (lf 7047274567)) (lf 3375389)) (node (node (lf 1269787) (lf 1134986279256424464) (lf 1269787) (lf 1269787)) (node (lf 12027736550504384708614) (lf 9298276011418640646208) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1957999) (lf 127554489745446) (lf 1957999) (lf 1957999)) (lf 3490127))) (node (node (node (lf 1409392645) (lf 1008913528579162128) (lf 1409392645) (lf 1409392645)) (node (lf 1876133) (lf 9150512885654113337368) (lf 1876133) (lf 1876133)) (node (lf 1098995421161226388) (lf 11409285162) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16577781975)) (node (node (lf 3020038157) (lf 136350381572140) (lf 3020038157) (lf 3020038157)) (node (lf 26941189365777) (lf 954863182198259756) (lf 26941189365777) (lf 26941189365777)) (node (lf 1827031) (lf 76974940848136) (lf 1827031) (lf 1827031)) (lf 8658067521)) (node (node (lf 46731190542357) (lf 1008926174237950042) (lf 46731190542357) (lf 46731190542357)) (node (lf 11585104751532957843482) (lf 8265123225404600696878) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1621361843598311524) (lf 8707628896098669903892) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3309863)) (node (node (lf 1286173) (lf 7084387473004291375120) (lf 1286173) (lf 1286173)) (node (lf 58829979639883) (lf 9150666047623862812768) (lf 58829979639883) (lf 58829979639883)) (node (lf 8855513644349823500462) (lf 8560172049193664806954) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3473761))) (node (node (node (lf 1105927) (lf 1008913529116033048) (lf 1105927) (lf 1105927)) (node (lf 11141415048) (lf 864776894657429532) (lf 11141415048) (lf 11141415048)) (node (lf 1843413) (lf 945860937054306354) (lf 1843413) (lf 1843413)) (lf 2056315)) (node (node (lf 5301723147) (lf 1080971124630487086) (lf 5301723147) (lf 5301723147)) (node (lf 11289920815357025861650) (lf 1080969471201902636) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1990887) (lf 666609714423037964) (lf 1990887) (lf 1990887)) (lf 17248821441)) (node (node (lf 3691192343) (lf 5756068777307456864272) (lf 3691192343) (lf 3691192343)) (node (lf 2072733) (lf 9150512902146787754038) (lf 2072733) (lf 2072733)) (node (lf 1925227) (lf 7748542319452104507412) (lf 1925227) (lf 1925227)) (lf 3326259)) (node (node (lf 1319063) (lf 8265123208911926280208) (lf 1319063) (lf 1319063)) (node (lf 7315431437) (lf 860268902083624972) (lf 7315431437) (lf 7315431437)) (node (lf 140753663525096) (lf 13153894448) (lf 140753663525096) (lf 140753663525096)) (lf 3482023))) (node (node (node (lf 1188963496369373188) (lf 954870333855924252) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1053944578863022218) (lf 9150404801462079504412) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 104576584825607806998102042) (lf 13154902084) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 68727732084845)) (node (node (lf 26939175837705) (lf 1008913531397734458) (lf 26939175837705) (lf 26939175837705)) (node (lf 2007205) (lf 1117012562409111596) (lf 2007205) (lf 2007205)) (node (lf 7852564549) (lf 8560054939110678544396) (lf 7852564549) (lf 7852564549)) (lf 3293453)) (node (node (lf 18143619751945) (lf 7895909104260166680592) (lf 18143619751945) (lf 18143619751945)) (node (lf 1597507) (lf 7896161332227578953792) (lf 1597507) (lf 1597507)) (node (lf 9224444023324234301610) (lf 11006312484) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3473729)) (node (node (lf 4362346521) (lf 9150287705672744402968) (lf 4362346521) (lf 4362346521)) (node (lf 102158438020455122562727954) (lf 860280997248581652) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 9224480056519836713138) (lf 13153894456) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3391869)))) (node (node (node (node (lf 1597575) (lf 878301992559493136) (lf 1597575) (lf 1597575)) (node (lf 417827) (lf 7600878297068635340824) (lf 417827) (lf 417827)) (node (lf 7852433477) (lf 1044940127917113380) (lf 7852433477) (lf 7852433477)) (node (lf 9298276040563618513108) (lf 127556905664586) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10403029131) (lf 116561319460908) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943850287122169870) (lf 864786790262095916) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 794653) (lf 15838576703) (lf 794653) (lf 794653)) (lf 2056439)) (node (node (lf 10403094675) (lf 954876383787122766) (lf 10403094675) (lf 10403094675)) (node (lf 35737953558553) (lf 8265006131814288850990) (lf 35737953558553) (lf 35737953558553)) (node (lf 16577798375) (lf 111060070252556) (lf 16577798375) (lf 16577798375)) (lf 3473695)) (node (node (lf 3959644179) (lf 7600842263873569800208) (lf 3959644179) (lf 3959644179)) (node (lf 1630405) (lf 8855446078252865290324) (lf 1630405) (lf 1630405)) (node (lf 7584210991) (lf 882798990016774186) (lf 7584210991) (lf 7584210991)) (lf 3277139))) (node (node (node (lf 4630683653) (lf 1116999919636250640) (lf 4630683653) (lf 4630683653)) (node (lf 10847144907794593103878) (lf 8855401009271242670104) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14430134471) (lf 105015306240048) (lf 14430134471) (lf 14430134471)) (lf 2039929)) (node (node (lf 86321394720907) (lf 864786796906020910) (lf 86321394720907) (lf 86321394720907)) (node (lf 62125695688721) (lf 1080963973643681836) (lf 62125695688721) (lf 62125695688721)) (node (lf 140752589668512) (lf 8707601867903835865096) (lf 140752589668512) (lf 140752589668512)) (lf 8657969249)) (node (node (lf 10182981046450943836164) (lf 1117012567442522202) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16845856939) (lf 9298167915131978907694) (lf 16845856939) (lf 16845856939)) (node (lf 16712016103) (lf 9932505108) (lf 16712016103) (lf 16712016103)) (lf 3391789)) (node (node (lf 10537361557) (lf 7896071233846752313360) (lf 10537361557) (lf 10537361557)) (node (lf 981897982089117834) (lf 860268901815189512) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 70926084153393) (lf 8707908131370195288106) (lf 70926084153393) (lf 70926084153393)) (lf 3162467))) (node (node (node (lf 4765048839) (lf 89620667007004) (lf 4765048839) (lf 4765048839)) (node (lf 15570616456) (lf 1008892084880769052) (lf 15570616456) (lf 15570616456)) (node (lf 1745049) (lf 107764957872184) (lf 1745049) (lf 1745049)) (lf 8255266907)) (node (node (lf 9731956875) (lf 927848737836482614) (lf 9731956875) (lf 9731956875)) (node (lf 12550824083) (lf 1080977167783411756) (lf 12550824083) (lf 12550824083)) (node (lf 1925315) (lf 9002677717688710758412) (lf 1925315) (lf 1925315)) (lf 3219847)) (node (node (lf 10268893331) (lf 7084234350616960499728) (lf 10268893331) (lf 10268893331)) (node (lf 516151) (lf 9298113876334496874550) (lf 516151) (lf 516151)) (node (lf 8255266891) (lf 134150351650836) (lf 8255266891) (lf 8255266891)) (lf 3522871)) (node (node (lf 1269903) (lf 9298167898639304491024) (lf 1269903) (lf 1269903)) (node (lf 12322920488879339946054) (lf 105012756086796) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7852679219) (lf 1044943972181000240) (lf 7852679219) (lf 7852679219)) (lf 3195253))) (node (node (node (lf 10268778631) (lf 1008913529384468508) (lf 10268778631) (lf 10268778631)) (node (lf 59926672416811) (lf 9298023790048298139676) (lf 59926672416811) (lf 59926672416811)) (node (lf 1126021967331803290) (lf 1062957277017636932) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 139105067245805)) (node (node (lf 10035244966473436872716) (lf 927847087293972544) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 1499191) (lf 1135030259721961516) (lf 1499191) (lf 1499191)) (node (lf 16443580645) (lf 909804095509233676) (lf 16443580645) (lf 16443580645)) (lf 3490065)) (node (node (lf 10330428900450345598996) (lf 9297861653864642740240) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 680003) (lf 9298113881832055013440) (lf 680003) (lf 680003)) (node (lf 68727060930605) (lf 127554355527716) (lf 68727060930605) (lf 68727060930605)) (lf 3178821)) (node (node (lf 6510092321) (lf 837753097467297816) (lf 6510092321) (lf 6510092321)) (node (lf 133605361361107) (lf 882810540257738772) (lf 133605361361107) (lf 133605361361107)) (node (lf 68727597867093) (lf 15570108472) (lf 68727597867093) (lf 68727597867093)) (lf 3408255))))) (node (node (node (node (node (lf 286725) (lf 138549404860483) (lf 286725) (lf 286725)) (node (lf 10805780625) (lf 981868287690637336) (lf 10805780625) (lf 10805780625)) (node (lf 133605092909203) (lf 945860935041040404) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104664576213) (lf 111063828348996) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10268844169) (lf 1135014318951071772) (lf 10268844169) (lf 10268844169)) (node (lf 59926672416805) (lf 8265123215508996046876) (lf 59926672416805) (lf 59926672416805)) (node (lf 6510305309) (lf 1062958376529264710) (lf 6510305309) (lf 6510305309)) (lf 1153060609606975724)) (node (node (lf 720655664502898824) (lf 963877535526600768) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 65424633258023) (lf 7822239238048180518958) (lf 65424633258023) (lf 65424633258023)) (node (lf 15906676901) (lf 8560090967907697573900) (lf 15906676901) (lf 15906676901)) (lf 3293461)) (node (node (lf 10268893333) (lf 927820693310373904) (lf 10268893333) (lf 10268893333)) (node (lf 1613893) (lf 9150566950839874437184) (lf 1613893) (lf 1613893)) (node (lf 139104396091621) (lf 93469628776486) (lf 139104396091621) (lf 139104396091621)) (lf 3162439))) (node (node (node (lf 1597587) (lf 927831143100301328) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 7600923333064909127704) (lf 1351717) (lf 1351717)) (node (lf 16443416787) (lf 860285396771553322) (lf 16443416787) (lf 16443416787)) (node (lf 7986667575) (lf 134155988795496) (lf 7986667575) (lf 7986667575))) (node (node (lf 11476885643) (lf 123151745122339) (lf 11476885643) (lf 11476885643)) (node (lf 131403384971407) (lf 1008901980485435436) (lf 131403384971407) (lf 131403384971407)) (node (lf 1024029) (lf 16376389748) (lf 1024029) (lf 1024029)) (lf 1958111)) (node (node (lf 12013756563) (lf 981901280086278228) (lf 12013756563) (lf 12013756563)) (node (lf 1405189058262908952) (lf 8265069182209072152622) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 16577781927) (lf 8707908114877520871436) (lf 16577781927) (lf 16577781927)) (lf 3227941)) (node (node (lf 14698127515) (lf 9150368766067990708240) (lf 14698127515) (lf 14698127515)) (node (lf 1908933) (lf 8855446079352376918102) (lf 1908933) (lf 1908933)) (node (lf 16175194319) (lf 1062942977795948586) (lf 16175194319) (lf 16175194319)) (lf 3490135))) (node (node (node (lf 13221568645) (lf 107212584615960) (lf 13221568645) (lf 13221568645)) (node (lf 12282290311) (lf 8855446045267516456984) (lf 12282290311) (lf 12282290311)) (node (lf 15101255893) (lf 778288) (lf 15101255893) (lf 15101255893)) (lf 13872528070710259417144)) (node (node (lf 85771571798154) (lf 963877534318641198) (lf 85771571798154) (lf 85771571798154)) (node (lf 11215908654132681342992) (lf 1080966172666970156) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 106994141370981130044981282) (lf 1098953083654111240) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 17249050849)) (node (node (lf 10537345173) (lf 1117015865977405536) (lf 10537345173) (lf 10537345173)) (node (lf 16980123835) (lf 7600923349557583544374) (lf 16980123835) (lf 16980123835)) (node (lf 16175145189) (lf 1062930883168108564) (lf 16175145189) (lf 16175145189)) (lf 3506479)) (node (node (lf 10537312397) (lf 9298023783451228373008) (lf 10537312397) (lf 10537312397)) (node (lf 7315480645) (lf 882810539452432392) (lf 7315480645) (lf 7315480645)) (node (lf 13577380161132323209264) (lf 107756703383600) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3309929))) (node (node (node (lf 13355835527) (lf 837759151358033948) (lf 13355835527) (lf 13355835527)) (node (lf 90068884532266470469812234) (lf 7084333436405832597532) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 2039961) (lf 1826872) (lf 2039961) (lf 2039961)) (lf 16980598971)) (node (node (lf 13892706443) (lf 1080971125167358006) (lf 13892706443) (lf 13892706443)) (node (lf 1466533) (lf 1117009263874179116) (lf 1466533) (lf 1466533)) (node (lf 1876069) (lf 8707601870102859120652) (lf 1876069) (lf 1876069)) (lf 3350935)) (node (node (lf 14429642899) (lf 9297843639466133225488) (lf 14429642899) (lf 14429642899)) (node (lf 1564847) (lf 9150666024534118629430) (lf 1564847) (lf 1564847)) (node (lf 15906726091) (lf 93469494558756) (lf 15906726091) (lf 15906726091)) (lf 3440955)) (node (node (lf 8191210140627507527822) (lf 6420169582758764707864) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1071978770998050958) (lf 909832137485139980) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16443662547) (lf 16375513136) (lf 16443662547) (lf 16443662547)) (lf 3424633)))) (node (node (node (node (lf 1138821) (lf 878287698908119056) (lf 1138821) (lf 1138821)) (node (lf 15100813457) (lf 1134990677302935576) (lf 15100813457) (lf 15100813457)) (node (lf 1744981) (lf 105014366699556) (lf 1744981) (lf 1744981)) (node (lf 139104933028053) (lf 129755526299716) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1138699) (lf 107214597963820) (lf 1138699) (lf 1138699)) (node (lf 11068532859376786292748) (lf 8855446047466539712540) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1024091) (lf 1044946177043005514) (lf 1024091) (lf 1024091)) (lf 1007727)) (node (node (lf 87970662170760) (lf 1008913531800387648) (lf 87970662170760) (lf 87970662170760)) (node (lf 93696104730988573316399126) (lf 9297978763947629002798) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1892455) (lf 1062926485121597452) (lf 1892455) (lf 1892455)) (lf 3424537)) (node (node (lf 10268876937) (lf 1008885487811002384) (lf 10268876937) (lf 10268876937)) (node (lf 1026937276495052932) (lf 9298167925027583557696) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 138554573168874) (lf 107763280150566) (lf 138554573168874) (lf 138554573168874)) (lf 3359055))) (node (node (node (lf 1409359877) (lf 981874338628845584) (lf 1409359877) (lf 1409359877)) (node (lf 1315106069256880132) (lf 8855301930079440338968) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 14295802005) (lf 882810541734133802) (lf 14295802005) (lf 14295802005)) (lf 16712130743)) (node (node (lf 1155085) (lf 131952334995500) (lf 1155085) (lf 1155085)) (node (lf 1071961176664227982) (lf 837769590141796396) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 778319) (lf 1099005865245966440) (lf 778319) (lf 778319)) (lf 8658067577)) (node (node (lf 1220629) (lf 981902379597906006) (lf 1220629) (lf 1220629)) (node (lf 67623924949019) (lf 8855392014166615818286) (lf 67623924949019) (lf 67623924949019)) (node (lf 66528037642341) (lf 8707601874500905631764) (lf 66528037642341) (lf 66528037642341)) (lf 3162407)) (node (node (lf 14698111115) (lf 8855256889685120040976) (lf 14698111115) (lf 14698111115)) (node (lf 1663051) (lf 9298167939321234718810) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 11408965674) (lf 16040911055) (lf 16040911055)) (lf 3375457))) (node (node (node (lf 11074183301) (lf 878307490654584856) (lf 11074183301) (lf 11074183301)) (node (lf 15637733541) (lf 9298239960631389061144) (lf 15637733541) (lf 15637733541)) (node (lf 15101255833) (lf 882810542271004722) (lf 15101255833) (lf 15101255833)) (lf 16712114409)) (node (node (lf 3154255887) (lf 1008901984982138926) (lf 3154255887) (lf 3154255887)) (node (lf 32439284424723) (lf 963875879145439276) (lf 32439284424723) (lf 32439284424723)) (node (lf 1876163) (lf 127552476479496) (lf 1876163) (lf 1876163)) (lf 17249018049)) (node (node (lf 14295408773) (lf 1135039058432458864) (lf 14295408773) (lf 14295408773)) (node (lf 1581213) (lf 8265006136212335362102) (lf 1581213) (lf 1581213)) (node (lf 16712081641) (lf 9002893894868871446548) (lf 16712081641) (lf 16712081641)) (lf 3195187)) (node (node (lf 221199) (lf 9150539902853831098384) (lf 221199) (lf 221199)) (node (lf 7315480589) (lf 1044940126038065160) (lf 7315480589) (lf 7315480589)) (node (lf 132507124990184) (lf 127550328602672) (lf 132507124990184) (lf 132507124990184)) (lf 3285391))) (node (node (node (lf 13745036271621) (lf 864776894858919964) (lf 13745036271621) (lf 13745036271621)) (node (lf 837765199679471754) (lf 9150368772665060474908) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 67626072694859) (lf 134153237332024) (lf 67626072694859) (lf 67626072694859)) (lf 16846250171)) (node (node (lf 7600842263877932630150) (lf 954870335869190202) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16443138213) (lf 1117010363385823276) (lf 16443138213) (lf 16443138213)) (node (lf 7047258149) (lf 6567806579146423091212) (lf 7047258149) (lf 7047258149)) (lf 3260681)) (node (node (lf 7896026202252887867526) (lf 6862891436130552741904) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11806492703664705503264) (lf 7822347334334842257472) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 16846250187) (lf 1044925280483147812) (lf 16846250187) (lf 16846250187)) (lf 3375425)) (node (node (lf 4362346525) (lf 8043483061248158040088) (lf 4362346525) (lf 4362346525)) (node (lf 50033618231379) (lf 1044940126306500620) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315731) (lf 11945836594) (lf 16846315731) (lf 16846315731)) (lf 3187075)))) (node (node (node (node (lf 1138823) (lf 783715955024183312) (lf 1138823) (lf 1138823)) (node (lf 303139) (lf 8264925054926368129048) (lf 303139) (lf 303139)) (node (lf 64327135158341) (lf 909832139095752740) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980549861) (lf 127556637229126) (lf 16980549861) (lf 16980549861))) (node (node (lf 2885902347) (lf 107215269134380) (lf 2885902347) (lf 2885902347)) (node (lf 26941189349415) (lf 9298275991627431346204) (lf 26941189349415) (lf 26941189349415)) (node (lf 8389402709) (lf 14966997074) (lf 8389402709) (lf 8389402709)) (lf 2105591)) (node (node (lf 5570207763) (lf 1116999922857476160) (lf 5570207763) (lf 5570207763)) (node (lf 1107989974220161174) (lf 7822284274044454305838) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 7047274535) (lf 108861046964236) (lf 7047274535) (lf 7047274535)) (lf 3490077)) (node (node (lf 1946378259) (lf 6715398548333900709904) (lf 1946378259) (lf 1946378259)) (node (lf 14430101703) (lf 8855446074954330406990) (lf 14430101703) (lf 14430101703)) (node (lf 7584211051) (lf 129753513033766) (lf 7584211051) (lf 7584211051)) (lf 3539279))) (node (node (node (lf 2483134469) (lf 1080953530431176720) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 8265096191712208519192) (lf 1368103) (lf 1368103)) (node (lf 1761367) (lf 1044940128319766570) (lf 1761367) (lf 1761367)) (lf 16577781943)) (node (node (lf 24740957888517) (lf 136352529055788) (lf 24740957888517) (lf 24740957888517)) (node (lf 62125695688749) (lf 963870381587218476) (lf 62125695688749) (lf 62125695688749)) (node (lf 1827023) (lf 8559919828922833928200) (lf 1827023) (lf 1827023)) (lf 8658034801)) (node (node (lf 10182728842672787832836) (lf 1008926176385433690) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12550824107) (lf 8855419035764380090414) (lf 12550824107) (lf 12550824107)) (node (lf 1621361844068098150) (lf 9002776801278559600660) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3326247)) (node (node (lf 1946329101) (lf 8264979093723850162192) (lf 1946329101) (lf 1946329101)) (node (lf 120410416439435) (lf 9298240000213807661152) (lf 120410416439435) (lf 120410416439435)) (node (lf 1974385) (lf 8707755008982864412714) (lf 1974385) (lf 1974385)) (lf 3490145))) (node (node (node (lf 1006706695) (lf 1080953530968047640) (lf 1006706695) (lf 1006706695)) (node (lf 15570616484) (lf 927827290380140572) (lf 15570616484) (lf 15570616484)) (node (lf 16711950549) (lf 1044940128856637490) (lf 16711950549) (lf 16711950549)) (lf 8389615731)) (node (node (lf 3154239495) (lf 1135002774548742190) (lf 3154239495) (lf 3154239495)) (node (lf 12550856883) (lf 1116998268757737516) (lf 12550856883) (lf 12550856883)) (node (lf 1892547) (lf 81373255860236) (lf 1892547) (lf 1892547)) (lf 9482761497348356702400)) (node (node (lf 5838675991) (lf 684626311150501904) (lf 5838675991) (lf 5838675991)) (node (lf 138551351525532) (lf 8265096208204882935862) (lf 138551351525532) (lf 138551351525532)) (node (lf 7449976939) (lf 115458653700116) (lf 7449976939) (lf 7449976939)) (lf 3359031)) (node (node (lf 1319055) (lf 9298140877041540218896) (lf 1319055) (lf 1319055)) (node (lf 892941) (lf 860277698176778252) (lf 892941) (lf 892941)) (node (lf 1990771) (lf 945863679390810160) (lf 1990771) (lf 1990771)) (lf 3506545))) (node (node (node (lf 1188963496839159814) (lf 981874339434151964) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 8633913991695749628042) (lf 8265006121918684200988) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1126021967331868874) (lf 14966882372) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 70926889558125)) (node (node (lf 82208726765350394861289480) (lf 1080966176089964602) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 2007189) (lf 1135026961187029036) (lf 2007189) (lf 2007189)) (node (lf 7852564517) (lf 8707628891700623392780) (lf 7852564517) (lf 7852564517)) (lf 3375377)) (node (node (lf 31337759285257) (lf 8264843985735028801552) (lf 31337759285257) (lf 31337759285257)) (node (lf 565315) (lf 8265096213702441074752) (lf 565315) (lf 565315)) (node (lf 1941613) (lf 1062939679261130788) (lf 1941613) (lf 1941613)) (lf 3506497)) (node (node (lf 6509830169) (lf 9297861658262689251352) (lf 6509830169) (lf 6509830169)) (node (lf 120410953392339) (lf 105013292957716) (lf 120410953392339) (lf 120410953392339)) (node (lf 2007157) (lf 13288128568) (lf 2007157) (lf 2007157)) (lf 3416479)))) (node (node (node (node (lf 1204363) (lf 837759150552727568) (lf 1204363) (lf 1204363)) (node (lf 1351843) (lf 7822239225953552613400) (lf 1351843) (lf 1351843)) (node (lf 5704818709) (lf 1062954526426628132) (lf 5704818709) (lf 5704818709)) (node (lf 2023543) (lf 129755928952906) (lf 2023543) (lf 2023543))) (node (node (lf 11476770955) (lf 117658683621420) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943850287122137102) (lf 927837185984806956) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8389402653) (lf 15839256684) (lf 8389402653) (lf 8389402653)) (lf 2056431)) (node (node (lf 12013707411) (lf 1008919577168183374) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023607) (lf 8855301942174068244526) (lf 66524816023607) (lf 66524816023607)) (node (lf 15638257831) (lf 8560199054298754662412) (lf 15638257831) (lf 15638257831)) (lf 3490079)) (node (node (lf 3959644171) (lf 7822203192758487072784) (lf 3959644171) (lf 3959644171)) (node (lf 13356277897) (lf 9150593983432754987092) (lf 13356277897) (lf 13356277897)) (node (lf 7449731119) (lf 891806189405732906) (lf 7449731119) (lf 7449731119)) (lf 3293523))) (node (node (node (lf 4630814725) (lf 1134996725959720976) (lf 4630814725) (lf 4630814725)) (node (lf 10847144912192639614982) (lf 8265123213309972791320) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16577650899) (lf 12818251824) (lf 16577650899) (lf 16577650899)) (lf 66528440295481)) (node (node (lf 86321394720901) (lf 878307492130979886) (lf 86321394720901) (lf 86321394720901)) (node (lf 35737416605713) (lf 1116992771199516716) (lf 35737416605713) (lf 35737416605713)) (node (lf 843877) (lf 8707628889501600137224) (lf 843877) (lf 843877)) (lf 8657969217)) (node (node (lf 10182981046451145187332) (lf 1135026963804553306) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 138001260109995) (lf 9150666020136072118318) (lf 138001260109995) (lf 138001260109995)) (node (lf 16712016103) (lf 945837291111579668) (lf 16712016103) (lf 16712016103)) (lf 3457325)) (node (node (lf 10537361549) (lf 8043645186436697161744) (lf 10537361549) (lf 10537361549)) (node (lf 1053955576127045770) (lf 860277697908342792) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13577380161132323242088) (lf 9003074050948594499626) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3195235))) (node (node (node (lf 9597689991) (lf 85766403620892) (lf 9597689991) (lf 9597689991)) (node (lf 15570600072) (lf 1080949679992438812) (lf 15570600072) (lf 15570600072)) (node (lf 16711852185) (lf 108864469516344) (lf 16711852185) (lf 16711852185)) (lf 8255135803)) (node (node (lf 9731956871) (lf 981891933365026870) (lf 9731956871) (lf 9731956871)) (node (lf 16308986035) (lf 1117005965339246636) (lf 16308986035) (lf 16308986035)) (node (lf 1925283) (lf 6272631652368769122316) (lf 1925283) (lf 1925283)) (lf 3285391)) (node (node (lf 10268893319) (lf 7822104113566684741648) (lf 10268893319) (lf 10268893319)) (node (lf 516143) (lf 8855401025763917086774) (lf 516143) (lf 516143)) (node (lf 8255266859) (lf 9002956945263654748180) (lf 8255266859) (lf 8255266859)) (lf 3211577)) (node (node (lf 1564827) (lf 9150666003643397701648) (lf 1564827) (lf 1564827)) (node (lf 12322920488879339945998) (lf 860285394758287372) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8255332403) (lf 13556596784) (lf 8255332403) (lf 8255332403)) (lf 3277173))) (node (node (node (lf 1122439) (lf 1080953531236483100) (lf 1122439) (lf 1122439)) (node (lf 24741897609229) (lf 8043735265026314502172) (lf 24741897609229) (lf 24741897609229)) (node (lf 9224371956382669815962) (lf 1098986074036666436) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 16980599021)) (node (node (lf 10035244966473436872712) (lf 927848738507571264) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 31339772796967) (lf 1117024657037197356) (lf 31339772796967) (lf 31339772796967)) (node (lf 15638241477) (lf 9395634188) (lf 15638241477) (lf 15638241477)) (lf 3522833)) (node (node (lf 10330428896601853558792) (lf 783705503087034384) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1614019) (lf 8855401031261475225664) (lf 1614019) (lf 1614019)) (node (lf 7584194605) (lf 129753378816036) (lf 7584194605) (lf 7584194605)) (lf 3195205)) (node (node (lf 10805813401) (lf 864774695634173976) (lf 10805813401) (lf 10805813401)) (node (lf 120410819158163) (lf 891817739512496148) (lf 120410819158163) (lf 120410819158163)) (node (lf 13724918087124272316500) (lf 15838576696) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3441023))))) (node (node (node (node (node (lf 155655) (lf 734170311808974864) (lf 155655) (lf 155655)) (node (lf 12953329817) (lf 1008889885857513496) (lf 12953329817) (lf 12953329817)) (node (lf 8929206034056162730178) (lf 1044940126843371540) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16980549875) (lf 8560199085085080240196) (lf 16980549875) (lf 16980549875))) (node (node (lf 10268844169) (lf 95668450738220) (lf 10268844169) (lf 10268844169)) (node (lf 59926672416781) (lf 8855419025868775440412) (lf 59926672416781) (lf 59926672416781)) (node (lf 745557) (lf 1098987173548294214) (lf 745557) (lf 745557)) (lf 1056891)) (node (node (lf 720655664502898824) (lf 981890282822516800) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 93694038668630720082395158) (lf 8264961095818015064110) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16443547845) (lf 909804095509299212) (lf 16443547845) (lf 16443547845)) (lf 3326229)) (node (node (lf 10268893321) (lf 954842291477250064) (lf 10268893321) (lf 10268893321)) (node (lf 11953940565910645915652) (lf 9298140903429819285568) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1135039063399416036) (lf 8707628905994274553894) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3211591))) (node (node (node (lf 7158066364012550996100) (lf 954870333050617872) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1315075282931302404) (lf 7822284261949826400280) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 14295916693) (lf 801734198536060970) (lf 14295916693) (lf 14295916693)) (node (lf 16712130803) (lf 134156257230956) (lf 16712130803) (lf 16712130803))) (node (node (lf 13624369291) (lf 123156241842220) (lf 13624369291) (lf 13624369291)) (node (lf 855780147877691534) (lf 1080959575597105196) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 794719) (lf 1062964973599031378) (lf 794719) (lf 794719)) (lf 1958079)) (node (node (lf 14161240211) (lf 1008922877850550356) (lf 14161240211) (lf 14161240211)) (node (lf 1405189058732695576) (lf 9150512897748741242926) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 15503777959) (lf 9003074034455920082956) (lf 15503777959) (lf 15503777959)) (lf 3260709)) (node (node (lf 12550627475) (lf 9297942718657935556624) (lf 12550627475) (lf 12550627475)) (node (lf 1613961) (lf 9150666042126304673878) (lf 1613961) (lf 1613961)) (node (lf 16175194287) (lf 1098971775351783466) (lf 16175194287) (lf 16175194287)) (lf 3359067))) (node (node (node (lf 10000375941) (lf 878297595049787416) (lf 10000375941) (lf 10000375941)) (node (lf 15503646887) (lf 9150593950447406153752) (lf 15503646887) (lf 15503646887)) (node (lf 1761493) (lf 115461539381296) (lf 1761493) (lf 1761493)) (lf 16712130805)) (node (node (lf 85771370446980) (lf 981880382318559267) (lf 85771370446980) (lf 85771370446980)) (node (lf 11216124835161333678124) (lf 1135009369000722476) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1892581) (lf 9127264264) (lf 1892581) (lf 1892581)) (lf 17249050817)) (node (node (lf 10268876933) (lf 1135030262339436640) (lf 10268876933) (lf 10268876933)) (node (lf 1532061) (lf 7822284278442500816950) (lf 1532061) (lf 1532061)) (node (lf 16712016101) (lf 107762072190996) (lf 16712016101) (lf 16712016101)) (lf 3178801)) (node (node (lf 720662262378037388) (lf 8265069165716397735952) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5033730061) (lf 891817738707189768) (lf 5033730061) (lf 5033730061)) (node (lf 13577380161132188991536) (lf 108856349229104) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 3342697))) (node (node (node (lf 11208417415) (lf 878304192388087836) (lf 11208417415) (lf 11208417415)) (node (lf 102816082649227) (lf 7822203199355556839452) (lf 102816082649227) (lf 102816082649227)) (node (lf 1117015867253227672) (lf 115461539381304) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 16846315739)) (node (node (lf 11745222791) (lf 1135007172595253302) (lf 11745222791) (lf 11745222791)) (node (lf 1466517) (lf 1135023662652096556) (lf 1466517) (lf 1466517)) (node (lf 7315726437) (lf 6272640659568023879692) (lf 7315726437) (lf 7315726437)) (lf 3178761)) (node (node (lf 12282159239) (lf 702640709660016656) (lf 12282159239) (lf 12282159239)) (node (lf 1581121) (lf 9298239977124063477814) (lf 1581121) (lf 1581121)) (node (lf 15906726059) (lf 8707628904894762926116) (lf 15906726059) (lf 15906726059)) (lf 3473723)) (node (node (lf 1318945) (lf 6715317487938654404632) (lf 1318945) (lf 1318945)) (node (lf 1071978770998018190) (lf 12818939916) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16443662515) (lf 1098993765584617520) (lf 16443662515) (lf 16443662515)) (lf 3449251)))) (node (node (node (node (lf 1204357) (lf 89619861700624) (lf 1204357) (lf 1204357)) (node (lf 15101075617) (lf 6715398552731947221016) (lf 15101075617) (lf 15101075617)) (node (lf 5704933445) (lf 860285396368900132) (lf 5704933445) (lf 5704933445)) (node (lf 16980582645) (lf 134153572876356) (lf 16980582645) (lf 16980582645))) (node (node (lf 2885787659) (lf 102265520603180) (lf 2885787659) (lf 2885787659)) (node (lf 11068532857727317475340) (lf 9150593952646429409308) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 745501) (lf 1062960575552520266) (lf 745501) (lf 745501)) (lf 974959)) (node (node (lf 87970662154376) (lf 1080969474624847936) (lf 87970662154376) (lf 87970662154376)) (node (lf 100617327796375) (lf 7084387489496965791790) (lf 100617327796375) (lf 100617327796375)) (node (lf 7449944167) (lf 1098955282677432332) (lf 7449944167) (lf 7449944167)) (lf 3473689)) (node (node (lf 10805780617) (lf 1080943082922672144) (lf 10805780617) (lf 10805780617)) (node (lf 1630279) (lf 9150666030031676768320) (lf 1630279) (lf 1630279)) (node (lf 138554371817700) (lf 108862791794726) (lf 138554371817700) (lf 138554371817700)) (lf 3440975))) (node (node (node (lf 2483101701) (lf 981891930814890000) (lf 2483101701) (lf 2483101701)) (node (lf 10773348923200854310916) (lf 9298023787849274884120) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 16443416725) (lf 891817740988891178) (lf 16443416725) (lf 16443416725)) (lf 16577880279)) (node (node (lf 24740957921293) (lf 131948912074796) (lf 24740957921293) (lf 24740957921293)) (node (lf 8781505959233624260750) (lf 864791188308672556) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1843423) (lf 1099008064269221996) (lf 1843423) (lf 1843423)) (lf 8658067569)) (node (node (lf 15944596496403) (lf 1008923977362178134) (lf 15944596496403) (lf 15944596496403)) (node (lf 11584834533905444192282) (lf 9150539919346505515054) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 13282196226605860044900) (lf 765693304271880212) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3211559)) (node (node (lf 14698373275) (lf 9150404794865009737744) (lf 14698373275) (lf 14698373275)) (node (lf 6107553867) (lf 9150666044325327929434) (lf 6107553867) (lf 6107553867)) (node (lf 16040911023) (lf 1062942977796014122) (lf 16040911023) (lf 16040911023)) (lf 3408225))) (node (node (node (lf 13221666949) (lf 954870333587488792) (lf 13221666949) (lf 13221666949)) (node (lf 15637733513) (lf 783712100156801052) (lf 15637733513) (lf 15637733513)) (node (lf 2040023) (lf 891817741525762098) (lf 2040023) (lf 2040023)) (lf 17249018089)) (node (node (lf 5301739535) (lf 1008913530592428078) (lf 5301739535) (lf 5301739535)) (node (lf 11289668611578869858322) (lf 981890277923356716) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1876131) (lf 129751499767816) (lf 1876131) (lf 1876131)) (lf 17248952545)) (node (node (lf 7822122132367603810436) (lf 1135039060579942512) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 2072769) (lf 8855301946572114755638) (lf 2072769) (lf 2072769)) (node (lf 1974505) (lf 108861583835156) (lf 1974505) (lf 1974505)) (lf 3277107)) (node (node (lf 86441664369572614215221262) (lf 9298113855443775946768) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 892997) (lf 1062954524547579912) (lf 892997) (lf 892997)) (node (lf 140753663541484) (lf 134148203675696) (lf 140753663541484) (lf 140753663541484)) (lf 3375473))) (node (node (node (lf 9739988966106397196292) (lf 878307490923020316) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1053944579064422562) (lf 7084369465202851627036) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 50033349713947) (lf 891820491177246788) (lf 50033349713947) (lf 50033349713947)) (lf 16846119099)) (node (node (lf 1187857) (lf 981886984287633466) (lf 1187857) (lf 1187857)) (node (lf 16443138197) (lf 1008926169741606956) (lf 16443138197) (lf 16443138197)) (node (lf 7852630117) (lf 765688906225369100) (lf 7852630117) (lf 7852630117)) (lf 3293449)) (node (node (lf 1253401) (lf 7084252365015470014480) (lf 1253401) (lf 1253401)) (node (lf 96718788228421268019740704) (lf 8855365002464456196160) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16846250155) (lf 1062939679261065252) (lf 16846250155) (lf 16846250155)) (lf 3408193)) (node (node (lf 6509830173) (lf 8264843990133075312664) (lf 6509830173) (lf 6509830173)) (node (lf 63227757764691) (lf 1098983321835044876) (lf 63227757764691) (lf 63227757764691)) (node (lf 16846315699) (lf 107764085456946) (lf 16846315699) (lf 16846315699)) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 878297594512916496) (lf 1204359) (lf 1204359)) (node (lf 319523) (lf 8855220865286147522584) (lf 319523) (lf 319523)) (node (lf 46734814781461) (lf 12819136548) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980549845) (lf 129755660517446) (lf 16980549845) (lf 16980549845))) (node (node (lf 5033517067) (lf 113260637044780) (lf 5033517067) (lf 5033517067)) (node (lf 61026049777679) (lf 819750793317302316) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510256157) (lf 15570821224) (lf 6510256157) (lf 6510256157)) (lf 2105583)) (node (node (lf 5570453523) (lf 1135012670153392192) (lf 5570453523) (lf 5570453523)) (node (lf 1107989974220062870) (lf 7896071250339426730030) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6912794663) (lf 8560181039900245147660) (lf 6912794663) (lf 6912794663)) (lf 3359007)) (node (node (lf 3959660571) (lf 6862972500923845558288) (lf 3959660571) (lf 3959660571)) (node (lf 13893165191) (lf 8265123246295321624660) (lf 13893165191) (lf 13893165191)) (node (lf 7584211047) (lf 801734195516145706) (lf 7584211047) (lf 7584211047)) (lf 3162451))) (node (node (node (lf 4630618117) (lf 1080971122617221136) (lf 4630618117) (lf 4630618117)) (node (lf 56628540203047) (lf 8855392002071987912728) (lf 56628540203047) (lf 56628540203047)) (node (lf 12618104422856248672278) (lf 1062954526829281322) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16577650871)) (node (node (lf 3020136461) (lf 138549404860460) (lf 3020136461) (lf 3020136461)) (node (lf 35737416622097) (lf 981884780365135916) (lf 35737416622097) (lf 35737416622097)) (node (lf 1843297) (lf 8707493781512778776584) (lf 1843297) (lf 1843297)) (lf 8658034785)) (node (node (lf 10182981046451145187346) (lf 1080983768276009050) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 16845856947) (lf 8855446057362144362542) (lf 16845856947) (lf 16845856947)) (node (lf 1621361844068098148) (lf 81367618945044) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3162411)) (node (node (lf 10477894764999764770828) (lf 7600923328666862616592) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 129206509461643) (lf 9298276037806919712880) (lf 129206509461643) (lf 129206509461643)) (node (lf 62129856946281) (lf 127554758180906) (lf 62129856946281) (lf 62129856946281)) (lf 3514795))) (node (node (node (lf 2617319431) (lf 1080971123154092056) (lf 2617319431) (lf 2617319431)) (node (lf 127554490237064) (lf 954848888547016732) (lf 127554490237064) (lf 127554490237064)) (node (lf 15101239449) (lf 1062954527366152242) (lf 15101239449) (lf 15101239449)) (lf 8389615723)) (node (node (lf 5301723143) (lf 837769597188259894) (lf 5301723143) (lf 5301723143)) (node (lf 12282388627) (lf 1135012667535654956) (lf 12282388627) (lf 12282388627)) (node (lf 1892515) (lf 8559955859918876213260) (lf 1892515) (lf 1892515)) (lf 3162371)) (node (node (lf 3691175955) (lf 6420151563962208682000) (lf 3691175955) (lf 3691175955)) (node (lf 532543) (lf 8855392018564662329398) (lf 532543) (lf 532543)) (node (lf 7315742795) (lf 127553281785876) (lf 7315742795) (lf 7315742795)) (lf 3424567)) (node (node (lf 1564833) (lf 8855446040869469945872) (lf 1564833) (lf 1564833)) (node (lf 1695823) (lf 860280996711710732) (lf 1695823) (lf 1695823)) (node (lf 8255348851) (lf 1098986069003108400) (lf 8255348851) (lf 8255348851)) (lf 3539313))) (node (node (node (lf 1188963496839159812) (lf 981891931620196380) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 26941055131685) (lf 8855301932278463594524) (lf 26941055131685) (lf 26941055131685)) (node (lf 999919527894007962) (lf 945863686705791044) (lf 999919527894007962) (lf 999919527894007962)) (lf 8389566573)) (node (node (lf 10035172900632860393480) (lf 1116994973108994106) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16443023509) (lf 1080987063388209196) (lf 16443023509) (lf 16443023509)) (node (lf 6778560549) (lf 76969572433932) (lf 6778560549) (lf 6778560549)) (lf 3440913)) (node (node (lf 84626873552489231146975240) (lf 8855139796094808195088) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 581699) (lf 8855392024062220468288) (lf 581699) (lf 581699)) (node (lf 7584194667) (lf 107763145932836) (lf 7584194667) (lf 7584194667)) (lf 3522881)) (node (node (lf 4362346513) (lf 783709901133545496) (lf 4362346513) (lf 4362346513)) (node (lf 133605092925651) (lf 860285395295158292) (lf 133605092925651) (lf 133605092925651)) (node (lf 66528306159701) (lf 13556596792) (lf 66528306159701) (lf 66528306159701)) (lf 3359103)))) (node (node (node (node (lf 1335435) (lf 878304191582781456) (lf 1335435) (lf 1335435)) (node (lf 1368227) (lf 8043600154838469885976) (lf 1368227) (lf 1368227)) (node (lf 7852433429) (lf 1098983323445657636) (lf 7852433429) (lf 7852433429)) (node (lf 8121147479) (lf 134153975529546) (lf 8121147479) (lf 8121147479))) (node (node (lf 13624254603) (lf 117660831105068) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943849737030778894) (lf 954858784151683116) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1024085) (lf 15838576735) (lf 1024085) (lf 1024085)) (lf 2056383)) (node (node (lf 14161191059) (lf 1080977171206242382) (lf 14161191059) (lf 14161191059)) (node (lf 66524279136281) (lf 9150449847353957941294) (lf 66524279136281) (lf 66524279136281)) (node (lf 16040911047) (lf 127552744914956) (lf 16040911047) (lf 16040911047)) (lf 3522847)) (node (node (lf 6107389979) (lf 8043564121643404345360) (lf 6107389979) (lf 6107389979)) (node (lf 1908935) (lf 9298167936022699835476) (lf 1908935) (lf 1908935)) (node (lf 110620845065368920025317422) (lf 11408900138) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3342675))) (node (node (node (lf 9463472261) (lf 1135014318145765392) (lf 9463472261) (lf 9463472261)) (node (lf 12282355879) (lf 8855419023669752184856) (lf 12282355879) (lf 12282355879)) (node (lf 14430134423) (lf 107764957872176) (lf 14430134423) (lf 14430134423)) (lf 66528306077753)) (node (node (lf 702640716170477700) (lf 927848737299611694) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 62126769446957) (lf 1135007169977434156) (lf 62126769446957) (lf 62126769446957)) (node (lf 942181) (lf 74770549178376) (lf 942181) (lf 942181)) (lf 8657838145)) (node (node (lf 10268876947) (lf 1135026965952036954) (lf 10268876947) (lf 10268876947)) (node (lf 9224227823600260169882) (lf 9298239972726016966702) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1908967) (lf 1044916484390125588) (lf 1908967) (lf 1908967)) (lf 3359023)) (node (node (lf 88521223348365) (lf 8265006115321614434320) (lf 88521223348365) (lf 88521223348365)) (node (lf 1053962173196812426) (lf 860280996443275272) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 111225898279995991999184944) (lf 97860293378096) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3342691))) (node (node (node (lf 10134560903) (lf 107212853051420) (lf 10134560903) (lf 10134560903)) (node (lf 1400875) (lf 1116978477548273692) (lf 1400875) (lf 1400875)) (node (lf 2040033) (lf 111063492804664) (lf 2040033) (lf 2040033)) (lf 16980599027)) (node (node (lf 11745239183) (lf 1008906383028650038) (lf 11745239183) (lf 11745239183)) (node (lf 133603213631667) (lf 963886874261880876) (lf 133603213631667) (lf 133603213631667)) (node (lf 1990851) (lf 738667307924226060) (lf 1990851) (lf 1990851)) (lf 3293443)) (node (node (lf 12282175639) (lf 8264825971336519286800) (lf 12282175639) (lf 12282175639)) (node (lf 1581247) (lf 9150566945342316298294) (lf 1581247) (lf 1581247)) (node (lf 7181262891) (lf 6272640672762163413028) (lf 7181262891) (lf 7181262891)) (lf 3277113)) (node (node (lf 1237135) (lf 9298239956233342550032) (lf 1237135) (lf 1237135)) (node (lf 12322920488879339913230) (lf 105012756152332) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7718199347) (lf 14093533232) (lf 7718199347) (lf 7718199347)) (lf 3309941))) (node (node (node (lf 9731907717) (lf 1080971123422527516) (lf 9731907717) (lf 9731907717)) (node (lf 59926403964965) (lf 8265096193911231774748) (lf 59926403964965) (lf 59926403964965)) (node (lf 6510305365) (lf 909835989198389318) (lf 6510305365) (lf 6510305365)) (lf 141304224719085)) (node (node (lf 10035244966473436856328) (lf 954868679756480547) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 31339772796951) (lf 1135039055815114796) (lf 31339772796951) (lf 31339772796951)) (node (lf 15638241445) (lf 1044912086343614476) (lf 15638241445) (lf 15638241445)) (lf 3178773)) (node (node (lf 10330428900450345598984) (lf 819734300642869264) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1630403) (lf 9298122889031309770816) (lf 1630403) (lf 1630403)) (node (lf 8389500973) (lf 134151425392676) (lf 8389500973) (lf 8389500973)) (lf 3260741)) (node (node (lf 10805813393) (lf 927825091356885016) (lf 10805813393) (lf 10805813393)) (node (lf 133604958691475) (lf 909832138022010900) (lf 133604958691475) (lf 133604958691475)) (node (lf 13724936101522781798484) (lf 16375513144) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3473791))))))
set_option maxRecDepth 524288 in
private def p26859 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d6a37ec7790df9073e3db81ce8e2b1edc38a47938f6e1e4a3b5c7b70f511bee3db86fa8e231edc38840098ed60022395c76b0e551bc63b586f08ea71dac3a946df8f561b7a379c7ab0de51e763d5879c8fa31f4c3e847918fa61e423a1c7d30e851cf63e9873c8f471f9c3d147dd8fea1fca3b1c7f50ec51cee3fa873a8f771fe43dd46e38ff21b8a3d3c7f90f4d1e863fc87a08f1b1fe43c647618ff21d823aac7f90ea91f363e687dc8ebf1f343af47498fc21d222cfc7ef0b3d1d763f7875c8e3f1fb438f46d78fda1b5a3cbc7ed0f2d1a463ff86908f971fec34847bf90021a423dec7fd0d211eee3fb86908b3f1f2c2cf44c58f7a131238fc7bb09891c763df84c4839f1c740e7471b8e36073a38cc71f039d1c5e38c81ce8dc71c5c0e740098dc6002236fc6df00111b5e36b8008865f0d64197433186b20cc2199c359066511ce2548472886f12ac21b4439895610e21edc4ad07b50f7e25683de87e70dec1f94ee386fa3b8a76fc4b11dbd1b8625886e086e3083c1b84ec786fa3b1a765c2211d9539c635f8e709d2b0e0474a4e9787023a5a73ec3811cf939b61ac8e6c9d1b0e047464e6186ee398273dc4b11cf539261b28e4885530d9415442af86ca0aba1f4c4b507d109b6110826c84e30884138426f844209ba23ac4b108e90e361be838c87830e041e043bb87020eea1dcc38107710f8e25a83e287c312d41f043e7896a0f9a189c36306250c5e1b1831686330d8c18c44078706101a19fc361067d092610f824884e70884139440b8706102a221c4b308850c461b18310862b0d8c18a42e384460b8a13ac22104e90e661bf8398877b0e041de43bf87020efa23ec4b108f911e6258847888ef12c423b447b896211ea716c3811c5912ee25784ba9dbb0dfc76e4ec587063b1275cc2211d7106261b181888863013c2184ea382260b44751813a9def05ec77ac7b10e1b1f9c3864ef380760e1a3d2c7b70f491d5e3f387569de3037c777c20502193bb62fe8eeb870e1e043ef4ee982263b3a773c7050fbd3b96292851d0ca13b8e281838c9dc3160c2c284e29dbf06b43704edd80d2149c1cc4edb81ce038c013438786ea0e1a204c383081112e625384b89db3168c2d084e29daf0d8c0af83109dab1ec43f2c7e70fc93b4e5bb8b7d07da2e0a768c6950d361a12767c375007604e47578386881317c42044de79bae350420b8de6881304a42044ecd8d8639ac29084e29d970e042b884e29d9307440ec81909d8f01441c64ec5896212cc20345218a4a148435442d184360b42761c1fd03213b061c1811f081139ae3618e6a9d7f0e0c2044ebd8a26016429980730f8a1bbe3d586ee9d77033414e4eb98ae202a413942ad86ca0ab275bc4eb0a653ad615486d38b5e16ac27143718da60dc2759c4eb070d3ac610e831504911e063d587809ca3045401c84191ca2393c09c47058f561c12757c7830e0f1dac3834ead89f214747484eab8b360d7415d80cd05353aa62cd857b0b853a9e359836a9d4b1cdc3904ea38e961bfa750ce910d821aa274fc20d01913a7604b82628e971fb43a5410f8afa15e457d4109821e0754084430986b60c2274dc6e90ef939c61ab8e709d330dfc03280eb073136ae10c821b1b553a5e04f83ba9d2b06940d183ba9d2712cc0b280270342079239fc7f90e7d1e163c2878c9d23198432f84e29d1f082c064c0df02190316062800d01913a3604f83bc9d17378c1e28ddc9d130d7c36683709d0f3a1c7068e7f1c093a1e74383c7078a3482743ce1d07a6346a742c56d077a0ee400f866709c53a0e6648ccf078a332a740c35f06e139fe1e683c51a210f9625a80eb07c939f604f83be9cf7199c1fd84789cf339e470683d11a4139e61e783d51a2139de27c8e758aca162a739c7750f6b1edc3da4e7183f60dba737c0471c8a009a736c65d033e0cc2735c5a10d5139a610783709ccf037c10581049ccb1084089813a9cc713b41164e618a2e016c1c94e5f845639760388e5b8e461ba63f786e89cb30854390822c9caf1e843fc8708845f085401a8289045d395605f81b9037e07923e4c7e10f91040e0e18103017d1b7636e87dd0bfd062631b816b0629060e0c4818303c9394e20c81150275394627a822e9c9f1c9c381c7cd0e05393638887b70fd1173e2d285ce9c9707540e982ad0d420c5a724c5a70559391e1ad81530c420c2c32287550ff21f8a370c66308f1193e04e80be8c93192432786a88ba70e0437045cd8b9a1a5c2e946e18ae202a41de46db89d21ba437786db0dc21f6c3e285fd098614ca722c11b023207921f2c5b107c90aae1b282aa9c87057c0c84e41896a0f9239ac2f11a751b9637287348f171eac3c547858ff21f3a36cc6d90f0938fe3c287ed0f8110c61be84308e6f1fb439b416182c207923cdc6dd0f3538f628983908f8714cc3c3c6db0f851d3e36e874e8e9b1b6c3c3472f8e5e1fbc3a644318a0e10c41c642a786ca0a9a396c7ed0e5938ee28a85328df31ecc2c8c7d30df105960b28169004d16362c884c90b1938e60b38163004d38de0ae815b004d38d633181a508f138ce06682b701f938c62e784f90ba10db61ab836c80ff01e403f80269c5f35bc67582891b4935be142828304ee33d266fccdf1ade0a046b04e2d834606941df422b842a08aa715c06300ce0792714c1fb06d5) (q (ReplayFast.packedGroup 6 0xe32818c015018140be0e280c0a05b10841c3502b86c60d941af8b03063e2842814c35314a5409e2f2861aa04b0d841b19023825217c417150218aca161a80fcb8f063e2d3a80ec2f30ca1406e1b08365202140660ba8ebca02f0d8c1af901595aa0c6c55e501386c20d947ae4ee782723b9c2fe50038a06400a808c09d04d9403e09c8e4f0fa5403628980590725402e01c81391c9e08b2804c5131d6d401e283842b200540163e68726a00701141c650018bb617f27d2c59b1f493ffe1ac86590f753ff63aa876c9ff71af40fb82c31e113fe6110821f05513fde3688e9c8bdf1b242a685ca8bd717bc2f54ff58072089a7f9c6cf1dd93fc630286130da5167606c859c9fdf1a5435085ca9fdb187c0aa84389f4307e40678fa109713fae01784f500e6396c1164fe9835e19bc23c4fe781b603740134fe5832e19641984f7d83f23df27f1c62502b20c2a7f0c20b1d113f7e1308f609fbb055430f84369fb70d340634fd989ee0e1a3adc4b91fa61d6c3dc4fd79c72009c16b83149cdf02741108e6e9f9b0274063410f9f9a043c57b4fc1863e3f027eacabb1fa70c7c0a9862106153f467e88cf7050a33827e8c289050e35a27e7cd0d050635d27e6c10f0afe2ed27e5c16b088527d624189f49f93187c3214fc782a6055455a4fc182a63f02093c12702460792545c499093612045454fc5941a15e45044fc38afe15f45264a838932126c2498a829f831adc77ac1f51de93efe34b8e809f7b002c00a80c6872f03a42d283969f771a4c334866d1c62138a782c1fb0eda3c127dcc5b101d60f9a7cbc1591f2d3ede1308f229f6b07047224fb3813a3e4e2b382708e7307ec782428d84c20a3439c873d0e7e1dcc14d868906d93d9e32e8f928d5f07ac35780b11ecd1c6e38d80fa9f6307e437cc6f901f93ebe01f80be9f5b129c0aa8ea709713eae02b823c9f3316c47cc4fa9854e077c18c4fa78ade09ca7d2c2bb0b853e8e0b183109f430f747cfc7910f653e7676d82ac9f370e0c1c084769f3303ac1564f9384c23aac7c983329f2f18941844f9587ca3ae47544f8f9d021a5434b8f8e9f271d8c3a04f9186b21d84371833102a20b2c18a44c58f0e13127c6c23f05520a9c3508f8c9f1f08fc1568f8d83be0c5a754c0eb1d513e2e0358f89846a3e1e294825a9f0b02240864f5f84063d7a7c1c04b1dc53e060ed810c9d173a2c6e94f7f8f461ec2759ceb307b90e5e1cb83e69efb033c07d4f4b9e960e1a7b3c5791ecd3dee3678f3c9ef3153c2d28f569eef1e843d684b89d2702f47494f6f8342068c013471b8b221c6a67dc59b019a1eb43d9873f0b221f447558f6f01f533e667c83c319f53dd63c683dc8c5f18bc3544f73875e16762ce83dc8bd717ac3544f718b3a0a6a7b7c2810b853db62998f6b8f0e1c8a7b4c3d1079637427b3c0cd0b361bf27b2c6b306d93ace75980fa9ec7033415b80fa9ec3065c32c83329ebf1b3c25d4f5d8ace09ba7adc28319e13d660fd86bf0971058625981609eaf1b442e84f5583ee0af40598f089c9308fc18b81df1c913d4e13083329e371b1478d4ef589723bd40bf4f51815e3d227a7c2a7055a16ac1394f4d80d604327a5c72b0f051be637c84b89e930b04066826101f63aac7a3c73f0de93d1604282051e6e3d0e0ef81909e830dac75d817e9e7f19bc23e4f3d8a9e1742793c0891e4d3cee0448e8e9e7318940ac84389e6f021410281049e6b057c18a4f018b323c02799cce319e209dc67e4f31856e03347844f2f808e0302784c36d1e1203ea170c669034e0b8419f4f2d8b360ae47964e9f81123a7a796cf111df2170a731c54f1cc53cae04481089e53153c2e64f2781c20432792c28919e13c8e0cf865d06653c860af83169e3f021c77743a381c20f9c2e883a302193c760aa817e9e37080c25d4f19834a11ea78bc59907b9041e0ed81069e2b07e42cc8ecd9d9a170a789c6591002166c13081cd8f9e1cfc3b081cd0535171e199825f055517062e386890b813c460f68f0a9e1f3c14786c7750f6a12e2785c6bd06d93c2637d87749e0f037c1554f058d7e0db2781c0df1d593c0606783dc9dff027c0634efd8cc611ea77dc68706d93be63bb87d69ddb083425d4ecd9d6a12e275dc7110ee907360e683329d6b1ed43ea4eb38f1a1bd2756c5a705553aa62d882aa86e30d7c1b84ea78dc61eb202fc3990755017602e805f03c93a761038e809d0b073c3df46fd81f6170c37e87d69cd716941f34e6989e63bb2732c0cf01f9398e2d285d09cbf105469c4e558c9e02fc07182a69ca3169c1544e4b843e3b32723c4f31cb138f60238e549c670d9475a4e29805e397a400c6af1d511ffe18f8e468ffb00c475947fb8cc239aa3fcc35d1d751fde10f8eac8feb0d5c75347f3842a39423f7c55f1d391fb60eb8e4a8fcf1b3c73447e186ee38f23e9c2151cc5040e01f81028f6f0e0474247ab80763992167c21b059d089e10a822686df0d5c1b7429b86ba0a6a132c21904c9098e10c82628f5307dc719439386ee0e4a185c35b061508f610b823c8473085c11c423b842e08ea14ec35d05390a661ae8298861b0d6c186430786b60c1a14fc35d053d08b610a822c8453085411442d384360b4a3bcc3571c510dae1ab836a86d30d5c1b4439186ee0e421eec4ad07b91c663bc87188eef1de43bb475b8ef2) (ReplayFast.packedGroup 6 0xc7c1908aae87df0d941af82bd056640ac58f43d9806231043cf817505e22fd21bccc5d187a2f7c02c837887270bcc1258bd10f320f6412588c71d6e1f143c0838708420e4a1ecc24b00760e4e1788bba80531bc43e3824b005200c401d88c717760bdc3cc8eb68053306c125903b04660bcc3788783070e00a46438421012f0bc45fe40298de21e0c1c38029081a1f1c37386d906ea144c80485310c7e1e642da8c391896016410c85b907262f2c21a8bed0b16157c04b84d90e3e1b5c1f7811107b100a63e3837518da317461480290a26402410c85310bee16d438e85530b152fb628990090a6218fc2da8e7519212f2e6578bcb190900a66358c5d0a2600a25e6c52f18f230c461a824b179a00c462a824b18d22fb481d8c83179a0164038807301de05d406281c5180d315e268858e98ab092c5e680310de21e0c1c3841b083a32b417b8c0697db31245e681e103c6075c1b1835f17da041413c80f3130625fc18d895505e20642618c275191a404c1e28caa98370d841b1836504de40d4136452f8a5e31e427982f3195914be27584e909fb0bcc63e40458012011427e84ed09d6304227ecc7909ee306a022c045192d0e2635386990ba101166118009182e011434c86a309fa18ec32885010c1e0e2401e822d0dfa1c8c3c3852f178f01ac12e452fa0760d8c1b288c7178e14bc03085b50492161e268858689fb308c0048c17008a30c462b8375007a08b4394878109fa106c3fe44fd808a305c01e822d0e461e1c1b18365118e13f40308249098e134462a853098af002462b8229202630b413b8c3e98af1c8c3c38c232076002463785130a6618fc62d4c558b6a162a618cc230012305c0228c31081a31542c0c03d0b0131560048c7d0a02185c1c4cc2320760024637851307121c8c3c385310b6a16321c4c36306ca08b40178bc50b1e01841c44c318012305c61887c70e5608b401e803918fa0bd45fd4c319846002481d8c3118de144c2988c230012011463e8c518b6a1a0c61bc5010c3613642c34c319846305c81d803d045a1ca43c083871862321c20e82f517f930c628985311846002402285b506c60d9412e806104922ffe26384d10b152f9e1b08363023a0b8a5f2c1551f922f3e726817a979718fc8044bc385ea307a5e0c5651d191f262108ee88dfb00f437e822c8f3f0164039479997a218fc5e1437981e601c2022c04506f231e46088c7b207631bc2898c3f18b60a142dc863f04523dac2974379808a1e6464b8379183a00f4635822d0c7e1bf6391878720110de664b8379182d16067a5822c86f300f410a851306ea08b472387290e461e043c38387201214c42fb85770e3d011681d836106c601142c0879f0dfa005c03082e30bce31f46438bd1183e32bc01883788dfb1e7c3e486fc977f01640ba80728f930d841b183650492134c171811d204a0f3c60e8ca7181200f43e984171e951e7e81d8c4d189e303c62b803d0fa6144c39187870a6216e461d46fd98fa0ba46264581995a0ba462a4045992e0d8c1b286fd0f3e231c5e08c7d178a31ec0308c3f18b6092414285b9098e134426982290e421c94391874b0f921e1c297863b0b021034212842f18ee2fec2ef81170072011418f82d08b0331ec30d8671177e16042ac8c2c97830f3c64e4bbf86c20d941374029805230f2463d03b06c60d942868513049201845e3479f98220f3c60e4799a076320237ec06b09fb40ec1d5438989a209221bcc3d3078a1f4c28980590e421ca439186d90dde1e1c3f0807300e214c40f880cf0b7216dc759427586c20d942b880a904e900a62dc85308013308c81d836106c60d9400484c709ca1324265850b09fa141c281824900a6005400b806104ea0b8c014838906f2321c6568c59183e32bc61c83770a26086c017855904fe08ac39086d90e3e0e4c2ef843507b33afc654437986c20d8c171836504ea0de46278c0f18aa309462b83770a260854017855904fe08ac39086d90e3e0e4c2ec8bfe86f3320464b83770bb6086c1b0836504ea144c1ec86d90e3e0de43f08c3707ae155c1de8c3087b31c8460b802f0fa50de628983770db21c7c3f0855f0ab20f5c1de8c8e80532f445e78bc7179a2ef45df8bc10ab20ddc289821504fe176c38f872104510026611802906f20e9c00443b189da3db43e9417389ea08b2004d03b19022f2c02c837703c61a9c1f38be7081a0d941d28423085a10ac81e8c97192630046518e970a2604542ec802d09d2322423583c907e61e7c3cc86f10e9a1e1c03980710fc214c42998173019e0ec41ec86b500121bf415d88c686f3308c1bc802897af396c1154bc9895a03640e7495992b20c744ad4379a0761a9c0f1903d07ce40dc1e58c88808b044c8074029a0760d8435381e306c60d94763838d001600340078029009e0114025824909a2134c286853f04ea0de41f383bc86f30d841b182e317ae2f241bc809118022f2c6408c1700b20d841b182e3042a2f9436c86d7072604540898bff886a3afc6294be58dce1c8403880b31fe92f265ff8c7f18622f2460a8c5106ee086413e808f00b2044c81f8ff497af2fb45e98be317ba2f945dc8bd517ae0ddc10d811300b2025c3e9903f8dbe1ca281ec69f03ba108c23c503b86c60d9481cc52700d2092281bc36306ca0ee41dd903589a200541245033881a))) (q (q (ReplayFast.packedGroup 6 0xc6c5234c818d6e3f2263fc4e90c7e406263bc5db05a131ce35b81f51eee3f72637c33506292efe0168bbe98d7089412e4c67838a3cba62fc35301893176155824898b300ec1c3877b0e96044c1688fd31d9d315e802822c842b08543a9871f0006396262ac72d0dcd313e26c84cb0b1d310604e8270987310ac7c14c3582f63aec1b54c0d884a3032618c03509da0a0c1154c2f8a163b1a614c3ed15e1308e2b38272983f033c7d84c1d809e3b8a60cc5670b11305676a86448dbb1b743bf40d7898e315a069c0d301ae1b5a524c7dd0cf1290e18a831705b228f612384e293db27b45248a3d093a290a524c48509222922609c0d91ee1303e75a85c4981b17947624c0b896212d4604c5650771301e7b48cf88bbb177432c82d293eb087c10e825493db27b44fa89ee86f3049c1bc410783a2041a602c05b04751e763ce875098030e9412e4bfd8cc611d25fcc5670b1d2fde2b3858a97e715941de4bf18ae20efa5f7c1a508f92f7e28a805704752f76289805907212f2e2898532977318dc7e5452f803a031a0eec1dd0a5e305c5dc8aa389ee2a8a5dcc4f7007a10347a541dd982e01bc0ee80088a5f305c0378009177207766268be117f6406c01c8113185a2f2c29781dc97a70074061423989ea176c11682d10e961c820eec1dd0e4208b425f84bd05a21cbc11c41dd8e5a1d2c0ee4bcb80de313400482fd18b52ee660b806f001200f427b8bcb17ba2f4c0898bb917bd2f8e7b286e30ed92ee617e822d0e421cb43a582d1098608f402b805b17720e845f14bcb8b022f2c20e8bf6979716045f78bcb083a106c2078c071816301427d85e50c9a186c34183cf18112f2e20e80090a2a13dc01e8bf905fa08b4390872d179608e25f7d01b083a2fca2c0c4f70b012f9e08b8be697db13dc01e822a97cf177c1f94bd597921efa5e8d01b18592f362b2858e97970a545fa4bc38d72190c1b7879b8eee1faa3a9c2d30e3b1d4c38e46e58d720dba33bc4c909b2186a2afc6e50f05077611c809189860b42037c1dd05ca01bc1748c1e80df077481282e50abe2f54608809117ce2fc41b0836305c6044460c84150bb219dc2ff803b00de1dfc1c3406f80761c0c3cd806f027519de01d84151dd502468128c19082a176426c8677183a02445e185ff0fb21e5c1f984691cfa11ac60a4bc389b2132c338858e977b1b5c37f46778cee02460488bbc8cef19dc5dec2e717e119de26c9025183210542ec8bbd0fbe19dc2ff4bbd8bb2105c3ce83f308d20f1473e8c14977705d4767455f83ba157c27982e51821157e0ee82e905ca307a0eec1dd09ee13d42af4aa3807a08b2463c01501851e26007801d01810776639803d05ce40943c48c0517a60ba460584150bb208b43938bf50f9a17fc004869f03ba0d9480d847917e6123414a827715451e26639803d204a08b43948781205a160420b82e919511cae20a8c668de718fc2fe455f85d231f2297c295187d13f600e82e287df0acc15e8b1c87b3144c29842278bca3afa05cc1151ca617fc037c49107e5014e18d897e80530c6c54b400998460024014824d049e01bc05c822700a600f40188bbc80a709345e18c4309ee014c1164275838a031a029c7290f021bbc1b183650a3a0924029827500e6093c1ec4275849e09d41ecc2f517a109d60b7836306ca1474124801700a6002c17a8071070e03cc2068bef038a053a113c0b900de0bd463e40b998c20d8c1b2851d0492014c127824d017230445e28c3f17f600bc0ba80730dd21c8c1138277183630b205cc0b9180200f427b822d0e521e0420e83868173093c126903b18262ef45f8803102ea1e7c37687030122107409c4091822604546079025183101be630836306ca1474124801500a6002c127824d2076024403784f30172304c5de8bf1006205d4210879f1d360e1a05cc275017205d4600427589e600f411687290dde01cc05ccbbb08420f62037cc11178a30fc5fd84f5005e05d411687290dde01bc07780f301862f82048cc6106c60d9428e8249049e09341f78c1109ea2f14017822d0e4e1f3439486ef002e0054029800b012202e403780ef205d02e627a80b9038a05bc0a7840d02de0d8c1af814f084e31dc2ec85fd063e0c8453740b982de06cc0a7840d084e31dc2ec84a50bfd024627a8bc5005e08b439387cd0e521bcc3778c3f002e014c00581e303ae2f84082828301e601bc0b784fd012202e40d984a5029e17fc21385d918ed02460478091185a09d463844fd802e002c206814f06a6127c4c943ef86c60d9428e8249002a014c005824f049a106c27983d900620e1c1c9878301de1cac817822d181a03cc5ea43d989e616045de439380620e1c74d8070808b13cc2c040298012308c014804486f3109475f40978dba1e22014cbcd0a5e092c81d802918de2f1404b87c50dde30fc62d83ef005a0bc45fd4097a07631bc2898c5b0a5e14cc31f84fc805340ec1b1836500520e4c0188231012e31741bc805900e203bc06180c5002a027c1248c5f098e13441e28c6b06a6163a04bd03b00520e4c118803106ea306c1b0836306ca0f641f78c2f0432025c039807700a603bc079824917c6134c28680c305e6007404f8c8705c631fc31f8c4f0abe3adc262c5db0989025e0ba809687df1a6435180590f3e01c480e816f06c60d7c1f790170f33) (ReplayFast.packedGroup 6 0x1306174903a873b0e8470b40f18a96132427284c70b660a4c85480f10b72098c1518d1f045e1c8439b8eb31b6d098e2728d1f045e1c8439b872d1d66364c6db8c050ba6385470d839d1cfd03c626484c70b660a4c2a5869706160d9c11284e50b2609541b88e810546079c690803504561c8439287230e6e1d243c382c501e2388c8588c9f193636e42dd808f0fde098c260855d0a6618f43df87b50f2612e41ee8ad88aaf174c743430b8616144614282831a410c2e85483a70a9625f42d8829309ca0c2c01a822b0e421cdc28885b91d660f341e98e070ba636ca288c3a112fa152c18584e5006a0a4c864822b0e421cb470b8e2304763652185c54b12fa16c414984c909ca34842dc85111a261c8439b8577078a0c2c68e85d319e51446115822f007a344a185ceb30fde098c82c8d1c860f08bc7528eb2842b2b2416189848393428c7a28215050a09dc0e4821507de3d1413b82850a96089412b82a31b71072601f81c9018508567a290b3218e2b4c4c782b72196263c55385b115b6033c25681f706ae022c50488af007e01ac2a580ad09ca164c061809d20ae03dc11a823f0dee1bd455d87570f1a054c18d830b07ba1b8c1838dfb1b5a1444311855706520852865c98f056e2a9c0458a09007e030c82b823f1bfa0c6c55d50c792fa022c01f854b0186431c82b50c98116152c863d0b1218b25f411f909f20a20c7c834903ea1673d14854c225211d301628b8c04a13f2abc161897e98ab00bc62a504983da1fd20e4c09d1b71060619a82f882fb06040e4817c9ffb3b7474c82a69e8b1a5c7fe90b3213e3a040e98233209233948548c6f8992131c350806105463d146378248a0931a5c824509fa16602247fe909f046633941f782a32153152c12a509f9ffa42cc854854b213d430e15f82c11371430615f82c11385427e84f8254a17f09ec6b150a98112092c1f7803f215200fc7b982a69e831ae40a98f40a17b1ae47a050bb967a0acc4ee50b985ca0c5285bd0b71a1a09e46d750b7850e09ec67750499d02410482450b59bfa09ec6d650b38a9608cc12e43ef87de0afc16082b5133142c66fe85b91bf542be5c48a77090a2e0a850c347018d33968508ce49e8307cc7a0423b80b608ea843c09b210d42b604f80c2a157277415e8b8ea153038c06150a79afa0a1c671509f8992427a852c1af067d359e02580c699cb359c13c8ce4a0af038c82b50a3869a031265cc27b19714286143827b19b9427e6be909d050e0a8c6208ce2a0eb1ae40f99074a13b35f413d8d64a0c3076c83082a693472e241588b3687df0fbc4e082b11345426e0168c54a13338942dc8e26a12f1b9c03850659ab216e46ab4ffd8d2e08cc832908f0a9602240458255131e28247fe909595a60dc47408af70402424e52e834f2123127457f4ffd83e20adc553823f15760c6c8348afd0d723ff47ea508f8a960972846c62102a63a12845c6b703ea12e2818c00b20613b8e29486448abf157c7715089838a0312843c1bd017d39867ff87e28f171ccc3c58e60a10b0f341ee5083813606f4063508192aa0aec4fb507f952e0aec4bf507d889a2b3283dc97d010a41e64fe82b913ed41de02c8392a0d741ac56a50759fa63ff67fe836aa0e72b941908acaa0e32b5415c831b155208fc55e506f863a27e2836d03f010a282a835c2b9155141a634b86a10c22152432850679e762552832c2330a96417682e8d7aa0c71f8c3f587550eee0c2c0e4836aa0c30ce40528f4ea0bf0ce4139505d8b7235f282dc1f32085416604683bca0af0274153505583fe083452d50539dee12e2828c9fd058625527eac235047e3f52827c45315c541360fd9042a097117c57b504984020312823c98705862b2a822c1df0209410e35f8f0d0ef141061058e80a07f2b5481ec2c3132140ee6fe863f1c4d40de4c8903585762aa2817caab0576264a4bec97d05760ae44c1497d95360b0c4be502b95ae40a61618992a03b05ac11f8316a02f022c12e500f847e3c82802c6210c893f2e76a84b89f77037c15345bd8f661f442de4fb1931e3eb615b8aa69eef037c0ff810c9ee702740614bbd949e0ae4529413b977a04ea62ac05717be31540384f71807e030a7b5c03b0842176c7344f6982aa3bd2169c5db02260b4a7b2c72d17bd3d8e0ff810498ef044c63b4f45854609ba606c4eb17750de66068378851b0ac41464f318d3a3eea796c1f51f5933ee1608cfa9e1307dc78446f389d21bca37ec4eb0df93bae35e8f2c995707dc79845198a3232aa774c03904593b8e2758ef29d9f0d3c8144bc986ba2f22763c0d91ee53b160fb8f6290030ad44004eb385023aca71ac6d11d01329e0b38ca68ffb0dd43fe47ef84321fba3f3c35f0fcd1de635f87789b2312c471a4d8f8a62144c28a8d911b1e0e741e38d8c9d6b00440098ed89d67023c2ac82629ceb3d3c1364e5b8c420c2272cc25309fe096a726c09d01320aaa723c3f519f3069423c4caf8d421a742f98ed8995b07640e981c69957158427c84e2994f091418b4ca383fe03740f2423b8a2a08ea64ec4b501c2079264bc1f302f5149e10f837f0a4e3a42649c5a909c53246067859907bd323e04e8272991b1a5c34e868499131b3474e4c8783fa3d1404280bd017638dc0c845c78326076c2e34c8595c217ec57c4c83857e0b0c4c64a47863a)) (q (ReplayFast.packedGroup 6 0x348a272c0f10a8a03dc2a085a720860adc81d90bb0b4e08cc2a285b509ca17342808e1908a62a7a862c77106d5410e07885a70a82151482190bba0da3e42821c54101e203dc81d82330a8a16d427285cd0a0238642298aca9c3317ec7128d7f04521c8c3c383d91c320e8412e40f78a8203c42d380f7208642a44c6504381e2169c2a080f7216607d485d90c5056241a482189a4a18b07d4834899120870c8482150bb81e203dc2a285cd0a8203c42c28499138942ce5e38954a15326fc84ac2b113412f1e4ab82b112b503de2a080f10a8a16942d39095057a0acc5088b1b162607c4067823320d22c7c83f87b30b2202cc5e380f6a12b150407885a70d3a1a5c84a8f912137161430a8684a12b03c42d38499130941666c98a9aa07703c42d3903b056e41a456a503ba0d22aa254ecac9056e2a727c8caab056e2b5a7a0c9f7056e27f24c2cad1056e2a922a0d05901e215044c28371069e3e444ec4985869a261406280f10a8a169c26484c70d2e1a84119825504ba3a04030834103a60924137831519de0ba47a04f91893227825e7cbcf0c8526160788541207641642a285a50b4e131c3508955130a12b406c899104660d3412a825d12ce0dc403081e906820d3c4c6824920fe26044c987ad032e19647c8503ba0b203c42d38371069e40ec4d0505981e2169c264905904660d341a0826f018a02cc671827719e141ee1a884991431416607885450b4e133c26684c9098e1a5c350905904660d342a083711d02097412a8341069e079c0e881d303aa01841378249062a0b2c03580cd212a426c06285a50d4241ea84dd07f1602127452f509594b62bec56180b11fca03dc847c6fb0ed141fe35b84b8a0f701ac06687ad0f661e342c880f701063f5c05583ad0b3a02c452a5071892e2b92836c5850b99416607885a7069a293c1b8834f154a1274555503782d60c622a0c541206d40ee24c89a6a06f18447034307810e0c1a5b3c159086d29c65b3849d14e13eb657c831f1571072684d905281e3072470a80f09ed342ec57e4eb39d662bda385c6ad0e161c443ee87e90cf21a2c3214f4585c60be27a0cef7050609e46b24ef79a3e18fc6914cef9dee338413b8cee9def0a0c13c8d629d67275c1598b369d4b25dc1598a6a9c2b0d3c2c64e078d2e1a843284d95a06e0ad416089a4932b41fc15a82c1132933ce67982c105762a92679c9a1056a26323c5c78b18091c3e57b8aeb0d7e3da20e4c1c919e63654044808b0e1e36ce4b082bd14591c3e07884f90a021a5c35086511b2a33cc04483ef039201ac078850509f242ac38782bd1d4a36cc22590bd02aa27426d9c2bd0112275c035850509f236cc7e089ac9b6736141f7470f839236546798089215601ac078850509f236cc7038a770112270405783ef0b622dbc27c85051c2a07c4067806b08962df40aa817f0e1e164407b4db387de42ac5c48fc11b653a966c28e7f86420c6c5b24e15863e36ce12a823f169d36560e48cf301e2141427c850115a602244c782b7154e022c504806b1b2a2bdc6d9845f15f936ce1908d851e822aea6cac6970d42364c3288afc9b270c8482d4d1d83ea0e720e4c1c91a3a365415f8d9308be40fa6c9cd95057e34746c78cf300d603c40458d931b66427c15f8f4120a1381e78d858c9b6f0c748024d958392117c68e8d95039203c42c682c11e3625bc22984a1218536ce28284f91b09365668e903f19e6022c8288d8f0b6208540788d93039216344c1806b0b2636542258acc9b2b07c406781550c3e05fc384870f0f1a1e842c883dd086e03dc1d783eb01622b3c6c88a529b27141427c90c504a9363e1f7897c839333cc078850509f2140434b86a1039234746c786512181363e16082bf137e01ac6c7808b12b5363e1f782c1057e3f046c289a8839333cc078850509f2140434b86a11a3a363c6418651011641440e4905a9b1f022c828806b0d2e1a845688d8f0ca240fa6c7c97d1f82427c6c2c23f04a934760448cf28393072412a4d1388f611d40d48ebe99e703c464fc50509f2097264dc3ab08963b72637c9ad057a2d3a618c6b7115d285e5a78a2320b62d82457c1f50eb51c9635d84b88def12e40998ef68b7b2b444fe81f50b79188e8268ab88b7b27f45688aaf15aa1aec3ad45bba0aa2bbc2488afa8aef0fbc4be898f0abb3eb4569453193fa27dc15c8a088a23144415a82bf1421144651682b1142d0ec628983b08983188418f8644873b1aec2de84b8860f038477740f19e8a08940788089211d07260e4907b20da08fc83742c795a2098e15c8aa4845f2a6c19089f683930c8483840f19e8a089434b81c90a9603c46b7825d04aa31bc15181d31d020fba078cf45039203c44c790b30d2e08bc2d88aa7056e4252117c4c9098e16cc16384c9098e16cc1498adb011628240f8854b09ca08bc151823f1576098c68483071b59098e18f906915f908be03584e50b26098c1ce822f0e421c8c39b87871d66363c29885150ba636121cec0cf01ee33a437a85150f1a14c41ef87c10e5a3012163c293011628242a584e51a42388c61887250e461d243c382c70a6e0c846fe430b82d60c5a078c5110d2e0c2c11284c70d42152c07885b1215201f412a8e810492074c18a839d0b72347c1e983a71c150e7669084e5006a08ac39187871c46130429985130739) (ReplayFast.packedGroup 6 0x74c6428ab91d1a2bcc2f28ff108fa16ea642c23f06323eec16f8c8e95e73e5c8624aed808e053a3a7c5f50be51cc610a844715c22be435080f70b5e16ac868817915a2320c11d8ab902a60c840f9808901be1af40869055026630d211dc089047e05ac7dd831905be323c084421581ee08ec10a84650b5616bc3ca90d488db08fc12d4215847605e4236821485bb3c6457942158d4203dc2d785ab042a1cc43a78c8503f61c943d887570f46037c2d5869d0d42175c5058aed1e6e18940ac843707d60b742f986090c0e2b9a16ec2cb05ba0c3464782351f75321635080f70b5e16ac10a87310b4e16ac07b8ab10b16126455f8ab58c0e3232558c6a1131308fc16c83128e9f1a8407b85af0b56169c10a87310b161264866860715ad1cc686490d321aa138c8078895111a175e18e904c842b16ac2d785b101ee1a8481f821520a20f6c807909f0c421aec2eb82c303f60c744c487250f621f947cb85f50c85175e1ad86bb094e1a742c98983159a07e40678fa102b21c941d687b10f5a1e8c3dd86e3086e064c23883eb0ab711f4567446d82f208ec350845113fa282c826831d203a27e211dc179047611b407b855b219215442eb86910da5175e44a888d0b7b0c6c826455b8b5616bc07b86970d4215441ed86030ca10f6e85d82c311222254271423b88da05e440885d70b7a07d439287b10fca11b47e38179102216c414985930ab607d439287b10fca1d5c3d187ad0d76204482984a7213e0f6c1ad88af0c42401472d8c731f92432c21c87bb0a5a08ec08985d90e621f343a785dd0bfd16f60bc846d0b7a20463cc90148b7b05e42de85d7a09a2b522dec1f50e4a1ec43f28593052616c40bc846d086a156c1edd03f213e0c7c1ed455b81de416c2ad41c982a63f0445781c92009156e0b786bb058a2abc2de87471f823d9480243db83ea1aec253903f042a427c3108fc106b6054c39288af20a61ec43d682170f16015c01687e50f1a1eec64883db00e2401432185d70ab62044373852d0a561c7a236c23f01ee1a847c6831304420a9416c82d50da600847a7432d84460e0c2f884e282f316ac2d780f7065a11b40bc90d10f2b154434841799d1207447f086971d3a16ac2d785b101ee1a742c986bb02f227fc86a89550aa2381c30085e5141a3e8424183ad0f2905e674481e701ee12e43d8870d0f223f1c744820103ce16ac2d7855108b2381c4fa8ab10c0601ac369889902f204cc42f4ab19c0e2ab6179825c8d23180c703446d865a16c43c886971d3a11b45038ad915722be47e386910d6a18841ad84ad0d2e3a745038593019e07c41a6834f0682296c57d8ac30fdb19640cb8e8488db0cb42d887910d2e3a742c984a70d7611b45768a0b15ba2af40aa81f506b6189425c87b10f5a1e8c3dd843707d61fb482089908fdb129c34e8593019e3e8437183ad08e2064c23e8af288db3cec35d832d0b621e4434b8e9d08da129c34e859313fe27e44aa8a0306b6056431081f9019e12e47d087b10f5a0eb43d187bb0dc610dc238819307d61e5623e8a0488db1aec19685b10f221a5c0fa84b90f621f9474081d1218e07d425c87b5094e1a742c98ab1156a25fc639861f1f420fac1d6847d156e11b43df835906822ab23c8cf8f047e1fb2196c44f065a1a5c57c84471d0208048388a5e865b18ec350901d0d2e3a742d88c8520ce281c56c8ab91f5a0cb4348cf3b13190cb6310815306b612b435a8593019e07c4648878f0f2a1e443ab87190d22396c19683411585431e18f8f8b915e3f047c59004a0cf321434b8e9d0b62111c86b89ff1402431c3d6878d1922419a86bc4471e761ad40fa84b90f5a1e343d887e5190a1a8480e85b121ae08d486c8fc100d60c7c7c39004a1b325fc6488ab0990b1ad4350901d086a1a5c74e82930f1643645038ab91f5a111c3108fd30eaa1f8c3218c85069e2bea86cc43505261e2c22390d78d6a1a8480e86971d3a3a0410090d71402125c4f150d7915e2acc24b8a50a1ab210c42284e2a1a722cc45a84e2a1a3229c45584e29133226444d84e2a19f0b6418a50cd8932323456b4f978c4a056434e86a10f461d5c7cb4f4d85b23cd237bc1f50ded1c3e7a6870ea19705546398fc90832414a864c221043e3eea7cbc4371f2e0fac16585f2a18f1c9424b81f5092a278c1a88a0ca177204c40784e2a167187c322509d8b4e16ac07b858aa137264415b8aa8930b26144c64c9b99364272836d0a905662c6a07bc0f701e215141199016a0d303b40f25043810e042281dc6971d392b9e24c849315cd386605082709adf2b445648acf03ea41fc7cf8ec699370a146dc82771af9150e0ff80c684af0c843fa40f781ee03c42a182570a831414272c08904b9095e2a185cc82fb065c84640f782fa139407885450b4e03dc12b82b120da269a12bc0f709ca03c42a2854120da271207bc17d0a82139412b80f68e1709dc65e425781e2169c12b82b1093e114c4ce425788a6127c4dc417d89ca03c42a2817d20da264a0bec4e501e216942d385412166260c07b823320d226442a285cd0aea140c12b806b08a6261c0be8f5f12cd05f62fd832102661c2c0be42579936095a272c0f10a8a03dc2a085a70d3a1a5c27282bd056641a458f8e1921362c82672cd6f19c938662d380b31c3217ec2298b149c3317342808f5f018a)))) (q (q (ReplayFast.packedGroup 6 0x65c3568659219e2ae40a9862117a9068e34b8e810402068c4f1834f093a28320d1c6971d0208040d18967069e12744c941a38d2e3a0410081d300fe03dc163831f034629441a785ad893a2afa0d1d0930d42324c18a81a305b23b6424e885e858f01fc34b8e8103ce080484981d301ee1a84163885f10b63b6483f87b10fca06848678a50858f01fc34b8e8103ce080484981d3094e04c407b849d03460d041a78ac715562afc1ac8197019a054c753907e83471a846498315069e0b6445c8ed883431adc7c54179a19e3b6203fc179026201fc3c7846120f105e6098878f02f201fc22d907882f3068c098878f11261e3c09885ad058d01fe03f845f034205e41a981a28cab136c2d941a382621e3c54c82c7092a0c620bcc1790343116403f417982621e3c16385ad177901fe0bc85b502621e5426984d90b66038403f820d1f0901fe098878f20d61ad43ca8593058e129c0fa8d95036641fc3d6807f06421e6416c834703122604550861f1ffe1d1a03fc1310f1e0b1c2da80f70f2a0b242c9807f03422a642bc8d1d0a5242c20d0c69d0d2e1814342407f82621e3c83582c70caa391c0fa85b51b2a41fc3d887e502f207fc35a879509a613642d980e109c2137c353831921962a840b58c9d0346068403f810c9b2b04c43c7906b0b6a05e43ca84d309b216cc07086a11b2a1e6416c831503a63e126cac1310f1e2ef483586b50f2a1a8432a8e4705b2365418a831902a21bda3cac1310f2a1e3c83588111c8e19541638f651e3604c43c7906b0f2a20447238655058e114c098878f1532127c18c4f6582621e3c83587951022391c2da80f7177a3d9454c82c91f0e04c425083189ecb04c432a82c70c42054c22981e90d6a0c642fd8133179d195609886551532126c449c353177919560fa84a70c42054c1ad86b50262164c83f90530eb61ec43d682170eae1f947ff87bb1cb6416432186550cae044c15c82370bf2224c3a94e47952e0ae45574d6f8ac216223cac79508a63d94098878f20d61e546b78353153135be098834713020b1c0fa86b509721eb4253859320b23ffc6b7861f154135be15c88950d42324c07b86a70d3a1a9434b8e470616148427185a91add3d963ca84531ec93e1e30b8c8c9ecb04c43c78bbd0f2a36541634f4f8112096a6cac131093a2a6430b85b501ee2652649c21f04460c4a4cac2c919191e563c789950f292b6e1a9861a932b06cc098831906a6127c09889950e8d1e56098878f0f2a0c62558c2f104b9064e0c9847c95432a8415c8acc95332b5c4cac2b91555260656082b915311e5609884a117791e3e0bc87798d2e41023a3cecf15ad1c3e15c8a4e8b5b125c18cca9f05722b2a164c5610b1505e60bc84590592114c0bc42c98262365435a86970b6a363c74e90810d4233cc0fa84b90f5a1d842d689951d02074c100831506320b2c2da8d8f069e0d048178fe5059116b60fa86b509721ec43f2831f0c423f04035875b046a3e1c32244718b5a324a18cca4f0576259a0bcc1310b6a363c1b8813102f216d46c78cf3069e125481742c995320aec4c04179953e0aec4c3413181ee05e418c813108b20b2222bc45515ed0b262d387950b4e037c22b85a715fa1adc45688b10da607d42238aeb15622aec18f878e826305e418c80f702623a7c2d387790b4e3f845698af70d7e2b8c2278aeb01be22b445886d30d4205544c48abb06361bdc52e81ff0e1d04c62d3817905260c6407782c90e8e1d2c06f80f708e204c422bcf1f141104c62d38afd15c62bac3ca81550b62169c56d84ad0b2607d435b8ab115760c7c09886f708ad2ac62d388ad11622ac436944718b4e05e42388c9188a22822238c5a702f22b8c18c80f7115a22c436985ab0d4211c43cace9f15ed04c60a9862106b61c5c3f487e30e221d543dd817b1cb604c42ee447195fa1adc11d8abb02a60c7c37b849508af2974224c35315fd0c662d3817901ee22b445886d30d2e1a8418c847114123a748078ad315761124575845d15fa1e5422b8af68f2b263c0fb86bf063a1e3e25c83f70f6111c62d3847108a62bda238c4590b4e263c0f888ad11621b4c57e86b720fe1ec42238aeb08e22aec18f83f688e31e446c98ad28633169c0bc898f08e20c6238bc6ad0bf6190a238c5a702f21184504845f0b4e05e457e85b115b6033c07b88ad11621b4c35081f108962bac0aa879513122aec1b88ad30d720d6c30f84ad0d3a164c1fb878f0e2e1ef41ee819308e20eb4578c47b15e11e56190837115a51de62328a08863303dc0bc83190b4e22b445887950da50c662d885a715b62bdc4c780cf0b262bf40fc86b709721eb43c683df0f721ddc3d88757115a22c436986970d420c645048e9d201e2b4c55d831d0ef10c661c78afd052605bc7ea8467086a1e2c7e98abb02d60c645dc4c83802600840634ab5841e3a22398c3fb19f10f6e0d7835482f305e474f83da8b773fc464643db82f216ec39885bb01ee16bc2d583db0b4e162c24f8ab520551cc622990468b770dc40bc43f78fca3e5c2fa8fc8863317c418c42158d3a1a841fb86090be505e62d585af01ee08548688795042a05e45688c830112037c2dd8eef140d16ee07b8179042a2b4435e8c830e622be4574816f15a20c840f9808901be16c42d785ab21a222ac453869d0d42119c086810903a2) (q (ReplayFast.packedGroup 6 0x1fc0fa907f0f5e1cec3d887e50d760afc06f80ef0baa0a4c34e859312f2195c0ff8105015a17745a88fc10eb640142be823518aa3eec12f828e8bbb07d483f87b10eae1eb435d82bf094e15ec24a84831a3a1d4c1ad862102a63f043ad8e5b0f76414c5ef81130e5e17723a9cb470e622d2a32bc1f520fe1ec43f287570f5a1aec2538a6f10da21a453d835b0c42054c8028e5b0f763ffc829852b0a5a044c32b875292f307d483f87b10eae1aec15f849d16a2054c1fb8e5b0dee2dfc165821516f522d62ae85430b561a8404488b49297181c2f9474f83ea41fc3d887e50d3a1a84639874f1f9122d606f810d0212074c64248999e7615762d3807f0d2e22642ae90ab1d020804549834f093a2eda2aec8990a86169c2d8807f0d3a1a5c2c986b70aba22d44b08a2314620af43108a2d1d02074410089f1114a3e8424287b1075a28fc3d1847d07d610045b38a3a916b157444c85a700fe22d44558c6e916b157444c86971d0208042d3834f115629c244cc07f0d2e0b0444c90c11d0208044bc834f093a278244cc07f05820afc34b889912b63a041008953069e12744b248998aba01fc16082bf113226a4455c31f034122662ae807f05821a5c740820111560c7c1a7889891571a5c74082010aba01fc160834f034222664b5849d1361157635089890a87157404480f721921b4c010801301be04342a18108907741fc30f8c148abb169c03f80f70d2e157444c86d3107622ac45a82c111ca0c7c42b48b590360c7c40448ab8026008403f85a7032a1a5c7408201017e16ac07b8341069e09cc6b790b69077252c160883a9133088410f82a703aa3a043fac7f5106a0af448747f5857e0b04410455d8b4e1a843c881310da606560ca8911057a20da0cac2bf0582208a098c221043e088c7d4407f81ee065403f854d0d421a5c32885a10b9a183c2c7407f80fe11640ca407f80fe065434b80890aa21a84556865080ff01fc57181950262263c2ae8ab515ee3a24100849714b90b1e0af8f3503220bac12e4195832a116c163479b828e031a163c2c708c20652163c7f5058e2be457281310f1e22d44598195092e1e2c52f42c7832a1e6c3fa8899026203dc56388a7115626145688205010a0b1c3c58a5a858f1a842d085a321a23d3455c831d0c421ae42d28ad9095a2a941ae869d0b2607b41638afb0c0e0d24561819706d61dc43ba876d0fca0fdc5e487bb1b6e2ba40a8865d0a520644577825d05d62a7256ec13f03212b3624b885e958f06543cd87f509262262550c21f043a094a54ec4010be52a6654b82b712fd22960fc84b8913303dc5708acb0b46168444c86a11e9a2acc18e904d15951fd681d81948f37065403f81310d2e22b44588af715c63a742ae898f092e29743c5c145190d0b1e0f681a38fea1e6c38b4195832a114c0ca82c703463fcc3c541a383460b1c1a981311152127c452478b80fe2b8c224c49f08910b1e0ca8453032a068c3c58ff3026222a425082c712cd260615b8888915f112c52c48a995962a7c15b8986914b3e444c9478b80fe29742508ae285bb07cc35c815318690b660a98621179d068e1b8819580fe03dc0ca8a09140e168424d89e306a611ba0cac1a300fe04c40ca8afd05b2297c2d28add15f22b5435f81f515521a7425c87ad0f1a167476383ad05b90b6624d8af8846f127457c4195834601fc09880f7032a08dc16c8af688e70ebc0cf865d1cda229423942d995a22a9416c835314b50b662d28ad901b207cc19086b906ae1e2c16c8ab902a60d241b58ac30eea065c5e448a587d60b2c65742d9914e22ac76c860705b232bc1fd848f15dd1e2e45388ab1db2181c2d28ad9095a2b84099878b1572054c0bd87090dc6065c1a48ac28f17229c4558ed90d420b648678caf031205441f58ae902f6395c7ee4237832a0d4c11b45f987060dfc5dc889e846f068c6c9849b14a506560d1807f026203dc2c986a10f162bdc56888a711562bec2d286b9064207cc76c8ad9095a06541a38ac306d61db47ff86210c3e2ae4574816b219d065625685d515a207cc19086b906ae2bec55288a51152164c52d836b0ee21dd43b687570fca1cfc4578ab902a6188483a8e5b17923ffc3dd8237032a195c3a985f90c8522be06c869d0b261a8416c90cf062605440ec823517920a7c0cb825f067e2b0a3c5c07f01ee1e2c449c49915fd1e2e2d0846e8e8f0624233455b83be04320d1c6972082068a237c58f1e510f7e7308fc8834704c40d189850f1e1e541ef878a834307d483f8ed503410f7e09881a30f1e1e544c281f500fe03dc2c9855d0b4a2a74067907f0f621eb43f2878d07be11bc408874703420adc557446f82621e544c281f500fe15742d28a9d20fe1eb435b85931f420eb406784a701ee1a743508c9311260c8454d889506ba3b64867815103b205ac3718acd18e60fac237855a912704c43ca898500fe157407b904d0d42324c0fa907f0f621f9434e88951db2433c16c816b159a31cc640874f87d61d3a3cacf4112a91e3e84d8ad48f17364c4c1474783ea41fc3d886b71112221c54b8ed9115e0fdc3c542c794a60adc52741a38d2e068c57c8e810402297c1a7849d1601068e03f813101ee1a5c2c986a103462bdc4c68aa5114e22ac50385a503e20d7476c8ad9095a3a040e9820114b60d041a78ac315f6) (ReplayFast.packedGroup 6 0x271c3568ed9095a0d341a089751d0226d40e98fdf0cb2433c3b189ab0c421f2a18bc2dd032a041434b90411d650b7603f81790566065408280f70d2e0b7418b834120821a5c1a686b7094e0d742c986a1101625ec406896d1db2196474081d3219e25ac310831f092a1ef44b883f7088e25ca18bc34d20823a9216ec179032a1a5c82082dd01ee01fc1598697092e12744e7883d107e3b64740848503a239ec4ea42dd80fe0acc0e4c49d13bd05e61a7817882fb05f469441a1877a11d20bec27b1a5905e634b9041032a041403f80f70d2e1a840be831f1d02074c10081a114c63a94431886102f1068634b8e8103a6074407b83df03422c1c24e8b0c83431684353869d0d4a1a5c3508c93062a0c5c290832d219e3b641c0847d11961214467417d832a04140e4817d03420d3453441a1869a0684531417d8392164c0f482dd0b4a0d042ae89a116762c945838b110d5a196425680cf06b605f22aec49d03422c3216ecb3703422c220e4c6970aba07241a682dc8abb06cc1ef82dd80fe03dc34b86a106820b747408c9303a60c5486782e51d6a3b6401080bf19dd0f7e59b849d167d072653582011d010656082807f057e0ad40ca81c9042a01fc15f82b501ee16d41648f8709422c52184c617132908561a98a64832b041434b81951dda08520e4c697020a072216ec56b04dd0856082807f056a0afc10a8b1b09322c8210ac697039341040cac5b51b1e06541b88cf2832b16d46c7834f00fe0ad416089a70b6a363c34b849d1d0208044b4410580fe169c0e4855d020a06545168a45057a3a7c4b04195820a15740e4807f057e0b045158e9f12b504160ca8e9f032a0854082855d0392169c07b8bb3171243242d389430ea643242d389430da61a845cd82dd13122d8216ec32105ba04cc1a98a8c832b0854082855d0392169c03f90ab032a08ea12bc7a50ee9065603f85a70fea065407b87530d4201fc2d380f70fea0654369830904ae0af40f986b9089627444c4860715e631ba12bc5a716ee12841a98a7684772e2415e89d6842b085474f821501ee169c082855d00fe1a8485581950fea1b4c184823b057a277c0f982570ee21f941ef845313950f7e35c85fb1f92112c4e8423b842a114c11d43099312150a11dc5b10b4e04142ae8b6f095a2e4407b807f0fea065436990ab042a164c3508b7704760c242258b7c861317ec356861f13120d1c2a183df16d108ee2d381050aba2ddc5c880f700fe1fd40ca86d321561a8453b89890a861a2c5a74215820a15740e485a70b5601fc07b86a11766250c4a08bb517121ab436982bd064207cc4eb836b0ee21f9411d87570d5a169c350898916c218840a9830907ee0b2c10a8ba484771ab45cd85fb0e2e3f243108ba504762d82082c5e71d3e179c864873100fe0afc2ae81c9121a42742dd85e700fe0afc2ae81c90b62037c2d5869d16ea02243ad81ff020a3a3478c848717011d6e5ba84a114e9179e398807f0aba169c07b81950fea179c3a9c2c90b75179e2ae807f057e0b0486085a701ee1fd40ca86d30e6226e42f3896f213a32342f28d91090e26f23a7c5a70591179e03f82bf058226e407b85a70fea065436986b50d4207a4099909d191a1d3c2fa85e705b22f944d489bb047e40da3a7c31f131226a2398c74f0ea603dc03f81c90aba0afc74f90c90d3a24345c686d30eb61cc42468b808eb7127c5ba475380fe0b0415f855d039226fc229855d00fe0afc16089b9093e27123a7c07f0392157415f874f1d3e29d42528b8c8e9f01fc16082bf0aba2714252896e8abb3cec2ae81c90b4e1d3c1b88a448e9f15740e4807f05821cbe1b8895e8abb169c0e4855d0e5e0dc45d9472f9e7601fc160855d03920dc44ec455d869a3cec1a7855d03920dc4397468b8d5a1a2a397c5a70b62164c5468b95176a275c3c881e9095a1ab40678b6106b618840a983410fda2daa345c1e9026617ec16c455d9e7601fc16081c90d1615741b888308d171e4435a807f058207242d886970b260dc474089c713560744100834f068212b4310897513b626d47ff857b0cb21fc433c85fb0922272473d89d28abb01fc16081c901ee1b4c1b888328a870c7c1908b4e851f012432741c98b4e150c2ae80df051e0724044810d03a207fc4f88485147e125c73d8a3683930a3c2ae80df0a86169c2d585b10d3a1a8444c81c9171e1afc044898916ca39fc0a9810d021207440ff8a930dee2e842428baf07f63a3423e41c991320a3c2a185a70d4226240e4831f1cfe2d3a0e4c6a10a86262444c828f0aba03bc2d38293096e285c0fa907f0f621f9435b81c88caf3f447e7428f8cae01fc15f8899051e0d4c24d8a788caf01fc15f8899051e12645c945d5850a09dc699428f80fe0a3c15f88990baa0d4c24d89e88bbb0b9412e45d5893228ba147c899116a15742a1828f063e022403f82bf0baa0d4c53785dd092e2d1a2eec607063e07d483f87ad0d7601fc15f84a70b260d245a085dd1a3a15d464645dd86b21a742c986a10a5218f412e87bb05ca19742f983fb1695175618f849916a10a3e2ae829301de01fc15f88b51132022435d8543051e0d4c2ee85d514dd17760fa907f0f621f9435d81c88bab125c0fa907f0f5a1d843d887e5168e0d245a081970baa0b2c172833104ba1a2c77145d58e9e08545a4428f8112))) (q (q (ReplayFast.packedGroup 6 0x270a385c7670e86304a345c70b0d151fd619087f4938f004400f80c6938715f47664979948e25e41908a2092971a74350894a938308cc2c549bb8d7a0dba078c0f11e55172667f863f1a0103c62e485610b623a342d3858b01e2140c4dbcddd0786374a4d8c6bd0b8517261a989b10b0a17242b086a1011209742ad81090462320c0638997002a0b1c12d49b59cbe34f24d7c551135d26ce7868e70936315842c5823309f213924d7c6970d4226624d5c21f043a09624d2c6bb1d99267e0fd899b8d7e3c3a4ccc60f0ca1265e6498a428f37324c0b5830b219e28f22ebc1910bae1e6a4cac47b0815263e38581f303da27ba4bdca73063627ca4bcca4716c525d61e38df692e71adc7e58c8092df022c12d496d9a1203cc6634965875e346a02dc05b0479258e0f981e912dd10160fc907e87ff0ffc202846690771adc41d49618752094a4acc1451d85232e465895906420c7c4d448cb9386258c18d89ae916b1ed4452489983a212ea436c83505722082434cbd700e51fd64f4831d13cd16ce26b84dd0b651fb635c836a8f7b114c1c647bb862a0b1c12947af823e053a3d3c50307551de666685b9199d1dae07083e28eb7288c18e8a2c8ea739fc80f473189361204543472f8c3e18845ae470b83f61c2a389cb8920ea2d82385c1ef03ea27a2371cca71fad1ab60e990448d4b3ac412d455b83a6156a345ca2b03d229d2309c613191919561e28df68bcf135432a42c78d4e1a743528697058d15a62b483bc8baf1a9c35283f7813602640f243eb8e1632ea16fc56b04e106861d584510731065605281e483270414230807f032a1a5c0828e9d0342064c15e82bf0476116c24989ca8327041403f86971d3a06840c982c1137e116c24990c283271a84082819500fe1a5c74e81a107de403c2d8869d0b262e3c5c48c6f13822dbc35b84a706b618840fc80cf08b622947d087b10f5a0eb43d1845116fa056421b86e307d6064c76941a1820a11840d042c78a4209220d0c105010a3bc403f81a105620afc0828085040a065434b8e9d0d42268c46888d3058e01fc15f82b1032a2cf42eb8b088343068408280850d2e3a7416f8ef116350b7e08281a1010a3bc416f43599c6e2b74013432d85e61a1216fc1050d2e3a7445e88bb0f16299422d849716290b1e0af8315032204740868109008e3f9a0d0c10505261a5c74e819500fe0ad44d18911121e06845c8878b093a29da14fc2e5067d068634b81051d3a065403f82b50526268c15a86971d3a116c5bb8353092e29da0cac5a70d2e041474e807f01ee1a9c34e86a50d420d640ca82c71e420a7c0d08f4d1c950a7e2d085a30d423cd419682cb046a1694353869d0d4a164c15982b1136e208c06c8e4b05be26cc130829f0e821d8c736832f137a065c6c8896e858f168c2d380f70116153c12e825b0462092403483ab08b60e320cac1950209068645e82bd102d06563508205010a06542a782c6832b168c2d380851dde037412481798a9e096a082c07f020a06541fb869702f2410428841958bce0d4c0bc83f700fe068415881950d2e41045c8868b08a612645c4468b8d2e41045c8849f16ed179e1fb81a1032a05e403f82b10d2e410453b80f70bce0b247c384a51721179e34b904100fe0ac453b84a116ed16ee7de82488abb16842c743f786b20d4c1ac817901ee0fdc044854f0212320c12e8231018e005410e86170b46169422383990756108c2dd43f786b205e407b83f70aba0874044854f021217347c183ab1906119c21d8ed90c0e16ee1728cae8abb05e4239c0890a9e0972237c047018e100600e814e87f734c469a863f1a5d0fde7f9817887bf07447c043098442088c48390a511d106860ca810500fe068459e830914d60f7c1a883f71e36268a1fbc3511b262c721efc105034206541848a6b00fe2cfc1a6849f165a126422989a28613065408281a101ee129459f83090342065408284a11659085624e8b36834305e43bc8179020a0d640d082151fe62ce210ac49b06a629b20d0c35902f204140d0821506a63fcc53442159b2608540d0c0f709360f7c7f988cd119e3b642d085a50d3a123c59983fb1dbe06821efcff309422caa0bcc10500fe05e418b834f07be05e403f82b3020a0c5c4b2834d12a6127439743df820a05e403f831707be0dc450a43df80fe0c5c1a78a19093a41ec4f24317978e0acc15e8a1082f304140ca831707be05e41ac8f6887bf01fc1f783598b4203dc2374317820a01fc07b869d0b260d3c1f785a505ba0c5c1ef82bd16260d6483686b71f420eb41d78b191e32126c53243598b4a2c4c06781f10166085445d88bd1db20d2458783590c0e169458984ad0d3a164c0cb83f7162a04cc0db87130ec21e343d386e308e60f740aa8b19075a2c5c200847487ef1a5c25d81d1091e39ec58c43df862e01fc082834f05ba0fbc07b899906420f7c82d90a887bf0c8435c81f3102a205c76c85a513361a5c3038349132e0dac3ba876d0ed61d84239899f06a625a425d81d11cf612844ce431780fe04141a783ef05660ac41ef89bf062e03dc41088231db21a5c25089b9091e12ec4de81d11cf50f7e03f82b10566126c18bc35312dd0b7616e89a5057a2c7a16ec2b30562270a0bcc371069e05e434b82dd062e41042d2807f05660d7407b86970b261a844ed88331062) (ReplayFast.packedGroup 6 0xd242c64c558ac2159c783460b9f3215a42e982a8876f03941db46018c02182c2714c4d83aa0aaa61fcd73050a37f2543ce4d1f5d277654389dd218240f261acf990ba530b63648b7c97e3159c5f84c1d9c9a030a60ac5cd0326163c608c6c30ba1303e72680c6944f27ac5134bfb8d2a1a842e84bf1984609bc05082ac876f0edc7204be581be0ab25f0cf9f11492f7e2b38c8e800f176c0034bd78c6e40da5eac2071c8518be11f82ac896712cc3174bd3887a18e25e8c5eb05c52f3e280858a967b141412e4a4b8bb2045477345078a0e0e320e5c753149503fe0208b3c81f303e40e580fe97930d6c0a98718978f033c7fd49eb869a27ac1b8849b14692f1615980cd01f52ef63689040832b09b40508194976b0aec2cd86bb181e22925d7c6bb19f62292585c1eb1ea1177e08b85de845313b411443bf8aca0efa564c1f315912a662a685cc941f14f42a484e293b31374267858e92eb34244ba8df28feb1fd44ec42af84420aba27ec2d706210d8676c85ca83c3078463d8c3f06c20a1c13d8bd117c10d8661f81e118f60d845d784fc86c30d8450744fd987e078462d84fd153200240f1836306ca2a5c17e831b189a27dc03780ad1e6d2a9e18d8a0895331a9c1b2835f12fa2a642f78fb089fb00241b0836306ca0d7c54d8aaf175e0bf4137826d189a136427e4a9986c60d9484d831d1531283e75c901b17c20f3463841e1954e2f1461f9013175e30b400481e103ae0d8c1b28b0b04f209dc0378c11189a0bc45fd819118b605d417e8a0e96170d8c1b28c3f20262ebc54b835f15360024553823503c2075c62d825306360bc40c889f6954f30fc8098baf185a0d8c1b2835f16160944608827715362a5c62d831d06362aa44fb854d010a25f45534b0b987e404c5d78c2d00120d8c1b28b0b04f22a5c5db8c5b05ca2ed25dbc009046a0952585c009046a09540378c4d18f2002434c83630d460d941798c5b0ca231f417e863f16152ed617e8c4c975f002414a8c2c8feb0d9c3fa495f83e607dc4af40078a2a0bf429987c10e5a1d2c11e800705a12e9610c808f0dad2e6e27a8c570f1509d60238274972f045420c8b958bb20fca5bfc8a51ce626ea5beced90ba106b61058f84835306b40d44b45807e2d125a5c6830b1d28a63338b4908f5287e5148321063a287a514ca29063e2d2a5a4c3810a022d220d4c1a9004d2dbe0d78f3e91331b1444c8efc8ccf199c33584e296d716947204b6981c20f9a5b3c0a7077d2d8e0088023029d1006006840096c302340d980be96bb158c2b28474969315942714017802e053a132c04704c92d1604f80269683026404f8e40967b047c0134b3b885a3072132c1c51dfd025639b809504ca066c36b45df8bbe0b4221cc7251efe10e259cc3630c5a1aa2599c5a714d92c960548bf08c5718ac3284b1d8d9e169425d81d507cd2c5e07b8e309627003c5e94b118022007c0614b0f9c5609221fcc38307f23b6a586c33b1f4d17a62f685e90d51178e5f985d301c60aaa2f0c5e30bc21aa2583c14102923b6a1b6c1f7057a0db221bc13302f6395c21b46278c52189c2714af38a9e3d5a574c6c91dc2189c300865095bb16642e149bb858626ea56cc6cf0ba12b260aa861f0d720dbc3b8870d0f461f9464b8fdd0832190a2a3cebb137514ee29d8546914b1aec45245478a8e3a421d1c3951f7101de1908e7080eb169436181ff0745000603b800100e90f062b283c0958f148c35440619ff2009c76d806105590abe10f82ae958707dc4ed4ab583ee0db254ece4f02692a4e6e9841d1a75272e4e58a9305860af457149cb939626e24eec9dd057a2bf24e5c9cb057e261a549cacb21862dda543cad521822e3a53dc41d1ba9161e263858694eb158c2c44a738d3a1a4c2e549b383f626ca538cc130b3a1e4c3a24a6d8a9a04f636485d0826f13dc20b81152015000e09e8003026d29a6210898e94c733fc13e8da28d5f0aec3574a47856a3c4a4b1c1f112c5290e31890ce931318c44c44a3f8cc63c62185c6370615274e4e98724947b1a0c17c4a3b9bfa34241e98df294370f4468440d981b202dc1464a119422286c690827d1af928c60bf8ebb06d1288e1e18d1a936b123c24d8b968f771eec4da8de6944328846a0841b1a71288620f841d1bad0a0614089f2943728446dc43ed82660ebc1f68d52936326c44dd4a1788460e32140cd6305023382508ca1104fe3c92508cce3050235922d5c4ed00b216aa4f9cd751a1a09f46d749e799be09fc71749e1887604aa4edcf0b13633be44d849af9dbe2fca4c7cbed09ee00f47a54427884e1eba3ddcde7083210846ea452f801e14ba3c5c5d90bfd179e6f1827f1b3d026e04d80c68baf0c7450d42df85460b7a2d5c02f1cba08b2196c02d18fd0c1e01d84211cd10416278822c81e304140788f28820b04140428ef1020a0c1c04282050bce16cc3c581090ab6175a082c08902090a0e85382851a420a0c8534105935e04143dd85b10b5603c40848e8d065a0e94745432d865a09723ddc0890f751a2e4c7868a8f770d4c3dd432d8d3a1a5c19649d9902227f23ddc55b02121a5c078869d0d423ef434282e905e61eea4e9c6bb181d274654d859d1591273e10e8231004d270e02382f892f70c7c5a247f5902241bc50542d9826607a418f82d88ecf1fd44bd47438d76)) (q (ReplayFast.packedGroup 6 0xea432882e903a511a623480048207001423281030c8a214c00284590926213a3f4c46500091efe0a782f88f771b242a686508f173f841f64103800a1544081837d06fe0eaa081c08902051c2622780048df31b044cc465b8aa2096a1f4c0cf0df1040e32d802109b609cc08180c11f1a0c6c1f48bfd11b9040e00287a10cb6008438483ed0d9a3a041b8820102061eec22c878b000a11643df87e91066125c40647e98566233c24b88628f7f230c15988268f77008426d827302de0014012801308b2053c3c587bf0f76230c41388ed0fc302bc3efc26119d51efe431886704c2367a3ddc1331a751e2e26f84cd09b613548688acd11351c2600287a10aa2196c01084db04e6137c26684d5063614e4384845f0f7611643c590d1113611fc24b88a318f6217a3c5c1f30f1607cc130899b119d1eee002863b06fa0dfc6ce8d9b1ac21bf46d147098a720014125845908be1c24002837d0706223444d88bd05da0bac3dd47a1800a0df41bf855107551c260f9802109b609cc3d08709103d1e8629c802109b609cc0f887090f17266c47947098a721c244cd89268e130df41c185391336233c1308da11b3610541798da687d300141f488db0e122ccc472470990361af42cc864511c20ebc7d0465b800a117c32d44698aa211a232dc34907060e045b783471129191622f800486af0d5c0cc8be28c87153423443f18692186a002c0050c860fc4322887318f612344924645893e0fc632183f1110a00144958c7b1301190e0d9890507e325941f84517864207cc4dd43f18a2e0fc40028f1b091e121c4394517800a24941f88f1b094221da234c37d06fe329a1f8c00507e22494249893487e312040028487124d0dce7d083cd1ef905ee71f8bca800b001448480050a2d04be3638e9c812f07d48294005888e114c04b800508d22594240892c812f2434002c45b10460014420846912ca123c4284005904611a44b2837d0706055430b800510ee07a404b870902f5025e23489651046001443b87a11fba259404b84531269025e338840d12761adc0f4815520a625cc41d812f172a13a43cb87d90f1500162348155000a1f8419090bc800b240c411861f095611a4338840d06e623f4384870d0e221e843b887e91fba3fb41f88059124603bc49d893f06ae1ae4321864509d2144c04b85ff0fb21f7c3ed86ef0f0e01c41ec80050b321c7c32d87be92471e847ee83f11fda187c338840d12461f8435c832106de190c32284e90bfe1f6c3c383d90586114c41948fd88d205543f0861706fa0e0c19088fd192d24fe3f08468920711a430b815506fa0e0c0fa890302f705ec49dc3210fc30d3c1f6409789d2025c3f0492f8d8e4102411c46906fa0e0c30b8822924707a40f8880c917f33bc45f491983f22eba484c453128922fe6cc8d6904fa33da45cc0df0c5d11a645f890908a621ec2348c7b126911a645f845308d222e2486c447125d24260d98905899a136c1be83810b1e320c74349038e1a1ec4845417b82f623f60968432917f126445f8c7b090224fa45fc4990936221238dc0b10e3522f6316831291732524246893490df03c47834517893212044a889651275016e28b805a909b07e435f84b90f66164442640f9816603e2426c1f906fe0df42a783ab00d61ea4488884d182214e473288be909b248c45c80cf057a03f21e2c49d09060f123c2c287015a1dae2ba89e687db2b7448c8caf121a1e1456e8919004a004c1bf838107062594484845308c2112c481876b1e3621340a7890511fa0fb443747858f0a03041be8381117a301a56ec4a510de31ec246890892230dfc1c08c7c818332740608bef1e76244448c4895912a2b744424c9d81823cec64e8caf92ca242264ecc9d121b12044864ca781120eaa64ec0c1191b1b147764bef81823cec01084db07020e0c5f7827316de0d2c48480c11e7632325f7c0c11e760e041c18f070d3a2fbc48480f1191b123448c4c87817e2842642c2011d1132061bf838302a605544708bb9125d20be24b847f078b203463d882e81830f141a680c0922b15e46f140c1878a008400980c112292b7656e894897fb0e041c18f9b08ea076c34e82aa95bb121449f496587020e0c5fe491586fa0e0474384cd09b60d3c2c74895912a124424e8934912b21ec24188768f0b008400980c2878b225448683e911fa0f143c28918878b225448683c51ebe2446252886e912b12044848c7b093621ba411c14b08650f164888823078a0b0444a47859046008400983811e36226443780c1121202c44b243c599020fa447e89110b32208c1be8381122a0f1464287850faa170c1e48dd08f0b033c37d879301f63c5c05883af15ba21ba1e2c0cf078a1e1407d8c8583e211844264add98f624223c2c0cf078e0f4c78b878515b90f162cc86f50df61e343ea8f17078a170a48ac6b508be2452640c82307d223f4488837d0702243435d8f150aea3a2a1f4c5b106fe0e0407583e898ff09842694c7d8b4a0f8263dc1a51f35260624f8487127d22f64118895056622f229cc53910260ac440b4539857a2602269cf7d1e8e304a0e9c62d062a074c74444c7898e134c29c83608bdb17b420345c78cb2171a63cc50118b5060e0c181c694fb120424d849314f931c62b085630d5131be1fb90689823169c6084c5b8da6138c2b382aa98af) (ReplayFast.packedGroup 6 0x20fe0028a0e906f00145144833800a2d12333c0050ccd0d860028360835300140d4482f800a2df2030c00500c120ae0028e92904f00147b7453b800a14ea411c00515d1189e0028626903f0014583481b800a265a3cdc0050f35205e00289ce8dc700143714359800a0d62238c00508e114660028518902b00147f34813800a3f5a406c0051cdd1b4e00286d29013001479847f7800a3b623f4c0051c651f1e00287f68f430014750478b800a3a423b3c0051c711c6e0028e3682cb00140b24027800a009a271c00509c51c4e38982771eb51c4e6b2827919c51c261a788b68def088c10f8ed68503087411082808de31a742e846cd8d662ad2325c6630d0907ee0fd8b7e8c8f169c317464589da3ba2321c1fb12bd13f60fb89ba82c7058c27e43b78b520eda306c005052601d476d45e786b642322a1c5430e2517961b3876686f317941bc4547894226d229cc31b20e9137e35c8db689b73aa47fe44d58bce35aa0cfc19f1ecd133603a84cd056e0aec48744cd90da01d2254c89d0f722f5c5e4888a891708741108d60889b038472043058446087c0a8830502a60564421844d11390fb610484ba87d323a40cb886a870701d415882b310410e061c1849d07010e0e43a848310f10e0624889328657235c47b827f8446087c45e41318d6212e2081c01f09ba0ef4240849b093224dc43e8a3f1299032e10e801f044200446434075819601d4081821f044243247fc8e51054e164c34b883503aa3a0410e8221104207ec40782bf1b3e35ac13f89da820701d40818ff90d4204c4110821f054e075434b832b1d022362195c0750196040c195821f043a094c4fa808b00d6212c7e0855112250cae7fc8221043e073615381d51f7d040e06581f900ea040c0e643298446087c0a88303060b0c4444541cd8702087410f8ff90d4204c4471904d0636094c045885482070b0c4cd40cb820601d40e6891d070225042cc84ad0446087c11090c91ff20a9c41886a10d2e1a7406581db03aa04c419f88df11e20c14740890a860b0d6c111821f04420b0c35e81f71b82367c6c5832906560c0c1828e848703087c1108e5086fb1acc1b642af87920f5468d41cd81d616c415741038442087c03a82a71ff207540814199895206640f5871a82071a5c25d4075839a233403a838111aa127c0814075910e01d426e84cf0b160df21c0c353138d0dfe26e84cf0b1608741108b111421073644381cd117601d446882bf133d01d64438075102a02cc1c0837f19f901d603a8ff3119901d600f84dd09361264240807510c10e0644381cd11760af440a8ff3119a0e0424d88608703221c10e822106fe33941a989d886ff271c5888ff3119a007c26e8499090201d646a88c900ea0ef451f437d843a088450841cd839a0d3443041cd894a0d3c46a41af93b22842009c1af0025040e22988c08183080c0e3407184c2166c0e685be8043191c32586a88037122c25184971759004e11182210cde0cfa002c103018201c41f6801b03f62dfc35e8013000a1164232870909be133401084db09aa227c86a889b1026055437b885f0c860ae403f88891e0e0d1c13940c18026001422f84df099a136c26a90d080e3004c002845f09be133426d84d521a2004c00284591136125c1a6801310bd00960f98547192d004e002845f08ca004c1bf88528027001422c845f0e120df41f680710036040c00988331056209c35d834d02aa1bdc4064013800a1164384837d07da030400d810300261aec48c88c511860d340aa86f710c5004e002845908ca117c1be83ed00e2040c01280210026249c1a680bf0c1a21ea1bfc37d018201c400d88091232211a1bec3e9000a117c232837d0c86214a1bec0050aa2116422f83e900e207cc1c0801b02062dfc29c407187d203bc044810306fe371c1be8dc50706372c002863b197e00c402c80710de21e0c3e390091b9a19346e7841508d313cc1c343e98036001415f878b00360ad416082bf0182205a1e2c54d04a9006e002855108b2117c234801b0703249c08180050c760df41bf83831b9a37146e38dcb0dfa105c20a8d691a6e0bdc6e7401b800a11a423284590aa21c241e2801b09aa0e041f4864487030f14081838111ca24c4494885702b21b341f686bf0dee125423f887f129e28fc49c46cd90ae24a40028103004a008400986cd20820d3441b88b1017e21fc306c14f026602bc66943e98c1a00142a8837d06fe0eac03583e90a7320bc4134469800a11a459987a108d2183429c47a1800a11a42a883c500361354322c0c10492095453682f31c0d11a623488370c8a030446982b31161191641b82bd1161190e08185f98d7e26ca1e2c6450fd217e41e2860d8c8600121e2c0050c5a1eec3d083c508be20ca1e2c005078a20bc41f860d104d1e86002862d1c9215341be837f075607dc29c8103000a01ac22f845907d2214c6408a3087d324440fb86bf109a0fa424a891a8bf317e432287e9000a0dfc1c18bb90206215c49881f302aa1e84035808902fe20dc38682bd08be1dc473889428bf322c432287e9000a18b472487bb0a9a17e4556884502aa07cc081806b02fe1c343b880890206001426f84cd09b6135429c8e7108be4342322c00507da206c32281d290371544002464587da001432286cd0c5a1944176825c8c8b00141f686cd0c5a))))) (q (q (q (ReplayFast.packedGroup 6 0x7be03a8261019a08841808c3300ea0d74111821f039e05440f7831111cd07be10f822103de0bfe17f83031b050c0603a82610e8a1da414d868d1ea507be03a835d0446087c110832f1b021da40f3c1cf060236a20cfc07505660adc081c7091121032e03a810301960aec15982b7115a07bc44840cb81960d3442840cb8ce2203c4ec80ca8207040c0cf88350ce201d426784dd0442203c2c4857b019636941a382611039067e33880190612126441841038ce2006418281e70612067c081430993b21b3c2e743058ce2276400c83050da2173a182c07502061abc1a6830483cf079c24c890a83cf01d43598cab0932079a0cfc0750b360dfc0cf8890860b06641a0807510b6291c432419986fe22440cc885a841f1b7c394810483df3de400c41e78166229a081c37f115903660fc80fa803301d406c801902060aec5f0899f020603640f381ef1e02006403a86bb035e1f541e48fa483df01d449088fb06a20d1444b8871161623aa0f3c499003106be3da88a4833f15e45614019803203640cf8103035e225c45b859d112106be2da837e8033067c00c80d9035e01d44a388790686213445341af833e007c26e83bd16221ef4427419f80ea040c06c82bb00320a4c2da85b309c2008c0d7835f06a20d14363887910e2216c43284af033e098443a8a710cc60eb43548475087a114c75f41af80ea040c06680d90576166c10e8221035e23ec5618ffb0f0a225a0d7c0750206033406c82bb0032166c0f381af10d5079e3388075019a036415d859b060a06be35e8ac31ff62ad43ba8793079a3c02081c0d90b6a0dfc407401980ea0a4c06c85b50b66007c00c80ed020606bc4128831103a203c0cb84af00ea166c15a8a4704c220f45388c130d8a0eb43a0873f0ec61db43e783331e221a1c329865d1042170c416835f041e15d423a86a90d0a10f41bc41af820603640f581af03ce02bc40041e7835e036403a86af116d06be06c8103033207ac03a80cd057602c407d86f50e7e3aac1a7889104c223a20ccc075019a079a081c07501b2040c0cc80cd035e22dc1a2889103cf02c47fd41af81b2040c0cc81eb00ea004c0578bc50dea1e341a489211d8e24f20ccc1b30b6a01d410e801f0442004441e8345017e203c26688210ed63baa081c013020601d435780d88207124441640d980ea06640668103035e03640f7832903ce216c43586bf1ea9079e0fc8075090a079c15980af178a16443b9849d0e72245c474866506110ca648e88a711e2242c00983af126507be08181af01b207bc4788013068a0e044a341ef835e040c0f7886500260d1443a8483110507be242849d03de0d3c47c41ef80260d1449e41e7911e004c4504199820606bc06c880b1062207400984851059040e0d7810301b2087400f8221002202fc0cc81e70e26203a0f3c07506ba088c10e821f019a0acc15b885b112e229c44881eb032e12b41e28ff71166210c35b908b1e5a12a20ccc01f035e004405f80d900ea07bc0cc832903ce229c43c82610e163f7a0f3c07503ce098424e885a83cf01d460981e70e8907be0d780d900ea202c4128831101e07bc0cb826118261d143a087b50ec63d4c34384b8833306bc06c807503322474453887904c207ac0578c131e8e2f120ccc075019a007c0d78011017e06641a5887111f6225c35f884a86970d2c4cf8890869701d413084d3182602bc39f8f0510d5066603a834f0652220c0cc88b6865301d411088710fc2225a0d7c34d035d079e35888b4835f06bc08180d903ce20c44cf882083cf01d40f38305133e251c48e834b11e2229c1308a7118260eb43a08a3f0ec63edc499430580ea23ec48b834b11d222441308a7118260eb43a08a3f0ec63edc48341e7893201d448586b3156a1dd437d87a9043e01ac10e854f04b106be03a834d07060d5c428410381b2040c4a04199815e31fa06cc1af01b206644a6883510fa07ac03a81e7126e004c47a8659032e22b40578f53211e2f120f3c49110f9066606c8835035e21f40f5891f00ea22b415980af178a1bd439f8c1304c20d2447a40d9835e0ca4110821d003e004405f80d91422216c4078853016233f206cc01f002202fc42986cf0446137411085750cfa0ef425d83711132079c0e8833f033201d4182880b104a207406c8820860b01d411080b319e2098447588e9075e23ba0ccc07506ba203c42d88a1019a0c140cc4853803e004405f8075043a0884389880f056e0dc444848518706203a194c1af0fce0ca41aa801310a10ca63f3807506520acc1abc2b711210ca60d787e7003e004405f8355002601d40668223043a087c1108c451b16367c6e08d6b19fa09f4450885b116e224419481eb06ad214641e848d1059213e4ec8e868f7b133c00887bc835f08741108b11109e3c6c0d7484f89ba007c1de884f101e225c448859d1e3622da2cec075056e1acc6558ab50eea1e4c1e5859c909f2c44267801106a227643de8e86909b291c478480180ea2f147a486fb11f21f54400484b815e0af47844571815215c413843af819e0af40fb80b31eaa0ebc07d86891eea1bd2074c0e9004d14de18e87ec87e704541f945358d72137c18e862120c512f629b84bd0a69147e28f8ac6800b00146164847800a316a422c00518f118060028600898f00142634841800a3e7207fc00501fd) (q (ReplayFast.packedGroup 6 0x1a2636480b50d0f189c328418b830a062c0f246659dee3422003c63f09d2001a10acb3f042a29aa0e4c9770392275a32ec0491ca9192675c8e868b670c5c057819305ba1744190831f0d2a0c4c2d946118136041a2d7c289055217ac1a48bf0851316bc1444603a0ae3eba2f7ce070bdd16ce2d988ca8bfb2d4418f8a2e8bd7141460c45e988b230ba2f0c4b50b11173e2e782bf1b65173e4ad82c11459170e0e582c1119516ce1598b028b532e242408b828917072c15f848a8a3f05d44f6448b89160ad428f459d846a00240f28767053903de07b84e08adb1de40ba90648ac3173428885210395157e700841f1a89148615f82b521622c7c28fc31f160513860c986910da5135e34d86930ca1135672684d381863ddc0634067813a019c79742898d421a5c07b81930ac235bc300865085030d94280884509621622033c09d050206fc0338288899b05b40f244bf8a7226b225ac627042512c633f82cc895f31542c544ad8a9e15da255c08907dd12a627c8bf6831f00fc7b94187830e063c0f2448b963e0ad45c7447f904e079208ec11d004d118e4c1897f063a264222ac1a908f1042e0eb81e302150fde333847483971d4c3ad81ca87d32dc418d8b5287b313d477443d5993613521e6cf33015a1c4c6b5827d1b3d06ae333847a834f06ac0d3802685330a647de43c58466163a1d7c1d51e850e0e8458e7300ed0e0609f81470c190dfe033806303c90de60ed8e951c5a16a41f3436989d240b21abc4e91c750c9e00083270ebe1bb21a8c4f31de50d2e21087ab1d5e11a2198c3311aba106c6a44331881e10446a6432f814a0792195c3bd077615b423c432989f21f1c53a40d581aa147a010c0d500410c2606a8c6e830703540c1430581aa31c2181c0d50c91065606a8194860303545e842ff81aa0fda168c0d50bd10b3606a85e0853b0354587429b81aa2ce214cc0d519450a3606a85ea851703547da428981aa2032093c0d5024d017606a805c8503035471e427f81aa1fea11ec0d50a41084e06a87a0841f0354722420981aa1aa20f2c0d503c9067e274819f0bf907be2168c2e83d70cd416a8c5c83cf1c8c3c383d8836f13cc5dd419f8f861f6a0cec4f30f91066e2af805a83330074139417b85fa177a0b9c49508fe2bd20b8c7b30b2203620a8c2b913b5025e0aa8096822f1364265858a81eb1a0c2c640d581aa322c1e18c75074a035464583c318ea03d406a8c8b0796045c61c8bea822f03d408b8b3b1805045e64c80f501aa322c1e58151022e10346528c9508d604542ec8b950f2e1f643798c6482a3108c08bcf8317d5035660580d4820b140c2c541038016231a07ac0d519420f2464540d5896212d474b8ca107aa2faa068cd85047e2624118823302c6032e3698840816b184430184e2815f29b42a686910fed008e0e1864e803f05ec806401982ea292a009c0750196004c41e834f06920d4c410881d1016203c0f68197070600643b487751df63d4a00cc013019620f41a4881d0446087c38a87a5003e0064166811710322f5c37b827f1052201c7ee8838803f004c065883d101e0d3c1c180750692207413082230442365a00cc2130026032c41e880f06a6202c110821d0446200c00f8011017e0d3c41081ed00ea0d2440e8261032e006406a80d1004602d436f87510e661b5c390821f015e03d40b9822d097e0b4408189f305fa361a081c013019620f41a7880f070601d41a4881d04c208843418da681eb004c065883d069e203c1c1807506922074130848a815f087410f82210aea0a246af828105fa024411e402399ba33b40db812d0072044c51e86d719ea1c8408240198026032c41e835310160d2440e8197069e203c1c1830100ea098441081ed06ba088c10f8221003220640118d81184e079a011c07506ba087c110802305fe073a011c21f0442308417e8c2a8033004c065883d06a6202c1a4881d032e0d3c4078383060220840f6807506ba088c10f8bd7062220a40a884ab039d004e065819f00ea033400c801f0022004c1a7834906a602fc0cd8103015e216c432826100462ad43b6873f1d5621f436180b3051a15d42e7402386a6088c011821d00221ae435f888110f2118c30784550f7d02be0658013069e0d241a9801f002202fc081819b033e01d406684e1099e137426b80af111e065c07a87450ed21dd455a83690d0e1a2435c8331053a434c17e827f111503d61a4888f032e0d3c1a9819b003e004405f80f5033222b207ac4e1099e137426b80f50936434207ac6c301621bec38a8075019a0d740db80f517d2073c25d81710412210a057c0cb00260d3c1a48353003e004405f81030336067c0ce81eb015e1dd20f5cab50e720da435c88f111ee0cac231831b109102be05780750df63b120cec0af0196004c1a9801f002202fc0cf807504421f7a081c19b033e01d4066835d0446087c110810307d221ac47480af04c20c045ec8ced19ce073c1818151062223620cdc1f703d621aa009c0cb002607dc0f58917069a220a009c0cb033623e40098347127a123c441419b819622dc0cf8075019a09840f78197033a066c441834d122e0a2c10786f50b221cfc3b9829b0d120db2145c37f116d083e1a6891700ea0984402819f019a084c7af89470e721db43b7873f0e760a64059828d01ea0a2c0178057041d) (ReplayFast.packedGroup 6 0x97400d80f71ca2090c75681db052601d4282829f0ac619a427140f781ee304400d41c1896618cc27140f78036169c7ab80f682ef27144de8483137d03de00d85cd02ee03da0d0c1eb050503de00d85cd01ee0684041801b0b4e2b64045807d0112361412a824317f2132c28082f905021d62087c5fd172503de1b281a101120954150823f04861c54041801b0b4e2b64045807d05ea0a041aa81c10376079421f801b06ca095411f81a100fa0a8404582430106169c56c808905ea0a041aa81bb089e052c75c80670e2a11dc08780f712ea232c15e84930ed5068600d8c11003606842e64279969a1bd45c541a184ba05de1198bf8821f140c5fc410783ea256a07bc0f7057a2dd424c8b7a81ef25744dc89c91b26273205fc2d10865006e0bb8107017e006c149807505e20b941198231069a13840688f0705520aac11a824303b6038c1d780f70e2611641c683aa81ef135406180c0817f0a4c03a824b01ee0aa200fc6011c0d006e083828902ee0a4c03a82f105ca08cc11884e105e6034478382a90556090c0ea80e30c1a02fc087834f1d12038c05f837103b6077c306812b0342108c0ed81df0c1a04ac1d7871308ce10d4201801b04f20a1c6dd8db51b7a32f46d784e9003d006e684801b064e09ec28f8cb083431c4c1d5401f8c7e007a087c2ab075e0aac0ed81df02560aa411a8f07021e113c22c81a106aa09ae76886f883430b8419f866f080d043e2e789dd0b86135414685af08a6272c09990b114ed041e083834d021e25bc083810f1d3a1a4c34a8207068205dc11882f3052601d411982e50496090c120835904d6138c2f98a171f2a0682087c10706823ae479d81770462193c144810f0cce096a087c24302ee092c08383411d720dc479d82310c9e0bcc1a7823305e21e441b38289052601d42f0856d08460fdc087432799b2147c65b410f8736180c0878287064e02dc0598953063e25aa087c32d1516043a301d0b10c0602cc0e446039a1a0f24683456d8bc230bc0bb4327999e03cc0e4856d064d17860bb810706823ae479d82310c9e0a24743433b80923dca0adc60b1d0d041e1448177052601d411984e1020e0d241a98eb902b6092c5f286030ccd056e083829300ea05dc06882330512096c11a82430f160cec2f0845b02ee0a241198231020e0cec1a9864f0692056a2f0c2f30d0a1b0436284d48abf049c75f44d58b9e277414687410ea50cee0bb810706a608cc149807509c209a61348108865b349c68c8cd9196e0cb469242698462303a011c29300ea39340118358820f05dc1188289020e092c0448f99074e3dcc2ab41238f0a0af415f89de820f13540bb825b046208cc144810708ca116422f810902460d1c0adceb9071a3a1a091c2a10482090c179823305ca0a4c03a836506aa0844134826706720cec0f284e30c4e205c09185f2820f13540bb825b054209041218235052601d406882f30466138417282f105120d9408389dd0abe170c2308ec908a21b540ad881704ce0d540fe81c682b700740ad8b0d0256082416886388abf157c4e5845b0b9e0a343a984530e81157e2af82871a1e107c669410784660b94178829300ea0d9474f81070d5a3d8c36a835504d2099c271881705a204aa26ac177052601d411984e1046213521fdcc4d1d01006e1fd87a1003617821fdc3fb1a6209e466b47a1973a2e8c24e8a8087f70fec31f827919b5178654a8495151d16be66982791a5d0a260bb8289052601d412585ae8513096c121829300ea0a240bb82f10a0a0d9417282310f4212fc22c85e1055613642b28563089e076c0ef860d025611ec20347a182ee08c4172825b047e090c149807505120bc43d082ab03b6077c306812b0b1a0d9433e868104120b445e947a182ee14145fb47338c6a18c42714667874e3a1a0c7c18f0551175633381a908f505f62ea817c850709cc26c82e282ef1ccc0bb82828e67139412e808b0e661e840e18255048208fc01f8365089e05b658980c302da0bfa3d0c29300ea03dc543473382ee1ccc1414785938a0b045c84741986208ee11d82bf0e811dae5c68b8109122dd23adc04b1f99150e52285431765060e0fe81828eb30b8c00e8c228eab18e4104417782ee1ce61d3825c8e2f2fc4154417f8ace138a0bbc25d0e7205dc12a823f04860a4c03a8289011601f404484590e2e3a24642834f068207541558567016a05fa38bc58d06a60d24227845f04220f341b282a10e2a308c0f28711803a05b2140c2a1052601d41b28267068e07ac0138211041e0be20bbc25d00d6022403e808b0e720954121823f1c2a05da0bfcc191846132c00e84011e8905de0c9829300ea173c2e188bf0ace0a84140823513ba0a343a98fd30eaa1f8c3ac87110c42054c0c9817f139605dc17c81eb204610ca0bbc12d0296258c0bb417f8e2e05fc4b181f106a627123a9c9a905822d3a3a0c2c1137d1ce612e808901060a4c03a828918391cce12e80830112064c60e44bf852601d41b2856705461782146c2bd057e12fa145c209067e0a3431c41bb851607040dd84cc8e2b0ce40528c228e27076c0ef860d13c23a62385c3530b191c2633e868104111bde62f858c8deb0c7c51546df83aa077c1c081908d7f075c0f1810c8d63028407646af856229aa354c6990d4e172a245c48b0a211a462c7865f09c5))) (q (q (ReplayFast.packedGroup 6 0x323c25986d502460b4426884950c720fe44e542858a4a02142bb83710a4a02142bb81c9869a02142bb834f039102fe16680be8403080471a42778566094a04dcf1f01ba036c13b83ae810b0214497820b1c6a006c7f08193056a0a1404d80890d5a16341af82f10682065467242b5810a026c02381c51e760b9c00d82f104160d7c82086950112184412982b30ab60c5204dc09b1e550a16733824f17c9026e15f801b013602147f0819317ca093c747409b81120214497820b1c6a0c1404d83430b1a404464d409b860a02141b8892f041638d414290110136163419b4285810a24bc1058e350b1a0214182825320821a54105835f00360f7c2ad82b3062a0cd464d409b850a026c15a8a15093a2862182c4e10109026e14282b513c9021604d90430136021418282f104a608d400481c5008e08140c280c6860b026c15fc085075e3bba159c51d053909de0a383588137022404d810883570c142c5409b8136006c27c8525095e0224159801b013613e429281ab04a608d4194800905920c0a0d5c5250136006c27c8277032614fc1cf83df16d22f042c686811dda06ac1a984348567149404d801b05ca0934128851107be156c188858d0d020fdc77683ea826f05d409b409b81120424044801b0aa2026a0e5c24d20ae205a04dc09b1d3e006c1d2809b03262f9411f824d1c9a3c1c29285291eee134c3458047073e3ee42e982b3187e072c15f857d04f228942cc839c856730fc0e58e830afa05f60ba8d588137006c2a8852509160f7c35f855b00360acc10682530a3a0a740be809b1882132426c845306fd05f600d85111486152c229837f070205d40be81c508dd0dfe808855d066a0fc44e142b38a4a122c15983d520220d1c24d837e8917149400d824d0aa2006c27f80490aba0b9413b81930ac2122c024855d2169158618883130ece1a6c399809f0ae5157604e90a120210a8e1518252866f0e0404d817502f90a2e19a8349066e0b5436a828a8a8718dc37145258a9e006a28fc143004d12ae334833e862f37cc31f8e0e85bb34241e58df684ef01d415a8276857b3b94328862d04910ace4d182bf056a2c6a158c0bb10550a164f88a45093a293213bc0750562243a137c66f214903de363858c803703dc2e6801a82ef1b0c2e5401b8a3e03dc2e6801a8137026c6d782771ae9026e14290be8037026c00d84ab069a026c00d84ab06e20acc0e440f781ee0d3c0bb80f70d061a04159801300360fbc2c285830d0d05de07b834f032603dc34082b3003617441f7416d838605b207bc58d057a0acc00d858d03263d5c16e8ad90136022c0418215002609bc07b83cd0496141417283c50b6615941d3897481ef150c18b90ad210e11ec6c980f702ed09be00d858d1eae0acc56c8543042a15c438a856704de0d1c23d8a8a8a3f026c00d834f09550af6364851e818f0bfc06342b38112026a07bc2bd05662c842418b188137026c07b85cc8583005438840f7813603dc1a7852481ef096c11a8009013603dc361867d047a0b04009858304ba14143448c1481ef0974118850504b6177416080130136006c057819315b217442a18695078a15741d58c2f08462d7424c848101ee0af44ea455d80d240e44098189076e3b722a1d06d057a4252160c09b0b9a0424160835303fe026c00d80bb017a06f406b89d904ba0b9412d82350b3a00240ef80dd1d621a5428fc51f0ba114963688f570a3f2c5c2ae42c18136147c16085218d8603c42e8451f8212006c04d8f29069217747d9825d00920f148418563067d0b065de8354842b1a4c378409b81360d3404d834f042a147c08442158036026c1b881c985820724159821485830b0415a8969134e12744d0451f8a3e428c04d451f84ba026c270c04904160d7c2ad82ff1fb512ce0c986d50411026e00d83ef013604221fbc6631382159423d43eb87ee16a41588b370b7a2c2204dc01b04ba08cc04d821d04b60fac123804906a6031c04f83ef0a5e20547de810d041a175421ac3f7215e0ac459b848116690fde15f82b51636120458c43eb81360d4c7de801b04ba08cc12d824909a214942c586f90036096c81c825d00920fbc10e852f102a420c11a809b1dde04341d58561041a30bc85884230a861b84398437f86fe1abc53b437f857e0ad4532409b84ba006c1f785dd1562096c11a8009013607fc05d81bd1e4e0dfc40b83f703123b741f543f780362ac41f7825d0136096c0de8235001207fc1bf80bb102e177481c83eb8ab60eac095829f884630ba04dc01b04ba096c11985dd07de16341798049043a0a7c1aa809b067e1a6c349866d0cd219bc32884e3048e14bc40a801b04b608d41f7810d1dde083428885211516150a1c0c3eb050a32e2196d03907550b6e60d81d505b50a7e00d829f013a09b412e804921410c9e689840685b73864268829c853f006c08483ee851307541c08e42850f1ccc10442818c5a1be20f5c6c1053503de5c68481170d006e00d80f71d5a075471a81ea84f7022c36f41eb8036304400d80f7050207ac75680e303aa076c781829300ea0d5440f8355010609ea141c41d06610a0600d8c1104ba08c400d829300ea03dc75681eb06aa207c07181d503b63c0c13dc0c3038d07ae00d85cd03d6006c07b8e5104863ab407181db0b4e0a4c03a808300c2202416d833e83d7) (ReplayFast.packedGroup 6 0x8c62f45978a4229d436a87548b2b16542cb871e8d5b2b5c8148afe8d530c844bd46a580362aac4c982bb15fd13862c3852109c11a361d0839f04b91a2e5298a5b14ba07ec4b34689891e296a343c0b1130d19b603f82a90aed19a64c68af705862b42300c02d177e108474d84688b6730d42b842a5854a38621dfc6010b660efa333c23f06150d5e31f83568cc7258412a465d951e123c5d54657893612045444655874a1ce2327c3171c1518ce399881a896740e412c4413894a18ca208c413083e10446aa447181d211c472044139ab6104c71044ab89660a9c0ed84aa8c1b004c3c4883285c312cc170860c8c67123c5d6460d8c1a0a9a314ca3712ba0b0c5134547882629ea243ca7d090e151a313c60d055518960518bf281d30394074461180c60f9a305c3e701ca0efa301c72f16ca18945d34407935e302215fc4071d7e0afc68945ed8cc617b212bc2571fd9151e53e8546890f121c2508a84802f002c00b4037806e338a300c56516cd0cf61df8442860312642408b8706422ec20ccc56f067a066418045fd95360c7454b432f8e363b0a050c0a1065d006631f84e9003117ce5ac831b16f117be18f8321168d179600d8f408bc31b2403f85d082db0314061801502d9177e4f1831b14a1014e02989548bbb281c568831b1571014e02989828bab35ac2e9c5811ba5173e4aa8991131a22ac4bf45c38bca29bc4f4831f14f1017618983110e66077c2b2805c8b7b260c4c8832112a916ce05181e48b5f41cc50043f787ee37ca05bc0b7016625c2171c96d1b91035610480d50c71048609082e28a3f053428f438f871e10e2226c471089916a63468a488b3b286c6f9455d88e20f82290c4d90a41110e221855c8a8f151c53f444387a2288a0b2c1c516c504960b283a10885048609081248b13008c2c641ab83561632198c3a117710a0e198841f05050b163a482c48ae71a8c34c86508adb13b47b6822a881f34e42078d3c8ac31b0432843c79c3e0f1c691455d9a220f2c70245258ae23ee42e945218996162228dc6d3055906ae280867f03551446078870880cf306c033401988320062270c473108d1356239884487ff07a41ff44d380361d0a16dc2a105b50da601d8368869700ec1a544d19ff22102266c6370f35131e00d897c896711cc3f4429180360a42162c01b058912be0af8958891700f47ec4473a192004a21bc08300fa02240098026886b16142c180230026138a055c235015501c600d8070812b086404a43ff82aa10da1edc425204d0a1e1ed828680ff006c03f437f95060dfc24f8a9087f32a0c1bf8a7e87ef19546fe43f19be6350c2108dfe87df2f9c3ce85de87d70c5464987668507104c1418e10877735cc4c78df2873b37f41e78df284f325e413c438186362d52092c12503c90dfe25084a5173d0c1642188b30642224213fc54d13ea0c144fa86c30d523fbc26385ef04fe18021acca0715f20c845684345989e20ba11ec6c90ba227d411e41d38d8608d4004821f03a507060e0820886870be41a482e28673029c1dd40bd817602f4013433795ce2b8219ac38f1fd9052624c8a0c828305040a480268653051c09f8026850b209c1424305904618a437c423d8b42168c05a8e0683b33fa4204826e8157002411e405d83b202ac3b3401d803a029c02e42d18a02186a166c1a916cd0afe00e8bf2800b1b245fd80050a02194202ec05d09990ad61aa82d51e690ace1908ac8851b0b3430d427d9a0235c413e8da6851733f41e88dd2850f0d5416a833e850b069c1aa4019805a006211dc51b0c71074e12385830b0a1e2c14341c98cfa158c2c740239e560724781808908e60874024854f21061afc2ad85cd053214142ee8521078a035c26c80230d2a20ba0e4cf2b1e523ecc04485670a9e097460883c480471a9412e401b80360ea400d8551050a074c01181930dbe0aaa091c2ff18cd02161a28c1880470214091801b0aa2064c0e982ab03aa3a0436385250b1a008a07bc0f71d01048e292808506e20722042c01b0aa2064c29280850a520fbc2e789dd03a60aac15481d5046a048c11f828d0ea61ffc35584ba83a7008c00d85250951068627c858e831f029482f415b87520eba073c2e703a5008e00d855100461184011837101ce056c1428525010a006c32b85c3047e25820adc0e703260a1400d824d055a038c1d2815a81cf008c1b88525010a006c14283a90326039c129823f0b8630fa073c24d00920682011c0e7031e3394011823b003506867b982a8831f02148518023831e022c0c780e7004633942928193050a0d9400d82530a3a0a842a5845108b60e947438eb906720a2c159818b05f1063e29280e7050a006c09189608047039c0c982850a4a021400d818f01163934633836504a61b7c28e823f04820aac011800f03420be427d845b0566323c26c8adb01890ace1a483f10daa0b320c7c0e703260a1429280850246063c1294123810a08d411f84d481cf0214142801b049a039c0918193055208ee1a08eb903970e947434123869a1972073c01b04a20bc41428193049a0ab41d7852502460a140c9801b049a0ab407380e303be0aa483084ff05e20b9440b812b0a7e0e941ff8ecb1d0d048e042823b00360bc40c9824d055a038c1548b0d01ce077c83083650026012432e81cb05ca0d1c1a981630256)) (q (ReplayFast.packedGroup 6 0x7b44fe40718af61ad42cd8659069218f403843498cb21ad47ff87cf0fe216fc31f867885830b0405042e187ea3fa2010c50105c2008219cc60b18110b862b18690856f01fc268427f88420d420fcc4f5005e08b20f5c041031a109a0e9c4ed00b21c420c7c62d0ac105c670a857682bf17f438a4157991e055a07ec6850a7603f20abc18f038d04c621f81e481fb135c34240fb9d2e0ce40e340f1822a00b428986d90f2e165438f8bdd07e60ecc06983dc81b316642cd8b26811f16c41f28b250555010e28280430e9e1c5a021c505011e010c172834902f217ac255408f8a0a0b842b38349078901de0478077019b0d245ef408f809214140478e4d0b1a008c061408f8b4e35ba03bc0490a0a21bc589874f0c4d00ae0158a5b00ee11844f1402b811e297403b89e300563fdc529402b81b201dc4f1808712ce07e40158a6102621ee43bb8a5100ee278c043896703f2033429b8a5e819b12dc03b89e308ba033206cc743005612dc03b89e314a6057c043896706aa19ec16a82b701b20c42065c5830b0a18ca015c07713c6023c52e8ff714a603ec2fc8f590f6616443d887e50d86021c4b3802b04fe297c18e8a510196293c3d4806b0a9e172c0e9825a819709fc52f807713c63fdc52980cb0a5203c207dc07713c6023c52e8ff714a63d643dc87770f621f94043896703f20adc527827f14be032c29487ed01e30c740688a50819701dc4f18ff714a61b0c015885b09be294411f900f0c8e18c431a84350b9615140b182890102032a047c4b70e86023a06cc23f149d023e03b89e3010e259c52982c30cf501de03b8a61011e126452d40cd892a295a03bc08f14b605bc015885b00ee259c1a78a531eb21ee43bb80d914ba1a2c28b85df14be03340f540d981b209fc52f40d9811e296c1a78d9314a5033632f8661107e0a0203bc08f14b6008c52e86bb03ea00ac25c87b90eee0d3c52980cd14be01dc2af8be5046a08fc37a40cd94a605bc2a880cd0502177a066c08f14b607d40118a5d0d7612e4529855101121ec43ab802b0bf2157c5f2846d046a29447f1844f14b102560f9861f06422f0a047c44b14b200ac1b88a5306e63dec1ae8a5d14a6157c1618e9f12cd00ae015808f08ca297a047c02b08c2055c52d402b80fe033452e802b14c2163448a402b81e2259c4f1808f005629540668a5d012a01fc2c98ecf019e07c4190851713621dd437d8793210a03ea066c9e3011e05c44f1808f012a22bc047807f05661f9c529409594be119404a8a5e8057112c015409593c6117c047ca5b011e036452f408f819a296a015c3d70b4a03f452d808f00560252047ca5f011e259c04380d913c5023e52f8a5d011e11944f140fd94b203f41b9c45f14bd03f623089e300fe03f41aec2b302e3114c52b40fd86e2294a015c02b019b01fc1ae402b94aa16c452780cd00fe278c2308a5b02e2278c52a85b1149e03342d28a5d00fe164c35081f908a229642028bb50f621eb43d9852b0f461cfc2c887f901fa08d402b802b00e63c843738a510db20e4479c415780fe055c4f1835d87061d0c529415788b6124c52b40d990b6036452e80b58b42168c05a874881b318ec047809592ce12640788a60811f07d435d807f0b26217442c88a5134a1eb43d987b90e7e16443e885c5011e293c2d8837314a9023e27381f5094e0d7406687f91d56036407e80570a2a1564015808f0a661f0439686d7012a3eac0ab87188e931a843dd4743869e126453047418aca2f3a014c741057200a23a0c08700462a9c55d473985fa08e2398ce0d079238121dfc3e107ce077c1df472b849a09440bc42a18542019a388c02f10d1184681c861104911c3e0258c0e8d6f1adc38742718ade09c2387c6bb15f9098e00d8ad104c62bda226c58b0aca113237ac01b010e297c52889e31862296a33dca5b133e294a32ec08700463f0a32bc2b915a1146e32b865c891f146c398848e8b2f126c2cb455f803619ec529443f887e157a298c01b010e008c29841c98592163408b858b03921c242b2843d13291b760168ebc8cff13bc2738dea8633006c18c433d83de195213bc33d1cf1026e51d862512e9021e043809a840b09dc12e409b840a2a8404d467b8e1e297224ac6dd092e1254530431986322b8a06ac67b0cfe035236ecafb0946296a2d5ce17199e35f42d58e228d131cac63640a7814e0ef2335c2350012390c764829c866f1bd419b464389e61b722cbc68915dd09ce7f48eb904e619ac23a45878e2235bc2c38596891f123c5d441078c86041a399c6430e6607c44df47338c86041c515472f8e9a1c0238dca631ad91c5600d878e857f0afc203462f80fe18bc2bb46f98df22642389c07f0aee0d94104471197fe045c16486390e111be600d903515f905260a48a06820f07e408346f595ce127c57d46f1803622a20b8c171080903b604c80ec851b140414645d78bae28920f3c1e704551ac66688d2301e63792354c25d04aa01f405582488c1b10ac617448d875205e2072c0e51cd50b6e16d8a8b15221234542437f86fe0fe22b5c2a10d61146e3988a8c8903120424c8b9885330a6408143e98d520fa2209d0310c190b6e24d8412854b11cc28d40d188e60342111c1db05b508862b582a4823b088c08e417f844205fa36ac013004622b2002c0050b991b4628088368d5f) (ReplayFast.packedGroup 6 0x24050402180120082146c009077d035600480d4840b0024102422380120a320b6c00902d9066600481988443002415841ab801206aa10ec0090e11086e0048510838300240e040bf801202fa063c009018d06ee00481ba831700240c541878012061a10bc0090961084e00484b4841f002414c420980120c220c1c00903050656004819483cb002417f416180120582093c009024d078e004821283c3002410741dd801208220ebc00903c906d6161899e82630024098419f8496010a0c8c6d31e0d04ae00483028217022415141018c0e185427140fb801207f423f40e1869a00aa06ec3cf0786387206dcfb90ae2088205bc07b0321017e05b868700550156178821d009220540ed81df05ca04ac14f804901b63f6c0ef82e500be093418882f105e6040406e8c6307e2350c6638dfd1bda37fc02a8df281bb040403880870cb61fd202fc10104b6017c08080df0659017e10e8049102a037408080e101b6058c123854300bd01c606f80e10036042c10e804900e2067c06d80fb0a863b7207dc0db04ea037c080801b02160874024881500e2067c12682d705f60bcc07d8de10a26376207dc24d01f6154c0da821b1b8106d60eb8cc11bc637646e48de51a7619fc0da41d79bd237ac21f8d3f1bb6370c33f8c7706ee1c720dac1750c7e1b7207dcc4101f5067e00482f3049a07540ed8223053a40e428682e501f737846f18dd91b9237046f28dab1b3e19fc2ac8377098a065a038c10b05e6040412d83a50216040412d801b042e01c4178810a80e304040cf810b043a012440a816303b6077c06d825b0cb614a400d812b00e206d422983fd1fb603840ea837301f63a2a0dac08708ce0dc451080d981b217bc50e831d144d03662f98a3880e3076c0ef812b0036038406f80870046111c2258403144201c45d08b9d01b210cc51c40718036288462280df010e01c413c837306a61012038c01b010e008c49789eb06820c7c5a18b57160a01c45ad419f85ca042e1ea80df0ae2006c32a8e8a80df05d40da800280530fa42eb8a328013078c0eb8f8500121a9c34c836506be3cf42bb4009987a002462483a5005100260378c3b05d201bc61d82e717ea409462380090a2a312c31f85d90832067a037c009021601bc0038c4a82173e24004406fa00e00a662181e10a521a7c34c86a306be00a41c487128053042c056806f03ba406c0f0852900523182085c69f0d321a8c1af82d302161c4a014c35f06ca14c4043801b00120d8c14b87f5005215cc54d82ed052a3092169c1e10a520e220f4c07b0102009a0f0cc4303c207a41b2835f05a60774056810b09590b4e0f48c430d3e1a64351835f04a21cac35f8712852f0d7c1b28531003600241b182fd00522aba0f0c1e900de0a5c5ed83d103c10a5e037810b0d3e1a64351835f0e26002411a848c83d32edc624801b001208d41b1835f18d2096c179857301161fd20e7c43b044d065e31f8bca82770dec08a813a81a703cc690405589de176c016844d04fe0c1c33a86730ef601543be409380923f3202ac34b033a07a43a582d3032e31dc2ed81130436108401d837501a60ccc2ac871f00aa117428785e680ab015404986d681a718841ad81530226086c01d83750eca1da43b187570fca073c3e58c590982034c28785b70aaa0a5c2cf446b8bb63a8a22ecbc90fd61302226c64308d110fe6f585db1b8510d6011858a886707d44e940e99da242e2051c0a301d20ef21e4c3c91c35109e0ba8134884705d4000440b8cba021c0118fc4880b124c24041998d2606621fac6c50c95041e39984b7020d018e031856a87e73dcc066c02301990ac60ff82b0824701bc09141998d3a06621b0ca730046004c36186850c0a0d821f7c4f90aca153c2c540cd9e5603342c643e58c2e07221f1c50317990f861f08d7b09d635da1f0c4ed09ee382a1eec2f90302408a029c46500a5079e01e84ed0036079a1ebc24b0bd6010c1a78576876700fc856438b8d860e2c357854f0ba20e4e03f828a8717153c2c284230d86008c0098655105e1744172894a86a33b7418942179b8a085c6e7416782ce0c4215ec6c9057901be03782f1182d01be0e2806f010e0312037c0ad06a201bc0f08aa30e521e04390874b038a0bd4023848b001210343d7814f0d1204441c58df102f632a21c5c03d0012105439c8c5286a30e9c0048235074a096a10bc251197e00c4279837505e234dc21083510ef61e0c383824d1b12085c02b839301de0b8c02482e51b7e044c3d58b610dad08861f0822107c5096613c85c3090a287a11dcf2b039308ec1a9802306c63ef45ff8365049207247a7423b84760d4c297834f08a6008c08b85030716420c0828efd17ee103412c82e508b2111c205858705f63e341d9801b0b2e157a1d9cddf1bba370423583ee84b30724272423b839202240118bff022e08ec22383ab13560964282834906a63ef41cc423b888e072404483ab043e008c08b81c91dba15041a441c98d02022408481c901121afa0e4c0230476022412982f104620d4c841852f09f20e940e4843286e7021c13c85c3090a287c5af8b85063629021aec4f30bfd08ee011811709f2087c28e84e30aca1f1c11a80090a320824229834f06a608ec11f83a5136e008c131849b0abd08ee223845904750d26011844c820b159408241ed83d2)))) (q (q (ReplayFast.packedGroup 6 0x1732035cda30c7e369a014c54f0b9a08541a980290d2e169c2d083c50d5100a61008023000a232c3fa80b30a9e006c0098f3d0d561b3c13c802919fa040c5a08b13004e205c01f825c80cb153c03285cc805300a4067835309323d5408740658402001406c87f50036008c46580a30a9e004c1a9850101ae313c2c78b4902fe02cc0358ea90046004c2ae8cfd076e2dac30880651626205c12a406b8046001410080d911961fd4051854f00523cf47af86ab04f20bcc00d825d00d6307a06cc0d90296028c2a782ef000a06240fd40d981b20ba42a78bfb195a0c5206cc54f05e60974011803f0186028c2a782f315b206f40688255048e00141008353013e173401180130a02313c368861b01b2006c4c285bd0602179206cc42b136d028e06c8f5f0145036601180130c1218643fb40a38b4e001434e86970a9e082408e85a7000a064c34e86970402153c1a986a901b214241189027014504762a780050b420d4c08e82d10b99082617b82ef0e8e1aa208ec4cb0c120472002c3531532313c2a78023002600120fdcad908cd059e122816682ef153c1c581770c260d820edc0cd1e0d04de6e48cc11a76374c09b8dde83b32bdc4cf8ad28387070c10441d78716313a069c0d31bc5073e01c83d90e521c14390879717362e5c2488e5281bb037439841c78f122bb20d2c42f08cd068601180130fed003e283800f044d060e08a80b48147141c05141319bc60f3c6e9411d899a119a083c11d07d501ee0fe81c7195a076c03d8ec881fb1b0407e40a38a8e103a00ec01b04f900560118213076607ec00983a1067200740d28015072e0ed41f381d50282071a00ac1fb04260e8419c801d034a159401180a30a4a0ecc1f1858f0a0a06840e783ad077a189400a81831eae3ab40838131057a174435583cd051616744c287150b7a12e42f287ad1b261e344e841318aca163c28286628147149458e80a2803b008c10983a10a4a15940d081fb00263d5c045801d03aa08441f380a383b20ee200ec07d0aca020c166835501160e842928c4f03ae19bc13782871fd204a421b80a3003a111c09842138aca163c0d08b3c83f715942d28e8d07c60e4a0ecc3711ebe114c22581d906a9029e2b28023002616140fd807f0b4a1fdc1dc8569014e3a3473d800d071a0a2a0fdc3ef0ba1075e1468c08839f14045a541bf8c7612dc2e741b99a3e16e46904169884a073a0b2c565086a42b208fc11f008e021c3d78165037206fc05e881502d2075a0fac42b0a0d03060d280c083e313cc2348e690efa130c3e141c983923e0a0f1c01b045506d62dc81e682a708742c640fb874a28ea07cc66b02f102d601c8a9d045501ee0438013010201ec07d407583ea025c4ce81fb142603e403a821302a62c5418d8b050c5a02d459686bd036a14a429e854903e22cc40f185930b8a1f5c3bb8ab483e306d429480b5165a025c4ce8153162a1b343b987d10af217020dac153162a02d459686bd042607ec509831b160a025c4ce81f101f20a045988a9f06fa15ec0da876f13b617d42d441b5816a2cb407c821303f6284c0a98b1506362c143168097133a194436581b4816b2a7c0a98b1501f207ec509821306362c142a6828116621acc3648075016a0a6c329862d0f7617d404b899d06fa1dbc3ee857f0cf1084e1098b2b04422c5407c849b190a299a110c0f908be17e4595421388be03e20fdc46501f303e40fa8dc88217064c79e40f981f22cbc0858a1306422c543f38201069e0fe2085cb2f08c22cac0fd8b15063a2c1404584af021507ee7fb80f9965e054c58a80f906420c745098b05011611842578b2b0217126c53340f9953e054c04b8b15165a267427e87750ede1bec39d81fb1656042c29480b30afa03e4148806b18d5042e5968153162a025c4ce84fd0ee21f9459786b5021506d60da8b2a83eb006c54f40f9812e267437880f9153d054e1a68a67069e1294598410ba166112c594407180e20432078c2211ec5025e795809701e207d40438e9f0046042c11a823f02a6006c03f8ae314022b841098ab31e0e30c40668ae50aa242c20a9c0871d3e07d4085823f02a63722085c0df054e024c085415382a6267c00d821395660c6c50041f581123dda00fc01f0425042e06f8be502160a9a0a9c381146903c604b836700460c64078815308be2caa0a9c99f012d03c60788b2b010e284c04b8b2f0642008c59686bd03e60d9c54f83190afa0dbc4d887710b2616643d18b23053a0cd45b440f1810e284c04b8d93165d025e04b82a308be025c1518fe1162a03c40a98b6d010e289c0118b7716ea07d42cc84d282a7006c0438a2716ea07d40118b77054a134c2be87250d1e1ecc3e885c10a520a045a3815307462dcc1c78fb8854b008c5bb8b7b0af6006c75480cd1bc503c604b82a31fc22b2a04bc0971e760d341b8892f14ce2cac24e8b30812f2c541588b730112008c5bb80df120223fc31d8087144e03bc74f8b7501e207d40aa861f0d6a1c9421c8ef50f621eb402c87e50f1a025a078c0d9047e262472c82a4812f055430f81f5087231cc35a8fc91076025c77a85d90a5a00b407890968563021c5138e9f0cce2dd44558b4685472de479d8b2e853b112c74f8b28853301fc15585768447356c31f8d3e82431a0c11140098012048214bc00905810076004801c8143) (q (ReplayFast.packedGroup 6 0xb8450240b988b23a7c00d8336811b01fc45c8087003602e455e8fe1011a02f474f85dc817b01fc45c801b01722af40ed8473017a030e30780fc817b006c05e802b00fe22e42d640bd811201fc45c801b010e2f941208f0701be11cc1a981ff01e23d8c55f8297017a049c2418273156d023600d807f117202e455e8fe1011902e679d801b00fe22e404389f90f3202365578e9f0c45019635c86b515a5015e55782c31575012e00d86ac808b006c00c40338a2615b200cc019008a0a7c022803300ae378427f8131051602344db4045806609741d2854f1ba635ac2c08131136e106c3a08de4807718fc1d84019806600ec00c8de5085e34ec6e4804505da030a022c03b00323794217842b006604dc6b540198076011400c8d6b009610b41ec8d3a8097006401d840d0ba900662fa80330032015c6f0810f0e6900661d28033007610b42fa8018808b17d401d8033008a10b41d28018808b0114390874b0bea377c01980571bc2043c0748d3a808b1ca43c085f51ad60114025810f1a760a2c13289b6809713d40198cc1005e1c9c3e687290e0a1c843cb8ddf0bb200ec206842d017234ea022c03b081a00cc6608de10ffa374c2168064807700ec07280451bc237946b584f5006633046e4804b03f2374c3918787032e0362022cddf0076379407283a51ba610540228d6a81d33724175824d1b8205ec6c540e58e6a00ec07283a5021d03960198de1185e015a01dcddf0076039417a8d3b082e30bc6e940e581ca0bd469d40e5806633046b5802f1b9204b40ba8137074a378432287290dde1e7c06c403b807634ec2188dd30b020bdc6b5403b9bbe04540198cc1005a37240ba81390e021ba401d8de1181a1e7c06c8dd2807700cc1cf80e9198100ce1d38dc901ca34ec6e983a91bc200cc6e0803b1bca18fc7b5403b8752374c179804a80670ea46e9804b00660bb46f240339ba6039469d83a91bc200ec210803281cb0e9c6e983a901ca379417b804a81cb0ea46f080e50496362c6e48007023903961d483a71ba6012e1c280e502520714094825d070a03944fa804103d60e844db804b0aca04c2094c385051503960728d3a823b0bac6e04057823a374c02b8d3b05ee106c6f240578a520eac6608dd30842105c6f28ddf02d237240948056823b374c66080310067374c08e8d3b0b0235ac6e481351bca0bb46e08113181a330412580331b1504d631f81f0823b374c27583870b021dfc6b587cd05d60bdc6e08de50bb61bcc6e4410f9bca0ea46e98ddf082e045466081b71b9103966b5812d1526174a061ccc1005a05d4061825d1ad603946e98aa30e521bbc1cf80e98f3e3762072cc010187030c6608175005a37040898c2f081a04e438086e9177e03661cd8dd88187330402bcdc11ba605d40ce82f31bc900ce6e0811305fa030c660802d02ea015c01986e700e5030e6e082fd022603646b580390472379480382fd1ba62a8c061872081b309446f08dc101b2001c6f240d98a5208d4179825481871cb402d83a11bb102ce26e84cf0b1502c605880b30055025e0448349072a1e9a048c58d0c5a06ac0c7408d80920592041c083146e0ae45134083812e18a203cc22f155100fe1d3803e80cb377c6f28d6b039e34ea025c4131cfa01ac03c81a8807f00fc1d2804b073601942e685031f062cec1f98a17081a116c06280c3036600140468d431b5a37d46638df904320164016813a80cb0e9412e8c2f08b6111c02581f5007e0a7c19e801900960314061816d069a026431740199a7637246f08cc11bca00646ef403f807e019402581f5074a0e6c2ad83df180230bc14f845900d6020c04880870096031c10582db0a3603a412c409181060f7c03580231b9242c4247408383fe0154086403f809607d401f4065874a019412e406b88f211dc34e809f16d20caa032c453185d017636f82ac807f008c0e4858c80671cb43a580911f5500a600d8794803b111c57140058402001400e8353006600a456b403386a600cc00e83211ebe0522019c201000a00741a98b0100533d7c24c8358803b153c2e680650036153c0418029068e034417d8023036615d47ae806b01b237ac320801d015a0714111803f00360974662822505ca05d401682911be21cf40898773026a1bfc380874b0eba0b3c191826106da255a00ec01b00ca03642a7808300520d1c0688f5d00d60bec01180130366172400e823104660bc4172822300ba37c4019824b022633140ba81350dfe1d2c16782610d62255a06cc54f005201941a380d11eba020c00d82fb0046004c0d9863f01b2172438d823104660bc417282231b860174019811318ee092c3a88cc30e0a109a06cc54f0036020c31f806500520bec0d981c50446107c01f825d19860b94016846b1b8500fe00d8023007e0e9c85689b68107153c014800500ca0d1c06c8255048a097406880230026020c413810f02d6150c198843b01ca008c08e410f84ba020c12a824501a2008c0098bfb0dc6043c187868d01ca008c009825d0106209c08ec1c30b9a3d741e6410f85f2052c7af846681b3153c014835300ca08c411982f105ca059c087811d01b2092c5fd8312823b06241cc852306a1043e011801317f6173437183b70b1d036600d8d3b198237946f08dd902ea00b42748ebc819f31f400a85cc81471b3c0118013068a) (ReplayFast.packedGroup 6 0x4161e78d5882070f3c667404781ba1edc7468e9709ba011c05e83cf02fa333a05eccc902ea351a023c087085e0694023811f017904061d48e8f003e06b4795855b07be082c74082e900aa1a5418a820481ff117c1a6834f06fd03f6022801681f708dc58040f58a9e007c37b854f0a7e0e9400f80130b1a0404078c565088503b60f982570dc903ae3bc80f3037103a62cc86bb1f41039600d80170aee0d3c1a683710d4a00ac070c49d19e5037e1148bed1fea352a065c097079102ce0c98b688153389400c80978b72018600d801080a3006c56a805100f1007e00f802301e9007e011858d0152018401180b3012e135c08b858d0d8218ac00f8565064e13240c78bff0112033449780df04ba0bc461782830632301c065825a803f008c2c683530112008c2c68bff0166025c030818f003e1414084811701ca14bc1a140978046163408b8c8d010e119c030809706a619f410d843d080e11d424340618b1201840548c8d0112008c73b83530d360f7c23d848680c3086c2c440518b360542013c02703de335a013c027074e32d2013c2e51a0a342c0ba839b004e016468b4027805a044c285805100e61bb438190330271005e00b84a115c6114c0138017802e2bf4015835315fe127c24c845715c5005e015801715d603e4504801101d22bdc0708ad30566413a013caf721220d3c00881d8802f32442258af7089e2bf4008838315a60d3400b401d893a00aa00bc01715ee03ec250802a802f00ac24b801c802303ac57b801106e2009c2298016804f01fc043862f0aee038c144823f0102058c030401795c603ac57b801106e22b4c0768afd0daa282419084490056128c0998aff1a86100400b800b0f5e041c01385430c3a046c0788aea81f7111457140118022282407cc0eb08c22bda008c0eb15ee114c0758af706e22b4c55d831b02de00440158ae30266350c00587af029e046c22f844b09462bac3018aff01e30ffc3708c28802303ac57b820301e202340448109021a0f7c0088055040903c60758af706e215dc5698abb08c2282418d81f306a62bfc359820300fe03b457e80f115c6052c1a38ac506d614e43b682350ec219b42e3825f02ae3ae4791856f15e103c631080eb15ee0dc4569846114120c6c0f9835303462bfa076d04b01d703a424d802a81d30d4c44940e7818a110a072c08707ca11ba06bc02704821342024c023018a153c2e680770a0a00fc0728049004642242e886c30046173485680131626040c06b8c4f08e2209c07680e7000a37cc1e18df681cf07f40c380f881cb3ca42d086af078902e606a80b88053035401440b782ba02da06fc4730321003e214800e81b700bc0f140d5811a14c2065c0110b75030e00d815e81531a0c11d4067842e0352031c01b13090106054804106a607142c68015088501060c680c3015201040f5814f038e10041d4811b00c608f42c686e104ed018e020818d0186053c08d811905e2198c1d08401038e005c0f580130152019c031867d0d021b8405580db0492032c07240db9f720f04221406787520bc4020818d06e20d042338c23024a0cc434a869b0d420fec354406380820634061814f02360bc41d483a10152037c03380db00c62b642c640df86aa0b9c19f869b0d3a08540a940c381864224054804100fa0ea41c9814b02860b9c31380df02ee0d3c072c5770515037e009858d15e608541aa8285067d030e17880a900ce0e841d4845301b6018c7ab8e14815310b4801406780ce3e4c0cf82df0cc5019e1d3809d0151018e0c680c30d2a01f4331806300ce037c054c0a90885037e0098041004e03fc08381e1024a06ec10840c38ace030c6478eb90885030e79e8c56810b0b54188407180e20422027c0591fd501361f1838b02090046011870a801b39e48108442801701040238109001a0104026825d04a608d42a7800b0aee08fc02b854f0a52006c23085510172277403287fe801b0104026825d0a9e003400582530aee08fc02b8093046a14a400d855113ba1adc3ff81470171003602080470211002e023804f00163fdc74e86c70b1a39e2005c07f009a01041b8825d0a9e002c073800d029a119c31b8152801b013c0238e7880170214363800b06e2006c008800d0a3e0cda042c00b00820134129825d0a3a09242a7807f001a3a040ea82ab010a0d0402780470c91021664f8085184500de00d86f8806b00dc01e80351a2100de01b8d76817b33e400b8454811f03ac04740a78aca163c2c58681014d015e00d805712fd02e600d90511411024e00d8668811b01fc45c8be5017202240ed8f0704860234043801b125e1fd405e80c3012609742a586071d960fda049c3530125030e05e808d0186036630b8c2e818701fc45c80b90112021c00d808d125e1fd41a981db04ba1c3c07d40bd80fe22e405c80870036023449787f506a6076c05e80fb1c9a359c05c808700fe22e400d808d125e1fd45f280bd049a076c07d83531e0e303c02383f703023ae2049c089012502f603f808904ba02341a982688127024c08440b9811a01fc0ed84730185023679d808902123ddc03f88b90172006c04688111e0e076c387809307ee1a34292408d81123cec05c801b010e023403f8f0704be2f9411a88b90fea3ddc4fe8a0d005641243b8876d0eae1d847f18f61140627ec25184911402))) (q (q (ReplayFast.packedGroup 6 0x1941d3854f0046004c0028505009202bc00c80f1182900566848d151a3e338c01d8d22800b01942a783a700460054100804d17823dc404e809901163ab400c8f5f0046006c0318215000a0d4c1dd8f1902e5013600a8065074e01342ce401580ca0e9c2a780230032178408586c3002a039a032c0650032006c01185030a9e0974617838b0146012403882e3131a12644c940718036140c2a7825d185e0e2c0eb81a10146116c2f48049009a00ac579801b00d3126c1ac404d809a0012032c54f07560106020839f07420e6c59e858f0aca0974024844280831b0c7318041074205e2020c5830d861614011801300d2149c76e81c10882169c31982c6807b140c362845308be0b24090802680670eac01080890bc200cc0cf80e480670eac01080890bc2116400182f101fe006c00890651396108417980a91c4d00861d585e10112006c001863b0022008482e8bed0e461e1c01983d3012e032c1d98d1e8067385c8048e22804301fc1d585e10112004c00d80030c76010412a8033007a35e46bd90090f8a1e045ff8369004235fa01ec07f0756178403e80890026006c0018a690b1a2ffc04883530042092406283c71f72178a019cd571a56353c01e803280bb0c2c2048fa31d7d014e006825c80a3000c0778df507e241da023c6bd00ca2b5201cc1b9003100be19e800280530f7c0648204800700bc0538e0d003e006403f802f000604f402e8029049633240538e0d0072006403f802f000604f402e8df30036011c2bb823f00a5011e001801900ba00a41258df300363224042895480070064014802f014e3834705801b003e000c4c882f3062d000e01780a71c1a000c00f801900ba00a41258cc9007303cc688807700f5000e00c805d0052092c6648003005e37cc03f801b00463d5c2e88bfb00921b0c68880f30b7a0ad42314029805200bc0538e0d04ba022402040299aee006400d8003005600bc0538e0b00ba351c01c8081008e00a431d868d1c160ec47014029803607b46a38e0d1be6087c3fa823f048e00a409985af00e2014438a8023002d01c66f983170642185c28084250c122b5c2718b5d09222b3a023c047005e029c7068e3501ed011e0468019003601fc01780a71c1a09747058081008e3d5c00b820b06e2000c015863b062e01c4341879101c21a92046c02f1c1635dc6a3803907621a347014071805e00640538e0d04ba0204023820b06e201fc7ab81d50036000c015805d00e20d3c121852109aa193c07d404783aa000c6f9801900fe006c04482111ef6117c0234081805e405a001c02f1be6017400c807f003606cc1a6808d14da00140b7814503fa351c0408d7707c2000c0c180b51c12044c2f88dee8103008c6f9801b049601246648e431a2203cc2314003803200bc0538e0d1be60234002814503fa02dc6a3816f00fe29b4011834d06a606cc02e821f003609746bb83e10102037c0c180b5104e1ca470481110e0a07a4001840d05a23afc327816101c61c52046c353005e029c2c68e0c805f0064046802f0a9e006c73c809f06a600ac062849b125e3234131409f811a006473c80dd013e383400d854f002e15e4017805d1be6093c352840b04ea02f2046c08d1b62006402e824d1aee093c66480c30e421cdc00d854f002e163473b83531c0a00ac07387ef093624bc6468656811b153c254802f0ae20372017c01900ba09346bb8df3049e3324061854f0036023411f839f1f7200bc0068e0f0952155c1508d47017a1fcc1ee8e088187036c0fc84f11c1e03d4706402f803201fc15581df03aa36c4061805d049e33241cf8e0300b20ddc7dc808d052609346bb802f1be6153c00d87210e6e1fbc06680bd0016189c0888ba502463442066c01b002e02e44aa89ff06e203a450340c382de01741278cc9073e380c02c824d1aee00347f58e0e8167099c194800d03010176059805d12c102ce12d8089003236340598db1052a01fc15480a71c1a37cc0b8807f00363d5c5fd8a6d00f23c8406140b38032029c706825504b601fc0668bf100860f5c1a08a6d05e6193c38a405d8a9e094427f80b300ba2fdc70640b39be6363400c807f003636c4154829500f6021c4fb808585e202f203dc0e500310176053824d0aea01ec128824d0a9e027402e826d04e20d046f9801900fe006c2bb80870ab6021409587f480bb37cc00c807f17ca01741479089069a02f405c40a78aea006470585cd012d01ee2d98e8680df42c46e4404d828a01ea013c027074e00fc65983cb014e332a013cb3b073600fc1d28655185e103402682dd01661bb4381806f0202009c1e58e1a820318fc36d40b381660f2c66a8bbf1a2902ce6a88bbf1c25029e28180a680df356c691806f1bfd01c600b8cf3006e06fc15d89f711562a5a035c1cd0551011e31787f4801b011c1d2864d09f601c41ed854f0b1a0034080839f074a01ac0628fb9016504061d2807109f6153c0068047214502ce06e809f06f20caa038c047074a03d462f8e7880d712b400c40478202007c1d2839d008e083400f80870752193403887f509f61934023845307522a842ad8633191a19da023c3a902120e7c326804701660062023c4fb0c9a0e941cf83a9003e14fc0118087073a011c06e8e8d1d2e041c086842507be01aa086c0830261041e043840d0942124c33b835313dd) (ReplayFast.packedGroup 6 0x543bc801301d6008c0108423063a0b14375401380120974118800b00fe3934039875a80230044045800907550046045800904ba00041cd80511cf1002e005837100363fdc00b807d025e018c00e834d0017002402d804c8013004403f8009001601ac155824f0dbd002e008812f06e2006c2a780f900fa018c1a6801c801300441a08011040e01fc004800b030a02840ca813f0109002675c801106e20004004808b049a0ebc73a809d0395002600880091d3a1a545ea824f1e41002600682f900220dc4000820702b63ae400484d9191e072a008c01b0a9e03e4294807f009a004403b8067055a097c02b8235049e0934120800d004e3b240098eb905f20b2c1ee819908fa04ac02086210a6a00a45608acf1e461d943b487570f6a0c34452815920fa2b42009c0110a9e01dc026807f055a09041268012804f002c0a2818b014a046c0248071036100462a7827b0099000e1b88001800200ec1a98037000e0f4400140018caa00ec00080d9004d0006008803b01060014044807f0d0219f417881dd017e111c1a78001009a02ac12680d10c71022601d8353006e0a2a041c45900230064002801b0022020c04482c30076024400d8353011902461a78ad08113006c01780830112023624b802a8107001400d8011007200d457080ff05762b9403a8791156622ac041808b025e327c36f84e081130d4c01d4015a0ca0062000c0010029004e00980b2810f000437b40858026035a040c00101cd01f60008cf280f7000404940578002015a025c001009501de000829880bf000402f407380260cba038c013034d01a600083b280cf0004317406380021a9202ac0010b790146000833a809f0004256404d800215da024c0130351010e009853a808300044ee40398002272a01bc001018900d60008986806300044c9402f80022632016c00112a900a60008982804700044c84021800225fa00fc0011315004e0008012802b006c00280110086131a000c001006a0064272801b003e000c00a841b079e00b200ac003131e0082000c029000200540118019003e00bc0ba82f120c900a600a8089046204242ad801900361544018820b069a031a000c019002a022407780d50212007c1b3820b035a00bc00080550dda00a43af82fb064500d61d284e5067a005401180890212006400f877920ca05d406a80550359005600a801f1bfa13bc2738dff001a37ea00ac0150112331c0118019006a0bc4006839f074a014200acd73006e13b427b80151bf500de0448cc71ae603bc0228e2900b237d41cf8023003200d600f90b08063021c01880bb03ca00ac1068068806302241ef8087060a083c018801901aa007c017803f02ea041400140318282147c237402f8112007c017802300320e943bc402f8112007c08180028047008c07e402d801a389a010c3cf1af900561d28002800f001c6918015001a016a003c021196617d400a85b50062338c003804f03f23454391839f0f0e347c33284bc804317d41d48036802b3424017802d0062338c27b8385006a008411687230f0e1c9c3af8015000e347c3329009064a345417d8037096500be020803119c600846918007009e00ba01bc03119c6347c3328048804300b41c280210e82110a010c045002e00841d48038804301140068d1f196600c4671800703a600dc68a4015802a00dc0168031070a00642a88020802b0064149802d0062338c27b8385006a001c00d80371a2a08ac39087290e5a1bbc6028ce90f3e32cc127804d002900de3468031806200dc02dc0050b9900de038801900c600c4084806700b600da033c03100c6347c00c80971a42096c684807100fe00b41c283ab0212006c11f807313ba1fd4332845100ce1632039c0311a3e006404b8e151a4101c6031802d070a00c400c83ab0212006c0038465089e17844aa8017057606e44fb850504b6090c25f84da80cb0014794406387420064045801b005a00c400383850066282c02dc2f30cc900c6128800d1a460bc466a8d09005a00c46594041875232ca018c601005d001e00382f10081001e0208007005a335420e8d09063e05d4659824b04a233a468f819b006101060208ce3000e18ec006825d009b00640068d1f005a0e842c08d15081a06d40f38c511a4101060038d23005a338c27b8385006a08b439387cd0b0217dc020402f873e3452003c007001a347c017802d1a1201341258ce90a2a3adc3e0872d0742345402d82fd05da340a026c045000e00bc671802d001a347c2758385006a08ac3918787201200c2003c02f0752347c0168d23005e34240248ce3049633a41ab80070f8a340c3c0827f05d63352024c02d0dfa00c61d08d14805f32cc0178d0902ea33540248d1f005a00c402682f51a45013620d81f08093338c0068d2303f21c9c3e6802d09ee0b9c681841b200100be6598d0902ea0bc466a402d9a2201240178ce303de00b2024c02d08623442016cd1119aa00b400690071a3e32cc0318ce3009a345402c804880c7344466a860d005b344401683a719660e941cd8d151a46347c2748d090cca4062017cd11074a347c031802f19a9018e688802d0a52089400a804d87363442024cd11005a1f4c39486ef00e605d46844041870a106c1ae8e790ce200ee002858c805b00b41d38cb2800b153c00280410b4a174436180ce800b)) (q (ReplayFast.packedGroup 5 0xd4c00040038016000a007c293009100363c88002800f001c006845b008a0cda002c1af0009000e0078011002e006c00180128023011400884991549004600884a1069a005200dc34f0932005e0228aaa802b01140154013808a2a92008c45300e9003e02480188017000c02280170016117c229801d00760064008800f0ef2016c2bc80d3006a008c24485fb003e426417a80c08023000c01d800b008d003e00b800300560dc4068803d0082012c01c800f0029002e1b8800b006d003e02785fb05b1002e00e800b05e6014a005c04508a6118422f803f0016071414183f10fea262411f805c801702b422f844b08c2114c022800f001600da007c4530071002e0d980570b5e2b9456f8acb140200d401e8bc7001500060078045002e000c0098529049a154400087f506b201540b18231176a006415b80788003004400180010035004e0018001002601140378016803700dc51d4013802600cc00c40138006010a008c045002e000c000801d074a00fc021801100aa03ac00c4011802e0004037400f803a003c12985510035003e00e825c801b00641b88014800f001c00c834d0029001e00680370162001a006c0450059002e0fb836f0ee21f943d1870d02aa3c74859809500523f74012805900da14ac1c8872f1ca5001615d859b0e8a1f543fc85c5046a14a400e825a80070d4c0058003000a003400c808f009100360108c090101002e22583710d8a12ec0ea800b009a0062005c353006e1b141f68005164a114c00e800b001a001c0588e8701b20e6c15785aa80171a1458685ed080200dc003841100bd00161a980370d8a12ec0e886e1000a0fd4225800f1cf1001600888990d8a12ec0e886e10026114c2b2802700163b042048004806701143fa80d1009100760198003074e007473c4033803a0e841d383a900c2011400c8e8700fe012401980150a4a3ee406882ab1022026a030c01900923ee4030401d874e007403480dc80c30004229800b003a00ec00980610885001651e800505f1018633e82be80b700641a6835300950086032802080af019407e401780ca005a028c06500f500560328014809f019402b404b80ca012a026c06500ed0126032804c80830194020403980ca00e2023c3a51cf1006e00c8065046a14a400d804f002a0184020803d047e1ffc02b40438002183c3608685008609aa01ec5b5008d00a619080ec800b001461b4027800a2702010c03d000100760028086802b002405c4013800a045a008c45f0001002e22580008013002402d800b00fe004413d82aa8023118400d80f908ca002c00480d105260004045896f0dbe090401380112162) (ReplayFast.packedGroup 2 0x183710001000e000804500060d3c01880450006126401740038002000c097816f000d000e02b8001008a00141a7800915f6283458086bb000500260008045069a129401540058002116407f4003915600140068abe8003000400480188003006400780010006012c24c80508003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26859 : (runProg 6 (evenMask 217) (s26859,get4 s26859 0) p26859).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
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
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h38 h40 h46 h84 h86 h88 h90 h92 h94 h100 h102 h104 h108
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26859 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3885,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z787 79),(R Z4945 u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2121,(R (R Z6142 u40 40) u104 104),Z2121,Z2121⟩,⟨Z2992,(R Z7687 u92 92),Z2992,Z2992⟩⟩,⟨⟨(R u84 Z181 84),Z4182,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1086,Z5176,Z1086,Z1086⟩,⟨(R u46 (R u38 Z2350 38) 46),(R (R Z6574 u40 40) u104 104),(R u46 (R u38 Z2350 38) 46),(R u46 (R u38 Z2350 38) 46)⟩,(R u94 Z3218 94)⟩,⟨⟨Z380,Z4527,Z380,Z380⟩,⟨Z1349,(R Z5417 u86 86),Z1349,Z1349⟩,⟨(R u113 Z2572 113),(R Z6958 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3413⟩,⟨⟨(R Z591 u44 44),(R Z4787 u86 86),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5743,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2775,Z7294,Z2775,Z2775⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4006,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4987,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2156,Z6235,Z2156,Z2156⟩,⟨(R u63 Z3025 63),(R (R Z7822 u40 40) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4294 u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1167,(R Z5321 u86 86),Z1167,Z1167⟩,⟨(R u46 (R u38 Z2366 38) 46),(R (R Z6648 u40 40) u104 104),(R u46 (R u38 Z2366 38) 46),(R u46 (R u38 Z2366 38) 46)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u65 Z446 65),Z4646,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1413,Z5463,Z1413,Z1413⟩,⟨(R u113 Z2633 113),(R (R Z7020 u40 40) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3488⟩,⟨⟨(R u79 Z645 79),Z4809,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5850,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u127 Z2834 127),(R Z7405 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4052,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z949 84),Z5049,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u108 Z2224 108),(R Z6366 u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3089⟩,⟨⟨(R Z295 u102 102),Z4342,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1198,(R Z5352 u86 86),Z1198,Z1198⟩,⟨(R u49 Z2514 49),(R (R (R Z6799 u40 40) u88 88) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u90 Z491 90),Z4710,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u94 (R u90 Z1527 90) 94),Z5587,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨Z2684,(R Z7094 u88 88),Z2684,Z2684⟩,Z3538⟩,⟨⟨(R u94 Z709 94),Z4856,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1923,Z5978,Z1923,Z1923⟩,⟨(R Z2882 u40 40),(R (R (R Z7494 u40 40) u88 88) u104 104),(R Z2882 u40 40),(R Z2882 u40 40)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4130,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1025,(R Z5087 u86 86),Z1025,Z1025⟩,⟨(R u108 (R u100 Z2286 100) 108),(R (R (R Z6466 u40 40) u92 92) u104 104),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,(R u127 Z3152 127)⟩,⟨⟨(R u79 Z335 79),Z4456,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1280,(R Z5399 u86 86),Z1280,Z1280⟩,⟨(R u113 Z2538 113),(R Z6905 u92 92),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3326⟩,⟨⟨(R u79 Z545 79),Z4748,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5647,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2727 113),(R Z7188 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3589⟩,⟨⟨(R u79 Z752 79),Z4903,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z2024 u104 104),Z6062,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2940 113),(R (R (R Z7549 u40 40) u88 88) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3976,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z791 79),(R Z4949 u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2133,Z6162,Z2133,Z2133⟩,⟨(R u90 Z3001 90),(R (R Z7748 u40 40) u104 104),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),(R Z4256 u86 86),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z1095,Z5185,Z1095,Z1095⟩,⟨(R u46 Z2354 46),(R (R Z6602 u40 40) u104 104),(R u46 Z2354 46),(R u46 Z2354 46)⟩,(R u63 Z3234 63)⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4536,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1364,Z5440,Z1364,Z1364⟩,⟨(R u113 Z2576 113),(R (R (R Z6975 u40 40) u92 92) u104 104),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3432⟩,⟨⟨Z602,(R Z4793 u86 86),Z602,Z602⟩,⟨(R u100 Z1752 100),Z5747,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2801 u86 86),(R (R Z7308 u88 88) u92 92),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3647⟩⟩,⟨⟨⟨Z35,Z4026,Z35,Z35⟩,⟨(R (R Z886 u20 20) u26 26),Z5007,(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨Z2170,(R Z6302 u92 92),Z2170,Z2170⟩,(R u127 Z3049 127)⟩,⟨⟨(R u65 Z239 65),(R Z4299 u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1177 u88 88),(R Z5325 u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6670,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u65 Z452 65),Z4664,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1464,Z5488,Z1464,Z1464⟩,⟨Z2647,Z7038,Z2647,Z2647⟩,Z3495⟩,⟨⟨(R u79 Z657 79),Z4827,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5863,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u127 Z2846 127),(R Z7411 u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4074,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z969,Z5053,Z969,Z969⟩,⟨(R u108 Z2272 108),(R Z6390 u88 88),(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u108 Z3105 108)⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4350,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1205 u20 20),(R Z5365 u86 86),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u113 Z2526 113),(R (R Z6841 u40 40) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u90 Z502 90),Z4720,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u94 (R u90 Z1533 90) 94),Z5602,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u84 Z2688 84),Z7131,(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3547⟩,⟨⟨(R u15 Z727 15),Z4885,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u46 (R u38 Z1932 38) 46),Z5998,(R u46 (R u38 Z1932 38) 46),(R u46 (R u38 Z1932 38) 46)⟩,⟨Z2886,(R (R (R (R Z7505 u40 40) u88 88) u92 92) u104 104),Z2886,Z2886⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4145,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1064,Z5098,Z1064,Z1064⟩,⟨Z2295,(R Z6482 u92 92),Z2295,Z2295⟩,(R u127 Z3163 127)⟩,⟨⟨(R u79 Z344 79),Z4470,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R Z5404 u86 86),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u49 Z2543 49),(R (R Z6925 u40 40) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3352⟩,⟨⟨(R u79 Z556 79),Z4753,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1627 u30 30),Z5660,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u113 Z2738 113),(R (R Z7203 u88 88) u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3595⟩,⟨⟨(R u15 Z759 15),Z4910,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2029,(R (R Z6075 u40 40) u104 104),Z2029,Z2029⟩,⟨(R u113 Z2952 113),(R Z7564 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3987 u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z810,Z4955,Z810,Z810⟩,⟨(R u46 Z2142 46),Z6194,(R u46 Z2142 46),(R u46 Z2142 46)⟩,⟨(R u90 Z3006 90),Z7758,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4270 u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1102 u30 30),Z5189,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u46 Z2358 46),Z6626,(R u46 Z2358 46),(R u46 Z2358 46)⟩,(R u63 Z3247 63)⟩,⟨⟨Z406,Z4544,Z406,Z406⟩,⟨(R Z1388 u92 92),Z5450,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u49 Z2596 49),(R (R Z6994 u40 40) u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3437⟩,⟨⟨(R Z612 u92 92),(R Z4797 u86 86),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z1788 u36 36),Z5751,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2805 u86 86) u102 102),(R (R Z7370 u40 40) u104 104),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4034,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u90 (R u84 Z904 84) 90),Z5033,(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨Z2182,Z6318,Z2182,Z2182⟩,(R u127 Z3057 127)⟩,⟨⟨(R u38 Z262 38),(R Z4304 u86 86),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1184,(R Z5344 u86 86),Z1184,Z1184⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6716,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3267 63)⟩,⟨⟨Z463,Z4684,Z463,Z463⟩,⟨(R Z1470 u30 30),Z5493,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2670 u20 20) u36 36),Z7079,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3503⟩,⟨⟨Z669,Z4837,Z669,Z669⟩,⟨(R u38 Z1875 38),Z5868,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u127 Z2852 127),(R (R Z7446 u40 40) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4104,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1012 84),(R Z5075 u86 86),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u108 (R u100 Z2277 100) 108),Z6418,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,(R Z3119 u92 92)⟩,⟨⟨(R u15 Z314 15),Z4358,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1259 u26 26),(R Z5369 u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u113 Z2530 113),(R (R Z6868 u40 40) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3299 127)⟩,⟨⟨Z512,Z4732,Z512,Z512⟩,⟨(R u94 Z1542 94),Z5607,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u100 (R u84 Z2693 84) 100),(R (R Z7145 u40 40) u104 104),(R u100 (R u84 Z2693 84) 100),(R u100 (R u84 Z2693 84) 100)⟩,Z3560⟩,⟨⟨(R u79 Z742 79),Z4891,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u46 (R u38 Z1942 38) 46),Z6026,(R u46 (R u38 Z1942 38) 46),(R u46 (R u38 Z1942 38) 46)⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z7523 u88 88),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,Z3829⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4158,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1072 u86 86),Z5124,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2315,Z6538,Z2315,Z2315⟩,Z3177⟩,⟨⟨Z356,Z4498,Z356,Z356⟩,⟨(R u94 (R u90 Z1331 90) 94),(R Z5409 u86 86),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R u49 Z2548 49),(R (R Z6939 u40 40) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3359⟩,⟨⟨Z567,Z4761,Z567,Z567⟩,⟨(R (R Z1657 u88 88) u92 92),Z5730,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2745 113),(R Z7214 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3616⟩,⟨⟨(R u15 Z763 15),Z4918,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2095,Z6102,Z2095,Z2095⟩,⟨(R u113 Z2958 113),(R (R Z7617 u40 40) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3998,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4965,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2146,Z6210,Z2146,Z2146⟩,⟨(R u90 Z3011 90),(R (R Z7781 u40 40) u104 104),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4286 u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1150,(R Z5315 u86 86),Z1150,Z1150⟩,⟨(R u46 (R u38 Z2362 38) 46),(R (R Z6644 u40 40) u104 104),(R u46 (R u38 Z2362 38) 46),(R u46 (R u38 Z2362 38) 46)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u65 Z434 65),Z4552,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1393,Z5459,Z1393,Z1393⟩,⟨(R u113 Z2621 113),Z7007,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3463⟩,⟨⟨(R u15 Z622 15),Z4802,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1817,Z5846,Z1817,Z1817⟩,⟨(R u63 Z2814 63),(R (R Z7399 u88 88) u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3699⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4042,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z939 u20 20),Z5040,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R Z2214 u44 44),Z6346,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3068⟩,⟨⟨Z268,(R Z4312 u86 86),Z268,Z268⟩,⟨Z1191,(R Z5348 u86 86),Z1191,Z1191⟩,⟨(R (R Z2479 u40 40) u44 44),Z6749,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,(R u63 Z3271 63)⟩,⟨⟨(R Z483 u26 26),Z4700,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u94 Z1481 94),Z5504,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2678,(R Z7085 u88 88),Z2678,Z2678⟩,Z3527⟩,⟨⟨Z702,Z4852,Z702,Z702⟩,⟨(R Z1918 u102 102),Z5954,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2872,(R (R Z7472 u40 40) u104 104),Z2872,Z2872⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4125 u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z5082 u86 86),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u108 (R u100 Z2282 100) 108),Z6446,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,(R u63 Z3128 63)⟩,⟨⟨(R u15 Z320 15),Z4426,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1265 90),(R Z5393 u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u113 Z2534 113),Z6899,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3318⟩,⟨⟨(R u15 Z531 15),Z4738,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5636,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2707 49),(R (R Z7156 u40 40) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3578⟩,⟨⟨(R u79 Z747 79),Z4899,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1989,Z6043,Z1989,Z1989⟩,⟨(R u49 Z2920 49),(R (R (R Z7532 u40 40) u88 88) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3842⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4174,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1079,Z5146,Z1079,Z1079⟩,⟨(R Z2344 u110 110),Z6558,(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R Z3199 u30 30)⟩,⟨⟨(R Z376 u40 40),Z4510,(R Z376 u40 40),(R Z376 u40 40)⟩,⟨(R (R u90 Z1338 90) u92 92),(R Z5413 u86 86),(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨(R u113 Z2568 113),(R Z6949 u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3395⟩,⟨⟨(R Z587 u44 44),Z4766,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5736,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u38 Z2767 38),(R (R Z7258 u40 40) u104 104),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3620⟩,⟨⟨(R u15 Z767 15),(R Z4939 u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2113,(R Z6122 u92 92),Z2113,Z2113⟩,⟨Z2976,(R (R (R Z7667 u40 40) u92 92) u104 104),Z2976,Z2976⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3895,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z788 79),(R Z4946 u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2122,(R (R Z6144 u40 40) u104 104),Z2122,Z2122⟩,⟨(R u90 Z2995 90),(R (R Z7734 u40 40) u104 104),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z4186,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1088,Z5177,Z1088,Z1088⟩,⟨(R u46 Z2351 46),Z6590,(R u46 Z2351 46),(R u46 Z2351 46)⟩,(R u94 Z3221 94)⟩,⟨⟨Z390,Z4528,Z390,Z390⟩,⟨Z1355,Z5432,Z1355,Z1355⟩,⟨(R u113 Z2573 113),(R (R Z6964 u40 40) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3417⟩,⟨⟨Z593,(R Z4788 u86 86),Z593,Z593⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5744,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2781,(R Z7295 u92 92),Z2781,Z2781⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4008,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4988,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u108 Z2164 108),(R (R Z6266 u40 40) u104 104),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u63 Z3031 63),(R (R Z7830 u40 40) u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4296 u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1168,(R Z5322 u86 86),Z1168,Z1168⟩,⟨(R u46 Z2367 46),(R (R Z6650 u40 40) u104 104),(R u46 Z2367 46),(R u46 Z2367 46)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u65 Z447 65),Z4648,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1415 u20 20) u26 26),Z5481,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u113 Z2634 113),(R (R Z7021 u40 40) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3489⟩,⟨⟨(R u79 Z646 79),Z4810,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u100 Z1854 100),Z5852,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u127 Z2837 127),(R Z7408 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4058 u86 86),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z950 84),Z5050,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2241,(R (R (R Z6374 u40 40) u88 88) u104 104),Z2241,Z2241⟩,(R Z3094 u44 44)⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4344,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1202,(R Z5359 u86 86),Z1202,Z1202⟩,⟨(R u49 Z2515 49),(R Z6803 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u90 Z495 90),Z4712,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u94 Z1529 94),Z5591,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u100 Z2685 100),(R (R (R Z7111 u40 40) u92 92) u104 104),(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3540⟩,⟨⟨(R u94 Z711 94),Z4857,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u46 (R u38 Z1929 38) 46),(R Z5982 u92 92),(R u46 (R u38 Z1929 38) 46),(R u46 (R u38 Z1929 38) 46)⟩,⟨(R Z2883 u40 40),(R Z7498 u88 88),(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4132,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1046,Z5089,Z1046,Z1046⟩,⟨(R u108 Z2287 108),(R (R (R Z6467 u40 40) u92 92) u104 104),(R u108 Z2287 108),(R u108 Z2287 108)⟩,(R u127 Z3153 127)⟩,⟨⟨(R u79 Z340 79),Z4458,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1287,(R Z5400 u86 86),Z1287,Z1287⟩,⟨(R u113 Z2540 113),(R (R Z6910 u40 40) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3327⟩,⟨⟨(R u79 Z550 79),Z4749,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5648,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2731 113),(R Z7190 u92 92),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3591⟩,⟨⟨(R u79 Z754 79),(R Z4905 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2025 u104 104),Z6066,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2943 113),(R (R (R Z7550 u40 40) u88 88) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3978,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z792 79),(R Z4950 u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2135,Z6166,Z2135,Z2135⟩,⟨Z3002,(R (R Z7751 u40 40) u104 104),Z3002,Z3002⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),(R Z4262 u86 86),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R Z1097 u30 30),Z5186,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u46 Z2355 46),(R (R Z6604 u40 40) u104 104),(R u46 Z2355 46),(R u46 Z2355 46)⟩,(R u63 Z3237 63)⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4538,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1366,Z5441,Z1366,Z1366⟩,⟨(R u113 Z2577 113),(R Z6979 u92 92),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3433⟩,⟨⟨(R u108 Z604 108),(R Z4794 u86 86),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u100 Z1753 100),Z5748,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R Z2802 u86 86) u102 102),(R (R (R Z7313 u40 40) u88 88) u104 104),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4028,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z887 u20 20),Z5008,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u108 Z2176 108),(R Z6303 u92 92),(R u108 Z2176 108),(R u108 Z2176 108)⟩,(R u127 Z3050 127)⟩,⟨⟨Z244,(R Z4300 u86 86),Z244,Z244⟩,⟨(R Z1179 u88 88),(R Z5326 u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6702,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3264⟩,⟨⟨Z455,Z4672,Z455,Z455⟩,⟨Z1465,Z5490,Z1465,Z1465⟩,⟨Z2652,(R (R Z7046 u40 40) u104 104),Z2652,Z2652⟩,Z3496⟩,⟨⟨(R u79 Z658 79),Z4834,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5864,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u127 Z2847 127),(R (R Z7416 u40 40) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4078,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z999 84),Z5054,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z6398 u88 88),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,(R u108 Z3109 108)⟩,⟨⟨Z300,Z4352,Z300,Z300⟩,⟨Z1235,(R Z5366 u86 86),Z1235,Z1235⟩,⟨(R u113 Z2527 113),(R (R Z6856 u40 40) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u90 Z504 90),Z4724,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u94 Z1536 94),Z5603,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u100 (R u84 Z2689 84) 100),Z7134,(R u100 (R u84 Z2689 84) 100),(R u100 (R u84 Z2689 84) 100)⟩,Z3553⟩,⟨⟨(R u15 Z728 15),Z4886,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u46 (R u38 Z1933 38) 46),(R (R Z6002 u40 40) u104 104),(R u46 (R u38 Z1933 38) 46),(R u46 (R u38 Z1933 38) 46)⟩,⟨(R Z2907 u88 88),(R (R Z7506 u88 88) u92 92),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3820⟩⟩,⟨⟨⟨Z141,Z4146,Z141,Z141⟩,⟨Z1065,Z5099,Z1065,Z1065⟩,⟨(R u46 Z2300 46),(R Z6486 u92 92),(R u46 Z2300 46),(R u46 Z2300 46)⟩,(R u127 Z3164 127)⟩,⟨⟨(R u79 Z346 79),Z4482,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1322 90),(R Z5405 u86 86),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u49 Z2544 49),(R Z6932 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3353⟩,⟨⟨(R u79 Z557 79),Z4755,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1629 u30 30),Z5702,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2739 113),(R (R (R Z7208 u40 40) u88 88) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3613⟩,⟨⟨(R u15 Z760 15),Z4914,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2083,(R (R Z6076 u40 40) u104 104),Z2083,Z2083⟩,⟨(R u113 Z2953 113),(R Z7565 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3988 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z811,Z4959,Z811,Z811⟩,⟨(R u46 Z2143 46),Z6198,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3008,(R (R Z7769 u40 40) u104 104),Z3008,Z3008⟩⟩,⟨⟨(R u1 Z206 1),(R Z4271 u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1129,Z5190,Z1129,Z1129⟩,⟨(R u46 (R u38 Z2359 38) 46),(R (R Z6630 u40 40) u104 104),(R u46 (R u38 Z2359 38) 46),(R u46 (R u38 Z2359 38) 46)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u1 Z414 1),Z4546,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1389 u92 92),Z5456,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u49 Z2597 49),Z6998,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3451⟩,⟨⟨Z618,(R Z4798 u86 86),Z618,Z618⟩,⟨(R Z1789 u36 36),Z5752,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2806,(R (R Z7380 u40 40) u104 104),Z2806,Z2806⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4036,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u90 (R u84 Z905 84) 90),Z5034,(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨(R Z2187 u110 110),(R (R Z6323 u40 40) u104 104),(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R u127 Z3061 127)⟩,⟨⟨(R u38 Z263 38),(R Z4306 u86 86),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1185,(R Z5345 u86 86),Z1185,Z1185⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6724 u40 40) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 Z3268 63)⟩,⟨⟨Z472,Z4694,Z472,Z472⟩,⟨(R Z1471 u30 30),Z5499,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2671 u20 20) u36 36),Z7080,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3505⟩,⟨⟨Z671,Z4838,Z671,Z671⟩,⟨Z1885,Z5869,Z1885,Z1885⟩,⟨Z2855,Z7450,Z2855,Z2855⟩,Z3761⟩⟩,⟨⟨⟨Z88,Z4108,Z88,Z88⟩,⟨(R (R (R u84 Z1017 84) u88 88) u92 92),(R Z5077 u86 86),(R (R (R u84 Z1017 84) u88 88) u92 92),(R (R (R u84 Z1017 84) u88 88) u92 92)⟩,⟨(R u108 (R u100 Z2279 100) 108),Z6426,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,Z3124⟩,⟨⟨(R u15 Z315 15),Z4360,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1260 u26 26),(R Z5370 u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u113 Z2531 113),(R Z6889 u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u15 Z518 15),Z4733,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u94 (R u90 Z1545 90) 94),Z5630,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨Z2700,Z7146,Z2700,Z2700⟩,Z3561⟩,⟨⟨(R u79 Z743 79),Z4894,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1943 38),Z6030,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R (R Z7524 u40 40) u88 88) u104 104),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,Z3830⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4164,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1074 u86 86),Z5125,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2321,(R (R Z6542 u40 40) u104 104),Z2321,Z2321⟩,Z3182⟩,⟨⟨Z365,Z4500,Z365,Z365⟩,⟨(R u94 (R u90 Z1332 90) 94),(R Z5410 u86 86),(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨(R u49 Z2549 49),Z6943,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3378⟩,⟨⟨Z576,Z4762,Z576,Z576⟩,⟨Z1659,Z5732,Z1659,Z1659⟩,⟨Z2750,(R (R (R Z7231 u40 40) u92 92) u104 104),Z2750,Z2750⟩,Z3617⟩,⟨⟨(R u15 Z764 15),Z4919,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2108,Z6110,Z2108,Z2108⟩,⟨Z2961,(R (R (R Z7645 u40 40) u92 92) u104 104),Z2961,Z2961⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4000,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4983,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u46 Z2153 46),Z6222,(R u46 Z2153 46),(R u46 Z2153 46)⟩,⟨Z3012,(R (R Z7800 u40 40) u104 104),Z3012,Z3012⟩⟩,⟨⟨(R u65 Z225 65),(R Z4288 u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1153,(R Z5316 u86 86),Z1153,Z1153⟩,⟨(R u46 (R u38 Z2363 38) 46),(R (R Z6645 u40 40) u104 104),(R u46 (R u38 Z2363 38) 46),(R u46 (R u38 Z2363 38) 46)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u65 Z437 65),Z4624,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1400,Z5460,Z1400,Z1400⟩,⟨(R u113 Z2622 113),(R (R Z7009 u40 40) u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3464⟩,⟨⟨(R u15 Z630 15),Z4805,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5847,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u63 Z2815 63),(R Z7401 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4044,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z940 u20 20),Z5044,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u108 Z2217 108),(R Z6350 u88 88),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3071⟩,⟨⟨Z275,Z4326,Z275,Z275⟩,⟨Z1192,(R Z5349 u86 86),Z1192,Z1192⟩,⟨(R (R Z2504 u104 104) u110 110),Z6762,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,(R u63 Z3272 63)⟩,⟨⟨(R Z484 u26 26),Z4704,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u94 Z1482 94),Z5505,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u100 Z2681 100),(R (R (R Z7088 u40 40) u88 88) u104 104),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3528⟩,⟨⟨(R u94 Z703 94),Z4853,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R Z1919 u102 102),Z5958,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2877,Z7486,Z2877,Z2877⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4126 u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R u84 Z1021 84) u88 88) u92 92),(R Z5084 u86 86),(R (R (R u84 Z1021 84) u88 88) u92 92),(R (R (R u84 Z1021 84) u88 88) u92 92)⟩,⟨(R u108 (R u100 Z2283 100) 108),(R Z6454 u92 92),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,(R u63 Z3138 63)⟩,⟨⟨(R u79 Z328 79),Z4440,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1267 90),(R Z5394 u86 86),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u113 Z2535 113),Z6900,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3320⟩,⟨⟨(R u79 Z539 79),Z4740,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5637,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2717 49),(R (R Z7157 u40 40) u104 104),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3579⟩,⟨⟨(R u79 Z748 79),Z4900,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1998 u40 40),(R Z6046 u88 88),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u49 Z2921 49),(R Z7536 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3843⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4176,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1080,Z5147,Z1080,Z1080⟩,⟨(R Z2345 u110 110),Z6562,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3208⟩,⟨⟨(R Z377 u40 40),Z4522,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1341,(R Z5414 u86 86),Z1341,Z1341⟩,⟨(R u113 Z2569 113),(R Z6951 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3397⟩,⟨⟨(R Z588 u44 44),Z4767,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5737,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2768,(R (R Z7275 u40 40) u104 104),Z2768,Z2768⟩,Z3632⟩,⟨⟨(R u15 Z768 15),(R Z4940 u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2115,Z6130,Z2115,Z2115⟩,⟨Z2977,(R (R (R Z7670 u40 40) u92 92) u104 104),Z2977,Z2977⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3971,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z789 79),(R Z4947 u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2125,Z6146,Z2125,Z2125⟩,⟨Z2997,(R (R Z7741 u40 40) u104 104),Z2997,Z2997⟩⟩,⟨⟨(R u84 Z184 84),Z4188,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1089,Z5183,Z1089,Z1089⟩,⟨(R u46 Z2352 46),Z6594,(R u46 Z2352 46),(R u46 Z2352 46)⟩,(R Z3224 u110 110)⟩,⟨⟨(R Z400 u88 88),Z4532,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1356,Z5436,Z1356,Z1356⟩,⟨(R u113 Z2574 113),Z6968,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3418⟩,⟨⟨(R u108 Z595 108),(R Z4791 u86 86),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1712,Z5745,Z1712,Z1712⟩,⟨Z2790,(R (R Z7300 u40 40) u104 104),Z2790,Z2790⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4018,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z864,Z5004,Z864,Z864⟩,⟨(R u108 Z2165 108),Z6298,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u63 Z3037 63),(R (R Z7831 u40 40) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4297 u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1171,(R Z5323 u86 86),Z1171,Z1171⟩,⟨(R u46 (R u38 Z2368 38) 46),(R (R Z6652 u40 40) u104 104),(R u46 (R u38 Z2368 38) 46),(R u46 (R u38 Z2368 38) 46)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u65 Z449 65),Z4656,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1418 u20 20) u26 26),Z5484,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u113 Z2635 113),Z7034,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3491⟩,⟨⟨(R u79 Z648 79),Z4811,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5857,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u127 Z2840 127),(R Z7409 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4060 u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z951 84),Z5051,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u108 Z2269 108),(R (R (R Z6375 u40 40) u88 88) u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R Z3096 u44 44)⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4348,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1203 u20 20),(R Z5360 u86 86),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u49 Z2524 49),(R Z6805 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u90 Z497 90),Z4716,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u94 Z1530 94),Z5600,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u84 Z2686 84),(R Z7116 u92 92),(R u84 Z2686 84),(R u84 Z2686 84)⟩,Z3542⟩,⟨⟨(R u94 Z714 94),Z4858,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u38 Z1930 38),Z5990,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R Z2884 u40 40),(R (R Z7502 u88 88) u92 92),(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4142,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1048,Z5091,Z1048,Z1048⟩,⟨(R u108 (R u100 Z2288 100) 108),(R (R (R Z6468 u40 40) u92 92) u104 104),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,(R u127 Z3154 127)⟩,⟨⟨(R u79 Z341 79),Z4460,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R Z5401 u86 86),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2541,Z6915,Z2541,Z2541⟩,Z3328⟩,⟨⟨(R u79 Z551 79),Z4750,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5650,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2732 113),(R (R Z7195 u40 40) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3593⟩,⟨⟨(R u79 Z757 79),Z4906,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2027 u104 104),Z6070,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2946 113),(R (R (R Z7551 u40 40) u88 88) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3980,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z793 79),(R Z4951 u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2136,(R Z6178 u88 88),Z2136,Z2136⟩,⟨Z3003,(R (R Z7752 u40 40) u104 104),Z3003,Z3003⟩⟩,⟨⟨Z194,(R Z4264 u86 86),Z194,Z194⟩,⟨(R Z1100 u30 30),Z5187,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u46 (R u38 Z2356 38) 46),Z6618,(R u46 (R u38 Z2356 38) 46),(R u46 (R u38 Z2356 38) 46)⟩,(R u63 Z3238 63)⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4540,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1367,Z5442,Z1367,Z1367⟩,⟨Z2594,(R Z6980 u92 92),Z2594,Z2594⟩,Z3434⟩,⟨⟨(R u108 Z606 108),(R Z4795 u86 86),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1763 u102 102),Z5749,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R Z2803 u86 86) u102 102),(R (R Z7355 u40 40) u104 104),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4030,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z888 u20 20) u26 26),Z5009,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u108 Z2177 108),Z6310,(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u127 Z3051 127)⟩,⟨⟨Z247,(R Z4302 u86 86),Z247,Z247⟩,⟨(R Z1180 u88 88),(R Z5340 u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6706,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3265 63)⟩,⟨⟨Z459,Z4676,Z459,Z459⟩,⟨Z1466,Z5491,Z1466,Z1466⟩,⟨Z2658,Z7051,Z2658,Z2658⟩,Z3498⟩,⟨⟨(R u79 Z659 79),Z4835,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1871,Z5865,Z1871,Z1871⟩,⟨(R u127 Z2849 127),(R (R (R Z7427 u40 40) u92 92) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4080,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1000 84),Z5055,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u108 Z2275 108),Z6410,(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u108 Z3111 108)⟩,⟨⟨(R u15 Z308 15),Z4354,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1247,(R Z5367 u86 86),Z1247,Z1247⟩,⟨(R u113 Z2528 113),(R (R Z6866 u40 40) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u90 Z505 90),Z4726,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u94 (R u90 Z1538 90) 94),Z5604,(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u84 Z2691 84),Z7136,(R u84 Z2691 84),(R u84 Z2691 84)⟩,Z3555⟩,⟨⟨(R u15 Z732 15),Z4887,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1934 38),Z6018,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R Z7509 u88 88) u92 92),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,Z3823⟩⟩,⟨⟨⟨Z152,Z4147,Z152,Z152⟩,⟨(R Z1070 u86 86),Z5100,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2312,(R Z6490 u92 92),Z2312,Z2312⟩,(R u127 Z3165 127)⟩,⟨⟨Z349,Z4488,Z349,Z349⟩,⟨(R u90 Z1323 90),(R Z5406 u86 86),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u49 Z2545 49),Z6933,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3355⟩,⟨⟨Z562,Z4756,Z562,Z562⟩,⟨(R Z1630 u30 30),Z5725,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u113 Z2743 113),(R Z7212 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3614⟩,⟨⟨(R u15 Z761 15),Z4916,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2084,Z6090,Z2084,Z2084⟩,⟨(R u113 Z2955 113),(R (R (R Z7571 u40 40) u92 92) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3990,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4962,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2144,Z6202,Z2144,Z2144⟩,⟨(R u90 Z3009 90),(R (R Z7779 u40 40) u104 104),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4272 u86 86),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1130,Z5192,Z1130,Z1130⟩,⟨(R u46 Z2360 46),(R (R Z6632 u40 40) u104 104),(R u46 Z2360 46),(R u46 Z2360 46)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u1 Z415 1),Z4548,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1390 u92 92),Z5457,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u49 Z2598 49),(R (R Z7002 u40 40) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3456⟩,⟨⟨(R u15 Z619 15),Z4800,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u100 Z1796 100),Z5832,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u63 Z2808 63),(R (R Z7381 u40 40) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4038,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z917,Z5038,Z917,Z917⟩,⟨Z2189,Z6338,Z2189,Z2189⟩,(R u127 Z3062 127)⟩,⟨⟨Z264,(R Z4308 u86 86),Z264,Z264⟩,⟨Z1186,(R Z5346 u86 86),Z1186,Z1186⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6728,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u63 Z3269 63)⟩,⟨⟨(R Z480 u26 26),Z4696,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u94 Z1478 94),Z5500,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R (R Z2672 u20 20) u36 36),Z7081,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,Z3506⟩,⟨⟨(R u46 Z689 46),Z4845,(R u46 Z689 46),(R u46 Z689 46)⟩,⟨Z1912,Z5870,Z1912,Z1912⟩,⟨Z2859,Z7459,Z2859,Z2859⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4110,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R (R u84 Z1018 84) u88 88) u92 92),(R Z5080 u86 86),(R (R (R u84 Z1018 84) u88 88) u92 92),(R (R (R u84 Z1018 84) u88 88) u92 92)⟩,⟨(R u108 Z2280 108),Z6438,(R u108 Z2280 108),(R u108 Z2280 108)⟩,(R u63 Z3125 63)⟩,⟨⟨(R u15 Z317 15),Z4366,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u90 Z1262 90),(R Z5371 u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u113 Z2532 113),(R (R Z6894 u40 40) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3316⟩,⟨⟨(R u15 Z519 15),(R Z4735 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z5634,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u49 Z2701 49),(R (R Z7152 u40 40) u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3572⟩,⟨⟨(R u79 Z744 79),Z4897,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u46 (R u38 Z1944 38) 46),Z6034,(R u46 (R u38 Z1944 38) 46),(R u46 (R u38 Z1944 38) 46)⟩,⟨Z2912,(R Z7525 u88 88),Z2912,Z2912⟩,Z3831⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4170,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1075,Z5144,Z1075,Z1075⟩,⟨(R Z2342 u110 110),(R (R Z6544 u40 40) u104 104),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3188⟩,⟨⟨Z374,Z4502,Z374,Z374⟩,⟨(R u94 (R u90 Z1333 90) 94),(R Z5411 u86 86),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R u49 Z2550 49),Z6944,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3392⟩,⟨⟨Z579,Z4764,Z579,Z579⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5734,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2753,(R Z7236 u92 92),Z2753,Z2753⟩,Z3618⟩,⟨⟨(R u15 Z765 15),Z4920,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2110,(R Z6114 u88 88),Z2110,Z2110⟩,⟨Z2965,(R (R (R Z7653 u40 40) u92 92) u104 104),Z2965,Z2965⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4002,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4984,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u46 Z2154 46),Z6226,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3018,(R (R Z7801 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z226 65),(R Z4290 u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1154,(R Z5319 u86 86),Z1154,Z1154⟩,⟨(R u46 Z2364 46),(R (R Z6646 u40 40) u104 104),(R u46 Z2364 46),(R u46 Z2364 46)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u65 Z440 65),Z4634,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1401,Z5461,Z1401,Z1401⟩,⟨(R u113 Z2624 113),Z7013,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3465⟩,⟨⟨(R u15 Z632 15),Z4806,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u100 Z1848 100),Z5848,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u63 Z2826 63),(R Z7402 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3704⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4046,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z941 u20 20),Z5047,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u108 Z2218 108),(R (R Z6354 u88 88) u92 92),(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z3080⟩,⟨⟨Z284,Z4328,Z284,Z284⟩,⟨Z1196,(R Z5350 u86 86),Z1196,Z1196⟩,⟨(R u49 Z2509 49),Z6791,(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u63 Z3273 63)⟩,⟨⟨(R Z485 u26 26),Z4706,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1491,Z5506,Z1491,Z1491⟩,⟨(R u84 Z2682 84),(R Z7089 u88 88),(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3531⟩,⟨⟨(R u94 Z705 94),Z4854,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R Z1920 u102 102),Z5962,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2880 u40 40),Z7488,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4127 u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R u84 Z1022 84) u88 88) u92 92),(R Z5085 u86 86),(R (R (R u84 Z1022 84) u88 88) u92 92),(R (R (R u84 Z1022 84) u88 88) u92 92)⟩,⟨(R u108 Z2284 108),(R Z6458 u92 92),(R u108 Z2284 108),(R u108 Z2284 108)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u79 Z331 79),Z4452,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1268 90),(R Z5395 u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u113 Z2536 113),Z6902,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3324⟩,⟨⟨(R u79 Z543 79),Z4744,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5640,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2718 49),Z7162,(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3582⟩,⟨⟨(R u79 Z749 79),Z4901,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2001 u40 40),Z6050,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2930 49),(R (R (R Z7539 u40 40) u88 88) u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3847⟩⟩,⟨⟨⟨(R u100 (R u84 Z177 84) 100),Z4178,(R u100 (R u84 Z177 84) 100),(R u100 (R u84 Z177 84) 100)⟩,⟨Z1082,Z5173,Z1082,Z1082⟩,⟨Z2347,Z6566,Z2347,Z2347⟩,(R u94 Z3212 94)⟩,⟨⟨(R Z378 u40 40),Z4524,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1343,(R Z5415 u86 86),Z1343,Z1343⟩,⟨(R u113 Z2570 113),(R (R (R Z6952 u40 40) u88 88) u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3399⟩,⟨⟨(R Z589 u44 44),(R Z4784 u86 86),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5740,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u38 Z2769 38),(R (R Z7276 u40 40) u104 104),(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3633⟩,⟨⟨(R u79 Z785 79),(R Z4941 u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2116,Z6134,Z2116,Z2116⟩,⟨(R Z2989 u26 26),(R (R (R Z7671 u40 40) u92 92) u104 104),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3974,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z790 79),(R Z4948 u86 86),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2130,Z6158,Z2130,Z2130⟩,⟨(R u90 Z2998 90),Z7745,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u100 Z185 100),(R Z4254 u86 86),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1092,Z5184,Z1092,Z1092⟩,⟨(R u46 (R u38 Z2353 38) 46),Z6598,(R u46 (R u38 Z2353 38) 46),(R u46 (R u38 Z2353 38) 46)⟩,(R u63 Z3232 63)⟩,⟨⟨(R Z401 u104 104),Z4534,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1362,Z5439,Z1362,Z1362⟩,⟨(R u113 Z2575 113),(R Z6974 u92 92),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3420⟩,⟨⟨(R u108 Z600 108),(R Z4792 u86 86),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1736 u36 36),Z5746,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2800 u102 102),Z7305,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4024,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z885 u20 20) u26 26),Z5005,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R u108 Z2166 108),Z6299,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3045 127),(R (R Z7832 u40 40) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4298 u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1176 u88 88),(R Z5324 u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6666,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u65 Z450 65),Z4660,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1420 u20 20) u26 26),Z5486,(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u113 Z2636 113),Z7036,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3493⟩,⟨⟨(R u79 Z656 79),Z4812,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5860,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u127 Z2841 127),(R Z7410 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4064,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z952 84),Z5052,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z6378 u88 88),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,(R u108 Z3100 108)⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4349,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1204 u20 20),(R Z5362 u86 86),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u113 Z2525 113),(R (R (R Z6822 u40 40) u92 92) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u90 Z499 90),Z4718,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u94 (R u90 Z1532 90) 94),Z5601,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u100 Z2687 100),(R (R Z7130 u40 40) u104 104),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3545⟩,⟨⟨(R Z719 u110 110),Z4879,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u38 Z1931 38),Z5994,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z2885 u40 40),(R (R Z7503 u88 88) u92 92),(R Z2885 u40 40),(R Z2885 u40 40)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4144,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1063,Z5095,Z1063,Z1063⟩,⟨(R u108 Z2291 108),(R Z6470 u92 92),(R u108 Z2291 108),(R u108 Z2291 108)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u79 Z343 79),Z4466,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z5402 u86 86),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u49 Z2542 49),Z6917,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3351⟩,⟨⟨(R u79 Z555 79),(R Z4752 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1606,Z5651,Z1606,Z1606⟩,⟨(R u113 Z2733 113),Z7200,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3594⟩,⟨⟨Z758,Z4908,Z758,Z758⟩,⟨(R Z2028 u104 104),(R (R Z6074 u40 40) u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2947 113),(R Z7556 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3986 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z794 79),Z4953,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u46 Z2141 46),Z6182,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u90 Z3004 90),(R (R Z7753 u40 40) u104 104),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4266 u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1101 u30 30),Z5188,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u46 (R u38 Z2357 38) 46),Z6622,(R u46 (R u38 Z2357 38) 46),(R u46 (R u38 Z2357 38) 46)⟩,(R u63 Z3241 63)⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4542,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1381,Z5443,Z1381,Z1381⟩,⟨(R u49 Z2595 49),(R Z6981 u92 92),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3436⟩,⟨⟨(R u108 Z609 108),(R Z4796 u86 86),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1765,Z5750,Z1765,Z1765⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z7363 u40 40) u104 104),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4032,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z889 u26 26),Z5011,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u108 Z2178 108),Z6314,(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R u127 Z3056 127)⟩,⟨⟨Z261,(R Z4303 u86 86),Z261,Z261⟩,⟨Z1181,(R Z5341 u86 86),Z1181,Z1181⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6710,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u63 Z3266 63)⟩,⟨⟨Z460,Z4680,Z460,Z460⟩,⟨(R Z1468 u30 30),Z5492,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R Z2669 u20 20),(R Z7070 u92 92),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3500⟩,⟨⟨(R u79 Z660 79),Z4836,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u38 Z1873 38),Z5866,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2850 127),(R Z7432 u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4096,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1006 84),(R Z5073 u86 86),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6414,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,(R u108 Z3114 108)⟩,⟨⟨(R u15 Z309 15),Z4356,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1256 u26 26),(R Z5368 u86 86),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u113 Z2529 113),(R (R Z6867 u40 40) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u127 Z3298 127)⟩,⟨⟨Z507,Z4728,Z507,Z507⟩,⟨(R u94 (R u90 Z1539 90) 94),Z5605,(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u100 (R u84 Z2692 84) 100),(R (R Z7138 u40 40) u104 104),(R u100 (R u84 Z2692 84) 100),(R u100 (R u84 Z2692 84) 100)⟩,Z3559⟩,⟨⟨(R u15 Z741 15),Z4888,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u46 (R u38 Z1941 38) 46),Z6022,(R u46 (R u38 Z1941 38) 46),(R u46 (R u38 Z1941 38) 46)⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z7511 u88 88) u92 92),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z3826⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4148,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1071 u86 86),Z5116,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2313,Z6534,Z2313,Z2313⟩,(R u127 Z3166 127)⟩,⟨⟨Z353,Z4494,Z353,Z353⟩,⟨(R u90 Z1324 90),(R Z5408 u86 86),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u49 Z2546 49),(R Z6934 u92 92),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3357⟩,⟨⟨Z565,Z4757,Z565,Z565⟩,⟨Z1631,Z5729,Z1631,Z1631⟩,⟨(R u113 Z2744 113),(R Z7213 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3615⟩,⟨⟨(R u15 Z762 15),Z4917,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2086,Z6098,Z2086,Z2086⟩,⟨(R u113 Z2956 113),(R (R Z7590 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3992,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4963,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2145,(R (R Z6206 u40 40) u104 104),Z2145,Z2145⟩,⟨(R u90 Z3010 90),(R (R Z7780 u40 40) u104 104),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4282 u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1148,(R Z5314 u86 86),Z1148,Z1148⟩,⟨(R u46 Z2361 46),(R (R Z6642 u40 40) u104 104),(R u46 Z2361 46),(R u46 Z2361 46)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u1 Z426 1),Z4550,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1392 u92 92),Z5458,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u49 Z2610 49),Z7006,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3460⟩,⟨⟨(R u15 Z621 15),Z4801,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u100 Z1798 100),Z5843,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u63 Z2811 63),(R Z7398 u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4040,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z935,Z5039,Z935,Z935⟩,⟨(R Z2212 u44 44),Z6342,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u127 Z3063 127)⟩,⟨⟨(R u38 Z267 38),(R Z4310 u86 86),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1190,(R Z5347 u86 86),Z1190,Z1190⟩,⟨Z2454,Z6729,Z2454,Z2454⟩,(R u63 Z3270 63)⟩,⟨⟨(R Z482 u26 26),Z4698,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u94 Z1480 94),Z5503,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R (R Z2673 u20 20) u36 36),(R (R Z7083 u88 88) u92 92),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,Z3517⟩,⟨⟨(R Z692 u30 30),Z4851,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1913,Z5872,Z1913,Z1913⟩,⟨Z2860,(R (R Z7471 u40 40) u104 104),Z2860,Z2860⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4112,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u84 Z1019 84) u88 88),(R Z5081 u86 86),(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨(R u108 Z2281 108),Z6442,(R u108 Z2281 108),(R u108 Z2281 108)⟩,(R u63 Z3126 63)⟩,⟨⟨(R u15 Z318 15),Z4422,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u90 Z1264 90),(R Z5372 u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u113 Z2533 113),Z6898,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3317⟩,⟨⟨(R u15 Z524 15),Z4736,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5635,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2706 49),(R (R Z7155 u40 40) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3575⟩,⟨⟨(R u79 Z745 79),Z4898,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1977,Z6042,Z1977,Z1977⟩,⟨(R u49 Z2917 49),(R Z7530 u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3832⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z4172,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1077,Z5145,Z1077,Z1077⟩,⟨(R Z2343 u110 110),Z6546,(R Z2343 u110 110),(R Z2343 u110 110)⟩,(R u46 Z3194 46)⟩,⟨⟨(R Z375 u40 40),Z4506,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u90 Z1334 90),(R Z5412 u86 86),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u49 Z2551 49),(R (R Z6947 u88 88) u92 92),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3394⟩,⟨⟨Z586,Z4765,Z586,Z586⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5735,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u38 Z2756 38),(R (R Z7250 u40 40) u104 104),(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3619⟩,⟨⟨(R u15 Z766 15),(R Z4937 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2112,Z6118,Z2112,Z2112⟩,⟨Z2968,(R (R (R Z7660 u40 40) u92 92) u104 104),Z2968,Z2968⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4004,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4986,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u46 Z2155 46),Z6230,(R u46 Z2155 46),(R u46 Z2155 46)⟩,⟨(R u63 Z3024 63),(R (R Z7802 u40 40) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4292 u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1155,(R Z5320 u86 86),Z1155,Z1155⟩,⟨(R u46 (R u38 Z2365 38) 46),(R (R Z6647 u40 40) u104 104),(R u46 (R u38 Z2365 38) 46),(R u46 (R u38 Z2365 38) 46)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u65 Z441 65),Z4638,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1404,Z5462,Z1404,Z1404⟩,⟨(R u113 Z2632 113),(R (R Z7019 u40 40) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3467⟩,⟨⟨(R u15 Z634 15),Z4808,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5849,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2829,(R (R (R Z7404 u40 40) u88 88) u104 104),Z2829,Z2829⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4048,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z948 84),Z5048,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u108 Z2219 108),(R Z6362 u88 88),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3086⟩,⟨⟨(R Z294 u86 86),Z4340,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1197,(R Z5351 u86 86),Z1197,Z1197⟩,⟨(R u49 Z2511 49),(R (R Z6794 u88 88) u92 92),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u90 Z488 90),Z4708,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1499,Z5507,Z1499,Z1499⟩,⟨(R u100 (R u84 Z2683 84) 100),(R Z7092 u88 88),(R u100 (R u84 Z2683 84) 100),(R u100 (R u84 Z2683 84) 100)⟩,Z3536⟩,⟨⟨Z708,Z4855,Z708,Z708⟩,⟨(R Z1922 u102 102),Z5970,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2881,(R (R Z7489 u88 88) u92 92),Z2881,Z2881⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4128 u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1023,(R Z5086 u86 86),Z1023,Z1023⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z6462 u92 92),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,(R u127 Z3151 127)⟩,⟨⟨(R u79 Z334 79),Z4454,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1274,(R Z5397 u86 86),Z1274,Z1274⟩,⟨(R u113 Z2537 113),(R Z6903 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3325⟩,⟨⟨(R u79 Z544 79),Z4747,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5645,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2719 49),Z7173,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3585⟩,⟨⟨(R u79 Z751 79),Z4902,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2002 u40 40),(R Z6054 u92 92),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2932 49),(R (R (R Z7546 u40 40) u88 88) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3848⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4180,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1083,Z5174,Z1083,Z1083⟩,⟨(R u46 Z2349 46),Z6570,(R u46 Z2349 46),(R u46 Z2349 46)⟩,Z3214⟩,⟨⟨(R Z379 u40 40),Z4525,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1344,(R Z5416 u86 86),Z1344,Z1344⟩,⟨(R u113 Z2571 113),(R Z6956 u88 88),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3412⟩,⟨⟨(R Z590 u44 44),(R Z4786 u86 86),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5742,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u38 Z2773 38),(R (R Z7277 u40 40) u104 104),(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3637⟩,⟨⟨(R u79 Z786 79),(R Z4944 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2119,Z6138,Z2119,Z2119⟩,⟨(R Z2990 u26 26),(R (R (R Z7672 u40 40) u92 92) u104 104),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3884⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26859 ok26859)
