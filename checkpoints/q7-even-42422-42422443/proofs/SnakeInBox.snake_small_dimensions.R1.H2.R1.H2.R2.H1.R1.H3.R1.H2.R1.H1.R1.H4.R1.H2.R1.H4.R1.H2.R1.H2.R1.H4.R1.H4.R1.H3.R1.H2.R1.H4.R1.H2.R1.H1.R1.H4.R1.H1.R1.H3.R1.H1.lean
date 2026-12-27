import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s37460 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14020102025499227553884) (lf 134155384815724) (lf 57349)) (node (lf 12550627467) (lf 1135014318145765392) (lf 7231952430489609371686) (lf 12550627467)) (node (lf 106115288719513) (lf 8855274908481676066840) (lf 106115288719513) (lf 106115288719513)) (node (lf 1826911) (lf 113256140750924) (lf 1826911) (lf 1826911))) (node (node (lf 40133315338247) (lf 3326217) (lf 111059801817096) (lf 40133315338247)) (node (lf 6510092321) (lf 878304193998700596) (lf 945853785531105330) (lf 6510092321)) (node (lf 56630687948871) (lf 8855301932278463594524) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577781927) (lf 1004423672310235144) (lf 16577781927) (lf 16577781927))) (node (node (lf 5301723143) (lf 3506497) (lf 111060070252556) (lf 5301723143)) (node (lf 1053937981793255562) (lf 10939531340) (lf 8117477228414757322822) (lf 1053937981793255562)) (node (lf 59929625468997) (lf 8855274923874838855732) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040911023) (lf 14966620196) (lf 16040911023) (lf 16040911023))) (node (node (lf 10268876933) (lf 3441009) (lf 9003056024455457079316) (lf 10268876933)) (node (lf 31339638464533) (lf 864770298393133072) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426781003847) (lf 864793388137316410) (lf 65426781003847) (lf 65426781003847)) (node (lf 8121147479) (lf 101162318291000) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1597575) (lf 974959) (lf 6272559592575707807752) (lf 1597575)) (node (lf 121506572230797) (lf 963877532842246168) (lf 909818391442309158) (lf 121506572230797)) (node (lf 11585104751532957909018) (lf 9298059816646293913624) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 942187) (lf 1135039055815114828) (lf 942187) (lf 942187))) (node (node (lf 900803497552822404) (lf 3473689) (lf 8560199052099731406856) (lf 900803497552822404)) (node (lf 1351717) (lf 107214598144054) (lf 909828287046959160) (lf 1351717)) (node (lf 40136939708425) (lf 8043744272225569259548) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905372803301) (lf 882782499154460684) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1224988445433233416) (lf 3490121) (lf 8560199054298754662412) (lf 1224988445433233416)) (node (lf 11142328850567594852390) (lf 1135024766928781398) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16040714443) (lf 9298059832039456702516) (lf 16040714443) (lf 16040714443)) (node (lf 2105585) (lf 1044940127917113380) (lf 2105585) (lf 2105585))) (node (node (lf 12282175639) (lf 3539321) (lf 8560054952304818077732) (lf 12282175639)) (node (lf 1098979476296319140) (lf 1116971880478769168) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 2040009) (lf 9150666026733141884986) (lf 2040009) (lf 2040009)) (node (lf 70926621122665) (lf 884799) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 4630683653) (lf 1958111) (lf 8117306057544056471560) (lf 4630683653)) (node (lf 221207) (lf 107212853313564) (lf 107763548586026) (lf 221207)) (node (lf 1564859) (lf 8855419023669752184856) (lf 1564859) (lf 1564859)) (node (lf 8929278100447367282850) (lf 9298276025712291807322) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476885643) (lf 3506473) (lf 6789140486433576091660) (lf 11476885643)) (node (lf 56628540137479) (lf 900825489529700416) (lf 134153707094086) (lf 56628540137479)) (node (lf 13490495625) (lf 8855256906177794457646) (lf 13490495625) (lf 13490495625)) (node (lf 16040943819) (lf 747678908379611156) (lf 16040943819) (lf 16040943819))) (node (node (lf 1812111379) (lf 3342675) (lf 8117306064141126238228) (lf 1812111379)) (node (lf 12886327440) (lf 684626314640162832) (lf 12886327440) (lf 12886327440)) (node (lf 63228026216531) (lf 1135006070466150452) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846315699) (lf 1044926379995160614) (lf 16846315699) (lf 16846315699))) (node (node (lf 10330428900450345598984) (lf 3539327) (lf 120957285662756) (lf 10330428900450345598984)) (node (lf 135802102669463) (lf 702645111196188696) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510733373595) (lf 1135012667535753280) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712114361) (lf 107759388057668) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 2617368583) (lf 17249050817) (lf 7305676339897124077576) (lf 2617368583)) (node (lf 1826971) (lf 900815593925050414) (lf 101167015591986) (lf 1826971)) (node (lf 680003) (lf 8855247889082935050268) (lf 680003) (lf 680003)) (node (lf 16443547813) (lf 9127321608) (lf 16443547813) (lf 16443547813))) (node (node (lf 5167620109) (lf 3424565) (lf 7231889365801174908940) (lf 5167620109)) (node (lf 7046733833) (lf 1135014321366990912) (lf 7748524331441874059332) (lf 7046733833)) (node (lf 99740291179273090748661770) (lf 981880382721572910) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1957999) (lf 945837291984273428) (lf 1957999) (lf 1957999))) (node (node (lf 15944596496389) (lf 3473761) (lf 111060607123476) (lf 15944596496389)) (node (lf 102816619602099) (lf 6862999522521609830416) (lf 102816619602099) (lf 102816619602099)) (node (lf 1728661) (lf 9150485880549023481910) (lf 1728661) (lf 1728661)) (node (lf 16980549875) (lf 14966734898) (lf 16980549875) (lf 16980549875))) (node (node (lf 6789122479188201341064) (lf 878300893047848976) (lf 9002920925262728740900) (lf 6789122479188201341064)) (node (lf 3825655833) (lf 810731500911099928) (lf 3825655833) (lf 3825655833)) (node (lf 51133398229021) (lf 1080973869248512072) (lf 51133398229021) (lf 51133398229021)) (node (lf 16980599003) (lf 1004423676739420234) (lf 16980599003) (lf 16980599003))))) (node (node (node (node (lf 155655) (lf 1153060609606975708) (lf 6272523563778688778248) (lf 155655)) (node (lf 1286173) (lf 878297595049787416) (lf 828753598149492774) (lf 1286173)) (node (lf 136902151184565) (lf 864774696439644184) (lf 136902151184565) (lf 136902151184565)) (node (lf 778319) (lf 981902372551442508) (lf 778319) (lf 778319))) (node (node (lf 1140924421) (lf 3408145) (lf 9127690248) (lf 1140924421)) (node (lf 10805780625) (lf 107214463926324) (lf 120958627840056) (lf 10805780625)) (node (lf 98531217785703672605851654) (lf 900805693824106524) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584161895) (lf 122604674187272) (lf 7584161895) (lf 7584161895))) (node (node (lf 11745239183) (lf 3195205) (lf 9396125708) (lf 11745239183)) (node (lf 7315218469) (lf 138546787221539) (lf 1044943972449714246) (lf 7315218469)) (node (lf 12249124504285601153092) (lf 7600923348458071916596) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 62129856946281) (lf 891817740586237988) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12147990677) (lf 3539313) (lf 7305658340891777351716) (lf 12147990677)) (node (lf 11363716797751741530132) (lf 864770299735310352) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 103367511432038389123694614) (lf 900822185156345914) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16712130803) (lf 13154902084) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 1335443) (lf 2105595) (lf 7305577260705321746440) (lf 1335443)) (node (lf 121506572181645) (lf 1080971123154092056) (lf 8560280133385698639910) (lf 121506572181645)) (node (lf 138001260109979) (lf 83569326784536) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990885) (lf 1080977167783559246) (lf 1990885) (lf 1990885))) (node (node (lf 1006739467) (lf 3391773) (lf 8560280116893024223240) (lf 1006739467)) (node (lf 125906229436549) (lf 100066497658934) (lf 1044936275868319800) (lf 125906229436549)) (node (lf 1477237857281671176) (lf 9298140883638609985564) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 1117024664621465828) (lf 909804096918732812) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 9731956877) (lf 3293515) (lf 8560235083095773691916) (lf 9731956877)) (node (lf 11745452175) (lf 131952334995552) (lf 11745452175) (lf 11745452175)) (node (lf 8781650092016033906830) (lf 98962489573428) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986896979) (lf 122606553235492) (lf 7986896979) (lf 7986896979))) (node (node (lf 12282159239) (lf 3391869) (lf 8117369123332002562084) (lf 12282159239)) (node (lf 1098979476296204436) (lf 1080943082923098128) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 136353804779672) (lf 7896107289032050409536) (lf 136353804779672) (lf 136353804779672)) (node (lf 13872528070710259515448) (lf 16376389748) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 11074084997) (lf 8658067577) (lf 6567788562548890320904) (lf 11074084997)) (node (lf 516119) (lf 107212853477404) (lf 134151828045866) (lf 516119)) (node (lf 1441187619047669792) (lf 1116976278525444120) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7047258181) (lf 9298276037806919712880) (lf 7047258181) (lf 7047258181))) (node (node (lf 1155085) (lf 3522861) (lf 7453223273088327909388) (lf 1155085)) (node (lf 1035927981531652258) (lf 927847087293972544) (lf 134153975529546) (lf 1035927981531652258)) (node (lf 15638012041) (lf 864786792409727022) (lf 15638012041) (lf 15638012041)) (node (lf 15772246187) (lf 1004400583371014164) (lf 15772246187) (lf 15772246187))) (node (node (lf 5570453523) (lf 3359067) (lf 6567806583544469602324) (lf 5570453523)) (node (lf 16107700368) (lf 6641530507245635469328) (lf 16107700368) (lf 16107700368)) (node (lf 12470512453668972421186) (lf 7084387493895012302902) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 68727597867123) (lf 11409285162) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 101715094462601) (lf 95668450910254) (lf 7305793448880598712356) (lf 101715094462601)) (node (lf 9076653869361651925158) (lf 6715398552731947221016) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003407855771) (lf 8855401031261475225664) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445854497302812360888) (lf 1004413780866187334) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 10134560903) (lf 1157563659344281792) (lf 7231925392399170682888) (lf 10134560903)) (node (lf 1564815) (lf 963877534318641198) (lf 115460666966066) (lf 1564815)) (node (lf 1728707) (lf 819740899189112860) (lf 1728707) (lf 1728707)) (node (lf 7449944167) (lf 882810539452432392) (lf 7449944167) (lf 7449944167))) (node (node (lf 702640716170477700) (lf 3506487) (lf 7748434228663000907788) (lf 702640716170477700)) (node (lf 1333122668064718856) (lf 981894683016511560) (lf 7748542345840383574084) (lf 1333122668064718856)) (node (lf 120410416439435) (lf 9150666020136072118318) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584210991) (lf 1044916484390510612) (lf 7584210991) (lf 7584210991))) (node (node (lf 10182728842672787832836) (lf 3162467) (lf 9932996628) (lf 10182728842672787832836)) (node (lf 6863008549520194945170) (lf 7600869285471334072336) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16443400341) (lf 1116992771199696950) (lf 16443400341) (lf 16443400341)) (node (lf 139104933028021) (lf 105015306715186) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 3959660571) (lf 864770297789153296) (lf 8560280132286187012132) (lf 3959660571)) (node (lf 35737953542169) (lf 9297969744653746339864) (lf 35737953542169) (lf 35737953542169)) (node (lf 68725987057693) (lf 927851480844189768) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846250203) (lf 1099000918181838922) (lf 16846250203) (lf 16846250203))))) (node (node (node (node (lf 1106053) (lf 139105000128732) (lf 7231754255613330292744) (lf 1106053)) (node (lf 10477894764999764770828) (lf 864780748853870616) (lf 11140956198) (lf 10477894764999764770828)) (node (lf 1116998273120780468) (lf 8855301930079440338968) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1585337444088922204) (lf 119853210615884) (lf 1585337444088922204) (lf 1585337444088922204))) (node (node (lf 40133852274697) (lf 3522833) (lf 8560172030501967134728) (lf 40133852274697)) (node (lf 303139) (lf 107214464090164) (lf 7305793459875714990136) (lf 303139)) (node (lf 127008023109831) (lf 963856087936237596) (lf 127008023109831) (lf 127008023109831)) (node (lf 8121032805) (lf 738667311078342668) (lf 8121032805) (lf 8121032805))) (node (node (lf 11745222791) (lf 3342661) (lf 8117450174931155845132) (lf 11745222791)) (node (lf 164933992267812) (lf 113260637192270) (lf 8560280153176907939914) (lf 164933992267812)) (node (lf 1695823) (lf 9150449850652492824628) (lf 1695823) (lf 1695823)) (node (lf 1657395039200723052) (lf 909817291058266148) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1677910023) (lf 3342709) (lf 747687705345048612) (lf 1677910023)) (node (lf 134702591025331) (lf 7896107262643771342864) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804116066455) (lf 9298059835337991585850) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880279) (lf 14966898758) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 872488965) (lf 2105535) (lf 6125057697579801018376) (lf 872488965)) (node (lf 990879889489084556) (lf 878297595318222876) (lf 97867943788586) (lf 990879889489084556)) (node (lf 1126004372998078618) (lf 8043708241229526974488) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1990887) (lf 9298239990318203011150) (lf 1990887) (lf 1990887))) (node (node (lf 5033287691) (lf 3522845) (lf 1098953083654602760) (lf 5033287691)) (node (lf 1026919682161262724) (lf 1135014320695902262) (lf 111063828348996) (lf 1026919682161262724)) (node (lf 110514274869385) (lf 9150666010240467468316) (lf 110514274869385) (lf 110514274869385)) (node (lf 1117024664621449416) (lf 990868890211549196) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 9731940489) (lf 3408207) (lf 1044912086612508684) (lf 9731940489)) (node (lf 131403384971431) (lf 1117024662070427760) (lf 131403384971431) (lf 131403384971431)) (node (lf 16174882961) (lf 927840485727911988) (lf 16174882961) (lf 16174882961)) (node (lf 7718199347) (lf 14966636582) (lf 7718199347) (lf 7718199347))) (node (node (lf 1253401) (lf 3506557) (lf 7748461263454904713252) (lf 1253401)) (node (lf 93696104730989123407855654) (lf 6420169582758764707864) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 50033349713947) (lf 9150485886046581620800) (lf 50033349713947) (lf 50033349713947)) (node (lf 16712130805) (lf 909834883244310596) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 13221601413) (lf 8658034801) (lf 7305658325498614562824) (lf 13221601413)) (node (lf 1319067) (lf 810743601377476654) (lf 8560181056392919564330) (lf 1319067)) (node (lf 12953526433) (lf 9298275989428408090648) (lf 12953526433) (lf 12953526433)) (node (lf 7315693605) (lf 1004384089891045384) (lf 7315693605) (lf 7315693605))) (node (node (lf 42333143932939) (lf 3457327) (lf 9002749775282748817420) (lf 42333143932939)) (node (lf 3825524773) (lf 105559559241763) (lf 134154512400466) (lf 3825524773)) (node (lf 58829174317131) (lf 8855337970971087274030) (lf 58829174317131) (lf 58829174317131)) (node (lf 7315742797) (lf 12819005460) (lf 7315742797) (lf 7315742797))) (node (node (lf 14161191059) (lf 3539291) (lf 8560054943508725055508) (lf 14161191059)) (node (lf 63225610018867) (lf 702640713149677584) (lf 63225610018867) (lf 63225610018867)) (node (lf 14698602707) (lf 7379562420672666271798) (lf 14698602707) (lf 14698602707)) (node (lf 66528306044981) (lf 945849386612178986) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 10805780629) (lf 13086851107) (lf 9002893903664964468772) (lf 10805780629)) (node (lf 1515577) (lf 8043564126041450856472) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675162) (lf 1080969471202164800) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615675) (lf 1004423676470984774) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 13355835527) (lf 3219847) (lf 101164197019656) (lf 13355835527)) (node (lf 2214830097) (lf 107214061436974) (lf 134152364916786) (lf 2214830097)) (node (lf 11953940559313576148996) (lf 837755297698627612) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6912794663) (lf 909832137216704520) (lf 6912794663) (lf 6912794663))) (node (node (lf 85771370446980) (lf 3440955) (lf 7231952416195958210572) (lf 85771370446980)) (node (lf 3154468875) (lf 1080973874818842696) (lf 9002920942854914785348) (lf 3154468875)) (node (lf 1053962173196812426) (lf 819754093328646196) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 110620845065368920025317422) (lf 747687704472633380) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10182836931263069331460) (lf 3342691) (lf 7748515297854340235284) (lf 10182836931263069331460)) (node (lf 8929061901273685835922) (lf 9297969740255699828752) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2007237) (lf 963870382258569270) (lf 2007237) (lf 2007237)) (node (lf 16980549861) (lf 1004410481391730744) (lf 16980549861) (lf 16980549861))) (node (node (lf 3959644171) (lf 927848735286345744) (lf 1098968476817391652) (lf 3959644171)) (node (lf 66524279119897) (lf 7600878297068635340824) (lf 66524279119897) (lf 66524279119897)) (node (lf 12839492374438441861148) (lf 1080973869248675912) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2072701) (lf 115455969452114) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1597573) (lf 1056879) (lf 8559919828922833928200) (lf 1597573)) (node (lf 10478164980977407000588) (lf 107212584878104) (lf 8560172046994641551398) (lf 10478164980977407000588)) (node (lf 1116998273120764056) (lf 7896107267041817853976) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 1585337444088922144) (lf 131948912312396) (lf 1585337444088922144) (lf 1585337444088922144))) (node (node (lf 110511187435657) (lf 3326229) (lf 8560181037701221892104) (lf 110511187435657)) (node (lf 1351843) (lf 1135014320561684532) (lf 882806689282687032) (lf 1351843)) (node (lf 8486466154191170060422) (lf 1116978477548535836) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8121032777) (lf 1004400582834143244) (lf 8121032777) (lf 8121032777))) (node (node (lf 1187857) (lf 3260743) (lf 8117459182130410602508) (lf 1187857)) (node (lf 1433647) (lf 981902379597906006) (lf 1098989367538319434) (lf 1433647)) (node (lf 12322848423038629232654) (lf 8043681235024925491252) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16175194345) (lf 1004418176631062564) (lf 16175194345) (lf 16175194345))) (node (node (lf 5838659603) (lf 3424633) (lf 7305676355290286866468) (lf 5838659603)) (node (lf 101716973625493) (lf 9298059812248247402512) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761433) (lf 8855364999165921312826) (lf 1761433) (lf 1761433)) (node (lf 16577650871) (lf 14966997074) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1409392645) (lf 2056383) (lf 90169080578056) (lf 1409392645)) (node (lf 270359) (lf 878307490923020316) (lf 8117369126630537445418) (lf 270359)) (node (lf 516155) (lf 8043744270026546003992) (lf 516155) (lf 516155)) (node (lf 1925315) (lf 1080983764853325914) (lf 1925315) (lf 1925315))) (node (node (lf 11476770955) (lf 3522847) (lf 7453151215494289850380) (lf 11476770955)) (node (lf 3154436103) (lf 981891933633462330) (lf 13154222148) (lf 3154436103)) (node (lf 15638012103) (lf 810743595539005486) (lf 15638012103) (lf 15638012103)) (node (lf 7315742763) (lf 122604942622732) (lf 7315742763) (lf 7315742763))) (node (node (lf 1187977) (lf 3162451) (lf 6789140490831622602772) (lf 1187977)) (node (lf 12953444497) (lf 7084234350616960499728) (lf 12953444497) (lf 12953444497)) (node (lf 16107815056) (lf 9150566944242804670516) (lf 16107815056) (lf 16107815056)) (node (lf 16443662515) (lf 1004413778718703654) (lf 16443662515) (lf 16443662515))) (node (node (lf 84626873552489231146975240) (lf 3408255) (lf 9002839860469435924516) (lf 84626873552489231146975240)) (node (lf 101717107957911) (lf 7379400274593406222360) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357961242) (lf 981890277923455040) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249018101) (lf 990899676537126980) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 1105927) (lf 8657969217) (lf 9002758780282980319240) (lf 1105927)) (node (lf 1826977) (lf 837765199141748782) (lf 9002956957358282653738) (lf 1826977)) (node (lf 1597507) (lf 7084360458003596869660) (lf 1597507) (lf 1597507)) (node (lf 16443580645) (lf 747672311309844488) (lf 16443580645) (lf 16443580645))) (node (node (lf 42333143965709) (lf 3277107) (lf 91268860657676) (lf 42333143965709)) (node (lf 7046897703) (lf 1080969474624847936) (lf 15570141288) (lf 7046897703)) (node (lf 50033081278475) (lf 1080959575597350958) (lf 50033081278475) (lf 50033081278475)) (node (lf 8389501029) (lf 891794096455729172) (lf 8389501029) (lf 8389501029))) (node (node (lf 14161240211) (lf 3318163) (lf 101165002326036) (lf 14161240211)) (node (lf 63225878437907) (lf 6641611572038928285712) (lf 63225878437907) (lf 63225878437907)) (node (lf 8929206034056095482002) (lf 8855301946572114755638) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724936101522781798452) (lf 122606955888682) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 101715631349897) (lf 878285499884830736) (lf 7748542328248197529636) (lf 101715631349897)) (node (lf 66524279136309) (lf 9297942723055982067736) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555817037) (lf 9298239982621621616704) (lf 53332555817037) (lf 53332555817037)) (node (lf 8255266875) (lf 1099000917913403462) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 7305658333200028598407) (lf 3293443) (lf 8560117987306438590472) (lf 7305658333200028598407)) (node (lf 4362346521) (lf 1116999921649516590) (lf 8117450195821876772914) (lf 4362346521)) (node (lf 1026930679425286276) (lf 864776895462899740) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638257831) (lf 945830694914506760) (lf 15638257831) (lf 15638257831))) (node (node (lf 1140973575) (lf 3375425) (lf 828739304498331660) (lf 1140973575)) (node (lf 90068884532267569981440010) (lf 117660831105100) (lf 1044942872938086468) (lf 90068884532267569981440010)) (node (lf 42336231399437) (lf 7084387492795500675124) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194287) (lf 860285396368900132) (lf 16175194287) (lf 16175194287))) (node (node (lf 10537312403) (lf 3211631) (lf 7748524305053594992660) (lf 10537312403)) (node (lf 64325255864371) (lf 7084387473004291375120) (lf 64325255864371) (lf 64325255864371)) (node (lf 16443482261) (lf 1116992771199860790) (lf 16443482261) (lf 16443482261)) (node (lf 9298276040563618513076) (lf 1004418177973239864) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10537361547) (lf 89619862126608) (lf 97867675353126) (lf 10537361547)) (node (lf 8120639513) (lf 9150404799263056248856) (lf 8120639513) (lf 8120639513)) (node (lf 14832853149) (lf 9298239987019668127816) (lf 14832853149) (lf 14832853149)) (node (lf 68727329366109) (lf 120953527591004) (lf 68727329366109) (lf 68727329366109)))))) (node (node (node (node (node (lf 90117) (lf 14020102025498824900700) (lf 5460866824533992112136) (lf 90117)) (node (lf 14698111115) (lf 702645107102547992) (lf 7305739406784581795878) (lf 14698111115)) (node (lf 136902151184567) (lf 9150422813661565763608) (lf 136902151184567) (lf 136902151184567)) (node (lf 794719) (lf 1080977167783411788) (lf 794719) (lf 794719))) (node (node (lf 1677795335) (lf 3178765) (lf 115457848393736) (lf 1677795335)) (node (lf 10805813401) (lf 864790095440904244) (lf 9003056040948131495986) (lf 10805813401)) (node (lf 47834057990151) (lf 9150449837458353291292) (lf 47834057990151) (lf 47834057990151)) (node (lf 15503777959) (lf 1044909887320743944) (lf 15503777959) (lf 15503777959))) (node (node (lf 5301985295) (lf 3522881) (lf 115458116829196) (lf 5301985295)) (node (lf 1053944578863022218) (lf 6443073603) (lf 9002920943954426413126) (lf 1053944578863022218)) (node (lf 51132458639373) (lf 9150422829054728552500) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040714415) (lf 882810541331480612) (lf 16040714415) (lf 16040714415))) (node (node (lf 12147957909) (lf 3457393) (lf 6272640672762163413028) (lf 12147957909)) (node (lf 64325255864357) (lf 7600923328666862616592) (lf 64325255864357) (lf 64325255864357)) (node (lf 47834326425623) (lf 864793389479493690) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147447) (lf 122607895412792) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1204363) (lf 974911) (lf 6567707497755597504520) (lf 1204363)) (node (lf 88521223348365) (lf 981891931351760920) (lf 9002920926362240368678) (lf 88521223348365)) (node (lf 11585104751532957843482) (lf 927825091357147160) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 106994141370981130044981282) (lf 1135043453861691468) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 900803498022609030) (lf 3490073) (lf 909801898767892488) (lf 900803498022609030)) (node (lf 434213) (lf 927848737836482614) (lf 8560235107285029503032) (lf 434213)) (node (lf 57729259986953) (lf 963856088607408156) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835899593) (lf 1004410478438940684) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1224996691971784716) (lf 3162443) (lf 909804097791148044) (lf 1224996691971784716)) (node (lf 11142328850567594852366) (lf 119859854442586) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 13893197967) (lf 927840484519936052) (lf 13893197967) (lf 13893197967)) (node (lf 1990771) (lf 1044925280483532836) (lf 1990771) (lf 1990771))) (node (node (lf 14429659287) (lf 3187075) (lf 6789203550022498926628) (lf 14429659287)) (node (lf 1098979476296319124) (lf 1134986279256686608) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1646745) (lf 9298239979323086733370) (lf 1646745) (lf 1646745)) (node (lf 66528306077753) (lf 884831) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 4630814725) (lf 1958079) (lf 8560027915313891016712) (lf 4630814725)) (node (lf 221199) (lf 927848736091652124) (lf 120957688315946) (lf 221199)) (node (lf 1564855) (lf 9150566928849641881624) (lf 1564855) (lf 1564855)) (node (lf 1876069) (lf 1117024657037197408) (lf 1876069) (lf 1876069))) (node (node (lf 13624369291) (lf 3522857) (lf 90169349013516) (lf 13624369291)) (node (lf 100617059360903) (lf 900827140743299136) (lf 120959835799626) (lf 100617059360903)) (node (lf 13490495625) (lf 837765194645454894) (lf 13490495625) (lf 13490495625)) (node (lf 16040943787) (lf 860280997248581652) (lf 16040943787) (lf 16040943787))) (node (node (lf 3422724115) (lf 3359063) (lf 8560027921910960783380) (lf 3422724115)) (node (lf 16107700398) (lf 8855121781696298680336) (lf 16107700398) (lf 16107700398)) (node (lf 50033618214931) (lf 9150666023434607001652) (lf 50033618214931) (lf 50033618214931)) (node (lf 16309182643) (lf 91266713640998) (lf 16309182643) (lf 16309182643))) (node (node (lf 10330428900450345582600) (lf 107212047671312) (lf 127554355527716) (lf 10330428900450345582600)) (node (lf 100617327796375) (lf 8855139800492854706200) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003542139035) (lf 927847082797678656) (lf 138003542139035) (lf 138003542139035)) (node (lf 17249018089) (lf 122608700719172) (lf 17249018089) (lf 17249018089)))) (node (node (node (lf 4764852231) (lf 17249018097) (lf 8560054936911655288840) (lf 4764852231)) (node (lf 1237135) (lf 900827139535339566) (lf 7231952437086679138354) (lf 1237135)) (node (lf 1614019) (lf 9150395794262824747036) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 12818907144) (lf 15369543845) (lf 15369543845))) (node (node (lf 81000833945388945089052676) (lf 3359031) (lf 7305676342096147333132) (lf 81000833945388945089052676)) (node (lf 7046897673) (lf 109964249628744) (lf 8117459212916736180292) (lf 7046897673)) (node (lf 99740291233316286277107722) (lf 1080959575597514798) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584211051) (lf 1004418175557320724) (lf 7584211051) (lf 7584211051))) (node (node (lf 29139004497941) (lf 3490145) (lf 115458653700116) (lf 29139004497941)) (node (lf 100617462112403) (lf 7084360451406527102992) (lf 100617462112403) (lf 100617462112403)) (node (lf 14832787653) (lf 927841584031563830) (lf 14832787653) (lf 14832787653)) (node (lf 139104664576181) (lf 1004410480989077554) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1269787) (lf 878301992559493136) (lf 8117513238520078680100) (lf 1269787)) (node (lf 8120639543) (lf 810731502253277208) (lf 8120639543) (lf 8120639543)) (node (lf 68725718605853) (lf 1117002666804346952) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980598971) (lf 1044946171204460618) (lf 16980598971) (lf 16980598971))))) (node (node (node (node (lf 155659) (lf 140754468946164) (lf 6567671468958578475016) (lf 155659)) (node (lf 15944730714125) (lf 878300893584719896) (lf 107763280150566) (lf 15944730714125)) (node (lf 136901614280857) (lf 7600923333064909127704) (lf 136901614280857) (lf 136901614280857)) (node (lf 1827035) (lf 117654187327564) (lf 1827035) (lf 1827035))) (node (node (lf 1677795333) (lf 3440913) (lf 134149546344456) (lf 1677795333)) (node (lf 12953329817) (lf 927848737702264884) (lf 127555697705016) (lf 12953329817)) (node (lf 98531217821732469624815622) (lf 9150485866255372320796) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500755017) (lf 1099000913752653832) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 13892722831) (lf 3227973) (lf 134149814779916) (lf 13892722831)) (node (lf 7315218445) (lf 138551552344140) (lf 9003056051943247773766) (lf 7315218445)) (node (lf 12249052438445024641036) (lf 8043645206227906461748) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 13577380161132323242088) (lf 891802892548751396) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 6641530511650192507012) (lf 3178869) (lf 7453232293481722200100) (lf 6641530511650192507012)) (node (lf 11363716797751741415444) (lf 9150449830861283524624) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 14430134471) (lf 900822186498523194) (lf 14430134471) (lf 14430134471)) (node (lf 16712130791) (lf 13154115652) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1597587) (lf 2105591) (lf 8559955857719852957704) (lf 1597587)) (node (lf 720662262378037388) (lf 1116999920173121560) (lf 1044926380263669798) (lf 720662262378037388)) (node (lf 138001260044443) (lf 1080947480969445400) (lf 138001260044443) (lf 138001260044443)) (node (lf 1876163) (lf 1117005965339394126) (lf 1876163) (lf 1876163))) (node (node (lf 2885787659) (lf 3440925) (lf 990866692060708872) (lf 2885787659)) (node (lf 98967120789636) (lf 107214598307894) (lf 9003056044246666379320) (lf 98967120789636)) (node (lf 13490512069) (lf 1080949679992864796) (lf 13490512069) (lf 13490512069)) (node (lf 1080992019110461640) (lf 1004413776973873164) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9731956877) (lf 3342667) (lf 945832894810177548) (lf 9731956877)) (node (lf 16040452267) (lf 131954482479200) (lf 16040452267) (lf 16040452267)) (node (lf 16174932169) (lf 1080962874132234292) (lf 16174932169) (lf 16174932169)) (node (lf 7986896947) (lf 1098983323445657636) (lf 7986896947) (lf 7986896947))) (node (node (lf 14429642887) (lf 3416479) (lf 8560090981101837107236) (lf 14429642887)) (node (lf 1499191) (lf 1116971880478933008) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 8043681241621995257920) (lf 1794139) (lf 1794139)) (node (lf 13872496543863466164280) (lf 891820484734795844) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 13221568645) (lf 8658067569) (lf 6789149491433807593480) (lf 13221568645)) (node (lf 778263) (lf 1080971123422527516) (lf 7305793452179133595690) (lf 778263)) (node (lf 1441222253865320504) (lf 1134990677303361560) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7047258149) (lf 122609103093823) (lf 7047258149) (lf 7047258149))) (node (node (lf 15944059559947) (lf 3359023) (lf 8117306059743079727116) (lf 15944059559947)) (node (lf 1035923583015338118) (lf 927848738507571264) (lf 120960372670546) (lf 1035923583015338118)) (node (lf 15638012041) (lf 9150449847353957941294) (lf 15638012041) (lf 15638012041)) (node (lf 1126030764498567338) (lf 828743701672427540) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 10134659219) (lf 3391835) (lf 93468420816916) (lf 10134659219)) (node (lf 1466419) (lf 7084252365015470014480) (lf 1466419) (lf 1466419)) (node (lf 12470404365078690807826) (lf 837769591349788726) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 66528306159669) (lf 14966669354) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 10268893321) (lf 107214463729699) (lf 7453367401470543560740) (lf 10268893321)) (node (lf 9076653869361651925142) (lf 7379481339386699038744) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003407790235) (lf 981890278326222912) (lf 138003407790235) (lf 138003407790235)) (node (lf 2056315) (lf 945864779774967878) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11208302727) (lf 3162371) (lf 8560090965708674318344) (lf 11208302727)) (node (lf 8191210140627507527822) (lf 981880387217866798) (lf 120958225186866) (lf 8191210140627507527822)) (node (lf 1613893) (lf 8855256896282189807644) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 882780300131205128) (lf 7047274567) (lf 7047274567))) (node (node (lf 702640716170477700) (lf 3522871) (lf 8560090967907697573900) (lf 702640716170477700)) (node (lf 1333122668064702472) (lf 109957605818403) (lf 8117477227315245695044) (lf 1333122668064702472)) (node (lf 1053962173398212802) (lf 9298239972726016966702) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7449960527) (lf 81371108990996) (lf 7449960527) (lf 7449960527))) (node (node (lf 10182836931263069331474) (lf 3195235) (lf 134150351650836) (lf 10182836931263069331474)) (node (lf 8929061901273753084066) (lf 810727104206766096) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1810629) (lf 1135007169977614390) (lf 1810629) (lf 1810629)) (node (lf 16712114405) (lf 1099000916571226162) (lf 16712114405) (lf 16712114405))) (node (node (lf 6107144219) (lf 878307490117713936) (lf 9003001990056021557284) (lf 6107144219)) (node (lf 66524816023605) (lf 7084369463003828371480) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725718491165) (lf 963880277863219272) (lf 68725718491165) (lf 68725718491165)) (node (lf 16846250171) (lf 990907373118521426) (lf 16846250171) (lf 16846250171))))) (node (node (node (node (lf 1138821) (lf 140754468896988) (lf 7305541231908302716936) (lf 1138821)) (node (lf 85837127537679366701088780) (lf 878307490654584856) (lf 134151559610406) (lf 85837127537679366701088780)) (node (lf 9150449853405433594008) (lf 9150449835259330035736) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1585320401457348640) (lf 1080983764853276748) (lf 1585320401457348640) (lf 1585320401457348640))) (node (node (lf 4899086345) (lf 3178773) (lf 882780301003620360) (lf 4899086345)) (node (lf 319523) (lf 1080971125033140276) (lf 7453367412465659838520) (lf 319523)) (node (lf 8486466157489772093634) (lf 981870486714155036) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 66528037642313) (lf 1004392886252634124) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13892706439) (lf 3162439) (lf 8560172032700990390284) (lf 13892706439)) (node (lf 1351139264657915916) (lf 113262784675918) (lf 990902975944425546) (lf 1351139264657915916)) (node (lf 61028197556295) (lf 9298023803242437673012) (lf 61028197556295) (lf 61028197556295)) (node (lf 1657395039200723048) (lf 1004413778584485924) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 3691192343) (lf 3252619) (lf 6789167521225479897124) (lf 3691192343)) (node (lf 99517816152213) (lf 8043681215233716191248) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798001593970114710) (lf 102261024456762) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880247) (lf 13556768842) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1409359877) (lf 2056439) (lf 6272631650169745866760) (lf 1409359877)) (node (lf 990878240020267148) (lf 878300893853155356) (lf 7231925411090868355114) (lf 990878240020267148)) (node (lf 1126004372998013082) (lf 927825092565123096) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1892547) (lf 981902372954128470) (lf 1892547) (lf 1892547))) (node (node (lf 5033517067) (lf 3359007) (lf 6051198665889813790732) (lf 5033517067)) (node (lf 1026919682161262724) (lf 878307492936286266) (lf 115461874925636) (lf 1026919682161262724)) (node (lf 1646791) (lf 9298239962830412316700) (lf 1646791) (lf 1646791)) (node (lf 1925227) (lf 1044940126306500620) (lf 1925227) (lf 1925227))) (node (node (lf 9731940489) (lf 3440975) (lf 9003056020057410568204) (lf 9731940489)) (node (lf 131403384971407) (lf 1135043458626453624) (lf 131403384971407) (lf 131403384971407)) (node (lf 16107815112) (lf 9150512901047276126260) (lf 16107815112) (lf 16107815112)) (node (lf 16577896691) (lf 882796792805621798) (lf 16577896691) (lf 16577896691))) (node (node (lf 13745439023113) (lf 3539325) (lf 8117396144929766834212) (lf 13745439023113)) (node (lf 93696104730989123407855638) (lf 6641530511643681980440) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 67626072694811) (lf 9298059838636526469184) (lf 67626072694811) (lf 67626072694811)) (node (lf 136905775554745) (lf 1004413780731969604) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 11074183301) (lf 8658034785) (lf 8117315064743311228936) (lf 11074183301)) (node (lf 1319063) (lf 878300895061114926) (lf 891806191956049962) (lf 1319063)) (node (lf 17248559289) (lf 783712102170083356) (lf 17248559289) (lf 17248559289)) (node (lf 7852564549) (lf 860277697908342792) (lf 7852564549) (lf 7852564549))) (node (node (lf 5167489035) (lf 3506479) (lf 6272640659568023879692) (lf 5167489035)) (node (lf 2617548809) (lf 105564055797824) (lf 127558113624156) (lf 2617548809)) (node (lf 43435877294091) (lf 9150485876150976970798) (lf 43435877294091) (lf 43435877294091)) (node (lf 68727060930637) (lf 14966489108) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12013723795) (lf 3178845) (lf 6789203541226405904404) (lf 12013723795)) (node (lf 32439284424723) (lf 8855139796094808195088) (lf 32439284424723) (lf 32439284424723)) (node (lf 16309215443) (lf 864791189114060854) (lf 16309215443) (lf 16309215443)) (node (lf 13724936103172250681444) (lf 1004418177033715754) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 101715094446217) (lf 117660831105059) (lf 8117459195324550135844) (lf 101715094446217)) (node (lf 35737953558581) (lf 783709904489005080) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956933029609626) (lf 1116998268757999680) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8255332443) (lf 1044943972181205062) (lf 8255332443) (lf 8255332443)))) (node (node (node (lf 11208417415) (lf 3227907) (lf 7231952413996934955016) (lf 11208417415)) (node (lf 4362346525) (lf 1080959579020197934) (lf 7305793456577180106802) (lf 4362346525)) (node (lf 11953940561512599404548) (lf 837755299040804892) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040927463) (lf 909801897895477256) (lf 16040927463) (lf 16040927463))) (node (node (lf 85771571798148) (lf 3506491) (lf 7453313345080875483148) (lf 85771571798148)) (node (lf 7181033515) (lf 1117002671837872200) (lf 945863681135755332) (lf 7181033515)) (node (lf 8634058124478159274122) (lf 819754094670823476) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194347) (lf 1004393987374891044) (lf 16175194347) (lf 16175194347))) (node (node (lf 86321931657363) (lf 3178857) (lf 8560172037099036901396) (lf 86321931657363)) (node (lf 1482805) (lf 7084369458605781860368) (lf 1482805) (lf 1482805)) (node (lf 1613973) (lf 981884780768084022) (lf 1613973) (lf 1613973)) (node (lf 139104664461493) (lf 891813887665029176) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 6107127819) (lf 963877532305375248) (lf 6789167522324991524902) (lf 6107127819)) (node (lf 4362543129) (lf 8043600154838469885976) (lf 4362543129) (lf 4362543129)) (node (lf 12839492372788972978204) (lf 1117002666804510792) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 68727732084845) (lf 122609640243282) (lf 68727732084845) (lf 68727732084845))))) (node (node (node (node (lf 1138823) (lf 1056863) (lf 630578721870413832) (lf 1138823)) (node (lf 10478164982626875768844) (lf 927848735823216664) (lf 9002893904764476096550) (lf 10478164982626875768844)) (node (lf 1531963) (lf 900803494800850968) (lf 1531963) (lf 1531963)) (node (lf 942181) (lf 136347495694412) (lf 942181) (lf 942181))) (node (node (lf 684626317392527492) (lf 3375385) (lf 891787500258377736) (lf 684626317392527492)) (node (lf 1368227) (lf 878304194132918326) (lf 8560181064089500958776) (lf 1368227)) (node (lf 8486466157489704943750) (lf 1134992876326453276) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108807751488355205487820872) (lf 1004403881369075724) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 9346855575561) (lf 3293511) (lf 8560181039900245147660) (lf 9346855575561)) (node (lf 25841409253391) (lf 117660831187030) (lf 1044956067077619804) (lf 25841409253391)) (node (lf 12322920488879339945998) (lf 900818887963639860) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1974511) (lf 990896932388569124) (lf 1974511) (lf 1974511))) (node (node (lf 5838921751) (lf 3449251) (lf 7453250307880231714852) (lf 5838921751)) (node (lf 134702591025317) (lf 963849490866470928) (lf 134702591025317) (lf 134702591025317)) (node (lf 16711868617) (lf 9150566947541339553850) (lf 16711868617) (lf 16711868617)) (node (lf 9150697582724241866934) (lf 14764728412) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 2483134469) (lf 2023663) (lf 7231862342004387381256) (lf 2483134469)) (node (lf 270351) (lf 900827138327379996) (lf 101166478721066) (lf 270351)) (node (lf 516151) (lf 9150548914451132366872) (lf 516151) (lf 516151)) (node (lf 1925283) (lf 1117012562409160794) (lf 1925283) (lf 1925283))) (node (node (lf 13624254603) (lf 3375401) (lf 8559955859918876213260) (lf 13624254603)) (node (lf 6912598055) (lf 107214866743354) (lf 134153572876356) (lf 6912598055)) (node (lf 13490512009) (lf 810743596881182766) (lf 13490512009) (lf 13490512009)) (node (lf 7449960523) (lf 1099000914021089292) (lf 7449960523) (lf 7449960523))) (node (node (lf 1319057) (lf 3195219) (lf 90169885884436) (lf 1319057)) (node (lf 16174817455) (lf 7379382255796850196496) (lf 16174817455) (lf 16174817455)) (node (lf 131955221397648) (lf 9298140896832749518900) (lf 131955221397648) (lf 131955221397648)) (node (lf 16577880275) (lf 945847187588923430) (lf 16577880275) (lf 16577880275))) (node (node (lf 10330320810210796666888) (lf 3441023) (lf 107763145932836) (lf 10330320810210796666888)) (node (lf 135802102669491) (lf 702645109854011416) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825608357357895706) (lf 105559559340096) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141303956283577) (lf 1004423676336767044) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 1006706695) (lf 8657838145) (lf 6789167505832317108232) (lf 1006706695)) (node (lf 1269911) (lf 878304193596047406) (lf 8560280135584721895466) (lf 1269911)) (node (lf 565315) (lf 7379508363183486566428) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 860280996443275272) (lf 15638241477) (lf 15638241477))) (node (node (lf 5167521805) (lf 3309875) (lf 8560036924712169029644) (lf 5167521805)) (node (lf 7046750217) (lf 1080971125838446656) (lf 134155988795496) (lf 7046750217)) (node (lf 58829979607051) (lf 1116988373153185838) (lf 58829979607051) (lf 58829979607051)) (node (lf 7315693645) (lf 1004411578487455764) (lf 7315693645) (lf 7315693645))) (node (node (lf 14161436819) (lf 3375457) (lf 8560117993903508357140) (lf 14161436819)) (node (lf 92487031301390908245950482) (lf 7084333429808762830864) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1810643) (lf 9150449851752004452406) (lf 1810643) (lf 1810643)) (node (lf 13724936103172250566708) (lf 1099000916034355242) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10805780617) (lf 878287698908119056) (lf 8117477209723059650596) (lf 10805780617)) (node (lf 4362543159) (lf 6715425574329711493144) (lf 4362543159) (lf 4362543159)) (node (lf 68725987057755) (lf 9298276011418640646208) (lf 68725987057755) (lf 68725987057755)) (node (lf 8255135803) (lf 945866978798223434) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 1122313) (lf 3318163) (lf 828737105475076104) (lf 1122313)) (node (lf 6509830169) (lf 1135002774548742190) (lf 8560172053591711318066) (lf 6509830169)) (node (lf 1630279) (lf 7600923335263932383260) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 1004418174752014344) (lf 16040911047) (lf 16040911047))) (node (node (lf 3154255887) (lf 3408193) (lf 9002839847275296391180) (lf 3154255887)) (node (lf 102816082649227) (lf 119852807847971) (lf 9003056050843736145988) (lf 102816082649227)) (node (lf 59929625469003) (lf 7379535397975390371892) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040943823) (lf 1004400584444756004) (lf 16040943823) (lf 16040943823))) (node (node (lf 86321931657349) (lf 3285391) (lf 8560181044298291658772) (lf 86321931657349)) (node (lf 29140480991253) (lf 7379535378184181071888) (lf 29140480991253) (lf 29140480991253)) (node (lf 16443285653) (lf 1135007169977778230) (lf 16443285653) (lf 16443285653)) (node (lf 2023543) (lf 1004423675531460664) (lf 2023543) (lf 2023543))) (node (node (lf 12550643867) (lf 107212048171024) (lf 7231925408891845099558) (lf 12550643867)) (node (lf 106115288719541) (lf 7379535382582227583000) (lf 106115288719541) (lf 106115288719541)) (node (lf 139103053766813) (lf 9298276015816687157320) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672658419804) (lf 1099000919389798492) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))))) (node (node (node (node (node (lf 155653) (lf 139105067245789) (lf 6051162634893771505672) (lf 155653)) (node (lf 14698373275) (lf 878287699444989976) (lf 8117396146029278461990) (lf 14698373275)) (node (lf 136901614297241) (lf 9297996766251510611992) (lf 136901614297241) (lf 136901614297241)) (node (lf 778331) (lf 1117005965339246668) (lf 778331) (lf 778331))) (node (node (lf 40133852209159) (lf 3326221) (lf 120955406614536) (lf 40133852209159)) (node (lf 10805813393) (lf 878307492533633076) (lf 107764488110136) (lf 10805813393)) (node (lf 98531217821735768226848834) (lf 9298023790048298139676) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 9076870068535266164902) (lf 105012488142856) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9731956875) (lf 3547567) (lf 120955675049996) (lf 9731956875)) (node (lf 8633913991695749628042) (lf 13087014988) (lf 8560280150977884684358) (lf 8633913991695749628042)) (node (lf 59928551661581) (lf 7379562419573154644020) (lf 59928551661581) (lf 59928551661581)) (node (lf 8855513644349823500462) (lf 882795693293994020) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 99516339626117) (lf 3482023) (lf 6789149506826970382372) (lf 99516339626117)) (node (lf 64325255864341) (lf 7896071233846752313360) (lf 64325255864341) (lf 64325255864341)) (node (lf 12618104422856248672278) (lf 8855301948771138011194) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986798647) (lf 1099000916973879352) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1335435) (lf 909407) (lf 81372987424776) (lf 1335435)) (node (lf 121506840682645) (lf 89620398997528) (lf 8560235097389424853030) (lf 121506840682645)) (node (lf 102816351084699) (lf 963853888912982040) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892581) (lf 963883576398102606) (lf 1892581) (lf 1892581))) (node (node (lf 900803498022609028) (lf 3522841) (lf 9002920909869565952008) (lf 900803498022609028)) (node (lf 303109) (lf 963877534855512118) (lf 8560280143281303289912) (lf 303109)) (node (lf 57729259970569) (lf 981870487116922908) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803273) (lf 891789698409218060) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1224996691971784712) (lf 3244363) (lf 9002920912068589207564) (lf 1224996691971784712)) (node (lf 11142328850567594819598) (lf 1117012567442522202) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16040714439) (lf 963869282075770932) (lf 16040714439) (lf 16040714439)) (node (lf 7852679251) (lf 105014367191076) (lf 7852679251) (lf 7852679251))) (node (node (lf 12282159251) (lf 3219847) (lf 97867541135396) (lf 12282159251)) (node (lf 9002839869819446395028) (lf 963849491537641488) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2039961) (lf 900825483691229248) (lf 2039961) (lf 2039961)) (node (lf 13872528070710259515496) (lf 1826924) (lf 13872528070710259515496) (lf 13872528070710259515496)))) (node (node (node (lf 9463472261) (lf 9445859000902036996286) (lf 738665112927502344) (lf 9463472261)) (node (lf 516123) (lf 963877533110681628) (lf 127554758180906) (lf 516123)) (node (lf 1564847) (lf 9298140881439586730008) (lf 1564847) (lf 1564847)) (node (lf 7315726437) (lf 1135039055815114848) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624500363) (lf 3326251) (lf 7231862344203410636812) (lf 13624500363)) (node (lf 127005875364007) (lf 105564055633984) (lf 127556905664586) (lf 127005875364007)) (node (lf 1908937) (lf 8855274920576303972398) (lf 1908937) (lf 1908937)) (node (lf 16846250187) (lf 1004396185324437524) (lf 16846250187) (lf 16846250187))) (node (node (lf 5570207763) (lf 3424599) (lf 6272640663966070390804) (lf 5570207763)) (node (lf 16107552912) (lf 9150269686876188377104) (lf 16107552912) (lf 16107552912)) (node (lf 63227757748243) (lf 9298239976024551850036) (lf 63227757748243) (lf 63227757748243)) (node (lf 9224480056519836713138) (lf 860285396771553322) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 84122774184073) (lf 107212584542232) (lf 11006738468) (lf 84122774184073)) (node (lf 135801968418983) (lf 9150287705672744402968) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003407855819) (lf 9150512907644345892928) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249018041) (lf 1099000917779185732) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 4765048839) (lf 17249018049) (lf 765686710691774472) (lf 4765048839)) (node (lf 1564823) (lf 95668450983982) (lf 107764085456946) (lf 1564823)) (node (lf 1630403) (lf 9297969746852769595420) (lf 1630403) (lf 1630403)) (node (lf 1099005867796758692) (lf 9127583752) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 86321394720907) (lf 3424567) (lf 8560054939110678544396) (lf 86321394720907)) (node (lf 1333096278577676296) (lf 927851487487967304) (lf 891820485607211076) (lf 1333096278577676296)) (node (lf 99740291233317385788735498) (lf 1116988373153349678) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211047) (lf 990873288258060308) (lf 7584211047) (lf 7584211047))) (node (node (lf 29138736029701) (lf 3514795) (lf 120956211920916) (lf 29138736029701)) (node (lf 133602945179827) (lf 7379508356586416799760) (lf 133602945179827) (lf 133602945179827)) (node (lf 16443482323) (lf 100062001201206) (lf 16443482323) (lf 16443482323)) (node (lf 139104933028069) (lf 1004413779524010034) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1946378259) (lf 878304191582781456) (lf 8560235096289913225252) (lf 1946378259)) (node (lf 66524279136281) (lf 8855247886883911794712) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057741) (lf 1135017065582264392) (lf 68725987057741) (lf 68725987057741)) (node (lf 16846315739) (lf 111057922941002) (lf 16846315739) (lf 16846315739))))) (node (node (node (node (lf 286739) (lf 1153060609606975708) (lf 6789032397843495747592) (lf 286739)) (node (lf 18143888187405) (lf 878301993096364056) (lf 120957419880486) (lf 18143888187405)) (node (lf 136902151184537) (lf 8043645190834743672856) (lf 136902151184537) (lf 136902151184537)) (node (lf 1827031) (lf 1080981565829988428) (lf 1827031) (lf 1827031))) (node (node (lf 4899020805) (lf 3457297) (lf 7453367386077380771848) (lf 4899020805)) (node (lf 12953329809) (lf 963877534721294388) (lf 12348915768) (lf 12953329809)) (node (lf 98531217821735768159698950) (lf 9298059818845317169180) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121032807) (lf 666609717040283660) (lf 8121032807) (lf 8121032807))) (node (node (lf 11745222795) (lf 3260741) (lf 7305793435686459179020) (lf 11745222795)) (node (lf 7315169293) (lf 963883583041880142) (lf 1098987168515063878) (lf 7315169293)) (node (lf 12249124504285601153036) (lf 864790090944610356) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 13577380161132323242088) (lf 1004411579561197604) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1237015) (lf 3277173) (lf 8117315080136474017828) (lf 1237015)) (node (lf 101716973740197) (lf 9298023783451228373008) (lf 101716973740197) (lf 101716973740197)) (node (lf 16577650887) (lf 8855337977568157040698) (lf 16577650887) (lf 16577650887)) (node (lf 16712130775) (lf 14966882372) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 7158066364012550996100) (lf 2105583) (lf 666607518889443336) (lf 7158066364012550996100)) (node (lf 8117288054694580748428) (lf 1135014318682636312) (lf 9003056034351061729318) (lf 8117288054694580748428)) (node (lf 855786745484361882) (lf 1116976278525280280) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1876131) (lf 1135020364117311566) (lf 1876131) (lf 1876131))) (node (node (lf 5033271307) (lf 3473693) (lf 1044909887589253128) (lf 5033271307)) (node (lf 125356406513826) (lf 1080971125167358006) (lf 1098979471933669432) (lf 125356406513826)) (node (lf 13490512069) (lf 1116978477548699676) (lf 13490512069) (lf 13490512069)) (node (lf 1117020816129425608) (lf 945832893937762316) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 9731956873) (lf 3391821) (lf 8560280119092047478796) (lf 9731956873)) (node (lf 11745419407) (lf 136352529055840) (lf 11745419407) (lf 11745419407)) (node (lf 13893181585) (lf 1116991671688069172) (lf 13893181585) (lf 13893181585)) (node (lf 8255332435) (lf 1099000915631702052) (lf 8255332435) (lf 8255332435))) (node (node (lf 14429905047) (lf 3441021) (lf 101166076067876) (lf 14429905047)) (node (lf 31339772796967) (lf 1134986279256850448) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398278219) (lf 900825485033406528) (lf 51133398278219) (lf 51133398278219)) (node (lf 13872528070710259417144) (lf 1004411581708681284) (lf 13872528070710259417144) (lf 13872528070710259417144)))) (node (node (node (lf 10000375941) (lf 8658067553) (lf 91268592222216) (lf 10000375941)) (node (lf 778255) (lf 1116999920441557020) (lf 8560172049193664806954) (lf 778255)) (node (lf 11806492703664705568800) (lf 9150666008041444212760) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852630117) (lf 630578720997998600) (lf 7852630117) (lf 7852630117))) (node (node (lf 1140957195) (lf 3408175) (lf 8560027917512914272268) (lf 1140957195)) (node (lf 1035927981061849222) (lf 963875884313002048) (lf 127557442535506) (lf 1035927981061849222)) (node (lf 1663051) (lf 900815588086579246) (lf 1663051) (lf 1663051)) (node (lf 68726792478797) (lf 1004403881905946644) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10403094675) (lf 3440987) (lf 7231889370199221420052) (lf 10403094675)) (node (lf 32439284441139) (lf 7379400270195359711248) (lf 32439284441139) (lf 32439284441139)) (node (lf 12470512451469747699730) (lf 837769592691966006) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 68727597867109) (lf 1004410480452206634) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 12416393367) (lf 107214597963811) (lf 8560172045895129923620) (lf 12416393367)) (node (lf 9076653869361651826838) (lf 783709903146827800) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029675210) (lf 8855419045659984740416) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615731) (lf 1004418178912763974) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 13355786375) (lf 3187075) (lf 801715507710803976) (lf 13355786375)) (node (lf 1318945) (lf 981891932828155950) (lf 127555295051826) (lf 1318945)) (node (lf 55530505183301) (lf 9150404801462079504412) (lf 55530505183301) (lf 55530505183301)) (node (lf 7047274535) (lf 1004410478170505224) (lf 7047274535) (lf 7047274535))) (node (node (lf 79174300680324) (lf 3359035) (lf 801717706734059532) (lf 79174300680324)) (node (lf 1400875) (lf 109957605818435) (lf 8560199085085080240196) (lf 1400875)) (node (lf 981897982089117834) (lf 7084369478396991160372) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449960495) (lf 122605479493652) (lf 7449960495) (lf 7449960495))) (node (node (lf 10182836929063844724740) (lf 3260771) (lf 7305793440084505690132) (lf 10182836929063844724740)) (node (lf 8929043885775664726162) (lf 8855247882485865283600) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2007261) (lf 927841585239539766) (lf 2007261) (lf 2007261)) (node (lf 136905641205941) (lf 14966784056) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 3959644179) (lf 900827137522073616) (lf 1044925280752042020) (lf 3959644179)) (node (lf 3825639449) (lf 7379517368183718068248) (lf 3825639449) (lf 3825639449)) (node (lf 12839492374438441861196) (lf 981894676372734024) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 16846119099) (lf 1004423677276291154) (lf 16846119099) (lf 16846119099))))) (node (node (node (node (lf 1204357) (lf 1056891) (lf 7453115184498247565320) (lf 1204357)) (node (lf 10478164982626875818004) (lf 900827138058944536) (lf 7305793449980110340134) (lf 10478164982626875818004)) (node (lf 1116994424628740248) (lf 9298023787849274884120) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 12987084341976450695200) (lf 1117012562409111628) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 4899151881) (lf 3277077) (lf 9002893888271801679880) (lf 4899151881)) (node (lf 352291) (lf 1116991671687872547) (lf 8117450199120411656248) (lf 352291)) (node (lf 7896134315035445444742) (lf 85768350040092) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8121098345) (lf 747674510333100044) (lf 8121098345) (lf 8121098345))) (node (node (lf 13892968591) (lf 3211591) (lf 882782500026875916) (lf 13892968591)) (node (lf 164933992267788) (lf 1117005970372755534) (lf 1044946171472969802) (lf 164933992267788)) (node (lf 43435743043599) (lf 900818886621462580) (lf 43435743043599) (lf 43435743043599)) (node (lf 1657395039200706664) (lf 945860936114782244) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5838675991) (lf 3375481) (lf 93469494558756) (lf 5838675991)) (node (lf 134702322573477) (lf 900799096754339856) (lf 134702322573477) (lf 134702322573477)) (node (lf 1761481) (lf 1080966172667117626) (lf 1761481) (lf 1761481)) (node (lf 16577781975) (lf 14966931530) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 2483101701) (lf 2056431) (lf 6567779555349635563528) (lf 2483101701)) (node (lf 990879889489035404) (lf 878301993364799516) (lf 7453286339975785627690) (lf 990879889489035404)) (node (lf 9224227823600260169882) (lf 8855364980474223640600) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892515) (lf 1080981565830070358) (lf 1892515) (lf 1892515))) (node (node (lf 9597722763) (lf 3440927) (lf 81373255860236) (lf 9597722763)) (node (lf 1368103) (lf 900827140340645946) (lf 120959433146436) (lf 1368103)) (node (lf 15638012103) (lf 9298275991627431346204) (lf 15638012103) (lf 15638012103)) (node (lf 7449976939) (lf 1044912086343999500) (lf 7449976939) (lf 7449976939))) (node (node (lf 10805715085) (lf 3457359) (lf 1098955282677858316) (lf 10805715085)) (node (lf 131403384938639) (lf 5756068777307456864272) (lf 131403384938639) (lf 131403384938639)) (node (lf 13826064528) (lf 9150548929844295155764) (lf 13826064528) (lf 13826064528)) (node (lf 16846332147) (lf 1004410480183771174) (lf 16846332147) (lf 16846332147))) (node (node (lf 18143619751945) (lf 3359103) (lf 8560118002699601379364) (lf 18143619751945)) (node (lf 93696104730989123407757334) (lf 6715317487938654404632) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357961290) (lf 927847081589702720) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16712130793) (lf 945863680263340100) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 13221798021) (lf 8658034753) (lf 8560036922513145774088) (lf 13221798021)) (node (lf 1319055) (lf 819750800632234030) (lf 909820590465564714) (lf 1319055)) (node (lf 17248559265) (lf 783712103512260636) (lf 17248559265) (lf 17248559265)) (node (lf 7852564517) (lf 738665112055087112) (lf 7852564517) (lf 7852564517))) (node (node (lf 1140957189) (lf 3522863) (lf 6567788564747913576460) (lf 1140957189)) (node (lf 7046750245) (lf 105559559266368) (lf 14764834908) (lf 7046750245)) (node (lf 58829979623499) (lf 927837185985052718) (lf 58829979623499) (lf 58829979623499)) (node (lf 8389533805) (lf 882786897200971796) (lf 8389533805) (lf 8389533805))) (node (node (lf 14161207443) (lf 3244381) (lf 97866467393556) (lf 14161207443)) (node (lf 63225878470707) (lf 9150287701274697891856) (lf 63225878470707) (lf 63225878470707)) (node (lf 14430134419) (lf 8043645207327418089526) (lf 14430134419) (lf 14430134419)) (node (lf 13724936103172250681396) (lf 1004423674591936554) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 10268876937) (lf 119859854393379) (lf 8560181053094384680996) (lf 10268876937)) (node (lf 3825655861) (lf 8855220865286147522584) (lf 3825655861) (lf 3825655861)) (node (lf 9224371956382669815962) (lf 1135012667535917120) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255332411) (lf 108864469827654) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 13355901063) (lf 3260675) (lf 7305739390291907379208) (lf 13355901063)) (node (lf 6509830173) (lf 1080971124630487086) (lf 7453367409167124955186) (lf 6509830173)) (node (lf 15369576645) (lf 8855274910680699322396) (lf 15369576645) (lf 15369576645)) (node (lf 16577798375) (lf 1004413776705437704) (lf 16577798375) (lf 16577798375))) (node (node (lf 1171471) (lf 3522875) (lf 8117396131735627300876) (lf 1171471)) (node (lf 3959775243) (lf 1135017070347386952) (lf 8560280149878373056580) (lf 3959775243)) (node (lf 51132458688581) (lf 8855256909476329340980) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175194343) (lf 860280998322323492) (lf 16175194343) (lf 16175194343))) (node (node (lf 10268876947) (lf 3211625) (lf 882786898073387028) (lf 10268876947)) (node (lf 31339638579237) (lf 819734302119346192) (lf 31339638579237) (lf 31339638579237)) (node (lf 2007189) (lf 8855419040162426601526) (lf 2007189) (lf 2007189)) (node (lf 16980549813) (lf 1004411580903374904) (lf 16980549813) (lf 16980549813))) (node (node (lf 6107389979) (lf 981891930814890000) (lf 93469628776486) (lf 6107389979)) (node (lf 8120705081) (lf 819738701508034584) (lf 8120705081) (lf 8120705081)) (node (lf 12839492374438441746460) (lf 1135017065582428232) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 70926889558125) (lf 1099000918718709842) (lf 70926889558125) (lf 70926889558125))))) (node (node (node (node (lf 1204359) (lf 1007735) (lf 9002641686692668473352) (lf 1204359)) (node (lf 86322065875085) (lf 963853888912646168) (lf 8560181054193896308774) (lf 86322065875085)) (node (lf 32439015923739) (lf 8855337958876459368472) (lf 32439015923739) (lf 32439015923739)) (node (lf 876647) (lf 138546787385420) (lf 876647) (lf 876647))) (node (node (lf 7379382255801213173892) (lf 3408153) (lf 9002902895471056437256) (lf 7379382255801213173892)) (node (lf 1400995) (lf 864791194952532022) (lf 891813888537444408) (lf 1400995)) (node (lf 1646665) (lf 927827291588378652) (lf 1646665) (lf 1646665)) (node (lf 136905372803303) (lf 9396019212) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10035172900632860393480) (lf 3424585) (lf 891789699281633292) (lf 10035172900632860393480)) (node (lf 61026049777679) (lf 1080981571400237142) (lf 1098999263142969436) (lf 61026049777679)) (node (lf 12322920488879339913230) (lf 8855337974269622157364) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 17248952553) (lf 990882084351082532) (lf 17248952553) (lf 17248952553))) (node (node (lf 10268893331) (lf 3473785) (lf 7748398213060121411620) (lf 10268893331)) (node (lf 134702322458773) (lf 79171280273424) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430052505) (lf 1080966172667281466) (lf 14430052505) (lf 14430052505)) (node (lf 2039929) (lf 14967079004) (lf 2039929) (lf 2039929)))) (node (node (node (lf 4630618117) (lf 2023647) (lf 7305649318299359805448) (lf 4630618117)) (node (lf 516129) (lf 85767007526940) (lf 828755797172748330) (lf 516129)) (node (lf 516143) (lf 9298122867041077215256) (lf 516143) (lf 516143)) (node (lf 1990851) (lf 1135026961187078234) (lf 1990851) (lf 1990851))) (node (node (lf 11476787339) (lf 3424553) (lf 666609717912698892) (lf 11476787339)) (node (lf 3691307015) (lf 1116999922454822970) (lf 127556637229126) (lf 3691307015)) (node (lf 1646789) (lf 9150395804158429397038) (lf 1646789) (lf 1646789)) (node (lf 7449960491) (lf 738671709124853780) (lf 7449960491) (lf 7449960491))) (node (node (lf 1204243) (lf 3227987) (lf 7453223277486374420500) (lf 1204243)) (node (lf 16174669969) (lf 684626313297985552) (lf 16174669969) (lf 16174669969)) (node (lf 16107765904) (lf 1080962874132398132) (lf 16107765904) (lf 16107765904)) (node (lf 16577880243) (lf 990883183862710310) (lf 16577880243) (lf 16577880243))) (node (node (lf 10330428900450345598996) (lf 3473791) (lf 111061680865316) (lf 10330428900450345598996)) (node (lf 101717107859607) (lf 7895909108658213191704) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733439179) (lf 1080969471202000960) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712114409) (lf 1044942878508122180) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 2617319431) (lf 17249050873) (lf 93467615510536) (lf 2617319431)) (node (lf 1269903) (lf 864786796906020910) (lf 9003001993354556440618) (lf 1269903)) (node (lf 581699) (lf 810733699934355484) (lf 581699) (lf 581699)) (node (lf 15638241445) (lf 828737104602660872) (lf 15638241445) (lf 15638241445))) (node (node (lf 42333143932933) (lf 3326259) (lf 6789167508031340363788) (lf 42333143932933)) (node (lf 3825508361) (lf 1116998271643877440) (lf 16375513196) (lf 3825508361)) (node (lf 99740291233317385855918146) (lf 927837187193028654) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 8389501005) (lf 909808494965243924) (lf 8389501005) (lf 8389501005))) (node (node (lf 1220629) (lf 3408225) (lf 107762072190996) (lf 1220629)) (node (lf 92487031319405306755432466) (lf 783705505100316688) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1728709) (lf 900819986133090358) (lf 1728709) (lf 1728709)) (node (lf 139104933028083) (lf 1004403883919212594) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12416458905) (lf 783715955024183312) (lf 8560199067492894195748) (lf 12416458905)) (node (lf 35737953558553) (lf 7084360455804573614104) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332555816989) (lf 981894675969966152) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599027) (lf 1004418179181199434) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 13745036271623) (lf 3326211) (lf 107761266884616) (lf 13745036271623)) (node (lf 4362346513) (lf 1135014320159031342) (lf 9002893911361545863218) (lf 4362346513)) (node (lf 47834058006599) (lf 8043645193033766928412) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911015) (lf 990896930509520904) (lf 16040911015) (lf 16040911015))) (node (node (lf 5301739535) (lf 3440961) (lf 107761535320076) (lf 5301739535)) (node (lf 837765199679471754) (lf 119859854393420) (lf 1098986069003436100) (lf 837765199679471754)) (node (lf 51132458688525) (lf 837768491838160948) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040943791) (lf 860288694903832612) (lf 16040943791) (lf 16040943791))) (node (node (lf 99516339658901) (lf 3375473) (lf 909808495837659156) (lf 99516339658901)) (node (lf 64324987412517) (lf 837748701971038224) (lf 64324987412517) (lf 64324987412517)) (node (lf 1098999269451923604) (lf 9150666024534118629430) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8121147507) (lf 1044940129259290680) (lf 8121147507) (lf 8121147507))) (node (node (lf 14698127515) (lf 1080971122617221136) (lf 8560090982201348735014) (lf 14698127515)) (node (lf 101717107974297) (lf 837753098675372056) (lf 101717107974297) (lf 101717107974297)) (node (lf 16980353181) (lf 963883575726948428) (lf 16980353181) (lf 16980353181)) (node (lf 14020102025499227619436) (lf 127556167499880) (lf 14020102025499227619436) (lf 14020102025499227619436)))))) (node (node (node (node (node (lf 286725) (lf 141304224719069) (lf 6124949611188743929864) (lf 286725)) (node (lf 8043618171440365453450) (lf 783715955561054232) (lf 8560118003799113007142) (lf 8043618171440365453450)) (node (lf 106115288703129) (lf 7379562404179991855128) (lf 106115288703129) (lf 106115288703129)) (node (lf 778327) (lf 1135020364117164108) (lf 778327) (lf 778327))) (node (node (lf 4899020807) (lf 3375377) (lf 127552476479496) (lf 4899020807)) (node (lf 12953329821) (lf 900827139937992756) (lf 108863999754296) (lf 12953329821)) (node (lf 98530627489893313900199942) (lf 900805692481929244) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1908841) (lf 74774039224328) (lf 1908841) (lf 1908841))) (node (node (lf 9731956871) (lf 3178821) (lf 127552744914956) (lf 9731956871)) (node (lf 2885984269) (lf 136352529055820) (lf 990900776921169990) (lf 2885984269)) (node (lf 59929625468941) (lf 864790089602433076) (lf 59929625468941) (lf 59929625468941)) (node (lf 1974385) (lf 1004410480049553444) (lf 1974385) (lf 1974385))) (node (node (lf 10537312389) (lf 3506545) (lf 91270471270436) (lf 10537312389)) (node (lf 64324987297813) (lf 8043645186436697161744) (lf 64324987297813) (lf 64324987297813)) (node (lf 12618104422856248573974) (lf 9150449853951027707962) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 7986667575) (lf 13153894463) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1597579) (lf 115457138689183988937637950) (lf 7231790284410349322248) (lf 1597579)) (node (lf 121506840682637) (lf 107212585041944) (lf 9002956955159259398182) (lf 121506840682637)) (node (lf 138001260109995) (lf 981868287690899480) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925349) (lf 981897974907617358) (lf 1925349) (lf 1925349))) (node (node (lf 1138699) (lf 3375389) (lf 8560235080896750436360) (lf 1138699)) (node (lf 827429) (lf 981891933365026870) (lf 990893080339775544) (lf 827429)) (node (lf 1477237857281687560) (lf 9150566931048665137180) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 9150666052579048063176) (lf 1004411577950584844) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1224996691971768328) (lf 3260747) (lf 8117513225325939146764) (lf 1224996691971768328)) (node (lf 11745452199) (lf 1135026965952036954) (lf 11745452199) (lf 11745452199)) (node (lf 13893165199) (lf 981883680853688372) (lf 13893165199) (lf 13893165199)) (node (lf 7852679219) (lf 90167202013220) (lf 7852679219) (lf 7852679219))) (node (node (lf 14429642899) (lf 3375485) (lf 7231925407792333471780) (lf 14429642899)) (node (lf 1098977826827436180) (lf 981863890047156240) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16711753881) (lf 7600959383852160712768) (lf 16711753881) (lf 16711753881)) (node (lf 113643749955258445950943288) (lf 16375513183) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 10000343173) (lf 2105473) (lf 9002749773083725561864) (lf 10000343173)) (node (lf 188431) (lf 981891931620196380) (lf 11409391658) (lf 188431)) (node (lf 1581121) (lf 1080947480969609240) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 1135043453861691488) (lf 7852597349) (lf 7852597349))) (node (node (lf 7453250302387237781643) (lf 3391789) (lf 7305649320498383061004) (lf 7453250302387237781643)) (node (lf 819750800901554310) (lf 107215269232704) (lf 13556875338) (lf 819750800901554310)) (node (lf 1646729) (lf 864786791067549742) (lf 1646729) (lf 1646729)) (node (lf 16846250155) (lf 801722103908155412) (lf 16846250155) (lf 16846250155))) (node (node (lf 5570224147) (lf 3490135) (lf 91269397528596) (lf 5570224147)) (node (lf 131954281660560) (lf 9297843639466133225488) (lf 131954281660560) (lf 131954281660560)) (node (lf 63228026183699) (lf 9298276004821570879540) (lf 63228026183699) (lf 63228026183699)) (node (lf 2007157) (lf 1004403883382341674) (lf 2007157) (lf 2007157))) (node (node (lf 10268893333) (lf 107212852977692) (lf 134151425392676) (lf 10268893333)) (node (lf 7010591510958326464662) (lf 9297861658262689251352) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120410684874907) (lf 9298086860234290741312) (lf 120410684874907) (lf 120410684874907)) (node (lf 16712016057) (lf 909835982755938374) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 9597689991) (lf 17248952513) (lf 97865662087176) (lf 9597689991)) (node (lf 1826967) (lf 107214061273134) (lf 111062620389426) (lf 1826967)) (node (lf 1663171) (lf 7084369465202851627036) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 14966390792) (lf 1892455) (lf 1892455))) (node (node (lf 86321394720901) (lf 3473719) (lf 97865930522636) (lf 86321394720901)) (node (lf 1333122668064718884) (lf 963880284506996808) (lf 9002902928456405270596) (lf 1333122668064718884)) (node (lf 129207314800843) (lf 1135002771931267118) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211023) (lf 1004423673115541524) (lf 7584211023) (lf 7584211023))) (node (node (lf 83417800140907063963435012) (lf 3539297) (lf 127553281785876) (lf 83417800140907063963435012)) (node (lf 133603213615283) (lf 810727102864588816) (lf 133603213615283) (lf 133603213615283)) (node (lf 16443400389) (lf 1080963973643862070) (lf 16443400389) (lf 16443400389)) (node (lf 16980582645) (lf 1004418177570586674) (lf 16980582645) (lf 16980582645))) (node (node (lf 1946378251) (lf 864780748316999696) (lf 9002956954059747770404) (lf 1946378251)) (node (lf 4362543157) (lf 9150395792063801491480) (lf 4362543157) (lf 4362543157)) (node (lf 53332555702301) (lf 8043708267617806041160) (lf 53332555702301) (lf 53332555702301)) (node (lf 16846315707) (lf 122609103372362) (lf 16846315707) (lf 16846315707))))) (node (node (node (node (lf 77978150488493595035746308) (lf 140754468946140) (lf 76974940848136) (lf 77978150488493595035746308)) (node (lf 51129237020685) (lf 878304192119652376) (lf 127554489745446) (lf 51129237020685)) (node (lf 864792845495992472) (lf 864774697781821464) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1827023) (lf 1135024762163740748) (lf 1827023) (lf 1827023))) (node (node (lf 1677860873) (lf 3490065) (lf 8117450172732132589576) (lf 1677860873)) (node (lf 864779649611399312) (lf 981891933230809140) (lf 134152767569976) (lf 864779649611399312)) (node (lf 118211393167559) (lf 927827290380402716) (lf 118211393167559) (lf 118211393167559)) (node (lf 66527500738633) (lf 1004384090159480844) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 13892706443) (lf 3293509) (lf 7453367388276404027404) (lf 13892706443)) (node (lf 164929563033612) (lf 981897981551394894) (lf 945866979670638666) (lf 164929563033612)) (node (lf 12249124504285601103884) (lf 8855301945472603127860) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1657386792662171752) (lf 909832139095752740) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1677910035) (lf 3309941) (lf 8560036937906308562980) (lf 1677910035)) (node (lf 101716973740181) (lf 900799095412162576) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430036119) (lf 9150485882748046737466) (lf 14430036119) (lf 14430036119)) (node (lf 16712130743) (lf 13288333382) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1089541) (lf 2105567) (lf 9002677715489687502856) (lf 1089541)) (node (lf 990879889489084564) (lf 783715955829489692) (lf 1098969576329019430) (lf 990879889489084564)) (node (lf 1126004372998078634) (lf 1134990677303197720) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1925351) (lf 9150666037728258162766) (lf 1925351) (lf 1925351))) (node (node (lf 2885804043) (lf 3490077) (lf 9003056017858387312648) (lf 2885804043)) (node (lf 125355399856260) (lf 1116999922186387510) (lf 108864805060676) (lf 125355399856260)) (node (lf 128106595147973) (lf 1134992876326617116) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117024664621465800) (lf 1004418175020449804) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1187983) (lf 3359055) (lf 990868891083964428) (lf 1187983)) (node (lf 16040452263) (lf 138551552344160) (lf 16040452263) (lf 16040452263)) (node (lf 16174932113) (lf 1135006070465986612) (lf 16174932113) (lf 16174932113)) (node (lf 8255332403) (lf 12819152934) (lf 8255332403) (lf 8255332403))) (node (node (lf 7896026202252887867526) (lf 3473789) (lf 7453313358275015016484) (lf 7896026202252887867526)) (node (lf 93694038668630720082395158) (lf 9298275985030361579536) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 67626206978131) (lf 8855337980866691924032) (lf 67626206978131) (lf 67626206978131)) (node (lf 13872528070710125199416) (lf 909834881834975295) (lf 13872528070710125199416) (lf 13872528070710125199416)))) (node (node (node (lf 11074117765) (lf 8658067521) (lf 7231871349203642138632) (lf 11074117765)) (node (lf 86441664369572614215221262) (lf 1135014318951071772) (lf 882798992701292586) (lf 86441664369572614215221262)) (node (lf 1441222253865320480) (lf 9298239960631389061144) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7315693637) (lf 666607518017028104) (lf 7315693637) (lf 7315693637))) (node (node (lf 1946263563) (lf 3440943) (lf 738667311950757900) (lf 1946263563)) (node (lf 8486322024707295297670) (lf 981891934036115520) (lf 14093746258) (lf 8486322024707295297670)) (node (lf 50033081294923) (lf 900815589428756526) (lf 50033081294923) (lf 50033081294923)) (node (lf 8389501035) (lf 9932627988) (lf 8389501035) (lf 8389501035))) (node (node (lf 12013707411) (lf 3490139) (lf 8117333085738890510356) (lf 12013707411)) (node (lf 30240126951443) (lf 702640711807500304) (lf 30240126951443) (lf 30240126951443)) (node (lf 12470512453668770955282) (lf 8855274924974350483510) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 68727597867061) (lf 891817740988891178) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 88520954912905) (lf 109964249595939) (lf 882795694166409252) (lf 88520954912905)) (node (lf 9076653868811560468630) (lf 7600842268271616311320) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191345281055680184474) (lf 9298140903429819285568) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615707) (lf 990900776048754758) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 11208351879) (lf 3195139) (lf 9002812823478508863496) (lf 11208351879)) (node (lf 2214830105) (lf 95668451147822) (lf 11946262578) (lf 2214830105)) (node (lf 97926681079912863791333380) (lf 7084387479601361141788) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927719) (lf 891817738707189768) (lf 7449927719) (lf 7449927719))) (node (node (lf 85771571798154) (lf 3391803) (lf 101164465455116) (lf 85771571798154)) (node (lf 3959808043) (lf 109964249792584) (lf 909834884116725828) (lf 3959808043)) (node (lf 1053955576127045770) (lf 7379517383576880857140) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7449731119) (lf 1099000914557960212) (lf 7449731119) (lf 7449731119))) (node (node (lf 10182836931262867980292) (lf 3309923) (lf 7453367392674450538516) (lf 10182836931262867980292)) (node (lf 8929061900174174208146) (lf 9150395787665754980368) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1810581) (lf 8855364996966898057270) (lf 1810581) (lf 1810581)) (node (lf 16712114357) (lf 882806688410271800) (lf 16712114357) (lf 16712114357))) (node (node (lf 6107127827) (lf 107212048007184) (lf 9003056033251550101540) (lf 6107127827)) (node (lf 8120639541) (lf 819738700165857304) (lf 8120639541) (lf 8120639541)) (node (lf 12839366271999406604316) (lf 9150566955237920948296) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 9298289549712696230074) (lf 1044950569250971730) (lf 9298289549712696230074) (lf 9298289549712696230074))))) (node (node (node (node (lf 1335429) (lf 1056887) (lf 8117197971152999383048) (lf 1335429)) (node (lf 10478164982626875817996) (lf 89620398833688) (lf 7453367402570055188518) (lf 10478164982626875817996)) (node (lf 1116998273120780440) (lf 900803493458673688) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 12987084341976450695200) (lf 1135026961187029068) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 79791760533807327459983364) (lf 3293461) (lf 8117459179931387346952) (lf 79791760533807327459983364)) (node (lf 417827) (lf 1116991671687995444) (lf 8560172056890246201400) (lf 417827)) (node (lf 8486430125394151096454) (lf 1080949679992700956) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584161865) (lf 1004396184787566604) (lf 7584161865) (lf 7584161865))) (node (node (lf 7600842263877932630150) (lf 3227975) (lf 9002893890470824935436) (lf 7600842263877932630150)) (node (lf 164933992218636) (lf 1135020368882270286) (lf 9003056054142271029322) (lf 164933992218636)) (node (lf 12322920488879339946054) (lf 7896107282434980642868) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16175194345) (lf 945846088077295652) (lf 16175194345) (lf 16175194345))) (node (node (lf 3691175955) (lf 3408249) (lf 7231889378995314442276) (lf 3691175955)) (node (lf 134702322573461) (lf 9150485859658302554128) (lf 134702322573461) (lf 134702322573461)) (node (lf 2040023) (lf 927843784262795322) (lf 2040023) (lf 2040023)) (node (lf 16577781943) (lf 14093639762) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4630585349) (lf 2056415) (lf 6789140484234552836104) (lf 4630585349)) (node (lf 270363) (lf 878304192388087836) (lf 7748434245155675324458) (lf 270363)) (node (lf 532543) (lf 9150512885654113337368) (lf 532543) (lf 532543)) (node (lf 1990891) (lf 1135024762163822678) (lf 1990891) (lf 1990891))) (node (node (lf 10403029131) (lf 3490079) (lf 7231790286609372577804) (lf 10403029131)) (node (lf 3691372583) (lf 107214866579514) (lf 127556503011396) (lf 3691372583)) (node (lf 13490512009) (lf 7379508373079091216430) (lf 13490512009) (lf 13490512009)) (node (lf 7315742795) (lf 76973062479884) (lf 7315742795) (lf 7315742795))) (node (node (lf 1187981) (lf 3490127) (lf 6125057704176870785044) (lf 1187981)) (node (lf 8781505959233624260750) (lf 6641512492847125954576) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131955221397648) (lf 981883681256456244) (lf 131955221397648) (lf 131955221397648)) (node (lf 16443662547) (lf 909818390569893926) (lf 16443662547) (lf 16443662547))) (node (node (lf 31337759285257) (lf 3383707) (lf 828752498637864996) (lf 31337759285257)) (node (lf 101717107957927) (lf 7084252369413516525592) (lf 101717107957927) (lf 101717107957927)) (node (lf 104575551798932480008470554) (lf 963875879145537600) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16712130745) (lf 1004418178778546244) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 7231862348606289805445) (lf 8657969249) (lf 747672312182259720) (lf 7231862348606289805445)) (node (lf 1564833) (lf 878301994572759086) (lf 9002920928561263624234) (lf 1564833)) (node (lf 1153027620231119008) (lf 9297942725255005323292) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6778560549) (lf 1004392885984198664) (lf 6778560549) (lf 6778560549))) (node (node (lf 1946296333) (lf 3162419) (lf 6789149493632830849036) (lf 1946296333)) (node (lf 3825524745) (lf 107215269396544) (lf 134155183489116) (lf 3825524745)) (node (lf 50032947060747) (lf 95663954690094) (lf 50032947060747) (lf 50032947060747)) (node (lf 7584194637) (lf 1004410478975811604) (lf 7584194637) (lf 7584194637))) (node (node (lf 12013756563) (lf 3277149) (lf 8560090972305744085012) (lf 12013756563)) (node (lf 63225610002451) (lf 9297861653864642740240) (lf 63225610002451) (lf 63225610002451)) (node (lf 16309248211) (lf 864791190456238134) (lf 16309248211) (lf 16309248211)) (node (lf 13724918087124272316468) (lf 93465736896554) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 12416393365) (lf 138551552344099) (lf 891802893421166628) (lf 12416393365)) (node (lf 31339772813337) (lf 9150368770466037219352) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810525) (lf 9150666030031676768320) (lf 1810525) (lf 1810525)) (node (lf 8255266907) (lf 108858899685446) (lf 8255266907) (lf 8255266907)))) (node (node (node (lf 13356032135) (lf 3285391) (lf 8117396129536604045320) (lf 13356032135)) (node (lf 2214797329) (lf 1116988376039227438) (lf 7748515314347014651954) (lf 2214797329)) (node (lf 13490495621) (lf 7379562406379015110684) (lf 13490495621) (lf 13490495621)) (node (lf 15638257863) (lf 945860934235734024) (lf 15638257863) (lf 15638257863))) (node (node (lf 1140973579) (lf 3350935) (lf 8560117989505461846028) (lf 1140973579)) (node (lf 7181131819) (lf 113262784528460) (lf 990899677409542212) (lf 7181131819)) (node (lf 59928551710789) (lf 9150404814656219037748) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175194319) (lf 1004396186398179364) (lf 16175194319) (lf 16175194319))) (node (node (lf 99516339626131) (lf 3178861) (lf 7453376399873705295892) (lf 99516339626131)) (node (lf 31339638579221) (lf 819734303461523472) (lf 31339638579221) (lf 31339638579221)) (node (lf 16443482309) (lf 1080963973644025910) (lf 16443482309) (lf 16443482309)) (node (lf 16443547829) (lf 1004413779926663224) (lf 16443547829) (lf 16443547829))) (node (node (lf 10537361555) (lf 79171279937552) (lf 8560054953404329705510) (lf 10537361555)) (node (lf 66524816023577) (lf 8855256894083166552088) (lf 66524816023577) (lf 66524816023577)) (node (lf 16980353243) (lf 9150666034429723279432) (lf 16980353243) (lf 16980353243)) (node (lf 70926889558109) (lf 1044956066809110620) (lf 70926889558109) (lf 70926889558109))))) (node (node (node (node (lf 1335431) (lf 1007727) (lf 6051198663690790535176) (lf 1335431)) (node (lf 121506572230805) (lf 963859940656201752) (lf 8560199068592405823526) (lf 121506572230805)) (node (lf 67623924949035) (lf 9150485864056349065240) (lf 67623924949035) (lf 67623924949035)) (node (lf 942183) (lf 1117024657037197388) (lf 942183) (lf 942183))) (node (node (lf 900799099506311300) (lf 3424537) (lf 8117477194329896861704) (lf 900799099506311300)) (node (lf 1466531) (lf 900827140072210486) (lf 8117477220718175928376) (lf 1466531)) (node (lf 57729259987013) (lf 9298086840443081441308) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835915977) (lf 14966423564) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10035172900632860393480) (lf 3457353) (lf 8117477196528920117260) (lf 10035172900632860393480)) (node (lf 11142112669538808283150) (lf 1117010368419266646) (lf 1099005860212736104) (lf 11142112669538808283150)) (node (lf 13893198023) (lf 9150485879449511854132) (lf 13893198023) (lf 13893198023)) (node (lf 1974505) (lf 1004423674189283364) (lf 1974505) (lf 1974505))) (node (node (lf 10268893319) (lf 3506553) (lf 8117333094534983532580) (lf 10268893319)) (node (lf 828761849185206420) (lf 1080943082922934288) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 16711868569) (lf 1116994970223116346) (lf 16711868569) (lf 16711868569)) (node (lf 66528440393833) (lf 15571083368) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 2483200005) (lf 2023615) (lf 7453223270889304653832) (lf 2483200005)) (node (lf 778273) (lf 89620667269148) (lf 9002839863767970807850) (lf 778273)) (node (lf 1581247) (lf 981868288093667352) (lf 1581247) (lf 1581247)) (node (lf 1990819) (lf 9298239996915272777818) (lf 1990819) (lf 1990819))) (node (node (lf 13624270987) (lf 3457321) (lf 6125057699778824273932) (lf 13624270987)) (node (lf 6912663591) (lf 1135014320964337722) (lf 13288439878) (lf 6912663591)) (node (lf 15638012101) (lf 819750796135940142) (lf 15638012101) (lf 15638012101)) (node (lf 7181262891) (lf 1004392886789505044) (lf 7181262891) (lf 7181262891))) (node (node (lf 1543675923) (lf 3277139) (lf 7748371182666264117268) (lf 1543675923)) (node (lf 16174817425) (lf 8043465042451602014224) (lf 16174817425) (lf 16174817425)) (node (lf 1728595) (lf 1116991671688233012) (lf 1728595) (lf 1728595)) (node (lf 16846315731) (lf 1004423674323501094) (lf 16846315731) (lf 16846315731))) (node (node (lf 10330428896601853558792) (lf 3506559) (lf 115459727441956) (lf 10330428896601853558792)) (node (lf 135802102669479) (lf 8043483061248158040088) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139083) (lf 1116998268757835840) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905641238713) (lf 1044942872669577284) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 4764803079) (lf 17249050865) (lf 7231889363602151653384) (lf 4764803079)) (node (lf 1564827) (lf 878307492130979886) (lf 1044928579286925354) (lf 1564827)) (node (lf 614467) (lf 810733701276532764) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 1004403881100640264) (lf 16443547845) (lf 16443547845))) (node (node (lf 5167489029) (lf 3391797) (lf 93467883945996) (lf 5167489029)) (node (lf 7046897701) (lf 1116999922857476160) (lf 7453376426261984362564) (lf 7046897701)) (node (lf 99739700883462732043010058) (lf 9150512897748741242926) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 110016824881924623630630988) (lf 1004413777510744084) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 15944596496403) (lf 3440993) (lf 108861583835156) (lf 15944596496403)) (node (lf 92487031319406406267060242) (lf 6715425569931664982032) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 2007251) (lf 8855337975369133785142) (lf 2007251) (lf 2007251)) (node (lf 136905641320629) (lf 12819251250) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12416393353) (lf 878297594512916496) (lf 909817291930681380) (lf 12416393353)) (node (lf 66524816023607) (lf 7379508360984463310872) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718605901) (lf 109957605851208) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980599019) (lf 990902975072010314) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1140924423) (lf 3211529) (lf 108860778528776) (lf 1140924423)) (node (lf 6509830161) (lf 878301994975412276) (lf 909824988512075826) (lf 6509830161)) (node (lf 56630687899719) (lf 864776896805077020) (lf 56630687899719) (lf 56630687899719)) (node (lf 16577781959) (lf 990866691188293640) (lf 16577781959) (lf 16577781959))) (node (node (lf 5301723147) (lf 3473729) (lf 108861046964236) (lf 5301723147)) (node (lf 1053944579064422562) (lf 6443073571) (lf 7748542346939895201862) (lf 1053944579064422562)) (node (lf 59928551710733) (lf 837768493180338228) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040911055) (lf 1004403882979688484) (lf 16040911055) (lf 16040911055))) (node (node (lf 10537345173) (lf 3408241) (lf 1044916484659019796) (lf 10537345173)) (node (lf 64324987412501) (lf 7379562399781945344016) (lf 64324987412501) (lf 64324987412501)) (node (lf 1761367) (lf 9298239977124063477814) (lf 1761367) (lf 1761367)) (node (lf 8121147495) (lf 1044936275599810616) (lf 8121147495) (lf 8121147495))) (node (node (lf 14698111123) (lf 1116999919636250640) (lf 101166210285606) (lf 14698111123)) (node (lf 136901614297269) (lf 837753100017549336) (lf 136901614297269) (lf 136901614297269)) (node (lf 138553297944732) (lf 981897974504865868) (lf 138553297944732) (lf 138553297944732)) (node (lf 14020102025499227619420) (lf 127550597431391) (lf 14020102025499227619420) (lf 14020102025499227619420)))))))
set_option maxRecDepth 524288 in
private def p37460 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x51c60a2942ea8df18c43bc48bd933622f24a3c965128d23964cd88e4a8db07ec11542b1858e0b240088625056151ae3ab847128d3243c4c75467828650baa32c329017a0c029a6c0db2699518e44b898ea8c31a0433c87c8866b211419a826a893701dc341849a82230a7c3f187dd06e10436088810d005911c622d8470a8bf006431582aea8bb18cc01093c6a8b3180c42d861497db51641f98beca8b71f842fd880ca8b3301c1f08d50a8af18941575455853219e49ab80110599514e139945183d20852a27c27512ce0854458c905116151361409432a8970a240f054498fc610ba30cc6030c31511e33c86aca88b1bd43798640a887110c0d083c6a883257c4ccc99b133150fe1fc83e307ea2faaa1ec6790d5150ee812900f041e4212892c4f70a0a44929ffc66327fd50e646b8906a86f20ac4198808a85f116c020816d280211c2a15d42f285550d6515808f13fd50ce301885b0c2a4ed499f4431888210c2a18c25104b60782462c8f7118950be1f983e11ab550b612c826703c150ae5fc83db182550a6a11828304b608baa13c0190042026aa12c6810cfa21121adc29706b5508e14181e0a8431f8c21853a990be4ea2a0fc86108ad2fb65f683db180d507602381d50141506e14d867905914d8621f828b08ad232e9b088caa83303ec1924433888210caa0bc4410fc610caa0ac1fb0461504e36480c50605447e424874f0ffd0ace14c8661072a0aca37ec7010dfa1902888cb8f01ae321a887d10f223e444427b912ea23f443c88f84f522295046252864908e1447e27d910fa246447c280910ea81f014c0c54e139c2638842ed8e18a81b13f427c92f6a81700f4239540585325012239c64f08e5243e4ac890ea813198c02a82b0912f256444b42ab809e0aaaa03c3f90ead501602782b2a807116c281820f27064e8ca00c911113323dc44c53ff80aa0aba9fec5010a06406a9fdc62f0c621fba9fcc6270c521fba9a1c68326854fde41c883510660b141e78263066d4fd6430880ea7e71ba421e80fb06454fc642587cf0da6177c400871127df26a44d5897e889f213421b8281089d4fb637486d50e214fae427844ca3a3180c42b8616873b0a641ce91d0a7d3235c44953e781e6217442253e5866e02fc08a84ee91af268c46b53e38daa1b5c70e53e185320e648e8c053056119568e886550ca24bf28e8d1cf0c9a47429efc15b0ab10ece21d83b2a7bb00dc237809710ff21fc4845321886e4c829edc03708dd0b2e14d8077065e0b2a9ecc3b726854f5e05d84eca7ab07f40fc84eca7a718340d3802d03ee09aa9e8c9b711954f3e301861704264f364ae93cb935622a29d6c78327594f269b0892e81e71f7c3ee864081df03bc00980f2a78f0a6c16553c5817613ba9a1c29b26854f0e32c87bf0d514f061218122a77f1f842fd880ea77b07ac2dd53bb8dd21c4a9dcc6e9056e0c929dbc0bb09e14ed6480896392ca258a9d9c65d2763013c15753af88760f6c99053ad88760adc3748325048e0ed29d5c7db03ea10823f5c4410fd64ea63798844a74f182c22087ed10894e963b3880c846b1d0c0ad836c846708cc1288234a7470dfc0a1816ea7430fcc1f08d5290ff269443f539f808a04cc075539d826e03b29cdc90708e14e663f18844a72f21b448353958ff21d629c6c04527194e4e104816ea723116c239538f81d20874111826aa71b04c4076538b8c5a189c180487790ee26343ac53898f3206b41e553878272027a9c2c0b72709248e49189a3120d4e1600d8013016a04cc04e81cf038a09aa9c1c653008211ca9c0c14502dd4dfe13a824f0c2a22cc4db895aa6fb118439281450a9d22564bd8894a6f7014423c5379832a1e040e087ad26ef228c4b2899ea6eb132c05153738876064c3c183b526e31eb447189b713294dbe3f085d0a6db197415640a5817203a2051c0a50022028a9b5c7b50f8621129b4c4670d920314277535d88c64d720a6c0b9064e0c020a5c14d029609aa409c60f0e0614a2408c8111052204a9b3c1a107fa078248dc95912354d961938344a6c7209c38989b526c326dc4be535f9346248a489c39d0cc24d3a436c86d12254d7625e8478a6b7068c135493f90ee24fa4bac66b091121c64388974a6a7196c9a948d990ee236248ac87112294d6614c839905554d5e32e82aea6ab197433192f8a6a7118c25f8478a6a31c7c355492985320aaa43dc87b12510abe14c82aea69f0a64159534d84f6180c04786172697049c446c9610357261444641a7834e06ac01641a583520694016419d833e067401653498fc207f42e8534781f604929a2c6dd01b614329a1c07705994d0647689b7134d4cfe21b844ea67b0e3c0a7836ca677035c08e533987ce0fbc1ea8d5aa66f4cdc99c83f107b22faa99cd3371ab60f5c609533787d60f4c1f48bf8a66b094c12d8230a66707e40fe84f0a66320bc416846508ce14a2997d32f25421414949532f89fe13e494c532b88ce118c99592c7265b1414958532b89fe13e495c4831906220bc10f822504d54ca612a825d04614c9e99191090a064b52991c5050a0244121bad323264e471c1ba9270a64f0de41c191a4a64b053c016863d06dd4c8e8d6926106fa4a3a859c3e907d628aa01dd323007600c401a90b280774c8c80f803b20054c8e0198039007e4012990c2810899) (ReplayFast.packedGroup 6 0x48aa84d4b50e21541e10285d293672004458c8b1136554160fa87db0845540e0fa85baaa0306841e654ff909a179436e9494a9fb19e49e354fb83be028aa7cd4d9267d53de0ca81c0a9eb07f42e954f38dce146aa78c683093153be3e785baa9db15449b754cb84ea532aa75c28302fe08b2a74c24329cf0c1c21154df9096537ca4254ab8fa2270437482ef12fa4f4447694ab06451c5610287ed0ba51c3e38a88190e1d539613a8614a9c709cca7054df92ba25844c6898329bd538642c933ea9bf200440f8710a9bb1ba4a6dc2ef064553664478900a9af048c07e852b1a65535614094d390b64cfca68c901299f258c30c54cd90b64cfaa65d485279a085aa64c96311a5531e07e851aa91f03f4a4754c583560492a61c1e9042d530642d9320a97f02ec07854bd842e52ee9e68614a973215c373861512c2260ca5bc6d70e2152d64818988a967038436b8316a963528c30c54af91462402a56c1cb04d552ae1218422a953506404f532187e64c82a53c6e70e25529630a94a392c6261aa50c1390145527e34b93baa93b1bbc192549b913222da448c12511221c4a456c127035622b2a4cc93f1219525e3e785b8a92b1854a49c801292326344ae548f911a0492a46c90f1169522e4b5895aa91307f469c543f90fa256aa15c08f01ae049a9a5c27f01b64d2c30a541980ce01a4135541190f222d29e0d3c1042d5036127896ea817048c388889191222622a01c01b01354fb6329946aa7d71f3c4c253e581fa04929eec04912514f6e42685e90c294f3e21193bd91ea259a9d7c2ed08454eb60ad874306dd4ea63ff864d10014e6e329939a866b111419a538f809a4e3a9bfc60326fd4e8e13a93cea72b116c9ee537388ce4f92992c3e32759270642593ec937f0f949b949bd8c9a4e524ddc29f264926e627f940c936f1414a0549b5806e50424d5c7df275126a621e9418934b50fca1549a3886e4faa239c45b08e5266e22d93da93270104a0149858c0a4ef24bac45d12e9259642d93ae92b301049d1494f90ba4e920a6c29d02990c8e21e832285f30a5417c44e588be1392482c27d268d121622e84848917117424543b588760ed2192c43d06490c7e21e831e89c3117c27043b188760ec21d7c43b075d0c8621e832086bf0a5c1af435d852e0d72226c4370899112e21b844a889310dc224446f88b611ba2a6c4610a99121e22e848689131174244448d88ba12322a4c4610a91152e230854a8b6f18142db45bb8c0a16ea28dc6090a3516d630285b4916724144594903920a240a47ac90511e923ae48288ea91ab241446a48c9920a2322461c9051185229648288a491232414448424f92ca093a457c965115d24de4b28936924325944a7488f92ca223a47bc9651241228e4b288a2801f23dc007488591ee2212440c8f71101237647b88dc90f3256443c4983930a260a49ac9851269247e4c2891e91a3261446848bf930a22fa470c99b11c125164cd8944923b266c48e498d935626a24a5c9ab129524b64d5892c91df26ac47748df9356237a463c9ab118d25ae4db896a90fb26dc43e4949936e25224a1c9b7128524be4db892e91db26dc47648e3936e238a4bdc97b1319255e4bd895692ab264c4aa492593262492378c9a50de122e64d188b890d7268c4354939934624e2413c9bd104d25e64e0882692e326e4413496f937e209a4b6c9bb104d25ae4da88268de325e4378462392da188a4b4c96b0c4522e64b48622916f25c431148b592de188a127c8b7049d22ce45c824e915322d4127487d9166093a007c87d001d21e643c800e90eb21d4007487390e6003a437c86f001d21ae435800e8c2f09d4301861712ba26ac45481e9042a26a43e887ff12b626dc476837f084310e421044238872108a2dcc6050b71161630385848b13181c2c445878c0e161a28cc6090a31145e30485168a3b182428e44df88be137a271c45f09c5137622f84dc8a9f11842a746158c061852308c6030c21184e3018612a8cb0a74a32545985025162a24c44128914dbe305936ea83f10fca0f542188825082a43c40726c14f6634193d885570a64155548584fe4742a41c85b26414f5623393d4a7af119c9eb53df8e864f7a9dbc467276d4e0e22d9382a75710e49d5536d85324db29e2c46727894dee231937aa90301449ae53498bf64d229acc05326b10cde2228336855b0a6415645298c1e14a217ec29d05f90c0614e830085ff0a7417f447988c611e22e6c60b0b9913ce23384f289db119c27644eb88ce13aa99ec29f26790f2622183c8879b110c1e643cf88860f3a21ac441086910be220842e885b110421642cd85360b32164c29b05910b3e14d82ce86070a741814369853e0da21b6c29f06d915662348558858f0a6c163449988ca12622c9c60d0b250f1e22183c68797110c1e54371853e0dc21b5c29f06d50dbe14f836e860b0a74182449788ca125a249c46509251256232849489df119c27744f188ce13c222bc43f08ad175630585d48ba3182c2e845cf8c16173a2e9c60b0ba54cce23393328937119424d5413853a504a1cec6610739502614c9408846b0a7c11a538988864e22a3fc05126a551f632c8778a7d3050c1ad93e902dd51ee0de947992be227e4cd889ea67709c406b933b04860842165c683059551de0208470a8eb05bca39d40108e1)) (q (ReplayFast.packedGroup 6 0x577ab07c6770931583639881490a994d4e0259352ac171c9c3ab5609911a57b2b03c5a5081d5816221844500d60b1ab01c6e90e21580621c87d112d5542e13e950a8e7b1d0439e48018fa22002affc0d904e2085aafec7810f49555e0819556abf724fc3115417a82e26c2afcc19510a657de13d95f5837a227c4af8618abe708143f685d0a9232134a4854d9a9b211320f3c0d103ce085aaf8c1e92bdf1f442104d2d84fe34b2af6c27f0c3157ae3c3819b076957a6177953eabcf17a410b55e5832a1e042c255e391ca23c2af0c34b0e8e0e9a413c983104d577e32b8470abbb176c70a55db92be25844cc89830f5a208438555d9834a00b41b183caabaf09d40f585dd297932f613a8cbcab870f94ae155d587ca064cae9c783076957469f18e450dba3862ae7c6952551569e4ca81e90fa2569aae6c7812b8a267c4b189470c3208e42c254a78d2a529aae5c1ad0b2557263e79494ab8f09ec0e055c58f021ea2ae1c1932b6d57060fb822aab7f443c989c9b925d61414989415582b205541354ca98bca179c2ec8ca8ab7b1b5c62755bbab7617942f48bbaab7730bc2f38bc6ab73062411555b790a654ae13d952aab6b101c0f055b384f2213c1f4844caa77213c3e785df2a7556c622081fb04d556be0fd8432ab5b024468f55ab91de23eaa66c281299956a63ed81f52b4f23b421155038fb6540aabfc1fb284132f60f487db0bba108cabf82168d6309c442580d919791abe35786250d614f06138888f115e4f029edd3db2b4b22340914d11893214a20c0c85704fe34420bac175030200b2ad1c27f2b43549409248ad915a0842a1fc603032a50fc30c559f81220702acec2410845566e0b1826f0429566613a93daab2f1f3c40055958382564e45188e8ab23564465685eb1c3556462f485e51931563e023809c926b24d44b0558d829e0da2a48c61529221ffaac5c8eb12f156262ac857ca92b2134a4a558788d2119c2e7558583f608baac1c01d031554ce42582710daa035ca054933aa6624caa93d527037156064588216aaff22bc47949b383d21f444d98216aafb227c45454df8daa537aabdc05d0cda504230bc5e90c2d07b60f68420aaf3011ca0c802caaef506404d5575a9221852ab9c89f11fa1132ab8c67f093155be844921105a647122bdc57b102155b633082acaa0f0c0417e86c92a0d55ae49482ad00264e2aab4c94512bd55361768432a9af260c38754b7911a55224a5c94b12b9522649085ba9a8709dc04781249a7f4cfc69cc2171a6722bc4804d2d81fa048a688c6e701fa502a65ec6d32a952a564a1895b0c3109b654a826d067e3444a6a8d3e98c7197435641918322063c1ad88d910e909b66968d431a7e215c54a8d3304da09d41408c631a2204dc19c8d39197a1ba436b94338e22261ca0bc9630c214efe37493b91a6b232c3884d339a5a350c69f8857152a34d46318285026e34e430a896113061b5c388870f0dce34cc296954c9a8f07dc0fc802c9a6b34d468885e7286534d642b8a95051a34d46318137067232f437486d70e22261c4b186151a73175c2ec94889a6b215c2f3861512c2260c19c8cbd0dd252da68fc1930381340e0fe823099ef09ac1e183369263252c4984b6f8d2e024c4484a97aa4e049254accf716de34fc13f8a950e4234b406d8a971a0632f419d8d1110b618549a58961012606aca6b8d1e9a0709fc07d8123110e06ac9e889610c2a206442683231a8e0bb41778d0317cf07eca0b4a978bca17646a393bf1a712a565b78d3f04fe33dc6a18857068a34b429c853d0dae183c38181152ad22a542eb85e50bb2351c69c81fd26921f8429f85510ba634d405d80ed009a08bc1418be7032a18644af8961128a260c2c288210e212a5624e85110dae036c42b827f152e2a54a42934b12be25744b08945125a06ac4c1850d0a1e048c388870f099a00dc324824701ee208437186e50a5211ec2478d350b1211c4483935f117215042725569868a04543818d2d1a8633dcab485d70bb234e40fe8231050e0d22ab4c6d716de036ca42895d125a14342669567896614a2ab2c1f702f208baa3cc61928f2070aab1c92308e155864158833101d516ea2d8569045d557e4279536aabb1f8c407555b8f222112aacc4cf2aaf1bbc28d473d8e7a2112aaac6ef0645554e1439414aaa3014c9a7554fa66614a2a44d4890461553634b8d1eaa9703ec374940a99ef2dbc6318d2d01b209c469f85e72996350c390871b19ee50cc6884cf784e210fc19d8cbd01f6048c44381ab27a225849ed86151a8e206419189a905da0bbc15b8d0319ee1f8ca0b842f04a20984a0f83bb1089532e2f380d904e2532aaa4c0fb0245551e41d8336aa8b213430a554392c2260c0d5895b27a203ec37493bb13520b6c092554185da4fcaa9fc1e90fa2108a9adc60d26b554f6427953ba67e2004a9cc98d11f554de13e80db2a15247e48f8960aa6b05ec0b9802caa6725142c3553181220492a97d4b10e2154b613f80912a571864a3c81c0aa53215ca499484aa4f227c4455525911a1862a91c26303c154863ed84cf0b75547e226951da95e0702a8dc1030a3954662f49512aa2f09cc2f49432aa2b1fb42ea551384ea035ca65d4852996258412181ab024554463c3819b0b0d543e0d083caa98f1b9ca63550d809a03aaa85d33f29b2) (q (ReplayFast.packedGroup 6 0x3eea79fc60d0c1e19b43358f3f09363f42b70c5751da55b7e2d0853aadbb16b4b2956db90e21a6a0a7c739029e0e5c1b756d98c16183c9eb56d78f4a5b564cc896cada704cc04d56d180ca19c424456cf8e4a518c9c056cd8c1e12f409b8534ad9724fc43a487390e62494b36495184f6214c30a894da8821eb247ac7271132194c22d837f12b2050c3ac875704de07ac397835d06b6178c2dc8193129a254447288f511665754030953ead93065413d884d28f61852b63c3f926f1000e27b86b7127a24fc492890d09c6000c23956c580ba21aab61c6b709f616b426e487790ee2432b60cd2918ba177469356bf89f24e42b5ec60d0c16183c27684eb004618dc2ac5669acd22442b5dc57910155ae6305860f018a1b2427956b78e720dba28ac7f10bfd144e2c185810a2a144ca0656b58ada202ab59c0ff020221aab58c9990f595abe3309404ad5b183430593dead57177461356a9873a2022b53c50327215a961e78414ad4705b4a31d4630eb15a860c4822ead3f20dc417880ead3b20dc417880caaab040caaa569b8c1a182c70485db1c1d5a663ba8808ad2f4f7c2be56958c1e14d2b43c049056512ee25d9686ad2708a4077569190ae5214b47d4a30e255a3642c844aaa7354e43ff568b892a124cb44c0110c4a11e274cc139013505460a885588e871834305813d028a050c7578e990e8615629efc46927bd5a1e03684949007213440156858fda0814219472f8e5e1f441ae5683a8821852a78c07729e14e6642f9398a0cb106c18150358f8e1ab2795c0ad09fa3caa811c30720c9407e811837d06fe407a811d023070e40d2b40c6210a9d1cb63968731084159fe31b8302acfb24e4449567b8a9a0024245563fac7e1522b3cc7e10b9959de18096758c5e4f1ab39c6c909e107760ee81cd04d559b605686b72cd959c633584a300be1222b37c7e3101559b627f84e0acd72504b34c89902d9599e282846e8ee71dcc40556658f32572ab31c6270c4a147c24b9661803613bab2fd64f0f5159764b589950f59596e17b82f5057b0a4c15e82bf282159661398d3eacaf04dc0775655933222aab29c1490e62153ab28d63d12dd593e48189a0ac9b110c21f840eac970d7446e88b6ac9321543d489a112061132b1cc855089958de280847280c30a4c0578061001d58d600a8023273958764358892ac0b147c29b5457802a008c076541b803603b29aec20901dd3ff602296349fab005401180ea9f7b181c2a64f6980da39da7a7c7a30ead3d1600a8023026e03aa797c8e511153cae2d684e29e4b198c9d84f0380d639c21abcf2f28360d5a43fc87f08e10d5e7978f0306ad3c6e2ad85d29e2b246c45a4f0f920e11c2784c87712313c0e2218445058e0044221844528ae0b2277ac011055d3a162208443088a39f617f963705f90d5e9ae83571cfa192c3248f029cfb3ef432b8f2086af4d741ab8f2e9cef04cc738c04703aa131c04e4e6f832a5714734d3770379396e3b787c89ca71e8c1364d4b8c6e1de21abc3571f7a3c0cb0282e11cd10d5e6a596391d0a1c9c73e83571e120b84b1c8fd51e56592c73886b92c923d3a1abce7d06ae3c941708e7686af39f424f866b0e4e0a5c22d84410886111472d96051ca6017c01b82c70592006c31783051dea1ae41ab88b51e1e246c73784ee9cb71c9c2208443088a0b8416382c92c0a592c00d862f0d720c1472d4ef98d9a22e2742ce851d67110422184451df20b1a6a5c441088611146a58e851d663be600e83710c620b22759c443088a0b1a742c443088a3be47b482c71d0a18bc220844500360c141848f449d0b110c22282c89a97352c73ecf211ffa58741868eb29cdf14442444d4b9a963c5473796051cd139be7378e77ac0a3a12737cf2b1ce2592473786b91e3539be7958e712c961cc47374e71ac0a39c2737c0432c72110c22282c705925814b26801b0c5e39bc73b886d09e2127c48385bd08de140473e564b9e56116cb25829712d22454b26d6390886111416382c92c0a016400d862f1cde39c4277849f0a2225d2795c4cd1e55592eb1c8443088a199c33582cf00d639ba795c8390882210c22184451e5618bc36582cf00360bf2795c441088a0c2417f8f1bac0a396a78acd4b2c0a394a6a5c2972c721104221844505c20b1c1648f031e123cac7928059003618bc333845b006e12941828ef50d720d5c78784ef0a2225d44368915120e25a44cd87311e363c521abc6b908b60a5c220844309ee02cc2378907117221ac1ac83571a953c6e28085651e35592622084452c8f1b240628304a6bb3cbc9ae84450886189416456458d7222e2b21c6bf09c158ee31784eea99f533c474535d9e5e58ec9ae5641828a1c942a6563f927e2462b1ec6090206093a437c91510dd58ee221844500220b1ab1cc443088a1a0c03b82cea837110c222941aac6f18bc00d82ceac6b0274b19c01b01d558c638f8532ac5f147c9b444858cd61212b16c06d093158ae02584c108f1056e0ad874306e158a60258478ac4f1ba419088d512f1589633082aeac4711042229616ac430bfc17e961f8c4e004c157561d888a10fc09b834091b71c9c0a1961d06b6236c46b8897131605b41fb8756ac3b0f7c1ee961aa80f501c0b6561b82da518c3ab56198e720daab0bc0b905f95856251866b2c27017c24556118086) (ReplayFast.packedGroup 6 0x782b68c1eb2d295aa613a8214ad2b09d410b568784e6530ab40c8532b8959ee4819482ac8b117443688b909a259c2a35c72706b52a56429827b152a5792a0ec38706fe3bea832c49f28ed3d76306860b1eb93286306860b192232842ec8ca29ff7176c6174fed927215327f0c60f026e14ea7e4c39106d93e0e0a281431ecd3d762f385dd1c111cde306860b0e6e15627aacf550ae23e327aacfc91eaa0b7c78082e30936127c32486871c820104238890711ae3d7473396871ec13d760a2873106ee50bc1f0835a9eab3db42ba8ed30082126c24f864908e2244444c8fc9028a3d747988f551fc20a847c1816f0ada3a7c1078f9c9fc33eec7804fd1928626527e4c55f1f313eee330839b05593dde0228f769f5b19841cd934e9ef7214caeb4f5d9eba3cc46188fad1ef53d561c88f549f5b0b847804f839ec20dec7804f55906e098439c83b706da0dac00e8f549ef7399c02281df1eef01acb694f5d9e623ddc16f82e318623d7472b4f779e6230c477f82e11cbe3d76022806b02623d6e04f85a301353cae2d696811e553d663b78d1a9eab0b1c19384329ea719847a34f4d898e04e4b4a4f4780920aba79cc8d7052e22e41ae86b320c93cd60228131013d3c7e335866d09353bde0208471120e235c0a1835b2baa50ba24dcf910c1a183c24d8f309d77006c0784e9b81720c0274bc0b9273939060cc8ed29bcf04dc29c41998ade06626e7ce972d723aaa489c2950c8a59120ccc837105e379cb548de70332014c4898fa91f3a1fe47d241999bce06647ce882f107a014c48993590f923e7c74d8ebb1b9e39047cc85ad2db23e52720c151031218a4aa84dcf84b24d6441784570c1639046e783f51ed93aee9ac80531226182c75d8e411dee3db275dc25926b220bc22b805312263db475d85dd1c8e3bde3d18fa89d7732141fa8cb49d370964130860b1d763a6c11887a31c8e3b9e72085dd19693b7e1f48ec5aae606f2740cfe70b5a3fca6f3c199106e20bc12c82610c16183c7478eed1dce379c77788090ff24f5c76f84fb1c2e38742ee822f1935392e09b80a49bcf06647478c31809e58924cdc18901dd06664cd81992d723b141858fa493373e944cd819918625ae4621c30b1ded30c67d281990ade15cc7cf86452d7230c41858f551e9a116c2b08f53136e24344bd8c430e4a1d4a621d6b9073a3d6a3a9c7f90ea530c67cf85752d720c2c7ad87a326b23d1a3abc7250ead2c26011818a93370664b5c88a5861a0c1c7ac4871adb624223fbc4a51335145610485148f43074c04d4199833218762b78ed28b070a0442d844d276a51622a3c86b0a8e22e20ccc1991da5160664c85dd1c350e3e64585dd1be506662b988712dc23e7c41b882f0ac23cd422d8649007a140c0cc838f1fba3fa43929391120e160445c88091fce1fe458445818c1a183c336866b1e72126c7e4438f9f3e19242b08583071e16022c1c503007a3cac49193908b03158473d81d50977131ca5041998ac206647ee86b71fe50e3e17082e31e324d647bc41999f3e0e3c0cc8e7505c20b8c78993591eed0666b70838f1fd2392c4388f350a0600f47cf8649272224344bd8907127221b4310860d00f607540cc87d709763f2424f87f70dd618742c085830f42176c62187528f4318046ef8c290b42386c3d187a1037e22944bc461d8c421874b3d47f789763f24b688f39098e0754417860d107a16a474087c88977183430784ba8333075403d8503007a19249c8890d12ae25ec4888885120e24e4305860f0a92153c005813d03321fdc7138c3104f606ec263889b113e379c4a1895f093e186440b8586871f5b8435b90010c425b844388f350a0600f47cf86492722241c49c85ad0a9e04f49af80ad09be24344ab897b122222141c78f1f05c2399a79fc01306053c7e05687f78c1a01ec02381d518861d4c3ab87f706e6062c10480e30bde3bce07e95a2871f1884b7088711e6a140c01e8f9f0c924e4448389390b5a153c09e890d12f6032412c8261071e011c0ea8ef30eae0dcc78f4ef383aa1834621c79d2dc90e3eb7088711e6a140c7cf85ad0d6e182c1c78e89094a37721c7d6e110e23cd43108503007a3e7c3249391120e24e42d685490a9e0664056890d12ae25ec4888885093a0e3ca3587530fee168c2d0860b1c76310c2f483ed2a56023c071438f8d6e3e7c3d1838f03ae3e0a1c7cf9f0f461e7431085ad0a9e04f4b6e8f3f1df63bfc72b838f05b610541db8ef29e7f182c79f940f041217cc3a78d269e7f0e4c1cc8f5c9e6b15847cf8fb31f8a3edc32387251e6a3cfc2d6845f1e56249c43d893f116a00342a74f358c1a183c336866b1e6a126c7d64f3f8d6e3f0a78fc23103153a0602381d300d602820a8c60d0c160542438c8710ac23fb2438cfe12dc23e7c7fd96e30ae63eec27c864727222424438890d12f61c947bd879d0b421d5c79f8e8105c23c7c02996e69e7f3eec3078f3f0e0e04e429d4f3f9e7e1a6c24f8fd100da5072b73c373054624a478f4f7badc23f847cf8ffb2dc615cc3928fbb09f2191c9c8890d12f61834b7387a31ef6075c2d484c72dc23f847cf8ffb2dc615cc7dd84f90c8e4e44486897b0e4a5b9c3d18f7b1d020b849ac8f1eadcf3e7c323875706e65b9c74082e11e3e5ba60298928adcf18340ea96e5898e16a2b71c03d0ae6)))) (q (q (ReplayFast.packedGroup 6 0x597a88fc849223d604e0ae8212a23f09d488f5811809a062ac07c29b053e0f22c06c835105a202ac05c26f0c2a257c4ae889f27965e26bc481bca23f17a43a7911f0c295bbe0f185d48dff1bfcb77436786ce10c2b97d2c72e5e4ae2c04c019004e03c2b88c3e91d89155e2ab9710b00f066cba94ec584f23b12baac19304f60f5cbaa4ec582c63b12c02c22101e1600e1ef9740a3ab1f6c0fa85b88f5f475425091cc8f571ebc40b87aab0031e043d657fb909a5feab43c0e12d0d5ffe0fe822caffb045c13557f98e9e214cbfc57fb8bca1842babc8532ead5fe6308911f92be25744cc898d0f52207488f57f784ea5fda857d0af0c25575e07095d6afef184c4ae80e12feb4f2cb6857f3817a0c02498d52112625562b87c1932e1d24ce081819b126522c63e781eb0ffe22c410a551f832a547abf8c3f7134555d6aba8800afdf26644c697d0ae930fdcba457af81c25ebabe8c74f2fa124ce23e878712655f8ebf185a8afdb5c0c90c57eb83265fa6426952aafcf15742c957e58d3212a2bf1c5512cc9086607081630bce0862bf0c5fb29e95f7e73487a8afbb214c30c57db80465f6600e8116a8f751ec30957d786c24e22beac1ad079d5f4e2ad85d4900709bc42485e92aea200aa27c19b0b094f3604795c2a357513c30a515788061f228a1d157228646ac8f750afa79a5a5210dc21b215d5f463fe881d0f515cee349973aa3570dfc1c391aaab1710ec3c3958b2bd524ce499851caf9f205cba957cd8bd2160a9bbc19307ca4ddcba057cb82ba15f2b9cc8512e715f260c9952aaf8f0d84a1057c581c2179cbdf57c383265c4abe0c34b2e255efe13a94c2af7b214ca6757bb88fa5ee63c08586af6f26344cb54cf84f6533abdac8570c315ece42b8610a287455c8a157a58d265e92bd8c8e50769533ea6795d4a393129425191c8af5f058c10c57ad894a4172bd5c04327215ea60a581aeaf4f1e0c1f287acaf4b215cb9a861888eb11d43bbc7770cc955f6abe81bcaf47216ca955377a6ee0702bd0c8572a555e7e99790f921e213dc879579da15a428427f9018af3715442d456d38c5a18acb6957998ce21232bcbc4f708e55e561c39380af2706b41e65309a15a4be42509308af2309fc30c978f911a047a9b8d3712bd55e3647183b4af174c5489884f925f15da613989a2a0df1f1cbb4502f83d65604acb501f8f8e1aba3b9c1630371086e150901f205e0dec8374219843208dc10d41c3906a20b43b941bf838608e40df578984820852bc3c8e52e25185e4268616af0b16a42ad8592af072154a8f578198220fc46eb577f87f23042bbec07305995dee357840d0145547e13c951eaef3473c86784f923bd5dde429894caeeb1b546e049898daa1b5c6f248c991922622bb9c077278d5d860399760a15f407c823509d889a593c3d65095a13a42bc24f9094aee301d42c78498aedf09ec3c1819310a618644af889f11ca2664b8981bd06fe1ea2bb6c8490e9e1ea2bb5c78303265032bb4c7c10cc95d9e429976584f61862b19c0112c655d8e3e7896aaec30ef4166575f91ca57aabaec55d2cc9247e48f8618ae772144b9d575bad66262aba4c2792e915d66140894caeaf09d44a6575582c657d2ba9c47d0b0d43ae89990bb06fe43aaba8c1bd04820842ba7c2812e915d360a5818aae9717f407752e589461294972574990b65d1ea689482a9171f6ca45574582aa1562ba1c183075125364a68618ae831e0c3d656b18f065ac2b9fc14510d55236a469382ae7b510430c573b8f065ce638587ad2e6f26644c0573592c25cce4c1870a86630cc43825731a20213dc87e51cbae62472c27f90c4ae63141427b90c8ae5f13e4884561d817203b298cd61d02dd44d697e931909f244d2b96c4332b5e0804078572b850a08aa9e2c52127895ca6020872727d95c9e0ca952aae4b1c9c0a1835cae47050ca35572180360c02b8fc0c106014e6e22d939aa913213ca4448db870a236aa3cc27b28f150fe13d943ea85709c4a154f4f8c8e3d3a3a9c64d0ea55afe02096beab93176cae455e784ea579aad6c2772b594dce2229372ae03055cb804a2184ea2882b76c27f2dd95b462ee96d0ae3b00f4b5f50658c9241929ccc44127315a9e01e96a6ac7b10f4b1e55b5851656d2aacc1032ab154860fa952085630a6415853b9887a4ee2b8cc6572e31572e3cc95ca936f116c4db49b588b626d2b8dc04926ad06660ae8198a90f2184a4353498c164d22b8cc04308dd1fde32487f6ae2f0144a5f44cb8cb21ef42659446ae2b19cc33a8844ae271e0c1d9571183fa1742b87c09507c2571ab86c83b106a1d14a22570b8c6618ac353570980ea1252b83c25b04a608b2b82c67b092d4a0e038826aa3030a14083826aa2af4604941838722ad46061be837b23015c0e25284a124393df61ab82d505a23df2b80c26104be5bfe39e836eadfb183c085826aadf709e40de56f98536119434180f2ab97157cae54a218bba185250fca1f14421902b7bc27304fa09e459a56f592aa24f2b79d6f30a0213dc96156f3a56a13ec95856f18d9203142fd84f0addf1bec32056ed81f65694a424d3f84ea216c69f56eb8daa212c38856e78186170427856e381720c0ab6ec82d106a2022a9dc5d9290952262ef87cf2b2e54ec4d8823729115b6e1438456adb31b9cb4856d3833a) (ReplayFast.packedGroup 6 0x24dc4694f559eaa3e7a0b8c8592a12112a0b5c171000a05aabbdd77b06911c2e26786e710961b4c2ef87cf0e16261c49089370b7663ae121851ab1d305140a19276b1cf215c4268dd8b1cb1a5c38743318d860cc2c5cc6573171239e42988e6b0ef09dcc3b585790a2615abe1c3e52f85546e377951a8aaf1f942ab57e18fc25f82bc9c7992f255dce3419772a78b1b049e2454788c2151a289c6090a2559163359644ac970a5cb255627887a589a9dfc43d277d33de2228cf68323064c0c858e38e061bdc1a1589bb1c6626c6df58e387b60fd46b4589b87c6354a6b0d89b2f6935466b083e307ea35426b0cd6107b636c2b82c5252e0963862c985a8a1c363848708dbeb1c30fd41fc8c08b1bf0c348c958d390a61852c4ec2d905be4632902c5811c29465e90292a505aa46ca870c3f31859437e86f989c8ce719cc32d86aaa18b4314186830b232d431687083092189629e8f698a72261437ec6990c30612437ac69c30d31a563768e19107060e4912c6dc1c1295f52bc22458b580d662d2485c9551215636606185c7040d635e1fa8c48b18b40ccc5f54b584e652d2a19c8572865414e82998c505c20b4c914467d8cfa0b22a52c857294a1c42a5ad4b531255cd642b97350c290cc633e8330a1a719cc32e86aaa0674024869903323ed415ec6b90ad05b2415ac6bc2e305ae48aac6ad8d7236e635482258d7b1ae63541689056b1af41ec1699208b1ab0b7416b9190a47b46dc87c83072479434e18690d2b1a70c2c8ca50338616631a804d0332011434e16990d2a0670c2c1869032b17f62fc91591ed05a642b2c5fd8bf208a0b5482b58bf85c262fac68d071319f47fc16d928aa8f709eca3d58cda96a5382878d00d094a43c2c43c7753019404e809849f20314c2e25284a1261552d6a5a9886ac8702ccb215053a0a6410416a90a8b197433416990dab1930a34a0f406580ca5042803d00705aa4062c63d0cd05b642fac62d1e905b64632c5dd8bb082d630e0a298c18ca650bac5fd19105b647b2c5ec3a931770edc1d358b3a31e62cc821903105b240dac59d8b305be0b4482a58b3b16641e28c7d8bb05c60b5c16e918eb17762ec8c282db236962ee17082d3240d62e6327864923d962de32586510cae4be2c5ac67d278d62ce16a904ab16300dc9f651f3a4120c248f958af8e4a1d62c56d8ad210e40e416a904cb15b62b48e182db230d62b616982e1241d42be13a90ae8ec70fd46d241c3906a20b440581c30ec65112c55d1b5240e0b4c83c58a98d321a5c70f51f7a3ee0b6c1709182a3ef468416991f6a01340241849004a1a70c2486958a7860e497a811d01b20464112c52c04127d9628e327942e8cab193c32a5885a0b60c2481b584fb10a613ac50c835105a203ac4dc8572d1d61ae139986aafcf5f9c2d4585390ae626ac27d853309d627e883830d238562768849247060e4712c3ec85530fa1132c4dc6d72a5d62661779554b12f5ed4349968eb12b07ac2ee96a8b127216422658918f060ec2bd9d7b3311f528c387511b8942446a190c3b511a20c82c46c1890751622e42b952eb1131da43e4580ba892602ca10588790b21c42c42d85304f209cc5e045558aaa16a29ded599277a54fac28c8532e7a5a02421c84310821b0c1829851017a09aac41d71304821082c40c5f7101161fe13f987ea21f17ac5ce49b9a21e56fc4dc92ef8a0e140c977587f81b2179ca5e587dac9e1eaac3dc189046561e63698800a6834d04a9f585f8ec60e9a473c85530bd234646888e6b0ef09e41378b4ab03f0facc0f5875a2b249841bd91acb0e70a0430c5871af1e1852c37c8530f022532c36c17d284560ee1b0983b086161ae3c183df30a95e660329798b0d3011404e586784fe5ddabacc8552eb15d4613781632ea161961399854b0c702ac35c9410b0c308c42b7822ab0bf21246ea55758bd255d2c2dc5f7181961460609850923f247c2534ee79dce616ac2ec5dd1b71616eac88e469dcf564477343af83260eba78dcf1b0ba945d627c9174b06720d4416880b0ada203a8a1d8332285616639c836cb0af214c42a8dd0b0ab215484e4079820e01e288fc3f1223d614e140827504f62eda68ccd211a36176c68c58518d860c12bc0d7811a1d42ce33d849295bf4a3c8ac837f24c1154e41d85930aa611a437f4a85950a42cc13683f714152a165428adf07e2284ac27cc0f04de31fa762c1951d89366e0f581e91b3561362f585e31c2134ce139981f1a660842c25d30509424bd2c24c8431082611e05b80b504d5611602880e8b08700440098116b0831b0c180583f818209aac1ed4a32f6560ee12d83ca9d77004475d583980260c02c1bc5e50c2960d61fb85e70b0560ce3a387aaa6834d0440058318036125aa45c60329162882c17c5e50bb6349ac16c5dd03d64dfaa5dc5e92976579ac15c6c305fd39a63c081951cd21eb2c14c6d50dae34ba2a9c5530b25029602780a48aaf17e42ab582793c60f944ec58258bae15f2ac9d5932bd5608e15b95eaab27564cae3582188fa186449a951ab03f09cc226581d87d6160a382c6310c6e1c12bc4c16304de113447e8901113e22bcbc4581b83261e0cbef581987d209b2c0bc3cb079206a49e3571f885e5c7c218580b84020c02240c48128215e1e42681630bd2602a454d787115160561fb95b30e9e)) (q (ReplayFast.packedGroup 6 0x24fc2a7800d0da222d29f0d63f2c2949ce2628536a3f719749f05069898e41a28d3c4b324e53d8e28f97088a6f14148d484ff24ea141c93c8537339a47ec8d38f891ec61b249b496e70a460b6c83481390146076ca5659cfb39e59c2ce6c4ff0a0a46a493a99cd061665ec91959cf8a224da48d359cda352141419391a7861648ca29bc505235249ec29b91fb0cf21c7c355865d061a469ace5c6c50b7e13c2931c51f00ed14de8d4850509fe49d49318523339a04bc29b5263a352141493d850724f213fc93a99cb0a42498c91986830b7e1c7c7c48f6326d61abacbdc0c50d920c02931c505235249ec38f8505235249ecce584ff24ea148415a82ed066e65ec834901f05ae498ace6d1a90a0a1c7c93d59cba3521414b18927ab39302fc29184ecb38f16fcc7b59c58e3e1abace1d6630a3e11e4ce0c011002658ec24b4ef98c9a1c9477c98aeb37f1c7c29e51a98ad612f402a8507061a46a2cdec86d2ce166ee1be838722a966e68b5837b24e153e613e80d729f15cee1f2973aa6c321949b059b787ba347acdac0bb273951ae2bb822e8583235c1498727028622e443582c128d5556e306955ab3671cf41b8567581c25962b0dc725028a586a0a6c32d278d049e193967502990486090823b024d644642888fd11fe26644c199110f5922ce21d8193116566c612d8430b35f176426785bb8c2a252c2dd59ad903a10823f3c2d705b61eb21b3c7e706cd66ae3f193f4b0f3212cc3c59a981c21b7418b48c986222324386572185920b1c3179720b34f040c9df59a5b11e521291fc30b247d668e96e830b249165a64329968abc71f4417799a30486091c21195e3076960fe17e80bd307d668e17787d1063e233c46688e511de5676ace83b4b3430fecbc95527aa4e50aaccfc8572d1e6462ccec3ed07f209b2ccdcac7158a00b250cca19142e00b2cccd999303230b2cccc3eb07ee2f82ab9c1bf04f255ca1adc14906b562d641d98b507995ea6bd4826ab32f193c3248653263d5dfe1fa977eb32b31341f98dd6a913133ca4459938dae1b7472459918c5e189c354598f8c6618ac354598d8c6a18b4354598b8c4a1262c82c29d320966263c783cab30f351c115524fa18a493c8e783072229015602a866308f1661613c827d1681649e4299926af1b068422188452a020f3c1fe84292e0124ce3778932929b214c34c83e3056e5d044a6899504725e32cc1c05326ad660614a80ab10d565fe0c185a880cb0a4c032597d8c1e379acbdc13906895fbe42783eb134623f4bf788fab2f31c942a7588387b20d343c187d131062654bb6588391c623b4c4159778bd209d4a4859758ffa207c38653b5b2324ed4c4959738812115acb8c4450e022112cb7c5eb0dba26caa5ec275297965b633b849283ff080c0ff5943808a650aac0d5810ffd65ae6448c1b02c6346acb4c4032db5659e10287ed08614d86206936083ff07fc0165541a7a25502cb2c2630b25175612e85d4aa2b0814a8a47e58fca1fa432059638aa23842b53c6532d4d52663299498b2c30c9cbb9595f809e03a2caec2e11e39656e2a88dfeb2b300f426f892308dd1afe304860501661afc27259578e2a5b8ab63d93d2d8e6502caac55d1cf1654e2b98ee4b2a3162c7ed594f81764e32ca6c04703aa0272ca5c04d01d9652605d80eca7371214436939a89bf182430284deb28f3ab42b08e8ca93311c4a4c9944acfb59f49c059458e4a18143038548adeb1814303872532825bd42a459418c0a180cca05943817600b2c9fc6050c0e1c94c9f8472b2831fe42f6593fa9321522c9ec6090c0a1adc26e44858c12181c24244df815a137ac9dd4993273181430381450a955b1e9af8952aad3017c243435b8e620d6a271c6b709c55426bda95690b0d22a60819508827f050409f8143115159ce024806b013d4936221878f1089492e13b808f2d8d1a0e062967280ef01dc34151c98f1a1f2282fc017004a03b2821d24b249a128c82f47afa08647243d7593797be023c5b246838d06125a821d0432076127c81e5935812a024c59b59338c5e189c35659318e7a0daa39fc08f17711cee39f873b10891e463c888450e7e164ac97c26f04e22cf239acc17011e2e3a399c7350e662112c96c27101ae085ac95c179030e0432c94c27d267d5276081949cb24f24044b195ec8f131e2c3c48640b24b219420496dab23b09f4c8e59238daa4aa2c90c40b0d5d647e13e808f323b536409257b9832a5ee2acfd4b127751a8e13b959e8d3f1a7c35157a1812a5e82c8dc86108126222c8cc8572bd91a8e35180f2b22f21744045915896e63e2c89c8512bda257c4b0899913061e94c88c8210e25643e1fb94828b671bbc21e860511fa240447c89452c7a25ac2d98584b21b0a8c18b590b8ca625643939462b213124c85999078cfe2112192c103064905ee312934e82e705ec0b98445021a09ac0fc9534b20b0a6c19b5547a8260cda465d547079d01c60388494864b1ba438888cb0649640e17798ecaa131bbcaab950906496406a6c8122b1ff06840f0564fac9e112aa7cd4f9024d63f60bf822eb1f71b9c0b858f980da027a817c27101ae40baa9cc84f2a7256cac7bc6c509d563d620396dab1e71d9cc78c5fd1021625e4289896b1df17f4ba3c77510211a8642a82812e8d1a76350869d01e563b6aaa95572a13) (q (ReplayFast.packedGroup 6 0x596606b9658b3370cf404f596584c22112c5cc78f07915c769af89072e3962de0fd842cb0e3477c53a57ff804200649c3578f801e24ac2725735965e177c591568f84fe5e3c309564381fa590c54597fd14a5590e07d810313c214b454555a58a22590aa5cc36107920f1c41999b0a5ef299cbfe8af695c31ba43738b152ffa29e256dc5d70bca176459999d516492b5e13c83f331252b3e42b99190dce5a3a565c44706912b1e419880a9567599458f4a5f956259945904a3981ae55224f5c43b087a295a358c6b115c24bdc8ef8a5f13d62b2c56b8ab3147209d40158021004e00642ee861312b624bcaac999a93d72b5c5598a3904ea27ac8ef8a5f0a5e2b6c56386e930a52ace56b89eb0d622b848ef8a5f08ce5f845678ab3159614bc56d8ac70dd2176436b943295671ac457091df29724ca455954b9a3be297c23386b115c25f845678ad7005600840138019333617644985329804e18e41808be6a5ef2b3c92ac5f733a92b0ecb2852893d7008400c802b004e666c3588ae123be297c4f580fb3172175c56b827f0c2625840d585fd147203640914a1384fe048a358c6b10dba2b1a358cad7158e179492a8adb109a1ac451c91df14be4bdcb1f8acf2e6a256c4979559159614bc29597d513d62b0c07a825d04aa4ca413f822f019205fcc38809114254bde97b8ac729725694b9ad7fb15ad569692a8adb0d6228e48ef8a5f12b624bcaac8acb2faa097412a9860a9732b1c06494b9026e27aaa5ccad70bca21348ef8a5f01f64fc613f9307ab4a185297bc6b1147217e4567525595ae49542eb91df14be1ba4a19525595ae1ac451c963f159e176c92a813733f549568ef8a5f0dd267cc4f546b1a4aa4bdc358852f15b54bde56b8275109a2b1c2f591df14be119c2348acb0c2a256c4ae892f27962634aac9557159e545455994c309fe200292acad704ea213456385eb04121fc401384630032119c23489eb01d626e430a85ff12ba54549e599cd15651ac656b8275109a2b1c2f582090fe2477c52f846308ca119c23486e90d621b4c8e889eb2e6a2574296898d1586200455995150bfe4c1c24f92f6a443673ccec8a4ea3bf62dc19c91df14725ff456598b715ae09d456385e7244214c4a5c8adaa4435ff4c5b833d0a65477ec5b833d316e0ce49108ae115b65ff4565828508ce11a4a2f92552a2a07ec5678ac72ffe1b543198467099e1c2c7f391df05be0c9ccee8137247949565708adb10961b9c5598ac72dd64fc44bf8acf131a58fc2eb99e8a44362dc19c84672fc22b3cbfe8acb067a2b6ca2f9221158e0c9c36b84cf23be495409b83072245488623397e1159e04e456386d7099e48848ef82d321455ffea2f8adb15c21b5409c97ff159e67f62fc963eafff2b6c0158021004e0064c5f86872ffd67ee231846713722b1acfcd9bb3371224642880fd0dce1a5444859f7877e0b32cfac74f238d67ce13f94a4b197632c9b08a04b19765a49b08a0c956b119c2348ab52a2a2ba2c63d8c705c2632acf8c85703d6058c8e759ef88ca11a40c9819533db2aacb328b1ab3d72be44599665154167a636a8800b3cf094422b59e590a61842cf1d45f08c6119454999df15e16786cf08b2d10ae2cc2cf0c85110a62caacefc2a30f5d6776222832d2ec209aace9c287283d62dece998b6b3b3676459759db946a599452259d98bba2c9acebc88f0249492e42886952495675623384692cf1622e373988ab3a75ff4ce8c33b0a71673ece785e30bd22c8ace7ca490bb6291ac5bd8b715ad673606c94c2b16f673456798b9316e21342fb8ae0b16f27acbfe8acb3172175c13f99cf316e1852ce7c9eb01b62b1ace6d7fd15962b1c26789eb004e006423380ed01b64402c5ccac7004e0064076846308ce26e2c5bc961035634b2c0bc1890af95ffe385999aaffb1c0c2328467022a14a2beec25b04a608babeac46508ce5df637b8528aef34b549218309238156fe23184672b7e2c12b1fc1fd2b0d4b8e25192e2872f50843f183971019204e08a8812ac5b0a0c0be822eab3f1e3c1e49461302d52f60f4827510a628844af895b12ba266447693cb275608541bb837f2b8952b6143822ea8e71b4ca5252ad850656c28e5d1cb2ef149f614197fea4f745a48e2838725b949e62ff89b88cff19fc3cc962ca4ef1004a21494d8f062532939c1e90bce0384a5e51cf84ea17748d5491f8d32247a8e6c5e904ea52526a5c5c50af91f5e0c983e52b8d145ec2397fc87bb189c6a543d38a2e0f4c1ee83d71a1d1d96c5b98b9239e19148e6475d8eba1d9432043d397ca0f4c60847d38f1a1e6420a45b790c259ba28bccf517ee0fa46ac448186020bf4363843086bb16f42ff41018e4e0d7207fc4cf03d6261407085b7103e1f4c3eb850b042614342a1851b0a2e193c02080ff0202120291fc3e319d948ce34b88572b3d46a613f97dca34f0684bbe50fba8e605aa834c7992fa9246e14598fe8da34ab491f90fa8a6f14dc28291a920d214148d4850724f21b442ad92768da314148d486d124fa141c2b692788a8b017c230886d10d61514b0a46d18a0a46a429b91a70e4a14148d4927324f61b4402f866b08c200c432284ff0a0a46a493a85ab0d0648cc14a80ab0d7225a445a891510f2150cb0a46d1a3521414939927b0cd613fc93a99cf0e4a118432289191236) (ReplayFast.packedGroup 6 0x25ac570852b16610506426861512ce240c4ad892f0f9e66bcaac84cf048629e4a7991df166214c4c9489fe800f001c006c89f12be5d9a003c27b0d162134001837308b2118c232846708d207ccb3283f909b606242be85a90bae17e424e861512be256c4cc8949000e1df43bf878113a62be458c800d0f561d3428495c7037a00cc0a08893112a21b445c890d09aa11c4b0992de828305bc9c081ef292d003623284692cca1e0457c881d04f6213430a895d131a1e7c36e87fa800f09ec426861512be26644a2846508d2599423184670f5a0504003800d05260a5c4ea89d313a20654b6497b92b8e05bc449889510da2434b3889b5099e49d490b83b725250506426827b0c2a257c4cc87a90e9a1d243d6895b1292251422c8245103e19a428495c7037a00cc39495e515f22c64a4b85b502821354a4d816e8e5300cc33481452702224c43689391172153437596712f71142622c8241032a063c57c8b19292e53bc2a684d52bf50916426827b0c2a257c4cc87ad0f52256c4a4894512c6180c12287d70a12070412481950e511f5e13d884d0c2a256c30181bd2d920924394d76316310916af28b190f9e525c122896e8a1300cc3a4895f128a258c22c846308ce05149c08893112a21b449c890d32f215344da87cf2f7225bc02f96711f5e136443544db84f6213422c846308d2271c3e68a45032a571c0de815d006615f42d485d7093a18544af895b128a266449797b92bca1ca43d487ad0cd6017c0a2874d2702224c4368939117221ac4ba997909b65acc375851a83e70fe413d884d0c061164231846508d214242be85d70c2a257c4ad899903e625243eb81c1146a27340c68241049206540c785f9154a2a8455385930f9e53bca4b877b12d6135439487a90f5a19a42a6874d2bf514260ae8189037a064c51a41f3909a23940f98ecf2f4d07ce42681f30e52251413d837308b2118c2348a35139a06242be85d70bf218545508aa712ba24b47378145006605bc4498895112e24e4486898f0a9a5ee4b4098010cd641943a68ef92c8a1422394c7290e921ea2737c27b109a18544ad894908ca119c23481bd2d9206341208aa529de16542c984cf153e20ec55180910a52042c4f141f391ca251413d837308c6119423495e503e606f40c98a35154a06242ca917122f2128454f41f384f6213422c846308d20574019857d0bae18544ad91ab028205bc44988d7258639bc0fa81f302022734552886b0b2a021454f41018f065f0c08087a8a587116423384692a2a17e451b89c7146a07c4b6295d4a35725242eb94971cde17e43e68a350f5a3b3e16d95d49cdf118c232846916322a9c2ca97a715d2128c25292e08d17000c1b9846308ca11a45168b3304f6214c52f92c30bae18544af895b12ce227c4a288e51332240c8d58a4f161617e4593868b259659942ca8ab115ea0f94be187d72f4e561c73781bd3216128c970468b949e06241b981f5157e1a2c59095e52b0e2ac41b083a307f63b3aac3ca5f10a609ec1f287d72f4e39bc0de80330c8e5b3a345c1f503de214c22c846308ca119c23496650b2a2ac457a83e52f861f5cbd3868f0d1639bc393964b0946129426a92dea357119c23491ab03d607a45939515157d46ae516827b1666214c96185d70c2a259c481895f1332239444f895b06e6118c23284692356057c965857f2cca16545588af507ca5f0c3eb97a70d1e39bc39384a3094a1d649708fed13154b2e5168a5f166609ec30185a9259629f4c8791dea59710f443e80fb020668628d5c27b10a6175c8d552c3945a297c599827b0006118c234857d02ba5d9c4af889f22c70fe40de4a5f88ca11a40ca819314bd000e0018b33145a1d1c8b1899f07f239ba8b1c9632ecd39be429846508d21ea4b40878314bd000e73791630ada000a401c46508d2295cb328a688f9b119423487810f06676a001c74700062134301846508ce11a42f499cf140a2934a8a95870b9a09ec51b81e304b6097441987cb106a10e42948593148629140ca87810f9a28c48ef97f107ee597a3e6c6ef2ca1000e231846708d2457c3e587cf0f9a17345928a471446200c0af92b525864b2c001854ea2c739bc3a3856d341e58fc8b15a0f82ba2134308963f109a25744b3898d1206688413d9a230d6252b40fd9a0f0ffd688ebf899d516496886b1f8a230f9e1ffac0dc1fb29593b3ec8786b09cdf15b476781892c7e21343a380270c7245942ed8b25144609ec73783f723be1ac453694ad03f62ae41778301229539be23284691cde606ccbbcb192cca2a9a8b1c5db0bca2bf2767c5751d9d457ecbb949104f62812767c84d08ca119c234916122be3b3c8b191650bd2673c50295870b9a09ec0f1825b04ba20cc3e588350b2614a452285131485687e8ef8a08b43b0cfc4fd5a1b8d620a2c8ef8a7934362abc200941eb4370f54c115a19940214b458b56edadda27cad0bc46508ce6856299853d3427042c29453638d2a4d8ad08c84f3239683e3e887cf1571683621b843d23be29c2d05d5151575682637386e9340f2c4cbfe8a70a5ef03f407d92f6961729042fe8b0aa1d314dc8745a058a5e27ec06c8b04b4070364b765a01a3be1ac49b08a78b3ff133c9f559fb8802111c8ef945d28856776427844ab3b309cc0f58214b3ab1f3c42787feb36310dc21e91df14a5))))) (q (q (q (ReplayFast.packedGroup 6 0x5ff429798b5342d209ecfe80030b32060c4138b1f164a176c46d85a315e5236e42688db0d6251644ad8961125e260c4b68b310b061274141802100320f441ed8aaf31fe027c2978b1508fa546cccd8a7892db1a5c570871291b7127422398f510ce25b4c1e8b30904f67f4426860300061664315863311b6127434c86ad13a60f441fa83e323be1ac4a2e98f51056219ca8089eb155a295c5528aa727761ba43c087cf104d274e1048599030606c41b989d10d62274c1fe82812eb261bc3c18aa493a70a0423492a322b605140b5975930de224c3be8fec93a312740108463003211942039297253612849c3907891b767f4001884d0c06166446d823d0502477c35898f510ce168c5738ae914c62bc43c087cf0dd24d8a46dd9fd000621342d18ae90bb618544ae898d15c61b74acb47cd81ba000c46d87cd0b4628ea3e6ca4d0f9a1664522884d030618ac231863308d2127434c86ad13a6477c35889d128ba101c4c0898712fa26644b188ed2bfa1eb43a383e30afa28d42eb9443138e634c1a58a37046e57ba4e9c69905020fd4c3749d1893a008400c91df0d6228c4a2e84072776292c19f809f12df517cc59496d95e66804a4f8b3091b7118c001818308d2166406e85a311b615f4a2f85ff08d2009c31c84672a2a0c0c499d80921bd236e2f4884d04ea18544af899908ce11a43a3856d29221f2c3e887cf0b9a2ad458c8b250e531a64afe40dd81ba000c2cc8b1b165e060c2d18aef14922cb4424862b0c661ab43948b2b11b627ec09c828934121a643eb936715560f8cb9c86d31609236ed04827103e62dba394caef0d322924013801908ca1ca446d89fb0126426423e8b13340a03ac80c48db851214bc9b38b13155624cc19e8a708e532bbc34c8021003211940ef809f0a5e2c4c23e929b07ea1a2e19f86b081bb2cb4001818308c611a4cfe80dd0afa168c3a38aef0d322cbc4248b230c0a1f3c3458b2b0506561455d87d70f4a2c144cf892116465cd4a908b132faa0974b16468b8fae6834d0486932dad037659799fd16461f5c42485d7160a03743948b2a81bb0374358886731e90376cfe896d1645000e00180dd14921a2ccfe8b228d17000c3458b2b11b625b6582896d0a5e2c4c2678b05165e119c36e92c692db27ec0f98b052abe2cba46dcb05144e009c00c86b1067e509c4fd80ed01b6023c80748d590ce5b6a345c003165a1f5c59788490e0e1a2c2eb872916091f5e23284690f021e0ccf647298f9e18143699a09341a25ac4b7897d0e522c4cbfe960314e11ca649b8921099e63aca77468b8006037452481890e522cacd048b2f165a2124d068a2708c611a4b1f857d0b2a2c8c3a38b1b0d161f3c3c0896d12f2266446a87a907a20fdc1f291df0d622aac53894ad2db6096c12e882b26620f3458982b529391ca65958b2d15de68245978a2708ca11a458286d32e7616a4b328aaa823f221c08f468b8c0e181458c45b5859e62b206ec003165e000c06e8b0483e703f407d9a0683df008400c80a081bb000c06e40078412119c23480072d0e682c2ff40dd965a2124513826f041211a423385eb000e17fca8a8abb01c265ba003d8092b7d000e231846708d2000c3458007041207bc06e95150bfe15f40ae81f30fae2c9206ec5b503de1a2c00385e9109a09d430a895d131a4f2c4ad88ed0412000c39486b12f9a60d455e87d1298657c4a29915f2752037446d47298bd2213413a861512ba4f2c394815d03e6514455c8275109a119c23494ff01c21f2cb7794ba8e5317a442682750c2a25749e5895f11ca1ca455e89d128be0ea24e8c44723be296c1fd8a9b139b0adcaea4729a656530a2dac1ef0d16001c2f4884d04ea18544ad88ed0006119c23485b50e52477c5338afd2a2a57a455b49c787f6208e1b083a28faf17a442682750c2a257c44f846508d20fe40de96c9032665da394d7cd07ee2c1a2dac20908c611a42d581f302ba17fc2be45099282583226dc46508d22a8cb328b0c848b09d430a89670c061194234937f116606545598aae83e717a442682750c2a25749e5989483df1a2c0038003005600840138019145628642f4884d04ea18544ae93cb0412118c233846903de2764ce680d9141e545451185ff03d6604c2be41ef84ea07bc50d97fd0a5a14bc5048a1514521ba436997a483df17a442682750c2a25744c693cb12b62524497846708d267fc5119515141e530c400987909fe28a4aab833d1411001e345884d000600ac010802708c600642348007140a06242be85d70bf2286451187cf03de286c267861112b624bc4a4955929de282412194f3145207cc19e89d883e72134308895d125a4d120f7ca2b0c0618f431586390c665ff4504843d03de16542968a1f13b21e0413f861512b625ac374852b145107bebfe8a09087a28ac301846508ce11a42d496650c2228344ad89610f0606ac4b586e10a5203d408589d904fe050606d8122800f1a2c426800308c61194234827b000e29340c4857d0bae17e430a8b07164a257c44f8141163e59942ca8aaf2e1e2bca0a0c27b109a18544ad892f12be227c3e7857f032a16a40a0882110461e1c55781ef162a66bc26798ea83df09ec30197fd0a5a29e44ff80fb10fa07d455e836107460f44a1a95c6828315fc2d4884d0c2a1f3c4ad860302822c54bfe8a79087a) (ReplayFast.packedGroup 6 0x1ac40dd97b910c2507c12882550ade20341cb87cb106a2614294877f305a144c08d89f08eff10e421e8a5a80c709ec3ba81950c0e118c234857d0bae634c03182f392be23944ad89db05e61dfc43e80fd01f6290cbfe8a308eff078c0fa8a3728425f1c1a597c314690bce21b843d23be28c2031c27b08c61dd4234857d0bae634c4af89452bca150c2a0896710a6065430381eb00c660b44598437087210f48ef86b114b6271c52b406384f6118c3ba84690afa175cc69895f128a5ee442987f10efe270c4f78063304e0fdc35889c724e62792031c06304f606543c0845905e66144c3781610c8e1df4bad87588eff09ecc69895f128a5ee403189610356214c3f892f701fa03649d1877f30a21df4c37477f836e04823bec6471e1225d23a8c19506360aec2bf800324aa66c45198751151e278454885a910a6590cc16475185760c6c00c802b031628cc3c0819504de15fc2d48a91152a214c4e599b100061fc422c852d151625b4179875130a261bc0b0815f0bee1c943238a8f0eb25d6cc16431b8576000c32a8a0b0636000c32a85fd15221d460ca846308d2214c13d98512bea1d1cbe546558bfa118c2348775302d0c6e1e899d315090aee18d82bb0ca91d2e37486e714125ff450d46558042006401580271432118c233939d13710c6e15d80030056008401380190bfa17dc5028a271432288c42995d6857706541f8878100060aec35888551d8a09e442a83f108c611a42268edf11fa24040ae899912c61ea43a3857d0bae17f4a2c8a4885770dcc001863d00560aec14385fd0caa08bcbee81fb06de674c22391df2ac20c6a32ac003057617f42ba881086375174b5242bb832a0fc41b98781005600640c582bb05e60c6c1378a4886371e041f8819506e60064015818b05e6118c23481bd113a4f2c46f831b0afa1d1c151838a8637175c52497af16090bce231846910a609ecbef81bd0e8e227c2be895f0bae634a15dc57f02c616a4524827b02c60bcc15d89da85e7111c8ef8a3105e60cfc52542f38a5a290c377985314810bc680490228577214c0ca83f102cb023ca95400784de09dc4ed40038006001c54c8b330caa28b41f88a5f0c7a18ac3bc846308d20594358885504f2113476f890102ba258c2be85d728b22cba15cc46708d20ae417882f30b5a0aea179d25906fa48da178d25706fa48d215dd23906fa497215cc46708d246748cd856f057505960b280270c72111c8ef8301000e18ac00c8003269e2a645998655145a0fc431e8779082a0a8c15c9194857716b48cf42b99532009c31c844723be0c0453e843f0c5600649a78a2d00560bbc55f82b903160a1c0fd95af085a20dc1dc882704d50ae62348467088e477c53e82ef157e545459384652cca2c8430382a328ba297c15c82bb02c6293c14381fb0456275421f837f234a0ee478087cd04d50aee21e846708d244f489b913f0b620c6cabe42b984f62cba0b2c0270c72111c8ef8301000e29f4315801900064d3c54c8b330caa28b41f889d70c7a1de422c846508ce11a4a2e82a3237246bc8c991b1230a1d443a582ef05e60bc415c82bb056e2afc45b8ab12a2a59945938b210b5a150c8d9800f0ade059489c46558006001c54c8b330c7a18ac3bc83ef0b322c843c0846308d2168c5978af510a61a644e887ad149e267c4b1817f304a18420c7c6e90dde2a4c2978a8a800f000c00389330d622a140c7826d141609e4bf8890112c62a44a2c85db2f9a2a3ccfe8a32831f000c00389330d62213c542862b00324d3c31e8779031e28acad9890112c6195452699fd165a2c942ed94588cab00ac231801908d20824bc4818b30490e260ca96fa831f213c0c7835f2c9e5db21afc63d0c5618e4319846508d21e043c18a1f2cca28320c7c74f109e116423184692b6609e4c0a88fd11f25fbc40e877d0efe1e0c44f88e111da1b3c32a95390bae15f40ae96fb07160e24120818f05220c24311842311b20d7a4b6d99d14560fbc50549338c56000c00c896d004e18e422391df06024d3c499496d800625b450099fd151e111c8ef8a53004e006454480ed0bbe1b7419f8a930dd250cc5484a0192da18ac00c8003269e009ccfe863d0ef227543a78b2501da2c1c19f99930bbe49ec2b792d493ab009c31c844723be0c0492491c706124b724b6c62b0032000c9a780270c72111c8ef830121bd209ec3087cd804e006409480ec800f1f3400386b123be000c2d186ad104e18ac00c934f11b75174c5948278d5a18ac00c934f004218cc20085b48f9b168cbff46ad8c5618cc3564007909e000c31e862b0ef200649a7802b08ce11a43e6951533fa0dbc413837507a2112c48088af11b6175ca268b05000e292246dc46308d2075c2be48279522545c51947cd8c7a18ac001877908c611a43e685d7244205fc2be47cda89a2cb45488b230fae0fac3a799d52f6e5db206ec84d29a2113a001c0030f9a03742d18af481bb1f3459980030b322c843c080dd10a6060c3158633093a1a64356896d149e09d44e883d107ea0f8c8ef86b1156229f414581a11236209c46d8b1713a71bbcc1049d184ea61ba4b6c6990b322c843c0885312da27443d686b12cf626824b6c3d107ea0f8c8ef86b115625174c7a882b2a01209e34c849d00420064500809f30ce4d9c1f18ab08f9b037441387cc91b7)) (q (ReplayFast.packedGroup 6 0x843198533342e5ff4c4382cf03de517c20a98b281ff1654031c00d000e000c31e862b0c7218cc50f80630b522c7492a8b192ece256c4b3892f12062be42ec80ff0bfa291408d97fd0a5a29a4d0189f282372be458e8b0d2ab229a4a7191de81ff2be42ec8b1d08c6119c4dc80c901fe5ff429696ed14d103fe57c846308ce379c4dc406380c6008400c8e9880c7003431c8633000e18ac31e8a1f04f6000c92a8b1910a616a403185d70bfa18545228af912b607ac49785310a5627cc58680fd099e66bc40f851a80c7495458c849d08c61194233852b098a2c3457c85d9099e4c04975909f2622017c335848b272e26d2006c0070006119423487d7163659942cc8aab144e0f9403180ff33c22cacd04811b14920034451899f0d2a1eb2006c599144e09bc23284692cca2aac0c98003037a058c5488595310e0034299411b955649545918605341a1f5c31e802b0caa2a441b6957f15761f6c1a6897911d65f0a07fc0ff04f21a2a07fc52f16260f940c9925516461814d0680ff067a29c4081887d03d607d45249329157503fe47c833f2c721ac2031c599144e1194234966515560f940c99255164627ec13b8063113656b42ca8aee80c727ec0f98605341a238c43e811b2e2607d41a5957f1575001e001800700c603fc4fd92551646168c15c85d70bfa2924582853501c207ac13897fd14e2552417988888573000c00380ff15de018c010862b08c6006423282b915224d3c356809f33bd03fe42980ff2bda259c48189610356018c003800324aa009c00c80ed08da1464289817f0465146613f80d72a921464a6691de8a33299caeb8a6c8a27000c003846d0572214c07f95ed12c206ac13f8a330a322902236c85301fe57b44b081ab04fe001c00192550fe2175c2fe831b08da144c58585198ea2036c8ef95491461144e13f80d7303a55248ef8f7b14d911b65448a8f2fee28ca18dc8532bda259c4819487299a1ac207fc85300c6000c92a89f501fe17f44ed95d713dd03fe031800324aa27d400382b913c203fc4ed85dd0a3260744f291df0d620a2c1cb40ff80c6000c00382b913c218ac00c934f01fe127401086330ea2477c35886ad33a610040ef85b48573118c2348775030615f207fc06301fe27b48d48961035609fc57180db2a92298cbfe853481ff168c0034063800e168c0318aef00c6000c92a8007164603fc0d887f108c61194233846905720c6c54887750306621c0068b13160a11f426792ff260645dc96f85410a86010423696a286370fac3c08a490d32619215cc0ff00c6001c2d182890006495431e802b0c56009c31c801923be1ac4a4386ad269e0c041cb8a9114922c8c538836f157607ac3ed82ef084623c44cc83ef063615d42b782b886371a648a140ff800e0aec0014063800e000c42980630636144cc39895f133203fc3a88a330dc21d1c394475190a661cc4b3890305020fac22646e188c611a40bf818f8bfa15f207fc85330e6259c481925501fe607c54740ff90a661cc2ee981d031e294cbfe8a8b01fe133c544418f8502214c0c789d3151614bcc4b8a928a27214c00382890f02000c92a91df0d620e5c3bf82bb0a262a3c5198a8114a6063ca4545138efe214c3c086070a26291c51b8a3103ea1f6c177842311de25c437086ef001a290a289c8530a2614649398afc8a331774a5e45139572575c55b43978c7a00ac31c980b283e10041b6431b90a6168c92a8ae9057628ecaeb8ae2857705fc0ddc5fd026e08ca07fc95b125e257c4a281ba80c7214c92a846308d21dd432a94870306621c358857d050261cc2eb85a312be256c4a2892f001a03fc03197f7148628ec26781bbaf7611f4123851880c7003442982890f022ba4587847d300e018c55340ff801a214c144878115ee2b8c23e98071542018e9b3807b123d003623284673425001e001925500560084013801908ca119c15d831b000e282c5118a0500c624bc4a48a270bba09d4006895d279624b40dd9887143203fcd098a1a81ff271422c80fe837728144ec80d724aa288c7bd8a0480c7000c92a8a2312b6289c006c8531441001e18d800324aa118c23481950ea21dd40038a4704de003444d895b00c615f40ae916280c749542eb98d31645003600192550636001c52382bb1286579492a8b230fe20fe4429826f032a57d4c28986f02be65e43238939131662ba003c31b001a06ec0318007072e221c52489fb160a07cc06c811c872f001c0ca860702372924d0689fb03d607cc43e4063837600343a8857f0006046c1cb813900c50e5e0ca9782837701ec00681bb011e27ea179d3cb2bfd06ee00680030ea2065418d87810afe119c08d806310aa09e452485a9160a14b458984cf03760cf4595980901c21b5c89141bb94e216cc22640638006477c358833f31920fec2d4945d331e009c31c830128be14b453899e116562aac58981372066669a006c0030ea21dd40ca82bb0f0215fc3f8846308d2214c13d80630b521274006811b038206f40ae857d0bae634c4af895b12ce25144cc93d112065794bdc87a90f5a150402f877d0a621a543f39483293a61c208dc3d107ee632435840638ea20c6c15d857f0006018c24e85a880c709ec4298775032a181c232846700c60574bb38a952bea257c4ad82f307a20fdc44f8945129207ac2ee93a323be) (q (ReplayFast.packedGroup 6 0x2bc450a8a9f067a022c0418a63056e122c90e82e128be4622245caf1067a298c2978ae515c60e5c54f82b7139e118c26884d32432191c24544d3872e2a7c15b80030f3a18f4015846708d2194c2459225243e1c9426793ed156a0dcc1a6836d23f9122e15b846d00061e74335869b12e6527443688cf2ebe122a268c0030f3a1164231846708d2488c913922d24361344269866b0c921a6c4b9854511711f5e00187c700420e5c31982cd08c611943eb833d1006209e04a8a09056e2832401d7ed2e06128c90a47d7812a28a22d8c7e7100628521cbc003072e0ffc20186b10d1e1194234966508da0f7c3e087c70fae09e42d88b1d15e2065404a98da8b631ac400c8021014211b42d88a8d150e065404a97a3152116c63158019269e1ac4413852f067a228c04a80270c720c04a2e827908da119c2348ae714c62b948fb819505460bbc2248ab5120223e4b1e93d1293a0b6c8f285b123b9228e13c846d11462b9c0ca98da9147118c23299de904f1ac413c862b00324d3c236846308ca209c47e889f0fce07040df819515ce1ebc1c39094904f1ac413c846d08911f5e1cb800300321a3c01083df01421f1c31583ff269e118c2328a1533be282a3a8c8ff08910e5e3478003072e168426dca2908da008431584630c6600642328af101421aac04a872920e50e5e1cb868f09b6000c3a8835f28ba5ff4a13846508d259941ef87d70f9a0254401c09313b11f36236846308ca41cc3e690748faf285457381950fad1d46a13846508d25994236863d0c5618e4319818d04c65f541ef87d7143e276450d8a1501261d423ebc2790fae1f9e04a808f13d91f5e236846308ca41cc83a81c1114206ac3e68ae527ca27b23e6c49f0e3e41e23bfc0952f45136e00185a100061e3c431868f09b6006401080a128be000c3de833d11b51df623697a28ea311f483a4729a0ea127c83c46e18942129494d439780061ac443291df072d1ab612984568cab218c26dc71f0f9111b6347846d09b6289a06ec28101b9136ea6a84db23be195424e83d1004218ac319801928ba1aac34780a112dd1a3e2d2800289b7477c358945d00320f4419f80210caa127404f945f09b51a2e4f6827d10b61864289896115ca06acbfe890514c51956236800307be169450a446d88da0f4434584470ca91a2e1f986b08cab000c35885b590ca150e14684568a83166c001446d87be11b228cc85d3111144e07e95a088db11b41a2945f28ba008400c81b1013a0f4426dc71f316511b61f991de887b129492843df8b42000a1cbc45704a651741afc78f07990c6e3a6874929190b3e3c183df0f510aee0f585e12ce90ae689a912525e213fc88b4269a1fa13d48804245ade64b1c95c84f525a9046e301846508d250fccf5406384f2624a006c6e70dd2136cbfe8802800f423c84b849f2151000e0038b2d000e2c1c003811b13fe091458a800d23be29e40318a2b04ee000c92a8b2515b6556449a8612848b0914cf08007023627fc00691df14f203ec0318a2b160e14ac56d8af30122036cb474245800e018c515811b13fe09dc30c89610356001c00691df14f2018c515811b13fe09dc58380db2a91046e0038b2d023629e48ef885b30e6259c4818063264228aa08dc00700c628ac13d811b29a61ac208dc319004e18e4180800700c628ac21e800324aa2c9408d8af30a5a2c5408182690caa0912134c00700c628ac0019255164a11942348269067e674c5f399e1082a2af4b3281f5287e2c7a134c00700c628ac0019255164a091652681eb0bba091419f99e08237001c0318a2b04f60cfc9198b308203058cc4a4063800e000c92a8b25165a00348ef86b114f20a2ca43806313fe0aec1cb8a4d157a09d40f585dd0fb60bbc9e7861280c7001c00691df14f203ec0018b2d04fe1ac4a43826d0b462bcc2cc8b1f3436024cceb88e8801b001ca6a8b2c800f018c2d180630b32003400380030202046c4f9827f235225840d582690d420fac18d8a8c84d3477c3588a690802674c51c8a448237040400680630006046c09fc3f50d41046e144863d0056477c358948733f60e5c1b74101800e0034031859915ce2a943c18699129a0f8c534975923bd03fe13f948f2351018e0068007000649543f8846508d2018cb3280ff059e5d9c4ad892f0b2a0d7c080852f057211b4bb3895f13322394429846308ca11a41f287832ede5e9cbe187a90d1e128c25287270eb24b844c589392c190406bb3895f133223944b3827b10be1194234966510a6180c3f8851303260f94a67976f2bee0a4c02e80330a6a5f0cbd383e508ca11a4b32860d08b25ff4bea86f7023627ac07a8269108a1dec45987a9027e1c9c32387591316235c43581f10201144e54f809113c50d7e0018007001a119423480632cca03fc167859510a6570c1af89e30a6a5f5455080f501b65e421afd2552b862a9cbb3895b125e14bc1af446d954e0d7e5518aa12ab2200cba491de859f018c2ca800324aa0034232846900c6599407f82cf13b20d7c5068a1505e71a641f19866859f14bc29882cf0d320ae2167c8530056008401380191446283450d8a190bb218444af895b133224bcc019559343d0ae650a976712be26644298a15153e07be3c194cf0fce570a08dc46508ce11a44198835158503fe07f970b08ca11a403196650006) (ReplayFast.packedGroup 6 0xd3c31e8a7b085a10bc2f187cf04a2096c4198829079e115c52a83d10812101c21d8a77140e21243c1826f03260d443a387490e9a0e9c0ae82151156229c44f88e5129221f44b581b92f8657549f5949701621aec045814905790d4614f829d316e28bc1a7842d04a210bc4148457080e281c14d825b10660f3c52a863d14f6102453b83d1014229ac4e4819304de1e0c424843b0f9e178c0f586050ffe22c4ac089ad1362269c0b0815f11ca2664490824f12d65f0caea87a727d6525c05486bb0e621a4415e434f853e0a74c5b8a2f0c7e18b45289449085a10bc53d825104ba098441484570cfe0d4426a8779069e10340b18a0689ab0a7c14c99b9238d0d3e14f829d316e5124216825104ba0984217882908ae0d4453d867f0536096c41983cf14aa28bc0508a6b0bc60d3a1a8ca7b0cfe10fc31f82990c5a0a6c00b974d03a64d843bc9213238e0b4c845434f94a2272414f8299004a0a6c8b2916b22aa44ec8a399cb0aee0d441a78a6522c2457426a84d70086195c15e467f945e294414f80290532005c3a78a77081a281c0c58163337644ea050c205014118f614f829d289118e642a991c8c670fecb6d462b906620accf384308b6311f449789430a3a2084ba9459f90a65d022a2c7830326227c4728999037a5f0c3d4815d2bc115062c594f089b710c421684d18d8e3a6a236d8011fa25ee2234c327068511963d887b91089118e05d950c886b39dc099938500d2019c9c743dfa9e20e5e33f950084931e2c34241f39a36160c682411b8096027a032c67100c9028614f829d0fda10d2015c11502160d02010c1ad0f325e1200cc33f082d0036006907d09464ada006c4a1093e421a001c0030b42006408d802b001a000c26886b10042102404a8a868043046c1cb84d123be517400c862b0c661c1c355945f231d006601581b128be0e5c38380210c5618cc00c81f323be517412483df0d560284c59424983e61ac4015811b072e215c006846d0006102420197c914fd07ce268811b80061684577802b0362006401080a10c5618cc1cb87070d56517c006846d0006118c23287af152268240f980950d2e04dc83c901908120c340b886b0805700ac3478a26805700ac26886b126c2000a015d45f001a0e5c383846d0006008431586330032282c1ef86ab0142134450a91df0d621a5ca2e84093155009e3298470801b1a3c1cb802b0042009c00c800d144e215c08d8275140a092430885d72c7e288c2ec8a1884930034513811b04ea08ec236974f0d62000c1cb91df1412256c9e893b93195046e0068397144e1d2c0158021004e0064c298a18801b0e5c23491df09b609ecbda896710ae150412382410492064c0ca800d30a6046a2a0c46d2a56000c2a085a10fcd1506a2e807b04f6009c31c8301072e1c1c001862b0c6604dc2d086ab0a8202545314541872e18ac00c8373269e1ba4819952e89b718ac00c8373269e0e5c38380030042118c31984650b422bbc05086ab33bd11a61cb846d0006118c23488592e9e09e4d0499ef1dbe6334b88815d0daa1b5c5978b0b0ece15f2269c27f2a9507cecf78aef08da27ec0f9809104ee2a5c351448b89464a4222cc28530c10e5e22c848b072e11b426d85450a82167c8ef86b1343a0cfc4f184d313e6277c4ec819b056e564a2cfc5410d1614bc19e85a30b622aac53882b70b3d16c62368281290623f444f88e50b622a94a7b8a0c8b6311b431e862b0c7218cc2d88a1f304628222d8c46d1a3d151626d845909160e5c2a285b10d1713444fd45b18a5e0cf42d884d1155516c634582b70b611a2e2688a708b631344538859f88da000c232846916265274467889f11ca57ac58d859f0f1a164c513818d04f207022a2c6b10a8a0cfc4f645458d62477c0108633059a000c231801908ca0cfc4f1809f13be1f3415b87c720a2415424f904e89b7116401083970c660b34001862b13fa151435584db0b621ac4206945f027262ca2d8c4d11655136e2a28397155a122c0108019014228a426d81930b621ac43be8b2a8b6318ac31986ab00061024cf14545872e2ab4245846d0a82168c58e8a2916561e1c0cd95c71136227c47188fd076a0adc53a896523bd134e2d3800288b30f7c08c848b00420e5c31982cd000618ac00c809f08b22a7c55687cd0f8e134c2a286b108124d3cc5645458232111c1a044d388da5ff48ef8aa304fa4f94233c1ab0ea1116600c80210232027c24583970c660b34236845909a6412c15b8a6308ce477a269c0190042046404f8633059a000c31e802b0c561f0423391df0d62298c20482b706da4d3c543905920620df4824446782321a2c57744598032008408c809f09160e5c31982cd0006118c23284d30f821f1c84a846708b2426482882d528be40f2233c0030f8e118c848904f05aa517c81d4459891600841cb8633059a127c82a8293057e42b423490a70e4a119c850865300061e7422c84f70d6e22e4483898b27061d4c815856f2151134e24580190042046404f863308da18ac231846520e641d424f935120f1122e00185a509151346236974e8917000c2d08021072e18cc16685b10916136c19e84d1104e11b423184652406128490044d1804218cc166833d08da009c31c8a9f14c60adca2f830123e64612245c5b100420e5c31982cd000611943e087c70fae)))) (q (q (ReplayFast.packedGroup 6 0x97ccb2463584ea18d2179c78305e51e2e13d92328efb13e4cac47518fc262023a5c28127691c4e42d98728d77100448d46b190ca65ca34dc28133091a3e05d98448d17216cc7344ab8956670a086c0030632005c086467f8c0a23d231ec43b2ed518ee42497d08c6b2134aba462d8bb25fda0c8c297032115ee303958a8aef214cae6429d90aa600a14cc3f12edd086e14e82990435135e1198231266615ec4dc44d381b61b5ca05435190ae134a17ac6e910ae34d49f9421ba1be04dc82f417183fa17e4a7540b1850663f2014c29f053600a204dc2871a0500a620198b8804b213430c401f8516507a00bc09b002e2b4c014833b01620ce429c4017805205c419e905f004a026c14d802902e20cf44fc827d01622c4407e871f003e0a6414e8017206601ec04f84c127ca43144438b0109ee24bc1a89536804b026c14d802902e20cf44fc827d0e3e02c4588801f0532009431d829d002e62fc03d809f09824f940d584ef1602417c47f91cb314e0b7c2244171805202c404d8b11053e0a6c59486e7159604e409b821b04f2289417a817107a20f6ca218aa885eb026c59486d71601086e42c80290162026c58886e705320a6c14e94e1319a23fc819898309ad026ea6a802901360ce409c833d15b22b1436b82f4813700a4058829f003e0a6414d80170aee086c04d862d31660f44ba789e71592284413f808f27ca222c44f81c10326065454e9069159918b62bb862c843715dc10d862d8d0e1c7ca6a80290162279c5648acf15b1086e3168577053e0a6414d863d31660f44205974f1506279c0eb87c10b4e086c0498ac08c5b19fc31686350e3e1aa233fc577005202c414c829b0c7a62cc1e8974f13ce2b2456e91a912c206ac69680db158918fe34a87128c7b007c00b8f5a8a2709fc04785128aef00a405899d089af1a1c38944d5a4124aa416a91b687b3439418490cc878f09f4c4943a5a9ae26721a8c8190a350d3ec63900720090bde37394b485eb0a64316829b0c6a62fcc6a87c70d5108561f9991e816304543819904805329bc01494d514b902860b1808f037d02662f3944c805300a4503809914aa028452c89c907c20854058840909aa2942058c029140e007c14c801701620e9419f834f13b902c6014801f05360a7400b82f523ea0b4c82e80b101350bd615282a71392028452c809914aa0bdc17a830906a20f1c1aa835305790f1e14f926e86a300a4503801f0536005c05889dd0136023c8264215853e0a6414d829d235a498491d84d723fd026604c83fb14a20a8c04c83fb14a2100c05883d881330a7c14d83c9078e20ac3564029853e0a6c014927714a900a614580290142296410a840d06a22944a43863d14f628bc3e881e9013227742bb88af136218fc2a28a728133028452c835114a2521c53d8215081a18f4517867f2be20a643168025053618d414e833f14e61b54c6a939f013248f453086ab075a1a5c915467f8142296410a840d06a2294431e8a2f03d2521c53d87d1005223cc47688af134e15dc4ee833f14e618fe42586d50ff915de06b95e714dd0d4610a840d01420d4452c4215842a0a2c2bb463d853e0a640be839e8aef29dc1f1854514e6663434a928a8a8b219c22b44d785ee0bd41aa8353054e0a9415e42158142296414f8299080e29441a682a3234906e613b808f037100a610a8a51005229ec3a78a7709aa0854528802914f61d3c53b80a114b20a7c14d98b914aa0d461a6829f05320f541a844d58546028452c829f0532100c26b4029842a29440148a2f0142296414f829909aa02c4cb482a309af29541a691a489ab00a451799d3042a294414f801f0536005c1ec837d337647e416987a120cd0f664ee80a114b20a7c00f8299002e46941a68a550802281c1a7c09b011e40e210ac029145e1d1c14f829903120e9a058ca7705320a6c14e833f14e6663426a83a480531d1c14f829905360a7410a8a770162281c0148a5107420e9c1e883fb02ba29540c9834f07b20cfc539998d09ab1a54c569245060e04c488343d9940e09bc4ee808f2a4d0ece44e88a1279606ac99d434f874a0cfc1a743a594ee0a64539998d0d2a470a1a7c2090532009400b89dd01d2062e06b90c2805302c4503820900520a6400b837302c6062c89d829f337502c610a8a77016229ec0508a59053e0a6414d948714a20d3ca218a5507b20d341a8c2a323450d3e0588a7b290e29440508a59080229541a682a3053e0a648d242158e8e0a7c14c834f14a208541c3837f02c60e148d1840d140d08560588a7b14de08542eb85dd14d61f844a7421594de09d43a3834f014229640f482150b4a229c47688ab11ca29440508a5903d208240148017140e062c1d283d1080629540c9834d335a0eca1a7c29f053210241d040b18412028452c829f0052007c012829b002e02c426a8a0704de135c0ae818b081262e452a834f28a222bc4d8835114e60cfc4ee80e901360f8406b808f2019135e1048747014229641d284090cfd0e9614f8299053662e41d28a5514a20f5c1a6816322a513569b080b086a3212ccf440b18e8e0a7c14c8a770e9e29440588a070306101c1d240b181620d3e2f58a64816329dc1fc826f1092028452c829f05320e841d383fb02ba2954a288545115502864e4829f05320a6c14e80a1316e29ac517860503d6) (q (ReplayFast.packedGroup 6 0x4fcb5c88a518863ca209fce81061a04fa4f7c60b1082022c708860f27ae3e542d68f9893db3ae47498eaf061216b46e7480d9d5616b475747b9841e3b4a2d9c25904c20e74b57822c847b0a8c09fcf130b5a3c6208fc60b1082022c708811f13e2158409f85ad1fd20df47b2413f9fea0df47b3411f9e2616b478c96ad0ac227c2045c08b0bc6182c42089ed027e08f408f89f50bae16cc41b882f0c1620243a38767140e38522d9c60b1082022c2d785e313da04fc11e811f13ea28542d981950bae20dc41785dd067e2d3c404808f07da1d9cadb8c98823f022c08f85e28b67617463c423dad562eea045c13f108220bc305808b07a208f450096db07e6283211ec08b07a204fc42099d3023e08f41c4d9991b7e30241f88d06847b175c41b882f2749047e2eb823c811704fc2d788410bae0964130860b0c1e0e24b4d8a010f72176c703808b1bca16ccba7815d141a08b4064811f067e2e8a045c3891082182c04585a1141d1ee61c4860b108204fc500808b141e5a6c0ca8e170f7216846ee47b9909a0254a9545b39c0e09ec0ca81bd1136250c6f297cf14090e262eb8837105e096413083888b030624a56408b8c16210409f808b141628042eb825904c208bc420969b10a605745024389901a15d4117408b8bae21042d7813f0f3a16042d983730502214c104825904c2182c0c4823d045a5a6c50080c92a3e53043c0808b11fa23ecc2a889f128a2664463869105c20e24af29681062e1fe4b6745b38f3a282420c8eff05021834429860b0c1e0a8ca418d251a4e348c5f08781032a649c2d98a108b0304fc42085d70c16283411e8d0708320a8c5048efe847b20dc4179698827f175c12c826131fa08f440c813f0b5e210430589ef19261694377858118a61ee450f833b18f1287ea41890112c657b419e8b4e8f7321043dc83f518f1282612c826126da0aac0cc822c847b282411e4a1b82622866022941b013d284665c833d16cd283eaee8e22941b36e42ed8dc09413175c12c826131f9271600d809e8f73178c2eb8837138a0fbc4fa423d827e21042d28c9910a6178c2eb8837105e08f209fc8410c1617743dc8db9027e169470a47b98c1621042ee82091eba27f42eb8837138a16944fa8e150f020fbc3dc85a31bb927ee2d285a30d5d16be2d7815d1082182c3008a09141e05fc506868b140228440c489fa94232104b4d81950c1628446e08a1587d25d3a508c27b0bb63b7c6dc4a0f8b5e15d42eb969c941328245058a0daba23e92504ca091082182c5058e12941328242d7815d1082182c42b8a0b2d3628040c489fb07da2812505c5d7106e4fd2504c17f0b5d28160ca95f694033fec61346018bc6175cb4f45af9082175c12c826132fa08b45028a01192e20dc2f1882f0bae27bc3738857047b08f440645778b4a326211ec60b1082324c4f685e30c021d1c3ba876713ea32643c083ef0aee6144ae285af047a5b52503c27b07e26142500d97d14023b4a502c5d704c20964cbe822d1da6210464a8a01841e3a7a2f1c8410c1627fc70e8e110bc632524ffc9fd1936176c64949fd8bba17a470b49fb9082182c4fcc9db1a5d27d6420860b2d8127c64f88eef1d7e0df476449f1a83a3dac1bd8f2c93df2104305860f1bfe38042ee8c8e90832104305860f13de13aa420c8410c1e379c4f848418c16183c42084eb13f227c47f396cd13e9126e02e805f093527e627d860f0c16210427584f51f865b344f849f38022506a420c841106e27bc36589f113e627d47f384f51f8527d628084fb1f6527ce028862726f614c4b0e49f193e23ae427e8fe693e3141c27d8eaa93df189c305860f27ae13b44f7801308f212f44f7c9ef1f86141c75149ef8a02140c75c49ed9eba32824f5c3cd079e0ff41b7411f84ee047a4f3c5bf1a95279616f82dd2f391ec62ec91d08f0f3df43d846ad909a54b2315c787289d0f2e1fd862b30760f2c41486ac93c72194356998893c31024c64476d808a55da3afc76d0ebe19024efc43f10ce1cea4eec385036e586a218c6530a021fe443b8472846b08143f69685086265ec11a951493b760bc69485df1a6d276606b93da93af1794a2649d5a79664b24e9c075250527462f1902e939f215ca7249cb81b24f024e4c5e523a1271e06b950a938b2184b4c49c389e21b1440749a7850650c411549798dce1b5cc664973a38e0dfc8d245fb850e21840fe93490bf6516a4b7c5b90a8f151c787496d822600b24b2c1fd0bf658b2058c5f903fa02c249ac06d023524ce0f582750b750006000800902d9122678a8488923f212c36995968b6320ec41687c8823f03f40ca80910b62047a3aec5e528e519ee33d99068007000c3ae491b8006650a3f2c0030fc907fe00181fe920b000ccc348f5800664aa475c0031a8d1a7e001869e8d3b000c34e478980061e220b9c00302e5070e00181c28dff000c37f48df80065c3246dc0032bb12366001953482eb000c0ba46fd80061bf2458c0032af1228e00194449143000c9f3489d80064f4a079c00301e5069600181a4833b000c0ce41a78006069a016c00300591906001864090fb0e144bd8895280d209e14f829b07fe62e23f3d0bf0fce4642401c64f27291ffe85f87e78616460a3ebc5dd1a7d1f3613c98da8f731a64bab47b186ae3c8416c8efc8f43435c16a90f68f1b) (ReplayFast.packedGroup 6 0xd60cc8e570062022c7ce8035010e06dc2b5879d06fa3c1c2b28f9f0bc61ef47868f2d094216bcc5240878332126a01ac19901163e7401a856f1d7d00d60cc8e5700620f441be808b1f3a099c306825902ba06dc0f08a110b523cb42b5855b093a3c1cc618f18806306640458f9d006a18740cc80351cae183c1be80310f3a1f1c3e08f9f1e5a12942d798b08063066401a8e570c163a4c0188f9f0bc63c342508a151d7e0df40458f9d0c1a15b42ad8f2d1e32194c4f894708063285475f846b0062145201ac60f1cce16cc41e823d142a021c39b8a1508b600d4148808b1f3a178c7c8805f0ab6577c4838911061a2264776882f1fe6033cb9f408788d6116c01a829106fa022c7ce860d093a129425085a91f3e15b42ad81b10bc6287c7e68edb028a05b42398087112a034c43a423d8b66399c305823d094a12847cf85e31d4d08f6305860f1cce16cc50a8e8f0e8620f432b837d0c1a50bc17081b1047a3e7a41ec7c70e6d20be1be93811fe5182e7338199105e3e7c0458f9d0ad628544528ed305c214561be808b1f3a182c78386490ada156c4da8f2d1e32244448685af028a22644bd87590a2a05ba2b2c37d01163e747838649094a51c478c85652d5a3cb41308efa905f1314417483783d6473a417c71f1fc1183e12c8267145e05740f08e5f105e022c7ce856d0c1d20be72f81991dfe131439bc2e11f3d06660cc808b0ab63e72130c6531415066613081991ef2022c7ce860b06fa284413081991f0a1c942b58f710ca620dc72f860f093a15bc4528027121a25ec3ac87f11d9a051448888990e6d183e7c2837d01163e74417860d107a156c2b785a91ef23b342b5879d0f921c947b885e3314a12847ba4199942209841be808b1f3a20bc41e81990ad6156c2b788a50c1e27b43e485e313ea3f147fa8eef1fb205144f749f58f3a0df44fa8ed71dc63b6c39284a127d927d63ce837d13ea3edcb0d864d1f8527d632989dd1f3127b60cc89ed05c63e7a4f6c8370c1a08f2307c08b1f3a15bc2b588a50ab6066441b8a1104c20df430681b713da390476b8ee30bc61c9476d84a113ea4fb20ccca1104c220bc41e8e8b0c1e3e7c3e481990f462844745883701163e74306856b0ab616a44528e7b093a1c94507460f8c1e1314b18483784c2022c7ce856f2859098613085b381163e742b58f8c84c328947208f9f06fa022c7ce8837105e182c307804104c2013c7d6880b0ab628ac9eb85ff041216cc0b78895121a26d474484f71ce916ce0a181450b6613dc7f94a2b944a3904130808b1f3a156c5158a291f0528ae7cf86491c8201044178837009e3eb44059391122222641be808b1f3a182c39b4a29871a0aaa39bca2b02dd098639b808b1f3a15b41304a25a7664db41cd873704c3022c7ce8837105e0964130860b0456202c2ff4a0f86fa39b49f68e8a8c3b15ac783437d94223ea41be808b1f3a3c041c3861c8937285475f437d94520df474f837305550df6305860d06fa4f7c5128f990e4a11847cf86471e3e0dcc24d8f4b052a283c45c890728123e344db8fa4941f1ae47d2449b86e6126ca048f8c8937289472096b91f2a02b401c8f9f0c8e0dccb5f849b27ba399a24dc49b120e182c3068a0f06fa4f7c5128e411f320514230837310d60a4c79883b7064e0ac21bec37d1ec1283e5078f6c945f28547664a2d80460c0a515c2090bfd0df61be837f145328447d4437d86960df2513c0112b050df65078f6d1da65b841be8f0123f6390250fce8b1f8a12847ec4a0f941e287c512c37326d9288e00893c6943f283c1b98f9f1c820e1450f8f5527ba0b8c7454a1f941e39041c2837314224f7416b8e8a941f022c7ce8a110ade283a50ac08b0ade3e72508c08b0ada3e72507ca0f1e5a0e1475f4a0f87020e0c7774a0d83aa3dda505c37f28cd27b67c289ed1ddd28269af89391e5527d63ce823c93e306c411e49ef9d16400425081b7314527b60db8e8a914b229402080371ca1229676b80331cd9210626286ae875b0eb41ad480d82724dd2404c3ed07ce301a1bec37d1f511ee633c86aa8e6f47ec0cc438f871e37ba300c04121f50df61be8f608bc7183430784b932d916be39287270b5e3c622d9c60d0c163d949ef8fdc8b5f5ab477d456786fe642a26cc5a10b46105a241d607082111ce9c180412cd108f626285a8827f1b9c42b94c727921c4208fc1d70f8e1062045c08b1082047c69485d7106e20bcb4c813e82a312f42be413f8116210408f8d290bae096413096a10bc5047e3058841011638442eb860d0c1e0dcc08f93df02a204fc1ce96af056616cc0098c9509da1ee4406413f8c16183408f93df1082022c708860f027e4f5c11e41518c16183408f93df06e621040458e110bae20dc417860f10123874241813f27ae3a043fc8fe90b5a3fd208fc3730c1621040458e110bae183c23981510906047c9eb813e890750242be95510cba06620a8c82f106e175c23988090bc60dcc12c82612d7a047c241822d2aa218a40a844838c1a182ca0286292c6a1562239c3731082022c3058e1116062bfc3078e010c1a382c2d785d704b2098430085b3114a15a4b5e87370ace08b409e801d28ae0a8c306860f1e523c1c75f8f13008211cc26c890710d6120c7868531092922962eb83730c0216cc3058841011638444f7813f93da))) (q (ReplayFast.packedGroup 6 0x14c4297811904020f6459198c5164b0b24b4482c69647493c17880370eca105c0d898c500ee0b1c58c805910fe025a1ecc13b027204dc1ec4b2184da0fd491f43d9962e626c6a883d9249e26942b9825728622b6cc5943d99642402428284a507b12c8681184a5314d2c5e91e8b170616637a58bd0c106124372100c13b0e421c6c19f871f025e04e419e8b1704022c6e74298ac8403105c58d8b210c5e0c0410081dc96430b24c564b1b85fe18bc3638b1b04b12c5e19e81390e3e1c8409d8787b1661e1c58b8e7d08562b6a57bc2ff05fa189c57b42658c4a18bc1324b1f9bbe379464385e9163b377ca268da496370bfc422863703461e6a58bd8b30f0e2c5a58cc7af150a0c3455f4b1786fa0b2233ac6750f352c5617f82fd0c5e60c2589c85f10151cce39985e3074d24c671d8e2b1b3e24c46724b119bd2333c6c589311bd92c3e1368be12b6e34a2586cda52e9e377a585c27716a100c621f80310e6615f2559cab317292c1e5788d3c955f1ccc5574265b07211e212bc25704ca0782582c0c10605183630693c2960721443d64aff90a621247224afd833215f23bcc6590e661de257cc0bb0a5118b66d28dad18ee18b46d54af7802611e257ac5e717852bce94c907b09424a72578cc4702c632aa0adc15b0af92bbe11e81531491008e00d802295d30f0412c4ae7a71253c2572cdb31a0a1d3c6d84ae38ea213c2570c2fd05fe004c313934e93e321944f84add93a6126256dc073058d2b66142822c95a763dc4dc4acf8f260962566c3ff0ebe1f2255fcabf2026129488d4acb8bfe156ca8a4ac98f1e0ffc28c4ac590ba187253bc929055a004453b4ac39e8a6042560c37d05992afe88691130946404255ec3bf04b12aee1de823c9573017c33594108f2b556c3ca8640956f17a462e4ab395662d9255ac04f2c392ace5a68b991676447c5cb4ab184f62ce2557c73b0af9000e00185b0955b18bc54e4aaba1f243cc27d90f4955345d48be4aa7a16e42f427b90b8954b1b74ade47978f2e45cc81584a122f51e5e3cb84a5093e40a23cbd027094645b23c9c7970f2619020ffc1ff0ba52a8e181863706e12a8607681af0e792a7e3628258953b18dc3cd4a9b8c4e5b8a3ddc85110a637c23d9c7b30f760962011c023035d2a665d78bab2f0e2d5254bc7b70f8a0962549ce9b0c4e4ec252cd10714b243f2548d071250a128494341cf80ea073a547c0bd022d2a36bc985a895170a0c1154a898a3e4f52543d46302dd2a1698492e52126127c84d443da0862a1421e9060950b127c25090628aab1554c704a8394564a3252ec0e101b62d320e8c0d718ed071e0e381d1047900360068a5d255d2a0687890f694df413490591f9228e29bc9094a6d94da20cc28c4a7f8fc629b253ec0b909b60bf253dc0b701d129e685a90fd2216439cb919439004d29de31282cc94eb1a04cfb4a7381ae31e2527ca4f220d29c605b9804945728ac96c4a6f806e282a536c76914d721744054a6984ba09541174a67906620a43e44a65844e088411e4a638b2a5622530d8bb0831297e028961c94bb4af4252907e94b74a3c1c3915894b312948074a578b1e12520ecd1c3094a40e20e4c1d903921cf252ac1d9039208f2529c1cb03b608f2528c385238d293e3d1910a826b1cf40764129826a04a411e46518ca2433c32290cc8ca3192c3289130949b1f942e64a4b82a606ba51dc783147529262f1836c89e7172c27945918b22292488e830724a52926184830d21c513ce36284f2948f10ac1814a4583060e8a182c42b0609290e3f0820691b304e408d4591a18e475c1859198839f1644ab841c5809a07140e7873d11b203ac10e85149483183c75d4a3b856e0f8c9b84a3984aa548a4c2c443034208f24b9c289021208f2396d9f912e644ea2eac20528250f2e27387e90baa14a20c8c3fd30d905861b083ca82bf166401040618fb609d4c69895b1292261422f81eb0b7225749e588ed12be239421c88532da25aa421184210e5a566c056816102be0644b06937f1282018446e95d506b528de17d968491b3086c39e804d11b203aa51ac6572f5528ce086833694630c9ccbd4a2f896615021d6c379075901ce039806f047928ae17190888cc7198cb154a2589921c7c09c977a943f109411e4a158ca651da508d26f141f0dfcb914a0b92b2500401349ff843a08f24fac0c1047927c63c791568ee709cc1f4877293df0a1ca3649899312378436e8df893bf13bc27686c50ba100c601889de93a700c44e949ed806255da3b6c0310ed919ee018867a886b00c421a4465806211924d5c031326122c6018974c8a2f00c428b48a580624ab2450c0312f5121d6018936a83bb00c40ee4845806260fa41ec031336520be01899708fd700c4bc6479180621e423a1c0312dfd05ce01881728e7b00c4c23473b80621cea399c0310e651cde01899088ce300c4a54461d80624932307c0312301183601897148c1700c49cc45e380621cf22d9c0312b61055601881548b5f00c44584565806233da28ac03128310cd60188334893700c44d5437d80625092135c0311141099e01887ea829700c40a542598062211211ec03104d50666018873b2e8905b6018821d2e99034e65489fe819f1c7cc90408b856e22a2018cf4d0061021e31886290d5500d633888b88063399c01a82dd0061) (q (ReplayFast.packedGroup 6 0x41c2696cd2d210e0b5c9074d2d85c60b6482642d585aa46b48c382d923850b5616a82df05a2483a68fc8550895340e2d487992fcd2346468949c8ebf1bcc37a875f0b6133de15a82c906fb0d5c1be473ba0d25dccb3242678c5e18dc3cd8266892f096439d89e7092d14c62988c0707ea307a654d07d19430b6c9054c93a4020b6c83942d5a3fe0b549454c43a382421417092d2982710a40ab8370860f490c882830723812ebe3f68f1a965b0e9ca368370964341dc95282e123652c6e5e982b717e92c6615b949c962b17842ee8dde8a5f14bc6664b11b33a2c441f383ef18252c4613683f907ea2f723d0c7a121812bde220823c95df4ce45904ae9a56e4b6c936972922cd2a06845907d204a5ca48334a57a3860c249224a23a47646b4184928c943f20ac1e683cf071a10624eec01100364e2c157480385b647d23ffc30b24891d8e01085a88ceb40e4184905c8cc3017c401462d855a24a43128a22834f00cc4ee41a5834e069433a453187f20fcc6d8452f856e357224bc6c50fdd119636382fe885f2c5c17882dd05ae1ffcc6a43d98ec6378a1bac7e1102217f4103433f9a52160c683406588ba019219ec6c704b10996c6b8c0e8403403481b830d20f5006609b8265067a1c7c00c82010f1e218c298852f02720cfc38d861d21be4ffc1ba82ad1252189431386610022004c3e48497278e13bc1e886db15a62c321bac3ff14ce0e541ba426587b204dc13243d984020064431833d2ad658841b0837484cb14bc9b4871f003208043c7844310c614c419f833d027204bc38d813b0c3a1b1c17f83010c1610ac50f801b047a12541ec98ad278e0ef413294610ada618423243d98602006c58c8265278e62b21bac3ff0ede567a100c137067e0dd41ec82ad125214bc29880130c4e13bc10093ff0032120c52b437584020f649ff801910c614c4297837507a210249ac838d07361edc5868a81067a04ec3169685085e51b4a2498f724f118b61b9879d0c5a2c4436e92b922d24b74b94926e8c5b18b44084ad396462a36598973095034ffc00c88630a5e4da44dc833d0e3604ecb10946d274e182c2ff437584020f6400c8531067e16949ff8bed06e9295e57485a517d911964dc8b1e84031c7c1ec813927fe14bc298801910c60cf4097871b0276080436d8597165108069ff820100190f661ec846502721c7c19f84830fd70bc439b8b168f0f11042128aee87b314c429783d908ca0cf409c871f067e0bc4c6282c9058e2c94317801b0e6e13bc58691cb05c2637239bc2e305ba629c866830b2341119600c8863067a04e438f871b02761e1c3db846516360962232c6c7315a0c0400d82c687b30064298852f07b204e438f82f108ca637425185910b2e5a2a232cad316310f6600c88630a6214bc19e8139025e1c7c38d813b04022c6457b85730ede11041d483a7084e2a5a100cb1508820804215873708ca2a5c8e4420193a6295c11e40df802a06ba00cc5310a5e04dc19e8139025e1c7c19f871b0e4204ec10093ff0032037c15689292ad6189431386610022004c0298497278e13bc36d83d903622614c7f87eb07a22c3415c83bb16650f6620c8a8c81bf110c9ff813b025e04e409b80df175e4d9c2d48a810f32096459680772cca00841ec4b2d8f3206b45964bafa6b20e4c9c4997e9503438458640dfa7fe037c0d6879915021b6c03b8b2d879a0e348344a81943e588206fd3ff1652003200cc20127fe1c8419f871f027204dc298852f01be00640d88a8107a24d64208838d07362cb42758b6f0db62c343a88b110dba2cbe59792dc96df598cce082ae965b14bc29881370e3e0cfc10080df00322a041e8935908220e341cd81b127fe2cb458682b916672cbc59890e721fa09845534b3189fe4cb2597d2b922d209849374b119bea53546d9462d8bae1d442fe862d29aa2c42596c52f0a6204dc09c871f0402037c00c93ff0db616645944b2ba572422425292d89653124c24a8b278c4a3bd2591d21121120b6c96c4ae9af3e2c32540c139026e2a04548437586ea2c32548d0ef251a0c2c91d4a81a7fe626c6a886db1502512c0d1970895034ffc029856f055e598c4dc46db957e10f41858a848033037c100833f0e3e04e409b853100321b6a3cbc01309dd1b6e9ff89a506ea1b6a275c4eb2c3e13b236dcb0d15d22a0482d830b20f51636946932325090dd694690ef0a0a4a1206fc20127fe04ec390871b067e1c7c0978139067a04dc298852f26d25884220956b06ea037c1e8839b073251b40ee80c1085608141808259101617fc317863713721e6c586858d0019037eab5936927fe0dcc0c1859928965c24548979f137235442b6855b157e2a143cb82b901be038427f85050db61b74b6792e89523626c5488b0c86eb0804297936927fe0cfc09c81370a62269400c979f15d241c2100c139026e14bc298833d025e1c7c38d8721027608041ba90de95a701dcc6243d98aa22b4a1bac44306ea0f6450f85a9130a10ac12c83bf31592ba65868095185a30a43508c08943f110c0d68799047a10ac12c43d988860bfc42286c715d10dd69b4844307b226140d098ff018221142b98301143e10943178493030615bc2ba8b1913720dd468a4a1f8886287a1ecc44307b216a450fc1ad143e4e221ecc443108a06b42d44201867e1c7c09c833d026e) (ReplayFast.packedGroup 6 0x2ebeb429369040a2eba539d04f0b0629ca828d12109ee444a827cb9d01ae32524ecc27f13b1412e1a0871b066d1e96429973d10a61e921bcd04b070a0de48aa504ba2d60ddc93850498dba1d62821c0f3101527d605e89f494bb297488841a78f46191c0d347298926125431796608dc30c343d7448b89161b84394443d950a10f418487ae8007000c305503d8a4608f281dc56d04651bd6ab58a908007086c37986f5000529ce5398b8083a307445bf50379b825d3c70e47ef884e1fba819c675211140c636093b6a05f165c5579588a057147c4dc50298a0a423a57cc0b515f10cf6b11833d2dc53fee7fd871f1a59122e94b848b20e502fe05f84f09fcf52dc8d448f584aa23d41164fc59fce40a47e28c0ea0530fc41f48dd29697036c0708b5129aa2d2a813c559017a5f62811d99d17c20fbc616501384660e74408500d96261d44c7b5009a1fa401e920830b257140062b788109fe74c9c87e92b90a0e4ad2101cff30bfe2b2c10182fc9ff71c7cc684ff58ada16da7f9cacb08ca397a7f6c25330c13f9e1368d0d07ee2f8a7e2c3eb18913a4e7f38fc50a023a4a342c8330d093fa60bc821d13a600b27f3d299254e13d49504fe184e22d027eec27f04ea2cd27ecc6dd0fa239427e8c56f0ada0ea27e6cfd530213f263b087710c813f1694a84fb25253b267e283f31d913f1659c83f51689302e74d8c0a9f870fd46f94fb7811e41c27d9c76f2ad93ebe1f18bee8fdf1b1c3f74e1586fa38527d6c15306d93ea68a590b5061645a22a2c28b0a893e960e785288a6b006429a4f9f8cee2b726e7cdcf1b620fbc6824f9d8e06204c08a95469f335d9ca518ecc8227044ca7e4f918e063e427cac01901dd3e4608a83369f1b0f846b44e9f864e3df41a0816105fe3a7c17e4f85811e2e72649cc93252d3e0e36a8b229efb0c9cb904f7b84b219ec3cd4f79806e025a7bad0711ee30b6c8ff4f5d9eba30aa3adcf2d0eb53db6bba8dbc9ed7054c1b84f67884a081a7b2c3491eca0d02448c08f04ee22427b2c12f066d1d6e09b83488eab1d6c30d87549ec31974a1e49d18daa212c4e84ced80a60aba5edc0b907b70cacc2043d587aa33b45ee83db17b533b61f983e119d91cde39b82f09ebb1b546174f5bb11e47427aacd450dba34aa7a6c0ef20193d2ecce8c1f07de2f7a1a1c43f06853d1636a870e90cb21947a2415782ae10ca7a2c8630691296e52d91ac9e63054c1b74f2d8b6a03bc795c8652db53ca687791ad061a4a32790c5e528651116c49844d30ae390a1a1c44506830d0c1a04f1fb13e4b626d7cdb10d2a36ba784cf0909313c6e2d084189e33213477949ed808e089410f89ec9d3311242c18e9911f10d0e00c83429e2b56aca82437b86f6470a789d26506b64aca784d3fb0cf50c5607083149dc7096c7714e8f8c4a51ba599c04128e9054e0a98e8e955307f45544ad982c62cca554c5f915b12a9e5538aa909fe14148b74249858a0922417c82f1e113c3e68d974f1a093c366948d2b17c21e2c65c4f0997c20fcc6834ef5b0b21ce457bc15702a62bdc1b54d4b84da1a6434a8d1c97d762a477a43e78d8213c21eac3ed07ce0f545f54a9f90ba1f22417c3ed07ce3022404c8611a951b063608a9e837f058c0df46c58d821b1454b471d90121c746824335905e5d8419a4f0787ee6062780c61d158132362f38c8c9dff1a6434b8dd69dfb207ca9e4acf88862b3a77dd9670d053be6bbf99948e8b18bc31386aa8dff20ec41a87450dfd3bd66f186951bc13bbe64b8dbd1c325f347104eed992e1a5464c4edfa7f60df2692c8551dbd0dee936837b22cd2c3e5878d25032a2f82438c64910e211c2771c253045524ce2ee89329dbf0fdca8f49eb834227aa21ac4c70869241610d890482e70a0c0b949bb872626ea505c041141527f62f389fc923f177c48f42cf90aa0b3a57fc85115fd0f2e37d83ca9db71ce47e44973888a25ca0c8c1a10321278e20189e2926b12c449a4c138e82304a1bec2b506f93b5e34082588cff237433f4ed388be5e3a767c8512bb53b3642894a68e23215c38848dbb01e236a0e1c21b03853b261fc8b8a9d8b004ca014ebf822e08f275cc88f1181271600989c49d174e847454eaf9d5e303c1f68d0c982b0f9c1f68c149d5f0f9c1f98be28e3b0fcc5ef47178e2e1c743c64eab9b8217a463c4ddb91ce21346ed4ea790d63c3a751cea31b9e0fbc6df4ea39b9e341a4ddc05313753a7e317801b278d3a6e1fa83f3186d099613283f307f2374a74cce112b52364a749c4f7253d3a3e0ab823c9d1730241ed8bee9d13218c3e44e8589fe4a7a740ce1b2e9e36fa73ecd0d19e609b4c358c5e9b1334546f18d891bca620c6ae48a38ee2228a0adc15b074d170e2e185fe9cf70a142fc82309cef09ec6044e518bca394273ac69d162539be736901509ee406a736c50509f2428a733cccb056e356a72fd7d30bfd395e2f285e71909394642694932ff501862ee80608f2b1e5412c4de78fc6379a720c85f101d385e029839312512c9e1648b27058d13b606184ec9c2b01cc9e34e1381ca039c0164e078b521584b324dff87a25d3a6f3c7751625373e1f383f504d936ae3f18b129a971f8412c4d4787e65d3a468c2b711a257520bbc177030a00b269acd351a7f34fc8e182dd210d34fe16f82e3207134d694591ad05c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x176c5c64207861249020acc159040e17042be415b8b46056a26cd0e7141643f2157ca0b24fd056e26282af098e056c26c8189315a0d04077832721bd13660ad84d9098a0abc26398bd3159056e26282af0966131c2d085950a560f441fd815b0ade062440880ef0676437c74f936913722d745aa834e8b93414c1a78507317d056e1fd8867087e199410d83a70e360cec2288733182619f42e480ef13e6056c52590608b932cb42e4467d90161a1482145c9a1be4da41018714855f16842ca852b07a20e641a1871b055e013ca2b8ab501da02ec2e4834109b228cc1de8ab10afa14fc408824522be3c6452145c993e6515c1fd845115410abe390838d07321314263852b06e60f4424e82af09b20eac33e97470bfa40342eb85c91d3e1e6c5398b748b931e6c53985c91f5119f615784d907560e341cc84c5098e16842ca852b06e60f4424e867d30f62b342ad84eb0412277478c8b9d1487386c6dd8e0b1a4a30a24eec2b9154e3c4cccb8b33141642340a286dd250119f615784d907560e341cc84c5098e14ac1b983d1093a19f474f93690f363c648278b748f372d2c2e48aa68cfb13641d5837307a212747d485c916963c6482745c994f2010487e42af8e361c841a18399098a131c2d085950a560fec19d8451055e1724b1089dd0b6e27bc5d78acb151e2bf22e4c3fb071a0e642d0849d0b925d1c2fe8a4315a62d743cb80d716e917261fd838d073212742e4820913de2b3433e879796ea2c8c537830b248a0b6c82e45c9873216841e891610b910abe27589e704b21e5c3cd86370c520aba3cbc6250c5e0abe3cb82aea1272dd45918505212517265ae8b5521b215f48828b7501a633dc2e48adaa1b32d745aa90e916e92d5606b8b55177631a49e6904e96eb43648834b5da27a2dd415b8b5ca2c326e456990e999ee170c56d509399524ada78cd74f1e3140b6816850520053c4e553901131d200cc0b7889311ae3c4a846d997142a241c48688d712f6283cc5790e925014046849908d09fe4042558c0ef044e04d2524c27f15610da61b48a48a2bf2e6c59e8b9d152a2e82831c0ef009a418a86cd00f05b64362557caaf0af9455e05a8116a23b44742be4d25811e34928a9d12d2197405c17090caa2870adcbde415b831256140ad513988b6117496f5095adee2eda4edc9db2129389630186070c12389287bd5912272388a69dc5e90bce2e8a4fccb51169e17945ab47fb90921fea4edc9f913b6176469d4cafae9e395a2f0d0f71a19034e2f080d3192a32bc2ef8ca49daf09f4a6c811c8cfb0b2433e93fb1dad44f65ce8b3d17425ef45ba5139ab2232d42f38e46a1bb459486e92d6a1e717942f58c5ea15343cc13647898f123a2282dd16705c244ea566c5f930f510b6b42842d04ba0662520d05b21520b7c82049fdab762f02413c8271599246e52089f282db097c0b64701ac66246a2f0c9fd0bc1092638082489cf707f473d513790ae527a84dc71f2135202621f880886671b0c19944f3818613ca33fc0410cfd0b061bf82c086eb1f8c1ba448988ba122218dc45b06352dbe28f8b6e8063219c0184acd8f1e2b320b6c25102d9270e05d89c2a26b0f6c516475592f61d52527ca4f21dd44964758230a247035c62f4b0980262c2288fc1f930c1061e0c381790059055e1b6815706d5447611781f703fa1562557c43f2dba3aac4308aaea2374564944820f21dd3fb612d8fec868f204c1a3511790260d12596d5c1165928b65168258a22312cc4094fdd84f63f72886c8590575440606d8b4886670cccbf950fb891e204a622ce432e9e375a56fc5d91889296ecde890694a3296c56f8a5122751e564158794a1ef09fc5b150f5896a14a2653c5e70bb2329a56fc381070645aa1bcc37915bd43ce62c83f717651786c2685e0a14f45948e0838725ad031e0fc80c6823701ac08d4fd5a686204c8534aaf955e1562421c8430a511106b4284f086d311041b4491b84363f5448d4fe984463fa2878c40d0d5d38f642593be8bc338742f08e3ca1cb1e04b9c50e3903e5292636c20f22cd2a6654c8b4496ab31b45aa8bc5196a32b404797eaa14309d430c471582b61c5485050dd86fe49aa755c43f101217dca1b4e579cae3aaa75fc073077a3afa863d5670a71431612e8255045542e6349870f2e6e2c0a85bc3b9077610a43c6823c874b214434a83a50f4d429ebb982c70cfa01bc2944aff8d26343a4b6caff109a215c724410f821e25b2851c15310794286b4b83a6a07b5b9c81e4acf83ae2a2a112c225043e08f2165d34305962b3a84fd58d267a1d04ad74429847a10a47984edf9dbe4f1a84dc4c5203d426627e92eea12f1a54387509593b635022e7c1fd0b9d424634a986e9d9f3e4429c4eb38d2a3b3a609ceb3182526ae3f189aa98270b2456d8c1306f905660ac98d8a11f036409050778e0a1cca3cac833107620fc3ca4af795ee0db283ad1c12276083c861507382fe508a78ccdb5170230246e0808f1e313a6e80282e32199371627c8505262905ce16181a102e6508a605ce9b1b8a0fe46055063844604d2830c2270442145a521c2c906fa1f8c1abc2b506ae0b241638adb06fa006c00e8a42a0bf4ff484985072021416e16e82e323d1416684a930b25ce128c97d5055af5a4912523c0c1148d28b63638427145a20f27f3c27f1fcd) (ReplayFast.packedGroup 6 0x1e418186370d8e3dec0e7d8ef10d1060e41588332d6a55820bad99702ea4bec32692f882eb191432392fc825b09b46a58cef1a2e32dc3dd8a3a820f041c8798b4a820f34bc55b8d28820b3de401b887e81cf04dc073821b0306098c082810702ea04b4a25418382720a242d285a30b32039c07281b1039e10fc19c8457283e20a412b818326ce56d4a188adb00321abc3308f631006397c2e98beb01a64b4a330c0190d5e04643308d2d1ee9095e14480e7039e115c416882b0032168c19c859904ae63fca8096e929e214cc2948383b2f6437a12bc28901ce073c00c85a50b460ce421f838328622b6c12b43838d5e5ba4566425780321abc69686f505a9073e1448383130a16942d1859901ce03940d880191a4a060ca2582570d5e0d043d788691b8a073cb848525151a28b4522856d1b5d371600c86af023237123d7c0190b4a168c073818306e603940d897470eea156c29987af00321abc08c88030a3e3716330800d1aa227723d7c6af17d6626c3d74daf9fe62c7c5958f6d29aa5742692c289070626142d285a301ce00643578aef1a23277494547059f5a1c141b4438381ce50c42b78575030616942d1859901ca006435796e9070532be5708df28b230bc492784a10b212cbe1c28e528f5f4a5c95592a322b6051423945c1854646d21c1c5c10f5e16346e78abf20b20e0c7298b2e8f5f3a8c2458b0c8b8353c4c59438389161ebc1c1905881cf04e407344ed8b8213b2632d2d3210a0b6c9064aad955a4144594cdc509fe4bb2569c82b10665aecab04a5ba49e6374178859114b626d2073c1d701cd2a36a7883371f2242ca401ca8d2e5d03c6401905c81cf03c400c85a33242039c1e8840715a521de329887695a7006407285a30b4a27740d881190cc3003433040e78032168c078992101ce0e341cd840707a2168c2cc94f10b4a03940d880191652147c4ee801918ca2b4c653ceef206e1b5496c4c6586e65d1c2ad8ad3188b459c95b92db24da4b340a48472975f2cbc88991310a0244b2597cb2f25f2140c98d4b2f8a0e141497a4aada6aa371489840f1839a168c2cc80e701ca0a240d88019155a100487882ad125255b431286270c52004400a849906da03c40068989165d03c621f80f0955b039c49480110b32168c156862509324db42d283d101ca06c4547c019023200344ee8661a20e4b6495b9087257a141433040f180322044c198a8f0a65039e2d18019203e039c2008acc81cf168c00c901f0b4a0f444ee8f1e81cb2ab45d780e501ce05fc07882890b464dec09896d2975f0a240788aad027205fc5d7856b2e0d29ce5399196955b04e42d18aac975f15cc0f04aad8ae60154078857105120064c7f856b0b4a0ea43578aad06722c94c594aad8d5e2bbc5564b87868608f2078c13701e205fc2b5823296bb2d548f6864d23dd2d5632586470c8a47c25a5cc650bce3502587cd0f0b0634f23f4ce1b1d9a38022e6c0c11ecd04aeaf9941306061fa42e640f181e2077c2d285a302561004a0480190d5e2bf609b8acc93bb2774ba78afc825703c409b94090032168c2d286af03be15ac1e88571102262b46218469195e04aa57fc69332212ab64088aad131249ec7874aad90222ab4ba78caf214e4b4c57f826c955b574493d826d155a34f2078c0190b4664841fe81df039a166414480f127fe2b32095c9dd31b903c6b8b805100325204095862501e214cc75d98491a212bf677f8dae93bb2b844ee8c4495c31a6434a8df095b3141c64d4acda1be3df4c5643158dba0c52557d18b232213fc85f4aad8d2639f2550c8391015055e7d697f302ad2a3e085903d0a5129ce8f482d12451277634b8df28f370a8ca594797994e481233ec69b0cfa09dc5c4451783f24ccc55683e6878309bc7f0415b898a0f040ad85a30b425ba426384152c9a145c8318715877a62b228bc3c102b6168c2d084190ade5ba419d8451098a131c28b9415223e136a28bd6e91612289c26c44db85fa437a26cd8ad2cee437a1e0c3c102b6168c78d43c18b2a0f0426c80ef28ae17f455744d990ce0f042db84c5098e16842d18595087e14ac0ad83d10e36114419d900d162610543ee8465151e13641dc87432fb610a226cc49d0e5a18b421687971f522dd40b180d7167910b655382b915b213621e0c4c5098e16842d1859510ce10fc295815b08a20cec20a83c101de27cc216871503f6136c1dc85168e2b0aac2e3cedf315910b62fc855722390f060ad85a30b42105419d84510e36219c2ca843f0a560f044f784970bfe15f401893df0332409c2164497a74e0eeccb343c18b46168420a83ab098a131c2ca83d1093a0f0424b857d275a066453999c91371125e2ad85ff04123b8cc3088452e0213b424b872d0c5a1e5a26ccaa705720dfc26c853724dd125e4ee87148783168c2d084150b2a1e6c2be93ad14e626e49b485c70782125a539c3d1093a1c543968ae10c5a43747d48797041e2dd23cdc5a30b4210542ca85f90f364da4ce385c104b20f061e0823d308624a486f479b8bae0f4424e8203154229cc86f8fa90f360ab4494862d02c618a400a836f0f2d29ce55382b9070e29cc8e54aa187a22a3e38a90df14e718b45694a49802624a2521d2bb24ca0dfc8ae479b985230bcbfc8c2c8e2b2c3c342cb67011e2f8233ec69b1492303a2edcb871712)) (q (ReplayFast.packedGroup 6 0x2c9c7fd44b98cba19dc25c90348a2b58b425d41c983923b120b6ca2700ce00440b682230a292d2e25d8ffa965333e4a818d0a9543431c29e4831902208944188aa08cfb048c509867c96431a6c2264ac790562b1a2e6c21b0b992b6e75f8ada963b131c3384b178d760d02587c65b0f712bde30386051c11242e4859390948308c40fc8a40958b3fec1a4426384c63e92456c27101ae22b2539d197313a29ca55ec6e70dd2337a55dcdbb01c231fa26cc43f002e13644584aa5802e103a547c27f268d06160c28056950f42dc57b4a799a36348468a8bdf16ca287e42685e52699232e00c815a8f5f16cc3d746ad909a232c3564a1192c2091ca6249dd958a1a744f849518e4e050c5434905ab6e232e12395a287ef09e43c083f72c91223642b94b11d991e364b091a88e0b1364146843f002e04bc458843f051a0ce4519935921bd1b0e00b80191e1a3452060c84508560304361971e8dfb100c56644d9a136011c026833900a6004c00884d88d3f4eec66a45cd8d3e29aa2e1c3ed2b8d163e2c78dbb04f230a22c7c2811ced154e3ba87508a6b22340904533972e035c64544ed8a6a14ca23bc71f108111d61bf972486af0c9c74f956a80eb163c03a409f83be12ea00ec015003a027a164c3bf0591084e13880d90425097e7b686dd1209095e0398a748043008409b82330bfa008409b825707f60d0411985d72e5607f40fc8ee3218a0a14a36837307a200644348357071a4ffc12f8e9f2826200c3828b2284bf006443483ab07a2232c1df83e704be12744018a1084bf00644ee92d904be26221abc21b074e62f41b283bb06ae0cdc7c886fd08ea14ca1abc32b0f19095e0108137218a0a1400b84170672114c43f8257164e03c212bd0c5050a3b8ca36821b002e00641d38b2d04ae428c314852d0a4a154c2d44257a0ee2cb2084c47700ad00861ab83fb06820d5c2e18811021204dc010838d06c60ee42e690de8043170cc438357026e04241fd881100320e9c9ff813b04ae0084296880326d213b455d8f64804300642998803002e147c0108a8e84af005c1fd83a7143e4ffcc2783ab1022175c1b983d10032095c24e8a1105da3a7c8348e810bee3a646dd8dbd181236dc34a878112a128467d490090082665c2378a79120e235c552830b14224b72552d231141e49223ffc7ff25b1287ea1094490fc6096c74f8a1f1015095e00c8beb002e2c74843809504ae16a22e6c13b047a17dc2e643578b86005c20b828d067221842db8357101604dc23280f196462dd418580f12489170e552838d0b860fec19c8137164e2c8c5938b0f16ea0c2c078962132ce2af2587cabd32ce58845679244957b034c2ff8c648b872a949ff838d07a204dc097813b157a14b42e19093003240dc7c18eee95fb2c8c567c30b16e9170e1a0801910d2005c20b83d1077a073c11e87cb09e6170c4dc8ca7206e3bbc77686d50d2a473470d4abd827604dc1a0801910d2005c20b83d10a66277465385a920d21e640d681cf2dfa170c4dc86c106312a9655283fb15f92ade2c785a8954b0e9c10d80170032105c43498bd06ca0d841dc83bb156e0d04097813b047a12f433286fd15492ade1d38361317a006443485330216638c09d823d154b3d9412c86c716092a8e0709108951f005c2d44a89892a0b848e544a3a02e44b42519118948b422c95d84a525b5290610d818694771b1c1804a33a66a505442249fb90425dda4f5d12b25e613e498749ab90ba60344d58a6a934f03840b190b492e734a469e8d0d18be443469b44dbb31611e2101d97b040506be26d931a80eb01d40d749058dae376243fcee3108a3b8c2d947ef877204b411e47e7802e0064552801700323d723ddd1e90946474a3d7cf31079d1e362f187ef04b11c16ae885831ed914de805853720d91bd640e87a68cf719ec24c4661818208f2082c05d0209191e4f291ca892b39bc8084493a8822c0a18cc52101850c1629480c381860c643c642898f8a1edc2948a9701860a22060c0c10f1a1b1c182417b892a124c008817a8c1f02b427145d3a5fa42c4250930c8b272c5cc6e82d905be1f9a2acc78d08560cf228bd66b26f9136e8f4830924b5120e36b97b2885b030c277436b94822c8218cc5cb09e10a262e583e684bf2cac52c830b20aa401a12bca8f0b1631120fbc0c102a6109455141cf865e2af2096c0c1084a59fc79840e78f2a164a03cc1530e09005e09c81370032168c2d286af01ce05fc4d385a50b46039c0bf8aa90512166400c81cd002e0ff4a368407159e61ec12f81f90bfa21a428b80190a6617f443480791e1200440e740e586fe4b6a00bc0170b4a168c073817f155216640728019125255b415680110026005431286270c5212642ac818f09e201e4200833913de0dacab586db025a10b46c4407980320d044098532802f005c00c89fa802f039c0bf828904ae63fc1e886bb032206842d285a301ca015c2cc801906820c640848973002e22940fc81f711d60b0c03c8a8d15120c0c31b836f13d61dec11985d70ada1cb47878d4b04da0cfc58790b916520d3a12bc0e702fe269c07280e702fe015c14489050036039c0e6812f114a095c19c84da84af00642d1853301ce073409788a50b4a03940bf80571552166424181cf80320d0c1a098e30c1e095c7ea81cf0a2d095e00e80191466) (q (ReplayFast.packedGroup 6 0x2114232982b04c60962240c087025e04dc19c828d002e006421f8481188e2f4c34b86d731ca26044be88e527a212a4ce28c4922624c9407085a917ea2f040d685b317fe2114177925e8953021c00b80190902311c36b8697026e04e42548be3054614bc8f693ff055a2a1428f8aac8a5f426c2da44a9881216d2240c087026e04e419c8019087e025429786c30d2e1b5c240901b31ca260448e84a9094e11ac9fe8e6d08f642accbd85210b2221d49ab801333951b0e00c8339027204dc043852f012a04643ff86c30b6a100c5138acc8fff006420498c9324a574465580e120351b0e740936d07da426c100452f812a67142408e4315c21496bce901932f61ffa240c6970dae42b21b6cfbb26b200340108b26810f0ce409c80170032021c9ff84811bbe305c6f08ccd0dd214942da8fbb26b2100c20482b11aba14bc3618929055a0054314836d10ae5d545374525802e305c6ef827b003237845f58d608903021c19c813702720a3400b8019144e149404a8c29179a30ac61691370dd2625c4c3897d047612044b193d10646679417785d7282a2ff2513d3ff026e04e419c85b508122c9cab586fba6da1b6a292d9c517d6421a240c017003230a45e68c2b17761ba434b82751ac1021e19c81370272087c24080870d85120620483fb338a2b3210fc13721be04e400b85b51e5211dc81181579d3e62ca043c339025e04dc09c828d003210fc86f8087067265ec229812f026e0a3421f85e33426149426c8705144e087c2404087a1be20d4c1586fb2e3e1fbc0ab808715991496229812f051a006421f8525164e178c39687c1338a2fac1bd4b27851a114c097843f0a4a178c19c9773002e24a415680110c4a126483485970829289e146911e8f9b31cc1e88a271b062c9c67f83ff0f9a362c00c8d9d002e2ffc1378d9312f214b46cb47cd802e2ffc6a68193012a1f32593ca27002e2ffc639826f07a200646ce8d83312623ec46382a32966364a513c409080633fc151801717fe31cc67f81631a9a0ce466182b7144e2c9c9ac9146944f461c89d8a27058d18fe428863e9ecf006436b8e28902b110c3cc849a8deb205437a40f381e6203a52fd1070a0e0714255856b2609071696284f7256e06be2b58f5d05424b1427f84f709f64bd40d7912c82db04cc0e2816c835f04dc52f81ae82d74d740b54f5da58a13dc27d8f5d25ea4ffc8f44f6382861c9cb514f5d8ad63c6e96284f7256d3c6638d853c907f131c034416d8982563c7fe818902d920ee1c3864d0e4a4df449c898b209105b61a1816c84af20fc12b48398686418a214c839085107161a181c4886b0d0c21a414d9476541a037c06f0299098e41d8262878309d41e04f1388be44e24ffc04d01d2088c1a189fe9d7f110c75f4445a9061112165c29b05953c3e42f900c8e83086c89240a187da0282214c74108513c361c298c09e1327d41804a11942256da77fd00320160dfc80e427184de09c41398b389ddf20bc8708ac91d1532f61778cbc863f4f4418f477384f252bc3b94d4b8096130c04e4c8d991a214c42a8dac991b37cc42d8db08cfb09fca92867c98b758245094ac596ca035c62d4ab784da0f8c6794a8d8966266e28f84ec91bf19743dc48a181da2be42764789808a64520cec0bb043601143808069033a299237fc4c714311b2e0229948868f04dc0e3c4c72ce5056e05d804f2739045e08b85eb0bca322208bcc8d1be901a6c348ffd00ce01a45324071a9e23e440388a8c816f15d42b9856f0ac22b7c1a1804d3292045cca580b9016a02dc0e386cb098a12cc37f80ef0312056c1a346ff8d960134ca4994b01de12cc26280b50aea15cc2b0815b2db623544168aa082b7062411180b515be086c1a1815b1a96199437f85388d970d0cca580b7016a071c0269949022e03bc111873d0a7a13b455b977c8b63426c00643c9afae53c41e44347944609141c441178b2e16841a1821b009a045c3e3871f2dbe16c400d96331fd23cac1a345b1ac1e445a08bc56f0b4a266c7e682232aca08741a184350aea15cc56f821b009a199445081170b62299c79588df1dde1b2c087878891bf086c05c802d00e62b1208bc99b0ade16947e682232aca08741a1843515be086c02688df016a04340878eff022d237e4cd88a10ae615d456f86650ade15842d28fcd0446559410e85a1068610d410d804d11be00b477fc07331591bfe37f852891bf088c10d83431a9614f427688df0a5122862d28fcd044608742cb85a10686086c0268fe913a653c4b8280b9016a228419b996906813bbe10d85b114ce14a436587898f125b7a56fc0ef03120aaa500ca010bca2b7a751d26f0ff249aa74cd04b06910d6694792890ff24a320f6c7d506b207b2740cd3d00322daa73ec04102de50049c84e77897e0152737d6e3160a08aa72fc3290681394e00b84189c131c942444a878ca61d622f1c5e3150d3716b5b8a509b6f0b343188f6a9b3f35e40b08d9e9b5f008c4fa42c9906620ac1be82c89b13133ca6393c91d99352e39e80b90772427a536c85507ea42722e6c7690b9a29b2692c0fb10a6024cad04d1793e641840774755a7060e143aa890c99f30e341db8a7699df012c26193868ce712fc3394cdf870a11ca66ac4b300ed07260e4938c996f01ac79a4ca78966498a632c4010a893116024938697bf) (ReplayFast.packedGroup 6 0x642a1808b020638a46718c4703de0fec4688d7683df150c0458017010e00640818c4707f2386419c8ce30a5a38a409b81393192131425e95d125525e7c83d84cd05b622a2081c08b0a86021c19c8019020605841fd98c9098a574411d863a8207150c428808b010e14b419c8017003207bc08198c9098a574411dc3f92b9d07be6148c3317a62c6c36b83248207022c2a1879d010e14b419c810303de1b5c66b852f0fd107be2a18339010e14b404581030f06064c21d83d110a21e7400c843f212e0e944c0897d0e8e2394292971319ba0d2c30486e712d61f2c0f78cc32e3e66441b641efac021f6c6738ce1310e3aaa081cd651ada32fc3738ecd0206261c4be893727a255641918d7305da0bbcb428d4c8117150c043852d06721a24c6483fb011608ec13d976712c2260c0f79097111a1b5c6b1423b8672021c29685430d1263241fd808b10a6005c19097b5047609d434f86e71d9a261c4be89370a3613343618bef17922ed4aac97e117e51b0e29298ef17611a7e5e78c2317e21b5c9df432192b625844c18ecd179e14945f8408b87a2214c00b80190e161a7c5ea8c2b17ee1b0c3778783056e022c600949d099a133c17788d318820c844b197e104722bd430a469f8e165d9c4ad93d10d3d1c2e00b8019186a07bc6b7469f802e006434f8bd516322fda34fc69f293a555417782b70e16353a34fc1ef19811a262a180870a5a04dc19c80190d1209ecbb3896113061cac34f87bf0f2e33646628fd919d51e5ebb3895b125e4f441fc81ef0f2d1efe7018e311fb236623cbd5552aae0bbc2668d951a9e0fec25e979e8d3f214c34f472baece25844c1827b10a60584385869fa12e1a5444686d70d3d1c2e0f78cc10e16359a0f7d76712be266442981ee8e175d9c4ad892f27a2257c472870b228635bcaac8d748e175a14cb382ed06965554be18d6e8d13150c043852d026e0ce43f3868902c2005c3619097130e25f44b189370e162f342928bee8e171a5400b872b17b22f3c385959917a239ec5d8472ba7a214945f895592aaa2fcc382c2ed2d091b0e00b801917aa30ac61a8bf707c60adc045949d099e233c62088e532ce0d2cc484689810e1f9c2a1879d026e04e419c843f0d120fec262836d826e04e41b68acc8d1313140ab962114562a422a1c0870a5a0ce414680170032150c2408c2d17ae30dc6248c4d0dae040c42b93bf17f205841fd941f180652ac628463b802e00645ff8c4b17a652ac6234543810e14b409b8339003218ec1d5816107f66324361870512da09ec344861512b625849e889830a8633a471798991b41150e55e85432dd6388a382ce4319ca391ca558d9e8d870fec2da463b810e14b419c80190c761b0cae885a11c8633946bc8e2b1c8e040c71e46c38c76021c2968339051a006435898c91c36390c6728d791c560f4436b8193056e040ca4e93bf119e205cbd8463b826e18ec2408689310e63bc3ba8eab0f2d1a262eb987b21ed18ee043852d067200642d0827b0c76150c6748d7d1c5e064c1f082b7293a233c46988e512c60ed440b86148c77387c66d8e051ad2474408194c92771150e36b8abd294914be4be8525a7a2238c99244818b42021a0abc1570fd5098e1f08262875f15bc10142638326040c15b808b2772117c46788d3117a239449b82e705ca0ed41d795eb2a361a2440b872b052e58549df89150d6e25a211ecfbb0f7e04dc09c86fc84071c142a1408789da0ce400c8087040608f44c48481338a098c297863b002e0064292895f12c223944c186c3212e37e2361c339002e00647ec9097183a33446c68161139a357a297c01700323d2c31d852f0a4918ee65792d88a5f257c4ae8eb3133226346fc863b1a391496bfd97671841098e6fb8cd31be6098c6fd44818672080c00c823d131204dc09c85b50806102484d8acd0c5a2c8a1b6cfbb26b2008211ec28d283e218409781370272005c21f909b06da102420187c10f6e1d44c0684810a4a08f401183e734262c9c566452590c20a34a0f836d0f8220442b5813710161f7cc0687b7010e030c40144818b2e0db6146941f2136021c097813702720ce400b843f0b520db420a81ad047a12042b685712056572a240c8610b6e2044c0697010ab61cea1b6d7470eea15bc01042638dd23c82101c20310c204dc09c8339051a10fc297941f0902098c86f93ff144e0db2240cff53355080e04384810ffe120c09b81390672006410186c30dba1f9c04a827b0c26257c44f970f1afe14bccb485250d323922361c6c3012a04e484446c3810e12043ff8203090604dc00b8019189e3f643618c008407120c09b81390672005c00c820317861f9c5514203812a09ec309895f12ba227c9e5970f04060384bd797bf20361b746bf8d4502c2368a101ccb318d63f6436e8c75215605841018acb05e215ac28f86fa89071a5c24147ff8902021c19c8017003217942f387ff123a56ec659878b18ad24762eb813706720a3421f88613356098c430854321be3eec40847ff8bae1204043813702720ce4146843f2aa61ffc430901304c6437a3ffc5d90bca00643ff86d7123a1f9a3ffc5d90bca005c00c87ff189e247671f8095155215cc82f47ff90ae63944c3897d12c64f44bda976504763014a6e8bd88d8727bc2b795528a5f006429786ae89530bfc86f4263b2f6)))) (q (q (ReplayFast.packedGroup 6 0x1fd49af893912f60704343865d26f25834841867f075e417435c88b90cce02921d7c09f02a20e6c845872700de41f40208373086242149d983af201e125430790808a2b01041984443809e392a21fc4ed119614e20a8d09b02a10ebe2de8682863b005c010843f0886105a0a8c151071a0e6c938809f00de0e64937926d20ce3d7c2b59265075e0c743ce80210d1a1d2493284a5006649bc3268471120e116c4899231156a08ec1ab880324ce47e435b829306350c761b984a500661934238890d12f61d5c18e43af813e0e34833839b24e249bc326926d02a20dcc0988725063905461c6839b24e20e64408926f24da3a8c93593ff24ca140428a8de502a214fc1d7451587a21a64711840907fe102c2cb8dc11ad630bc70e8e0f03361dfa1d7c5a10b4616547118e1d185e2a54707431d8ab649a20e0c727150e1fccb05884911ae283c3c182610326282c137847503d2116c0579087063a0704211889b0a2a244a057ca0b04c209bc46b847503d2283c3938143052e010422d831d08461ae445c805b075e19a431e405b80b602bc435431d8f0610ec0c98143052e010422d88f111e623bc4728999049e25c477b97a72d6619a438486b5063a1bc2330c1e9100226cc9a089b13302016c127464780663d8a31dc4b3255d150e02f93188a5f4e0c486897b120e235c0a18727141e11d4b058473150e4b64424826f0ff25d04b2a94c28a37442410792d4801f050c14b88dd001e283c02f83ab26864aba28bc0c9013e40241ab8ca880fb22644428167001e01f407145158cd2580226cc0cb00fa003a267d2d3041e441a258c1450a2d120639393e8875f22cc4d097a6874b193432992b884e709ccb1c4383a11641f4505906686db4264989433190ee009a192c73f16990c865388129156101be1cc806f22d10a3654d93b084c719343ac9469136d08ee34199672825087e3648efb2dc5081e09c94fa839301b42589386806b117401a406f873201bc84d9166814b232c354406f87323b4403781c9204a3d1c3138207014a5b8a103c39927fe457485a89b707320dcc1cd916b00de0e348aa82970e4e0d5c8a3866d27fe457422d864d120e243445c897b0d9e2a1a0e4c35705b6451a098c75928d226d2052ca93065204c405281fb0a2a2954113876c80df0e647d4839b22d619341c6837327fe4ecc8b3806f052a1ae48ae915508b61c9c0e49025136a241c48688b912f61934346960a83933b440ba406f87323ea4761806f204205d609881c880df0e6c1cc916b071a452439393ff229a3ea49d886252766459c1b980370862453c09b8ec305b64514bb0806f14ca03ba082d0c510fd040e10391ba81175ec44674079810e12f408281030116021c29680170032087c03c840302ea34ac6918be11f3209b20bac0870a5a0ce40828079064204dc097808b08a60ebc09c828d003210fc151817521be40e43f7837b05b6461c1648331077a19820bac137011604e419c823a80f304140458017082a1f040458105002e105410f8321010e14b409b8139067200640ba80791a56348c65c8be119e21bf4150826280f30ce421f828d08a6022c00c80870a5a04bc03c8137075e04e4396823baad608ea10fc087098a087a190c4c5010d087e09b8139043e0c84191ca891e3d0c8609b821f06720e0a10fc1370116021c2968929055a004c31384ef1005041604580870a5a04dc09c84c5043e24a415680130c4e13bc082979f092a0b8c55641058116087c19c862d2ada021c09c84c5093a0c842d08017003230ac0ba8119204630b4649869520f2041490343218116087c0438139098a55b40ba83390c5a5ba4ab582a1020614b409b8017003209ec19183210b421b44192836d2f260e947068e1f2bf22a543a781630a7e38840c78c96874b5ed44ad93d1074a38148488dfc874b2234c458cdb159e55521b6cd671ac622346b443258532387c66d82631c090c8613d8d2b1a4632e44468263064209b2191d02307da0f84190c9f119e1087e0438139098a04dc19c87eb043e65ec323979e847b04dc86f4103810e04e408184c5051a507c00c95d11505040e09b808b08a60ebc19c801702062f4c66b8cbb134e315409b812f0116114c1d7813906720a3421f887f0475040e09b808b07a2021c29681390032040c7148e011a623d9c37482a3047a100c715863f10a21a544c088bd05ce0c8c464423d810e14b4081808b1a620a8c700813702720ce46b682b7047665ecab58f7d155d08ee86f936d0c5a03c2081c137025e022c22983af010e14b409c8339051a006421f8321056a0adc081823b080608f403c8cf30e5a1f1c0f7d56b01e1040e14680191c3207bc081990328da367211dc6ef06465554c7688d3119a4f442668937118e25f476687e92dd608ecaac8e472fc238ea191c2b505da2bf49b690de86431bbca4e88a9119a4f44463897d026e04bc043808b03de3b3429696eb06420c8c2d0823a864704dc0458453075e021c2968339051a51b411985d7090224c43f44321826e022c22983af051a0c840fe822a8643022c043852d0476021c19c808b080608d43e6843f051a114c00c852d025e01e4190823d0ea10c86ae88d7b1a820d34937423b84da1fa43cd8cac83df006470c84cf1c7239ec081c0191a7a0a3400b8cab09b22bc407090b48117021c2968339002e) (q (ReplayFast.packedGroup 6 0x16c9ff83a5015e02149578021006a4adc32e87270066050c1c687c70476490435c80ab00ca482c262944680430dcc0378151014a016c9ff83a5015e0214010803302860a5c958845f015a01f42a192ae80fb4ffc1b9806f02a2029402d83a5015e021401a84b9256d00d6010837300de0544052805b27fe0e9405780850e4e050c14b838d074a00cc1b9803516624ac422f86b7015a55ec03e920b125622dcb36866b0a2233549574035874a00cc01a8a8d255d00d622e805f0cd608ecc31924080430dcc0378151014a016c9ff83a5015e0214393803302860a5c1c680211662034484d92b7151a4abc22e805f0cd621e445a823b038100869ff837300de027c0a880a500b60e9405780851f120e6c1cc8021036200d495b87c7026100d61b9806f02a2029402d93ff074a02bc0428516804300849ff837300de054405283a50c8d008601087f127fe0dcc0378151014a016c1d280af010a083c95a8209006617fc2ad85ab09624aca010c0af0fe24ffc1b9806f013e0544052805b074a021410792b504123e240198143052e0e6c1cc80351316582c3ce816f256e00842ff855b087e16ac959851108c2594c4a0893b09b224545c796710c7505be03793ff074a0dcc0a880351316582c3ce809f014a016c057808503623e241cd83990263131433f8734806b4ffc1b9838d07360e6401a813115d21f1c2628de2826301bc0a888d7141e0eac43680af0fe61fd41b980a500b64ffc1d280850e4e0a5c1e882db24164d0c957845d2c2a19ac45c86b50af500d6037815111ae283c1d593ff06e6029402d83a5015e02143f987f5041608347c587270066050c14b8035256e04c49579343194104c6436845d2ce219acb5988b90d6a18f201ac06f02a2235c507878327fe0dcc052805b074a02bc04287f30fea3e1c7c58727052e0f4434384b9137e597495786b5006902163938033028614144db826308e639f4483890d0fea235c4bd8a0f08ea582c146845b094a0214bd399812b4d02be9ff805b014a054404f806f06e64ae40578a0b165612840b740af81924ae44c9845b1f423e8c1d2872702860a5c104820d015e03444018131151a1fc495f84a10a2904c696a8033151a0d742ff92bf259e16ac02f96cb26f902be22d87270066050c9c18473120e24340d988d712f611d4b0587591092198202dc0af22123c9405791091f423e8c0a8872700de02940198143052e027c1b992b9074a116c10f92d9165604c44da8a0b04c262944248907041206d40d9879f11ae110c23a872f248e07a4330805b0bd6503435e86690635087e05793b3221105be25c92be815f0dcc037815102de39dc05284b927663a7487e90ff094202ba0b7d3ff02de082432681510e4e02940378373043e127414690fd049e1ae495b806f014a00cc0a88143052e056c25992b11e264abc0598ab8843f05bc104864d02a201bc052809f06e60f44160821f051a12942978a8d1e35087e1b9806f013e0544052816f04120b0487e824f0d724adc32681510e4e01bc052803302860a5c0ad92b108be02cc10f920b0a8253c400792b30afe1422160c64d0e4e0a5c00682c1051a4adc957805f0cd6122428884ec851b1c9c0198431015e3e6ca4c828c85831c9c01986b9049e10c419880af0d9a3e6cc9f828d8ab63e5a127d0fd088649020e0c6b9248102be326872700660cc450a98a50fea1fcc48380af121105be0b786b90382093c73b93b321f9093e9ff864d02de1ae40e081510e4e01bc052803302860a5c1b98f8921fa4adc027815b2562117c059821f2416003c4c888b7137a199c95a97610641087e22f80b32af5070632681510e4e01bc0528143052e0dcc22d8959141639f44498897093a129425088b9131e199cb05879d18c6071454692bc82df19340a8872700de0294019814306e60f440b78a0b27d239f4250843b09ee07047a48f932c5e3e3a0b7c64d00de0294019815102860dcc4a8816f0ff2224c46b84750836087c127828d0ad64412127c56b2485087e87e828d2481070632687270066050c14b845b0ace256450593e91cfa1fd43f98893112a225c25286cd11ae188c4c784750f0a582cb2e87ad0cde265447188ed2b39029603781510286027c1c6839b06e60f4405280550382422c7328e61074a41f41c182ed0152403c10f8443210208241d740a98082116c39381430a0a098c4db84731cfa1fd43f98907121a09bc10588d712f6283c23a960b032654fc3c188f111e623bc472824f12e20ed405486b505810e0e04f80a500aa41f40e0839b211601bc020837302a21c9c218845b074a39847328143052e0f4482e86b907064e0c2398e7d120e243413788d7117225ec50784750eb2064c20f841d0fea11fc185821688ff1e1445588a711ca25ac33783b48707070404f905d0d72029402a907d0736422c037804106e605443938431210a0e941c6850509ee403c840804f0c1e420ca5f908b20fa116c3938e63052e0824113822107062564449893911725834333857f08fe2b7483f467f80321abc010460f813e029402a907d03820e6c845806f00820dcc0a887270862156c84243af89ee39f20e0c09f2111029604f908927fe0e6c04f908b0c9a05443938e611cca127414b806f071a0e641b983d120fa0e0c540845b142a098428a879d120e2444486890904de) (ReplayFast.packedGroup 6 0x1646259858b0581134e24f939a89074e5c242442f885e39541718f22885f0b7c16e8e82883b127c24243d590da241cb08424d904a181411f824d1036180c7088ba709a638e21d0c64f2ccd017e304860700be1284243435f89ee64f2105c71f041508960e383a907fe1bf2045c08b135106161ea99891621055e0ab83f91f5d055e7c68c2c80af04e40c28d2d00f2015c7be9343030a0f4409b8285002e0f544d28157025e4ffc36d8bed0a5a166c745813127aa01cc5c382cd004658ea0c2c057026e005c00c8079098a2fb40c28469268651545878590830b00641e88285026e01e42628745002e015c4d287c30f7a1ed41a083d5030a0cac35a83a133064d5ca368f3e830b3d94869842e80af01e402b413193ca061202bc35f026e00642348057098a1cdc142813706be0d0416181310466014c3a0413180ae005c09885a121c106d6ae894d504bd04c62eb852d002e00642d08130830b1254171874282633be460582650dae1b9ca19405786be0d0416282c3050a04dc09783d1003211a400b81b524c65dc424c80c70b664e2402b89bb0466175c2cb8ef921c214c4241826480af086c1af8341058a0b0c0da8499050a04dc097801908d2498c063841d2ee2005c37d8057030a0894098882e8df706d41af8137003211a41058736836b04dc1af801908d20f4400b86fb0eda17f43b1856b036a006446f801907a21b6c4c48a828df711a41e8871d0df6164458787ea8edb04dcc3d46fba7fe1bea1afc137002e00641e8876d0ef262cc1af8ef90dae43821afc35f3172385c7714779826e0f4423b835f04b611623b6c3d131aa415ccc184771dc60d7a3acd8291ea91d5e2d986688e873d74bc5473f809a08a4725473da76e18bc9db8a9d0d111cd613e990084d3204c134473390422c0a0a8c27d02a11cbe36a94a48e57478c107913e83d307a4210472982c60702384c7090f411c2e0258139098e12ec23c8cef126a09c431380671e3213b429493330d1d1c2638482d105be436a384d0cd05b242fa1a1c343107d19fe1a1867e8dfb0d0c7b546f5868636da378c3431b5d06761a1819c80d30d0c03446d18686345a060c34301811b3e1a189f48d9b0d0c56d46c986861eba362c343146504161a181048d870d0c4d5467b868619ea360c3430fdd178e1a185e285130d0c14441f7868607da096c3430259073e1a181ce8d7b0d0c55846b9868644d235ac343145908961a182248d530d0c851460d8686183234fc343205d1a261a190308d0f0d0c83046718686299209ac343026919be1a18e148cd30d0c7984661868627b2323c3431f3d0f9e1a183e682a70d0c0a9463d86861b1231dc3430d81188e1a18f008c1f0d0c39945b186862b722d7c3430ef115ee1a18a528acf0d0c560454386861eca2a0c343152d01ce1a180728a5f0d0c48d4129868604a20ccc3430331146e1a189d28a2f0d0c45841dd8686077228ac343108914261a1883c89b30d0c3c844af86861d0a24dc3430e7911fe1a1867088eb0d0cb7e445d86864d6a0aac34302a910c61a185ae883f0d0c24d426b868609aa20ec3431139052e1a1814a84b30d0c12c40ff969e326464780ff1929106e0f587d685975be416543af86765dca1d3d6e9001e115a1d2c2772a610e6e1628340873309e4cdb438d868621d21c1c08f18110db613d826f19290d76c4b869313f50d6e3a381c68663041c96b43219cae36ea18dc7470b6d0b5e14c8d528583147c394429789da3c6429441c980960722138c343002e076c58e4269ac8e210a131c8eb28d5087e0079408838f0e9c00783a28383087c81281c104d2071c1314269843e4094131971b228e459c10f9025013e0b648ac4263843e40940e0916922760c3485a80452c3a0c248a54261808a63e2127c71f11bd087e10f913b049e0d5c7d493b301d6459c1719158849f087c89d9147049e0b5c8ac424f80b60b6c8b3421f843e0a8482d421fa1360b748ac420d8e3e131429e420b8cb619dc25786aa838345a409c8137204a42d40e0820b22b2016c8b3830b05b6452c1ab9146841704e481281c1026e3ea41ab82d7228d070609b90b522d20c3489d4175868605d20dac76f311906ce1a08079068905be1a18f0882a31a645364131860e0db413441038dea1ff2075c00f0555034626d88a0815f117c0568872815709c4c3b9094814b06dc786408582064ae203ec51b22d101be00793dc80b7003c9b640358e6a024c04a8b3c8043116c02f84a11d4d003e9ff800f0736027c84d8a4525ba4aec327806f02a2050c1b980210a0a13dc88592c9009e02ec09b80eb04122cca010c00f0736426c96d93ff2576116c03780a5006605440a182970fee241c010910b009e00d4960805f10d6029c9ce4035801e0e6c052909b25b600d416d9212806b003c1cd80a527fe4aec84d92db0fee241c46b815106e64d0c1d5835b145e4b42010c39b001e4ffc95d80a521364b6c3fb8907013e291422d806f006605440a18297071a0f44010805d00be484c960934309660fec5864021b30221ac92480ad04764b22007c09f27fe00842d88021093a0dcc0378151014a016c9ff83a5015e0214393803302860a5c25c92b7151a13b4958851108be1adc056966d2af624ac007920a80430dcc0378151014a016c9ff83a5015e021401a92b709720dcc0378151014a))) (q (ReplayFast.packedGroup 6 0x5e47278eeb1dc23b9409999450ff2011449e823f1db905e601693ff0ad605e40998223005a15749ff856b1f4e18143018f171e4e3c74ca287f9008a24f4788823f92aa1a3c10485f0844704cc016855d0ad612f47d3823f1fe2088c7f5423f870e00fc30285bd096208240d88ffc844704cc016855d00a23e9c022816b32923f6a0b5c60502d505e60168fa70c0a65547438e551cfe05ae41d96f4813b15cc016403d8c12181cab4402d805a3e2c01b816b007a3e2c016803704960d0c04e804d1ff200e4ca48fde82d73e9c11f8fa2813b00f47c5802d006e3e9c04e816b07964d7c49c8223328a092c7d386090c0a05e411f8ff10b22162c7f284f50d7e137457b8f570d66655a0bccff91fd600e42c88fde82d700f47c5802d006e092c7d3865300f60d0c4498907136a4e44238849d094205ac0bc822305b23fe47fb8039049e12e41688fde85b300b47c5803700f60d0c7d3823f09ea3ffc02d8fe5049e0b467fd960484473e9c7e7823f1fad05e67d38f1d047e3c9a0b5c387012a05aa04ecfa71dca08fc775402d868600f40138fa7005a3a847e08fb91cd601143658fb0808b13ecb63402d87ca0d0c10d803d005a3fe473f80451dca2b7c78e804300723f7c05d8463043a088c0bc8430808b00f47fc8343008200e43658fde805b0f947d382d9008208fc7438fa7008208fc1a1802d1ffe132465b8f43144a3e04168971b1e4d00b60228fa7008208fc10d84d31fae131c036809d0362072c0ef81db09363e0401683850b3604f47f884730ac6174216cc3e5068610d42a8864f0086137c56f8e4f098e027cb398ecb05b23b02327cfa7047e134c7758e871ed23f5a2a8cfa71ffe1544021823e886b0d0c1f284352766137e7d38f271d7a395426f8e711e06254c0368ef110da121c78544359f4e010c11f8eeb086a3a1a2e8c4f51fc915467748adf1e450f967d3803d004e3adc75885012dea092c020994686870d0c09b80270df50d0e01e802706860f9211fc653047d0d0e01b834289bf1404ca043e5826e3a821e5c4a100be4e5c50a4343826e092e7d38653004e3adc758823f8a02242cca040699cfe1404743403d9f1615bc01e824b00d20d0c05d8a8d339608fc72784a11db108fe9e2823f093a3e9c302855b0796127c2508e831d0e39e41c6937d327e20ec49d8e55122a197424394471cb10f2e5468f8e868700f4034823f04963e9c3028343079639cc76e84a51fc6156c7ed993f10764ecc78843cb847e00e21a1c069049612742768e87094212947eb8fff0a4e19dcbb8824d8ce2595a034c24b093a0114099806903961af2125c6070c06092c09984c7068616646f5424b9f4e181c301823f2932093412584b3151a377c6f586b50b1613dc7f8424d9f4e08fca4c824d0ab63b82126ca15120e156c436805f1cf1092e2ad8fca847f00dc0208e4e833b04cc0ce852309d900f60138ea10ade3a340138eb700823e9c01c8ea90c0a2a3475284d31d6a13142ad8ead26fa64fca4c893b1076128448a8e911c9a121c09c96731d2900e61af89232f2d009e7d3881b0c0e180c01c864d047e00f4282993f2722137c483886d004e3f6c5468e0b1f9659942cb859909a6121c6b28e1b137e30a2013cfa70072009c11f803d0c9a14149c8830d121a255c2a8890710da092c2b1824d1f9e3c7402f84871cfe3cf41d0c1392ce5092e01e864d0a0a4e4448689570aa2137c2ad8fde847f3e2c2ae8f8b0c9e00e4013823f00aa0c34788423f9f1600e40138fa70c0a181c30184ab00aa092c11f83a11c16141c1e58feb1e3a20ecca943cb8c0e180c2fc85f70e810e8627683cb00aa0f94ca2893d12aa15442b583a087cb16642cb8fcb090e3cec14d83e51fde196c33c87950fca1a9c2b587170ba10f9630486070cd658542468e7900b204e46a543a1861a3c7211fc6050c0e180c71984ab047d092e02a8919127e255cca28551061a0e8211fd66500aa18143018e111ae6141c2cb8e3b0b3230fc125823f123224fc18699451e2d092e2b58fce847f0f9411f824b1036181c24389bf2baa5854aca47419c6e328c36980d91c6a00645d2464f9f4e00e4304966d124e193c49f99451f6a13fc39bc6050c0e180ccb18e0a8c9f13fc304966d124e255cca0893f328a15ac32744878c12181cbcc4039890e3f042b98eeb0ad600e47fc820f0ae63bac7d393ff0aba3c9c7f883870b7b59f4ca245638b16147c7124487890e3f5c7d3865309be2a347f24487804e16f47ff848709423a1c09c99be890f00f47d38653004e182430286070c061df4a4c8fe51fe2158c7fc96a70a06241c486886d12ae017c24385ef1d0e01641078139329a3baa2b1c6050c06158a2dec03d09a63e9a2b1c5bd1bd915462839940804f009c25e8f8a87433c742b18f16804f009c2598737093a3e9c01e83a109a63f5a1d0c6530efa00f428283a1120e24344368957090a3f1c12699411f9d093630286030b7a3842013c4b30e6e00f424e8fa7004e241c436824d0a0a3ffc7eb84c900be3a1a126c6070c061d04296852b049a154470547418c121814303995b1bf91cde24e8fa7007a52647f883a1120e21b439b84b31f951cde24e848500be3fbc2648e788e3b036c70d46fb8272393235ac6070c065264ca88dea8c9f15747f544df89f25c7426f459bb28a1c9449c898b1e9d) (q (ReplayFast.packedGroup 6 0x29d40cf8523022a2c5c7ea419f8506126c29480b107cd05f614187210e36002400c817d0b4605fc2cc84ed052e41cca188a3931fe067c0688ffb29e2098457c852906fa1cf4ce585c513ce4dbc74740d180a2034214bc0190dfd09868d381e082fb168c00c817d04c21664a788ffa82fb13b40be87210e3600242cc824f032228e429480b10e79093e00c8a18849314d48d44177a7aa277a03ac5a5097500260bb82ab0492006403a824b20de1edc3e387c10dfe218c10d85a10b4a02dc21f8f190a822be4127833b102600240bc424f8556515c077834109a227c4c7983690e5a10f453c424b80a212f4ca480ed016a0a5a124c71f00321bfc0bb82ab1a69044e2948813022505de38f876f02ee218c00c821b0ebe16842d280a313e600e47fd41778b42218c00c80ef13e6102403a821b09da3c6457c834101da05dc40980510f821edc2a089e707cd08fec5684b310be53c49a1881505961dc4332407580ea006405b4075803227cc38f85a109da149c2cb94f100320984431867b09321894317863126f63fec077945700ea08fc74c84272dc508fe7fd87c1038e0aacc5640758f8216942cb89f108a201d4338911c84471c6c12c419d80ce14a20bcc2590fca0f9a0b5c8e70f59054e4fc8d3b221e2eb20a7c853011e0fe4482414987221b0477a413d827604bc0a940f3978a2edc1f58bb281cf0ca417e40a98ee2039c42f85fd2aba02a4ba39618815317f4073885f2aba053c53497dd0e720a7cab080f301521d9c0a486690506106409e4149872204f61cd83cc81cf17f41a480a98e720a1c430845733560e44ab2836e813b0cacc154069aaba0cf2000c0012cb9017e00080a8808b0004b13403d80e60b3201cca670c45009e4e382432cb100261a08249081d00162f1872c8003000400284b50cee009c32c86ab0e3e0012000c0011f1d001600080051fa600e40a482e11e1500160048039000a00f416e8f7e807b00141708038800b001401e80390292009c7918f17027a15d475e403d808a3efc01c81490079002601c8149001201147df803d85c23c12004c027013a15d40048ff71dd200f42af8fee807b00e401b9939127e2434b1b8ffe8013009c2ba8039000a00f409e8008807b00e425281491e2e3fc401e83091fb658bc7a840398292009c01c805f01ce395403485751c9e28d448389393272157c73c40e782ea039a02fc00101ce05ac72e805f1ee505ae0a4816b085d01a604e806882d705ac0a4800102f20b7c785417980be039a0b5c00101ce3f4c02f8e828073052400080e7004e05ac2b88fab1e0a04cc01c81df1ede0b7c7df416b804e15c47354149804e30c4073413db27626d202fc1330f1100e625b806d30d1002601386050c0e26d448389390a96052409e8ec71db60edc0044001804e157c01c80450002039c01386050c063ed424f84a11fde39e426581331fe23cec2438919122e255c492835f1fb61c0402f82091fd614042f7405f898e067201cc001008a00147da80e7004e00e47ed8ff1007a30c478b403d89ee0d7c49197188073000400280e7017600e49c68e788073000402280051f6a039c0ad8f1707aa017a016c7bd08ed00162af80268003011400280270446001407386093272250449d8899122a121c799802d007200047df81332ce239aa016c49d098a131c01e4001890e3ccc304860700723efc01696710cd606c4735848d03be59cc0008f6f07023c1201cc0270cb205aa016c4871e66039c3048fbf2ce23ddc735400985b63b02002c005120e21b449c99390071001601386090c0a181c01699390a96152400580050012188430d861f08e2123424e84a1122e249427281790aea393a0bcc0e702f23b740ce8eeb2c6e3b92016c93b122a00b401cc41d090e009c01c823f099615d4760423f81ce3ba45068f408073017c0bc8e4e805b24ec48a848700be009c01680391d06396432c84c502d71ef4a234039808200b449d8915090e039c2638039196e3d0201cc4c7090e039c65b8f43007258dc79b819d004e017c2438e7f09963cf2073c6050c06039c1258ded047e05ac708850305a2093a125c6050c060d0c0738ca50c12389c0b5852d04963842168c6050c0618240738e270a3e08fc013856d093a181430186071c663f3c2508e7f0b325282127c6050c06039c708809d05a1039e04e83430c06039c1e58387049e32521e5c0190c06093c5ce438781ae05aa073c6090c06093c7008603049e38641a18c9501ce1cdcb3c93e3070d039e301824f06863254273851f070e574430386031c162c0401387370ee24dbc12d80e6870f05e40b58eeb041e3fe21a1c179013a08ca16cc72104b10b4611f816b09f2140c7ef424f847e05ac28285031ff1092e06c8ba6847f009c2b88f8a844715d476a41798aea009a01ec485007a3a0a0a4c73102923ef20b5c02702d615d4746416b804e05ac48389393272157c756416b808a3a84020809d1d6258dc75b409d8ada009a022c571004d00b624f848320c9009e0138e9d005a51fc2b593ff0aba05e404e80451fde0b8478b404582d60114cae8ff682d73c9c1708ffe808b3e9c392802d0c0a181c0b580451e463c449f084ab1e1502760bc802d0aba15ac04e947f1f4e18143038eeb1dd23b847728725008a4f8476e84ab1db105e6016855d0ad602747d386050c06) (ReplayFast.packedGroup 6 0x15c42ae85730ad6082c01d83630a22015440880af01020164cfc81c7007e310a057c56b0ae212b42ae8573041600ec1b185110102204402a8c4300aa0ea4528803f895600fc3fc8d2f09f606bc170908080b312b4105805527b262b201fc4ab22d600fc98b82e1214900fe01f81450522014435b85ad2d86249c49f854b0afe136c02c8ed301663a5c9244081a1060b849664077818a04ac341403b82320d7c25680550ae600ec105856b0aba15c425583630a220d0c03b836522d6051410780250b9e0da405685ad14122bec6ee830d110602bc823808101c50da618691e086cb11ec3268147061a46f203bc05508f6194403b90c9028e434203bc05500ee4074170913280ef194423d814700ee44820a3c7f90e4a1adc2d696c3124e4d7c4bd893f12ae25dc3a9854f0a9217b42f986df0f02051c13a9508868700ec8a98461061a2d748f49141208247ac8ed81450e4a1adc056966d124e24fc2a6857f29e24634149957a823315ac2ae84ad00aa0464893830d23c5046625680550aba440c08c84ab061a476208cc4ad0ae215742b9835f00aa15ac1058343220602b435b8b5500760c348f3872b0ff20d8c28884e112564d7c442897701c6046429e87070dbd0d8e25684ec86bf12b402a820b06be11ec52f84fb0a0e01dc25590c880ef0d3c17080770a3e40521afc4ad00aa11ec1058a5f0ad6432c27f830d0956476a1a1d1e5061a44a217ec0f50e690b4621d843708723522165c25d11e90b0e16182cb0e164ffc86042cb8272130450c82a10586130409c811b26a61c22161c2c30982015418691ac8587130409c811b26a6015426a429f826e29ea14bc72706fe62920c2d11b004904360c283d111aa1c7c08693dd1ff60f14588956d1d1104360c28393021a08cc2b583d116960f4446a8341030a0e4c0868365072a1c7c1e282c51d120f4446a90e110060f4446a83410df2086c14b86410e4218ea14bc23302ca1c8412c85bf27f104360c28363072a0f4446a871f009e3c949d883410c4e1be408696e3066e0f141e182c311b63a2433880bb04d70914870418587a2061400c8adf055630c41d141859fda0f4446a8185031240ec1d1426190b6376a0cdc19b158e2a7a0cdc21b1ce90596c79816483272014403825882cb17f4ba383d133a62c4207fc2852aca086c7098a410465022e2b688ca804b0094130808b177609ac6488195190e0bf464a402581162eec012816500322d3c047879d01fd022e1308c950326059400c80250f3a0a5c34c8c8701fe009414b86910d1a1a640b2833b18a6006464a8b4f04c209ac6488781147a01fc16d8c6518d2066caf5808b11d2238c37786ed128e265431595111c125a0214bc16500322d3c64a827f004a0984135986f19210596012879d1dda325c130826b19221e04581899f12c605945a799191929059664b8261004a09ac64887810f3a3bb458189a11206059403c8c7882cb09841e3806302ca2d3a130c29718f2009414f8c8704c20b2c012429f853e168c5dd429f87f2009214bc3f5004909ae1c8826b190e009414b8b4f0032005c64b829f05a22eea14bcc9504d600941a1829f052e321a1a1c26b190e009464a827f06ba0a5c64b42fd804a214ca9682d1169e006464b40ff8a5603fa135c26b0b3a2eea135cc9504d62d3c0a7802484d7009400c8c97002e2eec3ce826b192a5d9c4af899906de18fa135c017177600944c389632ece3252012c26b169e00940b2c017177500960b283d1192a00940c9d74f18f100960128c97192a059464c840318d2064c1e897a105f909ae0b283d1192a009464b885719321d2c1af8c7882cb0e442bb8bbb192a009464b8c9902ca0ce41a18c5282cb2d3c64a8025192e15dc5dd826b18d2064c42b83e102c909ae64c83910f1e09ac1e68253031a32540128c970aee2eec1b697b512be227c1b48c5306722d3c04785c30d6231721b4cc95004a325c64c83438f160bf2135c39106d232540128c970aee2eec1b697b512c206ac4af889f072232643c78857147e023caa18d4327ca04846298247191e032438182c50b8631741a18c9b323609ac193880d0cba0bc2012cc9907220f2c64a8019169e09fc1cd8619004a184c40c8c9b0bae0cec62980fb268e221ccd593d129b631c21cdc3cb00322d3c4b081ab073604921e5c019169e024c0478c870b4e2eea1cdc0fb0676314a1c8cc9529aa31e21c3c69d07190df636a953c86df32641fc87071dda1cca081c84b06de266408187a7135e2084b99436f909626044d6997486d301e45a7435f87a210342018bbb18d2023cbe44343992e3254c8c896113063d14776869705fb168464342d1992a0db41ae429f87f20a7c5dd42cb87f22eea14fcc87053e09861308c94853f321c64b86930f3a0a7c6438017169e100463482f319290a7e00b8b4f190e325c357809320f20a7c62e93dd0b810a7ea4399231935098600b8b4f052e325c13083ef18b90a5e13f833b1a4a314a130d4871936214c00b8b4f2bda25844c186931e8908fe42a957283af168429e419f88f6204a043c4ed010e638a0becbe10dae2f92068c5a309da16640be81cd03be0a0c390871b0e3e00644f9813501a2013c0cf85270cf6126411f88a501624fea0cfc71b0e4205f40ef81d7039a168c276801913e6067c1418135009e1c7c0ef98ac833f))))) (q (q (q (ReplayFast.packedGroup 6 0x5b64aa184cd18462f3440984b30a79062e03a8c2b0b4230b459e869510c263c4012992f10a20f443a8880b1022309c3e585d718525a4449996d930de1ba42668c23184a43ec5e641358eea046e5f082a303de21840c5813502360d1411a8343004a430c06b820316790d0e1438342868b55b4408434390c208cca0a956104620e9c12c81f90fbe0c0c86f411b83de175c03a8c2b0bfa009408d8c28826b062c0f7886117c201d461582ab068604d41a28579100a09642a1860d185a105434a83bb06f50d1609a82ab031607bc4308be105462b1c2db8bfd067a46541778bcd0672515cb4984af0e5904d640882ab031607bc4308be10546285cab099ab101e04d45fe833d0fbe00542579195234a0bbc1a68bcd17de0c069fb8fc8826b07bc1a184510556062c4308be105465584cd5880917fa0cf461389c3232a5de48de82ef0b5a2f348df83390ad203bcbee8134846b08cc83a8024831708d40f78be105460c048618345031600921a2c5fd31410c060f78343046a2184180980c86872184b6d98c901dd0c0641a807502ea1834c56832f010a33da11ad56d3019046ea89811a83df3024a6a8c288317035c08dc079167901d603a806d06761c7c08d82ab27ba07ba08dc07517c201b4151833b179a046c00c8b3d031608045fe82ef232a0a1cb0b82ff020a2b4c20f418b804a03bc0c54201aafe00640548daa823701d45f0806d10ce006459e8c2f0236080403d833b054608d4012828711aa0c04352871926da16bccfa8c2c86030cec03d886700320c04c56834313e60214163434380f662b416480190a561c6c12c8acd21be11942158ebf077a1b3a180c07b055607be31681ee846b082406b80ef21864db43168b74840301d45f0806d00322cf41008ec506764f749c682a32186035c012828721be041433086c4840301d45f0806d06760a8c81c82ab2ad6403c0a9d08902530c2c82e411b8032028c01a8c2f00ea2f8408d8c2d0e9e01d45f082a3211655b481c411b80da006401a80a3185e01d45f0811b050e009419d8867185256ec30b908517fa17fc78c82350fda187208dc06d00ea2f84433845708060cec15180f1207101d6614806d00322cf403a8c2d10a6046cc778775004a0cec0e180d7179a3aac07d8c270bba4fc208dc019023601d46168b3d185201b41fd8bef0f060f44617885304fe0cec2288bcd056e578c5fe8153031256142eb812882a730bc4298b3d04fe0094add80ef01ae04a42b79104823701d46168c2900da219c00c8b3d2db6009419d80d71fce2f3203acc2900da006459e992508121dbc012819b067630bc06b8bcd109a03ec62d406d985230240368c2d21c21a82036c71f181201b41e8882f1d161e3c3b78e8880db5d3c614404b8e3600ec00c80750ad60c049ff820126a6012c261847901464e1c08d862703b6019c539847f09da1c84182806d06861dec99990f7163e054c0a8832084034ffc1808059003201d425e834521c200d41004345a7fe12f4276856b023215cc2ae80590e3600ec51c852900ee1faa180c5730aba00ec03a830106764ffc08c84bd31662c94b3286bb0b510c0602c801926a6130c331833b2c52046c4e286270602164a1a1c4c12c5633bc27689c50c4e197c571806c80eb12f408c80750ae2299c02c80550ae600ec2b5991714a20ea4119820b1a2a009408387bb00fa0c342514331a01e40e4186908880d30d244309561314208cc5348069066d0c7e3ba8189038d0b0ebc08f0717ca0fac62642b1863e221a146cbc507d2320a05fcae73171008eb7383e7017e008c5c341d398520fcc6dd4143828639f20b6c37f051904a63c1954512be23944cc989106960d6c3d440f1aad60ac4155805b01e103065a3809517310216094825d2ee603ac2008f7708a611441de83bf076e0304819849b07f60f4403c81b30e361c7c4ff870704b205b424e852b0b2a13cc368813513e603bcbbc802f00a24f1c10485b303fa02143b282450cce4fec23787f131e224343a389570bea1a141bd887103a62e6c5038b3c83a7023c13f9851184905b624d825d13fe100420183fb0aaa1d8cbf185a91a065de4ae58375087a1cb468c4129aee611441de849b0802100c09486cd170e0d14295883901de1d8c53440c1864e030453e41338a0e0092058c4c309da13042b98059294258a432f856b102202c402a81c1046616940ef9743058629445978330816315ac05893532c52197c96d92d910224b4c3fc816d03a604cc05141d383824b4c8838233099e2b620b6d35325b201540b6989e81634d4cb14865f25b64b6431380550686005c46c801b00d601b427880b10e02441c2b5881125a61fe42838c9b05aa074c636434382723c62125c09f05a906760e0987507020ddc8d2406d80da0672107c3270365082e119943b004907268808024835f04dc05b414790ba1d42095c7c30f6a05e208cc4bf338a1c7c25f865b0f72082c23c80130ce61d140d9838d342a038e27899cb0b8a04ac9b940b3838a4c6a002c373000a2942057c45310d10206829976106d5016601d8137049500ee25680550076082c0e491c525b20b84844403f86fe120201dc1c9095a01542b8803f238e15ac01f84ad00aa4704255855d007600fc04084ad26f6190c02a847b06c6144402c91bc810312b402a91be80b313ec0a3403f895a) (ReplayFast.packedGroup 6 0x5c2c1804300ca024c03480f51dae213c7238e5f17cd01a600081fb03b9019613e817f050656142eb858328da03240fd96391202223c032809302a204743c080f508ba35c2032c27d2c7223f44cc88e510aa0b3c3a381c706965c4c123873480872eac5bb88550d320a744ca89a111c6240ccee844d175a08e4be0942080030ff41e88017030e000442a8043089623f44cc974f16ee1a6414e40438002061c1fe83d100861e0c0a8404384fa58e447c88ed1202223c47e88bd2e9e353434c809302a218e41758121103a53a2000c18707fa101c1e880170002010c0498b728087005c0bf878301262e245bc89e90d32253404688532eee5d045ad8239046e267c4ca899712c6238c47688c70c22065c1da97130bae0ad4169835500862e342ed87d124fa108c064965b0db20c5a021c17f002e01a442f81c32c5a558453482330ab23a62000c18707fa003c20383d102fe0a0c00b80431712355c34c878300020ba446088bb117e223c471899d024262443d5816b01920d2c3a3985f165900060c3840707fa010c6ab86991b06005c5c483d102fe0a0c15a800106a6065c0d18e9903e2033a000c043080e0ff46ab8ad115aa005c5c4800100ca039c15f83d1030e1a6406a80cd06e605fc10481b103f21acc45b889902ce07020fccb0503b9033e24e80ce83e31bf431b8e6e80cb010c20383fd1aae0adc66481870d32360c00b8b89093a0f440bf82830e460d5403286fd019f033c0ef906a80cb045403240018086101c1fe8d57056e332415a83d1002e2e240c3869901aa03346c1817f1f223a64000806580ca370a06ac0d5054a048475c82ea834723a444781a2819b1a6415382eb118222fc47b899d2fca194c3d5406586aa1f5403280cd0347048406490c4819b221c476842080cb090411b97131e5e4f92000c043080e0ad41fe8d57056e33247c88dc3030e1e0c34c8ad51b060b441e8806503e207d415e8dcb0fb21bac4b288e700010196203804307fa355c6c18017056a3a6412e81870d321e0c5c4800f07a205fc141806516065d043d5816b1ba2211c3a381c30456183c0e3945706e101964cf89a1133223dc44788c3094e048417580cd00ca1f641a24043830e0ff420383d1002e214c0fc8b7916e627a434c8783129a5d04bbb8b5b133e26544d0823912c623dc47188c32e260ed4cf297e5094e065c1758355056a0afc2eb8657008611ec7ce8b8308fa2e140d182b11d3205fc53442b186e60a0c10481b10d9e3ce44498167067907e612480db05e6354a0c3c3fd0816101c1e8817f002e0d1c6e98b8b1ab6361c076809305620c7c0d582ef12c20ad4af686132f6a211c13085d71bae58b4ab081c314d207e40c38336863f2e2c09080db1b7d0bbe6e980171716222c0d588e512c257b440b826107620d2c18f42b19996399c54780fb05de0ac21a3c3d1068e024cba78baa868f0f44ba78bab04fa1124480888f0e3a04821a2c88b11e2539c090419786a6065cb89434381ea090c9d78336867b05fc0e0433585020aac885428186fe0702086c7390df90396072926c81db0a0413f8b8a80db0aac7ca98ef1e4a006402780ed016a02ec7ca89f32c3a0aac00788d515be30c49d883411d3218941a382cd02e604340e383c30d7a3a4c1ac806d1f6e2e8a086c2ab001e006456f804f01da02d47ca88d52c3a3a641a38c3113e64ec431282cd10460d040b9810c84af095c19a418b8436062a138c2710975030e31d80c2828f1d9c0a340e7817a039a0fbc25d03ed04b612e812c860b0974182428984ba0a2219cc44708890cd619a866e86331e1c354430986c20f2214dc3e90ee500a601489dc84a318ec18c4173853605ca0fbc25103ed04b6128812c85f7005c29e42f58dfa071a173c017082d0b2e06b8b9f0daa2e8a11ac0d716cd08b607081c884073bf4c6641ef93b2566412189d512b9075e0f5987e831760343b088a2830f0cac18187df04b104fe4269836823764d4c9b40c7909a57b203ac1ef1852046c617807518561b5403c8b3d2a3200940eb8bfd0fa254a42eb8a0103fa16045f080c705560a8c8e240c7840630a408d8c2f00ea30ac03c8b3d2a32009414386d503ae2ff43e895291402175c0fe818b179a285c11680c7030e01cc76740c7942e30a403c8b3d00ea30ac08d8c2f03ae2ff436a87d12a52175ca8c802503162f3416582031402031c26684e9027e308a101cc29023630bc03a8c2b00f22cf4a8c80250daa075c5fe87d12a52175c50081fd050e504ca7a85cf106620a441a833d0ac208b20ebc18b179a30a408d8c2f00ea30ac03c8b3d2a32009450b81d705f6080c2eb981b2aa627cc0c342039852046c6178075185601e4a6f8b3c83af30a408d8c2f00ea30ac03c8b3d2d0a2804a6f418b9852046c6178075185601e459e86d50dd20bd4a5599f305da2ff4b428a00826b09d42f486d50e5e207c8e6411b98520114a6a8c08808b01d461580450d2a1a5c61685a1182d011609a8451008a30b4358811a808b046c03a8c2b10a204d41e8886107f62fbc3c1818b06722f343748525056e22ec4be899505ce1c343d383090e8e01143e5880a831730a459e813507f62fbc1798c170eea062a09ac13500ea632410181d71859080e03a98c9167a2184ce98025185209d461588570d2a1d444058811184e1f2c2eb8a211266)) (q (ReplayFast.packedGroup 6 0x96c0f381d3263e0b6c91741e7893a16c454241e5804224a400982ad0c4e55b403c803d003206d4ae892b900b64d64150813700e61e7409c846901e2074c24e86db094a2dbc3a141d383a642f414b90ec83a700f427c80e10a06074c29684ef055e2a9a0e9c079002e006460d8dad1bea0ba46f841b5826e06d46ff80c500e600f409c89b9046616843e385970ac24d6427682c10a2201dc52d41b59bfe03140398137025e0a1403c80210f6e1f142d085970ade2a9427698e30bc61164771828929e20f3a062c01900f2097c09b910901c20c746424073818a0086010877500e5069e01e81370562504c548413d807a04dc2c641119c325d3c6de4073827a01cc0108811027204442b7867e80e704dc09e800f027200642d0807307f6131486f8469315904460888020827b00840888017027a632440885f709da04dc0d3851f0d061d8c4d28a90834f006401098c9022204f440881370ab615bc42081a71a2104f609b852d027a008440885f709d604e42ad81110ade006442098c9034e2a4423498d0834f00640108111108200f409c80171dde3be436b82b913d60c7c55381a7092904f609e8020822f1b5c7ad4021836a005c00c81f5004239146558c4704de01e46e8884f267e240447d88af118e045c2968e292ba23864a4485eb062a5a1c71c82ed2d0a367208bc019004207d472281b51956005c623826f00f23744427933f11fa227c1f981391be2025408b83991aee0ffc8384117802e00646238df1012a0fcc0da8cab04de04e472186af15c261f411f90790e8e057433f402183ea06d40108079002e613c09c80192ba2045c6078abb1b5a025409b901a822f216499f98cd11fe207c4c198e5022d00860fa81b5007a04e400b80190a5a574403c8137309e00840e982e70049008617b95d1068e370c63f8ad115761b9c2f5901b222a5bac01b898712fe22bc49b88c7042e079ccd4824303ca195c010851c868f080c4bc85eb19390bde6ea8e2d12f23872173cdbb05ee38020fac07905ce06d400b8019309e0c7409a95990bd20d144ae944d1b0a231c0fa8dbd2b920c543828dcc863b005cc278019063a320436a80250eba2724373896118f6260c29698e518ed0c7618e944c85cf06d400b807905ce0d1c5e38d4719090b9e00c82e71bb10d1e0da8079002e613c00c868b0c3225844b389831206538c1a38db304be63921a3c0190a5a371c12f988a868b18d4acc895d279617a4bdf830b2779045e6ef8df5022e0df2173c2e7289a17a418ec5e500490b9e00c8cb3013238820fac01904bd06d609b81b500ae2a440c48285026e51b40da8057007a0bb4a09979f031204dc554828528da01e402b8017003201d42c781f51b7638646c98e111e2a2b5a0fad74f1b7a36046dc97b50fb607d49e741b5826e06240da82e70272426c2d0831c836b06d4173c56d30f506d614281890272003c33f83ff2b72071c0fb823c832f00640da411182221da40cb8ac70a31065ec43838d0fc604ec2cb85a113c200641738f652826065c3239a1485cf168400c88df027b3f44ba34111b10e15041ff8769102215bc0e3813d0221038e2d08079002e0e242ba856f31e2394c1ac8dc129aa387206fc2a10661031603c8e52807b12f401e407380f20b9a01ec34500f2005c01e81f905cd00f61a28139007601e427680550232005c01e840f0276638c144871508e900f61a283ff068a00ec03c84ed002e006409d834131c6204c14485410c7a11d401e8f65018a038a01ec073007a189423c859701bd0d1608c805500b204e4c59807906820c9c3f5433d95fe018a18fc1c52f150bd60bf816485df02e45ed83411476114c12c42eb876e11442298c1285d309e4101405f86fe017a16ccc7f02c63432168d0d72412141490042cf893a4cbc4cd8af2857f0adc42042bd900600d215bc7c70b6a0832146c3e907ae319a079d0a901e60fc414642b1826e5e7a153c11521e90a9642996830f4d0a76007841884c703bc198405184360144131426781fa19f211cd561083d08de1fd82f4846b17949a5422d909a1794983422988a20a3a10ec451170d07e62d4803b2eb907c61e08fdd161502f605e80c50a5107be12e954e81a3168c00b94fb01a103c6cd1910a81a3005c07880d101dd03c6200840703de0cec07841ef86761004145859910ce10340e690df0a2a099c0b741c98a7a3c6416c41c388a2178a082c1050ade1b120d4c5e903dd068e04780a102c60eca0cbc6c7148d061e00b8019182232040b18d0e82d73a6c16f82dd2031059ec0d80692aa505462f589ca823b177ccea40ff85c60b6c1da40ed8bfa009400c80ed1a5217dc693841b1a0e0cec65c8d290bfa00942fb8d27197a33f420d8ff51a0d03b60e4822d046903569ee862d1ff5033e14381fd013601a411740cd81fa271a05bc947111e16141238239024502362f58d392ed1010e82f804280d302dc0c48229043a03fc29781a900f22a92021d017205242aa000c3fd0816101c1e8817f0506005c00095850bae010c0348b8916e62e2c34c859f133e258ccf24069808605fc14180012b0a175ca3680c9002e0ff4205840700d202346ab878301261a641e8812111162664581816b1bce3742046c093049101a66e9809301da019629a8612808705fc14180012b0a175ca3680c903f60ff4205840707a2) (q (ReplayFast.packedGroup 6 0x17dc708407380e6204401f4063818a025201ec0c500ae5d3c01f8073007a175c408403d818a015c00b808700ea006470c806311f223b44808921007e2174039803d01c659bc09b8d930bfa645c3f08e112a0a4754176853f15220c1c079d3590af9038e0628057002e021c03a80191c32018c48088af004234a401f802502c667640a38e10818b01cc02b803f00f2008400b88110bae5134757409984a210b2043c073007e400401f803d010e04dc158858d0bee1a0c5484087826e00fc0398095102201e40108e530b4213b401f8147003217f44b9810b00f201cc0108e53007e217401e813b31c6150400288031492672a039c03f0ece015c03c80170032021c039852d0132163c19c88ff13060314ba787e8818b021c03c8019022102663a380c5013200640438057007e01e4010803d002e311c72183f71a3e38d448088af01c604dc729858d15225bc415840e380f20064c2b8057004234f400b8c4704f200fc5838cab01c20aecbd782111c72175c0f194ec818b021c039852d00ae0264b4688ff13061b5cc7d870f0d2a38aa04cc087012b5d3c02b408780ae00fc03c8021002e05947e29999013203ca039c07300ae01e400b80192e9e15b409e811100ea377c19e8e1a80af01e400b8057181e008404382d9003237446dd8abb0dae031403c8057003237446dd86d7010e2aec00b80211a1a2b0c097813b0296503c0714087803201e402b8dd10042343401f803d002e05942fe81371b761b5c043858d137202549ac8683060e493c28180e38546433a062c1372179015e00b805700ea031400b807900ae006460886d710ae00fc010803d01c605942fe81370b1a26e404a9359181a1a0c2ec830681c705745db8ac30bce0384897883730b5031600b807900ae006460886d700422f740438bb70bce03844e7895d118e6432043c1bb007d015e03c80570042031462c827b1a0e179c04340c5803201e401080571a1e09ec01f803d002e059409b85fd1a0e163404a89b91a161a0c26685d90f622f9c4a58b28812b01e401081471ca5021e00c80790042343c36b81173116342429686971a09015e01f80e30bfa038c01f80870ece04bc00b8165050a025402b827b007a645c3f080c52f6a257c44f857d02ba20c40c681bc81c7021c01f811f0bae038a08fc087007e051c13d809523a2256c4768087007e047c2b78767007e01e453581c10fc6058c63e8c6f0b424eac01284ed18ee0a0436b81b4823f00fc071c7671021025613d8079003202546e680e3190204042ee93cb12ba184a071c03f0bfa00fc043812f050a01e400c80951b9a015c01e80c50ece04bc00b816500f200f400c818f02ba20c40c6947b0bb236f2062c7672dba21740cc8155035a20c434f4095810e051c01f408780ae00fc03c8021002e006404382c31bae5d9c4af895d113e25149e580951b9a0314640975101c236f2062c07900320a149a481fd025e14fc5c395e5035a372204ac0790032021c6eb9857002e00841618057007e00f404a80c51b92281c5028a950e8e057429f818e818b01e400c8dd730ae02540978285002e008416181ad0b6636f420c81a6812b01e401080191902061c41b408784f600fc03c8021002e5ed44ae93cb010e031404a827b2f6a257c44f8857007e01e41ae9479037e05740dd8c82818b09ecbda895d279600fc03c8021002e021c071852d018a36fc4468db4818b01e401080170189038e03c8021002e3694062c41901c5021e0b28389043203ca02bc27b00f2008400b801900ae104c99b80c5010e038ebda8961130600f409c86d720f61c3c16d813705620b445188a90818b375c14c8d58810f0b5c6df405780f20084552803f028e015c03c8021002e00640b283d7051a0f4ccf88d5480af00fc3b385a1010e21740108137025e04ec5488319102215bc1bc403f807e015c03c8021002e20ba02bc07901c6005cc278057007e006403a802502c607040cb81d3018a034c09780210276005c28b8053161201e409b81391e5208f40a68327023e62b2062d44d0189074e12f832125a9065e0718057002e00fc03a802502c615bc0e040e3807e01e400b80190b1e038c2eb80c50b06097c6e08dbd21c65252062cdbb018a3872071c137004201e4119803f007a04e40cb928d2136038c5958b0c818b160c70c95d10405015e01f80790042341cba78d28807f01e4010803d0272006401f81e50eb2015c09b82b10b1a43e454885d7059e4da429681f280af00840f28079002e015c68983f317d1015e0108079002e074c0f2802100f2343402b80c483cb00fc0f281e70dba4a320f3c1e5007e01e401e81390032079c12f8137056243e454882cf26d214b46d941e783ca00640f3974f1c89079e0f2803f0dae4a320f2c079002e30541f686dd00f2005c00c81e5181e30440f3881f1ca1079e60785e50dba50ca0f2c0790042005c0e9c9d71d5d06d601e81390ba604dc28f82b8807f00fc0da8137007a437c11d8802836b04ec09780790042005c20786c1047900fe00c81b52ba204e402d803f19f22c8a01fc021125200bc00b8079081e0eacab6803d003206d4ae892b926b204dc09c81d3203614dc858902d01c200fa0e9c0211252004c15686270c4a00f400c81b52ba2016cab68073002e01e4207878f25724d6409d81370f3a04e40f283cf20d2) (ReplayFast.packedGroup 6 0x2da046c07f080a018c1e894d5002e2e546448df304e624040468df502a2377a046d4d500c6322403f84051be60f441398901011a37b400b8b951bbe2c544e5408d8bee1f847204063811a535403f8ddf080a37cc1e88017172a09f4b1c8901111e050404694d500fe13b46ef80971bea08046c5885f0dee10146f983d1002e2e5413e963911f223b414180f501f6261466781fd1bda1f6c1a183bf083e018c1824097880a37cc1e88017172a09f4b1c88fb131a0ff468d8447191a0a0c3a7811d1bda05c40fe80c905fa2612046d4d51bbe535400b8b951836023c34d807f07a2111c04b841931e637d404689a2812f535400b8b951836023c34d807f07a20ffc6f99639011b240444780db024101fea6a8447014a1e7442a802100fe02b400b8b950d36306c590808f012e085203fc447014a1e74010885500fe535400b80b12a1e2e541a5827d2c7223e44768c89011a03346f4408d84fa1bdc6ef80d90e6a090c0468df510be182c12c8d8b0f9607a205bcc89211e377a058c447014a1e7401094d5002e02acb1c8901111e2e5460d942b19110296a6a8017172a535413e80b1015a37cc60d98f307e6023c6fa9a11109e0292058d4d5016237cc03f94d510c602dc38f8f590f9102de60d8c890b2e023c14d81951bd502c62d28df280ff535400b878f172a37cc42a80b1015a111c3c780210f321deca6a827d09da58e428888fd1202377c5758aed1bd632244a28999111e03648478735011201fc121824701ee02e48ac87ad016e161c0a2886f12e902e60ae8d32815b068405640b18f1e1e642d440ad807a41ca053c71f1cb502962268097848e547204ac64b0c8a4712043c27f1b5901e606d822c80e70f440b282f52851019e00b834880bb005c29e405798360fe46f940418082016486140418ae647142b580c9238208cc83a813280670104005c00b25a615bc019400b80164a2c020800f00ae5ba40e040418082032478f40578bae05740e0804101924b6402e92d28083441c020800b251603ac05c938d00e50106005928b25b203ac52b400b80ce4adc02080570192002c61892da80af01e40208057006707042b6855b25b600cc9664041a3864b641e88017008234fa03cd2d300ce4adc02b81c1220e133c11985030049019e96c80590ad64b4c02b81c1220e017626782330265015e03c801715be441c96c8573256e158496689b7120e235c1ce92db002e2b7c88392d91c2e0c2c9369245075a0d5c907404180ce295a019c033210e02c495b800b013e4a2c02e80570066421c05892b72706243402081450e4a21f202bc64d25b100ce9ff92b700164ffc0198057256e017628292d880674ffc95b8033028a118400b81b1036e4a2c007808725b226dc282890712724df42d58035093a16840b68415083249b41dd845319f2483c149805d10d6029c05683e72589021e00592b680af051495b80872516003c9c18907127259042bf891111022264019807b08c21d1c239816901ca33e4907829300ba21ac02b8097093a00340bd800b015a147c96240578196015c8834087836e337a03cd2d9035e627a039cd35315a4b6478f8a5700d70c9c16482ee80cf0a8401e936505a900be12598ac8017441c005815b038a4b62005c017220e2b7c0e08041009e4e0c483891126be22640ad802f25b201b496292cd0d6e015c00584e109c614442d596570382005c104895924da4f7c2ca853a8017002c053939301d1015e3a38056805f005c8838adf03824e0c486897b120e194c3a392d9005e62bc02bc38501ca28a4945402f9222226488380170ff24b4c02b961d156a595c39f802f23860824bca81c080af441c00b935f248a295c036815b0a72569496240499b8a067201ec4c70039006e01e81d503b60e8402480191ea64f749c3847f00ce015c2a2801a80af006402b85451d31015e0fb81c6808f454485d830b22fd0076127806b007a00642a2801d072e510c00d90df03b6011c0968e5f0af5011e86f81a12972039ca09826909d9006e6228f4727ba006c033862729720c0c74c401d80ae093c03c804921be00f42a283410652011c00e80730af501e601e81d500ae093c03c90df007a151400e807304e101e601e81d51ea600f42a2806b003231149ee8067038e3a640fb827080e72bbc0fb839e80d701ac79a801900e601ac19389c52ced01ce1d090de80c71664a78401d943600f40ed806309da1bdc01e8019043600740e5807900e6043a03cc529170e2a442ea868280c7018c039c0491e51018e00c98f880af169401ec0190145009e10d81ff29ea58ca010c03d07ea37cc013801900f600f4010871312c206ac09080db07b1009e1ec803d0a6235440d083d120e6015c64680190042009c2f38fc280af0fd4645403d8a6235441e88057007a53c41ef8ffa807b00645bf8dad04fe32346d880570c3225840d5895d125a4f2c4af89451b5235442988dcf007a0f6437b806318ee064403d80db0491018e3c0827f01b2179c847812305c603d412182470f4a14a41098585099a0514052850a80af1664298403f8e3e0c7a01ecda700322dfc07e827f03420f4430c8ef312c201ec0d5907303a2048a010c3f5172d001e003984b094a4b8a00bc0790042005c00c803f00ae0314043858f007a0ce448088af00c601cc2fe85d71a5201d4012816333b2)))) (q (q (ReplayFast.packedGroup 6 0x5c600b826682db005c15e416b802e07c20b4c0170391057e00b822882ab005c165412b843604aa0a9c21b070d054600b8f84829b086c0bc414b802e0a3a0a4c01710c9051e00b8f18828b005c74c4143802e2a820a0c017078104f600b85e08277005c54c4139802e3f7209bc017209d04ce00b86868263005c4f94035802e00d2097c0171d9104b610d81a48253005ccaf411f84361e4a08ec21b1499046e00b8b428223005c4fb410f802e2d82085c01716e1040600b8b6281e7005c5af40ef802e2daa076c017166d03a600b8b7c81cf086c32040e5802e2d62071c017168d037e00b8baa81ab005c5d240cd802e2ea2065c0171739031600b8b688183005c5b640b9802e2d9a05bc017169102c600b8b408157005c5a240a9802e2d4a053c0171669029600b8b508147005c59c409d802e2d5a046c0170a71021e00b8b80810b005c5d6407f802e2cfa031c03305c6011202fcaab0a0e3a1200dd4a103be006c17d4045a11201148078063210a141c02f907d0ae6082a031c05f0ad641f202fc045201e42244db89071272243c043856f0ada156c0e0908b21064df439285ab0252021484483d100fe40e403180330c92116c022900f1cc20bb402f906719f24134149866d116a1adc3419080810f011480790890a0a021c2b0820a810f021403f903908d603cc042807f1f7640e2042c045201e054c838807f2072018c1ab8d2c80ff037c022c04521120214792807e810b056c84084f727fe41f203fd07d00c600cc32280eb20e2005c56f81c100fe01b40778209010a422c3d18e1f0daa1d52042c01715be070402796af05660dcc0a1906680ff01fc075804580c6011203fc0090eb5018e00b820c808b34d4c569089066201ac33a40238086082a00cc01900460cec022877501a9011619d80610316060c20f860b0951008e00c833b08a21dd40308fbb21be008c42f80450306107a022d46505fe178cc0540238de6027419981493015006638f8097004616dc19d8b1308ca018400c800f21bd00a604780a0803316dc19d8023162611940308a9110be1d448008811158e646ca0f825309760ea49ff8ffb075e5e142958f0f33a6175c00c8131004a01141fc8ba11c36366c06b90ae80470cec2db80611626119401180d521bd008e408980d00c60cec2db885f00321144011855b0b2a10fc2cb841502be06b439d85272e022e1a011c02309766034031900100fe00a4361872d14ee1cb44948011055a18944088061003217f44658499001a29748758eff066a0b6c86a402388a22c4c3ef84bb158e603442f87511022018c0308019010a00a404380ed1196008c08d8494810f165c042c81100c601fc20a84bb00c200642ca80ed087e057c08d851f092901fe46585a880c715ac408406180c20064ba540619c8208e43f180611f2a00f4039806d2dc6288a030c01901de01a4bee8811003202a4004956100c21dd419d8057010a0f3a030c8111c821f8c11c96e3003202a4004821b06825d1c1808057882a03442084003800601841e885a50a8a0082001c06100c6005c0018b7f1b5a01fc6038165011e02aa001c06107a22354001801700ae32245a68325109a08d401240578006018400b8057172a2cec1a283ed16f605845b24057800601840d48c1b07da50ac68d888702c20cec4768d8b2bd2333a001c01700c20f44051800316762ee461080d7010e05843ba8bfb283e204438f805704a609541268a4e810f0f447a580090e3e0cec06a816a800701841e883ed010e05847a58d210f1e1c7c001408780c20fb41fc808719f636446c7871f1591021e00b806107da021c1fc886707a2015c6fd878f014d015e43383d10eea1d4419d819b1bde334c02b8c8b0a6632f2043c0a31e96046c5628009201d01860308063002e02345bf8dad010e0294603808f014236c4c7980ab9b66213411a8da4814b018c046801716fe021c6d68061015a16941fe8db10b3236a4c28874731e22b92046c061011a0344056408d814a01841438867002e23542d481ad067602ac2d9871b011a149c27640ab91aa16a419d88670c660a1c38d808d0b161cecb8085e330c2146c2939156811b06b43cc8633050e5e1470384d914d208cc04286c880c3018404680a588060024548886706761c6c30e8465084e278a030c061002e023404b8c1b172a023c64480b71116227c05180d7014a0fec7a640a5802e2e5460d808f191265ac0dc82411159018604680611916025c00b8b4d04fe0c945dc80a194225d9a030c0170142023443380a516762e5cbb3895f12ba23849e5806115662d94151816302020e2c5c987470ea1018600b80a316762e5c429976712be227c45e80ab02c216a45bd857f068a03040308553172502ae00b81bf2e4e2d945c883fb334241ec15a8e9f310a0a8417240a58142035c13a808d10ce02940478c1f235225840d5954906762f2a052c1a901ae09d412481211bf6307c0d581a312c209b43098553071d0286046809781a21512046c0631b5a31dc03f808d035625842d28c8d214102360318c77002e01fc6d68b7f1b4a036450982430b4a3234c3f407f802e018c63b8b7f180e023c03f908f1b4901fe0318c0718ee36b400b8b7f111606ac44f89612b325d9c6d98db10e3e2b240508d0480c7005c22394d500fe0f44031808d01562e5460d808f08ce) (q (ReplayFast.packedGroup 6 0x162001c027008200ac7fd80030e3e00242d1804b20463a7c3f5404b80123ca2013c5a10007009c020802b1ff6001c02584ed028e3f5400180550012658454840558226122a015c007001200acbcf856b0012024402f92a6807f001c25e803b102613b2015c007001200ac02a803e805704640038009005601561718041000e002424a811900de01544f2806c80df001c0048041097a1252036c009012e4112035c575207500c600580252e9e032c049803080c300242e4405980c62a4201ec67926ae1974009812a800f001c01e80091522009e38f804100c5001e01e800921be001c01e800927fe01bc007805b055a24a4313801309de14ac28f85230db6000c53b8144800f00f400488670e361c7c003845121be0e9c9ff806f001e3eec15689290c4e004c27884ef0a56147c36d802713ce1502003c71f007a002400387eb0083131c00e40078676001c263803d00122a4438f8062800f00740038bde807b65ec19d93690a56504c34187ed040a148cb178a31012a00f40ee87b72fc6105a01ecffb003b081c00e40318016386c065885529f10026018803d001100c60ba8008805f183c11b40098e3e0022010c17b066d002603880090042010414e802f004201ac0208021006201c4004965700d2055420b83bd02620a74295805900da028403081328143595c12280bb0abe05da036c075001640cca6a815080c30cb41264041804200c4b2b80410116033a020c0312cae0084098806d0676219c030808b014100c6018825500e200242d480590042051c2768451053a105c20c814b0f321ddc034822701661c840b4860f0d1214a424880e70d8e02b2018c071001216a402c802100c206bc02088670676051c27696570262031c20a87d3035a02fc01880cf14d2059c76f86c8818f0104098833b00420fec163806d31590106010800900e2105c001806d008102fe3b18527049902ce2d4979b2fc6147c248811c815b091401a90328143059c2e3404180820114170803280e3595c01080018b460002010c0092cae23547fd80210a56595c1a080a102e601c403080c9025e099413081711815028601080710b462692038cffb0262049c0504021acae235402c8ffb0e3e01b41a08327015a008421e80591ff60d0419683272cae01c46539343035a05cc338826a815b3fec1a08327014301b45114097a00a13fc81f40918bae017c55584fd2541006e263801a810f4a34877830d235a2a4402283571ee1001e02e8087000e0a2c0d0801d03c1001e433809100060ceca508ffb2ee6025c003878f0f920024a508abf150a1dbc3b582ad0dc1001e0488097067652847fd977300060064bf18763000e235406940978ae227c40fc40918e3e0172015c56b0055021e0438597010e5e4c0488e07075e0172048c09700b9021e02e8087012e16a2043c05d0f1e15d432a404380860b8c2c6402b838a441c05984fd2629002e00585a300561694005402b9b76021c6d28dbf0016024c179824900ba354c0158025000202b2015c0d7010d002e03a80871b7609fc0158091001636fc87080a0812336ec0438075029e16846df400b805601d40438dbb04fe52846d2800d1b82213400580c71de60f444178e8b12b625846da878f11da06ac092824301f6331c02e8ffb058a024440980bf06120d2caf78d808123218c3c7863b0e3e209a032c06500cd01e6ccf97b51042124a032c09100f23424295806480f3040406c80791a250366006809117ba040404780d880f303f46838d0d020202445ee827700f10366686809117ba09b4bb389610356040413b93e480cb019468240918122168c68240918202024c68680d9027a0404683861912c206ac09080db0201019668680d902022f74af689610356341c1d280d902022f7404880652bda257c44f82470d4605940ca8d1281b3214c426826d001a344a032c10118b2613c68385e700c900363b3800d01b2066c2e6805c82a700d402240d98ece29ac3ee800d14fe2044007840b081263cc2d0815f0ade08941a0811509d900362d0805d0b4a52843b3980d1022006403081530336103c001856b008a29640068b2b006a2a34598406581b20192020c1d90081065e74b972c813318ec04c408b8ad6022a0cac84d0469063e38182a682d706c40b54155853a298208fc0e102a900ae1c180868017024435640018b4a0004068800b044213b41a0811503b9002e005800f07fa1c7c04f8acc80170734015800b09da000429386708017077c0bf8ee3218a2a2c01580010bae03441e882830076047c31386292dce1d5c2b680270e3e002c0ca411f8e3e063c00085d7005605fc545803b2dce43142b6802700ae047c77180d107a20a0c0ca800b085205a20cac26d067e1a6418f418f850605fc8628ee30c6e1d5cc99802b007613b400085d701a20f442b6851f004e002c401833e80171cb4521800b094a0112015c0010ad6034420884ed0dee05fc0158a8b03de64cc013809f001900ae0d084ed00020344015867080031c7c00040958e42088a000c17f031e00040078373041206c411981c10066025404f8059008a0b8430091ba831f077c0bf823300da00cc022818f0012009a0c7c4a500b20b848dd418ba9be32d209bc0e1026d010602091ba830f1b4c48f93ef212d05ee0e78566804f000c02b4017802e009a0bcc01704c5) (ReplayFast.packedGroup 6 0x67cc9f8895f12ba208437286e3048e03dc07c8089128a24b4287850d0c92133404d881308f6123c2c48bbc806f007c06d8027093a09fc42b85d92a76256c4ae8961129224b40d58983007e280c36b811726961c44091850f0c9200dc40f86e50dc6090c07b80f912dd00fe00f80db2a765fd44ae401f811a007c053803f00fe07ac0258075016205048e8895d27960384b4a404b807e01fc00f80a70bba02c201fc03f01c617dc058801f014e023403a965701c21b5c2f3912e807f007c05380b1026a023200fc01f00531684013401f811a02c442b801f002e02ac01480e30e9e01d436985e5007e01fc3e794170ff500fe058802901c601d42f2808d0da6007c00b80ab0e9e155c2fc931d28fa1a5498d40298156023434a98f1005a00ca00fc01f31de038a00fc0750162275c0519925015602c404685e50dae4b542fc818700fd007623b9130802f002c00b805d0096007400f826d001a4d8401f8a1f00a9007e00b805d003a036c025827f0f3a214c014805500ca022c0d485e7007e18549f8934b003e257c4ae824707a2100447293cb01025f143c180ff00e20c6c152406590a6017413f817f2352257c4b088e5133206ac090812300f6091c35d80810f060f8c07f87ac805309fccce8028802f005c36b80b900e60194006826d002e012c0a780a080e701cc00b86d70b463452039c0170dae02e40258065001a09b4349827f00f20f4400f800a80cb60a400bc0270b46012c00b8065021664644b081ab17d234bc06d808f02410196062870f130e258c4c0899900ca175c4088747001a09b4013804b10ae644c3d590a1098e01cc05b40c5801a1a54136406580ca005c062826d001a34ba062c04b018a52144b080c79306425a062c0b900cb012c00b80650216003413686952f6502be00397e080cb215c13f948533e6669406d934b12b62574aa1881f0dce1b9437193f111da2524463892d048603dc07c80890a1a143c22f84a50c92024404d85b909ca3b4c495887b00ca07b445a409b8a8e558c272409185220a541894065918a0be404d401780960244032801729bd026e1708312802f1fc42eb810713b60a1c0fe809b019e08bc22b804d105266d400b4065809603740324091809602e42f28135016e1b54bfd8fd928665ecc4af896112ce043c41086e70dd223944c18903018a0394227811500ca0a1c2d9818d212e09b49b08f2b32d203b41e880f301fe5fa2025c00b01220f4402580ef018e35040688cbb019a4d847958be318be02bc065942a81a3031c6a0809107a2012c07786e901f62704a55953312fa33fc62f93d12db607ec9f988292a990336136804b018e350436a809107a203bc55b999d212e2f8c4be828b034223b422b882b2a02543c196832706962e1c0f195ef19fe2294b428c5f13a234da065c6d51112223c4638987062e0b7c7a240c781220f4400f800d333a2f8a048c0cb0096024402d80c704da1a5401940c78122032c02d800b019a012c00684031a8229dc7c14091801602440258d290dae032c5f1840d04da012c4288695080233cc84b96b11301024600580cb08a2114c004804b01de0334063808f01a240cc698809106560ca42f18d2904761b5c0c798be81a303bc13b804b0dce22449f2826d111e00344c396eb1a81033626380c79a36012c34b800b018e00ca065c0cb20e203bc066808f17c503362d180ef019641c40498d1a8197131c01340c9898e41c2063c2b7338903062c68184800f002cc788007017b5584c5085fb10c20a1c4e180c30461015e02b86d5013902ce05980d7017902fe0078a76817b2f1c36a80408167038c36a808c815f448c077400180020afa056c001023d02a600080ae814300040be409f80023d8204bc00102850256000896c81230004107408d8002046a045c00118c102060008cf480e30004680406f80022f52036c0011869019e0008c4c80c30004623405f8002033202ec0010181015e00080a880ab00045f2404b800234f2020c001178500fe0008d448077000462040358002390a018c001182100ae0008cb0804f000402e401d800234aa00cc001189d002e0008066801300040d94007800e060c0c94007800214840464003811a00060048001000e200c001800b097a00fc00c805703f203441a040198ae615c4001809f043e00040e380190ad61c7c001833b05d60182005c5a1000600040058009000e087c401400b8002002c38f801d000e00241918019807e0d02005c0030f6e025438d84ed003a001c00480190016125200cc00301a2001c004816d00170cec0018009043e00ec86f80bd147500060058027000200746ef80930089000600c85a70001002e001801901a2002c1e8974f0195009e001801901a237fc005400180060064068800b0002009c2d1802a8003000c0008018805753546ef40278006006406883d10061006600c8025000600240138035097a01ac46540278006027c02240198032168401340198056009c00c80030012165425e808b119615d4b72943a80331c7c19d800308a200641048075001201ec02084bd0116232c7dd857507ba3a3c86f872902de041c040404180f6000c38f8009001e0fec566402b8016000c20c829d013e01d41e8800900563a7c178974f02a100ae001829d013e1c7cc564027803a054a001c0411ff6002438f800306ae))) (q (ReplayFast.packedGroup 6 0x1409c801f00260bb40109967038e005ccfc872d003a006415689290c52005453185d70c2a2574463830f062202cc0a7805680430014006801b003e16842db80130b2a131c2128021002e05841b38023000241c400898ce8047005c2298451001e1bc401581090d722e1c0968acc8043007c2db8013003e0dcc004802b06560084794936d010e00ca010c4530385004e04a80112d0a2a4407890df001e002400b8f91003a00643a78012803700bc0044013813a2f1c2898c9e801b006c00685a100690036263800d0daa008401184c51505003600d800d0b42168c624400d8036131c00980df001a0212010c0112add006e00d80210b2a00142638029006221440b5869507f200dc06a80851cd260040b1899f002e22bc3ba9747026e16dc2eb94c301d100de1fc869510a2068c047924b002e03249bb83fb1ae100c602f81a3011e0fe400b80c9001e05e2014c0290026017a014c849093a1b5434a83f9008a040c04780830e9a1d2408880d508da439437386e30dca1222010c0050042168c5e04021800a02942638013811e0112002c037050e00a4c308021000a003cb6d882b006e004412d81fb160a0f3431381f719da08cc2b68012805300a40108005001e5b6c4168011006100a601b82870051001601b8287000a00a612e9860800b00dc035803721be0024195800503120082002c029000900860108037050e61840fd802e804300dc01090df050e0412010c037002e0a1cab682ad2dd2189c3148029218a39bc334802101e100de004801f005f000c01380111f22504c888401386f2004a00cc01d003204ea014c01f13dd008e008805b16450086140802124de0c2c91840218502439a00ec729000d0046004832d065e004404b4005803a114c22880048037168c0034005800a00bc00b4013838e005a008c0131462002c004832f065a00447dd845321be02ecb2b813114ea008401f83e680230024196800b002600b4518802900360e74618962527fe2a44008856d004600dc16686bb000e06dc1718046806f004c518800b00120cb40148037186215b454893ff003600b416280270b46055c0218bae8053437c511994f2cae06bc00f802920660a1c0e0839f036e04340c88006806f00dc005801314621f0479690de806f3ecc009c03700120cbc009803d013d004e01b80131252003c0ad8a311522006c0314013806e056c01d8009065a0cbc00593ff003628c40088013002a014c01c845308aa05240208a77059a071c31784410de90106548800900161aec003999d038e05840ac8564807300dc0298015002600440ad8009065a0cbc0058a310082001c02482c500960ab43138039077a073c27884510b962e1a01cc009065e2a4401c999c8097014c00981c705520f140a6404994ee0b340e3862f0d0214249d384f08083006c35d828b017e115a01dc037003600ec51880588077002c1438009065e03ac22980bf077e4d64061822a806f00dc01d403fb396033a01dca3121bd00de01b80bb273a01340989657003a5f74534800b08a6114453a8099170d00de05d939d009a595c11099cb044e0074005845304ad00a614381af003e0aac00b801d009215b4ab2401f835e007c9d8804f055618940b080291d76110c094829f059a10cc05a883500630cdc0044029803e03ac02796db1052065a00fc0270b46009c2d0803f003e595cc0d81fb050e15b4098803102c2071c52580290b6500c600b80290061007eb2b801f303500c61b9872d082a0ee410e402b86520022014c009022a000a00fc56d003b29441d4801680333b9c656818b0055001e03a8007003a0064030801f0bce176402080af0075007e003801d0032018400f81650bfa160c018828733a64fd405e98f10fbe135c122813100d2014200fc007003a006400f806101b60104b2b800d220a019c2fb885303ae00ea00ec01f000e018413f80db027e179436e822d12ba03d407d80fd125a01bc036850d0e060152003c037000e00a462440078dae1e7400f800701b6595c34a801c800f002c004803700ba312c2fd8c3f00961b5c00f80db0d2a425c6c489871866223c09080931836001c0c7803280bb012c36b801f01b600dc3f8805d03fa01945e990971302261c4bf88e5111e231c4c6812100e22ffcc3c990d0bae160400b407180f60a1c3ce8a372d0a0f6c1768329064e0c4c2d982a105ba0b4c0c698d52ba602a424b8bf480cb007ca5589c117fe25f4aa0968480bb00dc61f8187009700dc624803700161b5c00f80db324a005c1518317118e25fcc7285a1183500de00f80db0012000c01f8037003e09fc025805d187a059403298f318320d7461d4065943a1b5c00f8181006e09fc42b849d015e30e42ec953b022e4d2c9f899f312b6257412180f701f2022440f86e50dc6252449685bb0b72143c324809a80bb007c2f294de8097007c013804b1286256cc8c404b803e1b5c01b849d00ba179403280070b42012c6284065822a1c0c04b405d8dae060413f8857290a045c9a593f133e6257412380f701f2022441086e50dc6231c49680910a1e1434324809b099a067c2c440378dae00da01fc595004d00de01b801f01b600fa02ac4cd012d00fe00f94cb004e000c5df803f0bae27f43f0894f178a007c025c0c70f1900fe00f83511762280c24e851104fe215ca4281172696) (q (ReplayFast.packedGroup 2 0x12f400d801f000a131c001802d0aea15b42af80c1000e3eec86f4007803e0304cd58011000e01dc4dc80250e5201f400b80ad001e0d3a001c595001a168400d801f0b6e0254009815d0ade000c2c683591c1e281400340038036004c2b78561003e4d6486f800300ee444400440138b42003400d85b7012a) (ReplayFast.packedGroup 0 0x2c01385a30006131c00080628007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37460 : (runProg 6 (evenMask 217) (s37460,get4 s37460 0) p37460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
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
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [30] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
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
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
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
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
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
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h22 h30 h84 h86 h88 h94 h102 h104 h106 h108 h112 h118
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37460 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3201 u30 30),(R Z6712 u118 118),(R u1 Z3 1)⟩,⟨(R u79 Z658 79),Z4048,Z7333,(R u79 Z658 79)⟩,⟨Z1426,Z4999,Z1426,Z1426⟩,⟨Z2401,(R (R Z5792 u102 102) u112 112),Z2401,Z2401⟩⟩,⟨⟨Z148,Z3359,(R (R Z6831 u30 30) u94 94),Z148⟩,⟨(R u15 Z768 15),Z4376,(R Z7621 u118 118),(R u15 Z768 15)⟩,⟨Z1782,Z5145,Z1782,Z1782⟩,⟨(R u113 Z2635 113),Z6016,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3618,(R (R Z6984 u30 30) u94 94),(R u15 Z318 15)⟩,⟨(R Z1072 u86 86),(R (R Z4606 u102 102) u112 112),Z7772,(R Z1072 u86 86)⟩,⟨Z1941,Z5529,Z1941,Z1941⟩,⟨(R u127 Z2850 127),(R (R Z6192 u30 30) u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u106 Z500 106),Z3828,Z7171,(R u106 Z500 106)⟩,⟨Z1302,(R Z4850 u102 102),Z1302,Z1302⟩,⟨Z2203,(R Z5654 u102 102),Z2203,Z2203⟩,⟨(R u63 Z3024 63),(R Z6487 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u63 Z3241 63),Z6733,(R u65 Z27 65)⟩,⟨Z706,Z4100,(R Z7375 u118 118),Z706⟩,⟨(R Z1470 u30 30),Z5020,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2518 49),(R Z5815 u102 102),(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3436,Z6860,(R Z191 u84 84)⟩,⟨Z864,(R Z4436 u102 102),(R Z7665 u118 118),Z864⟩,⟨Z1822,Z5178,Z1822,Z1822⟩,⟨Z2684,Z6063,Z2684,Z2684⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3658,Z7013,(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1151 u24 24),Z4692,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u104 Z2006 104),Z5550,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6222,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u79 Z544 79),Z3864,Z7199,(R u79 Z544 79)⟩,⟨(R Z1336 u94 94),(R Z4874 u102 102),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u108 (R u106 Z2282 106) 108),Z5705,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3082,(R (R (R Z6525 u30 30) u94 94) u118 118),Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 Z3260 127),Z6760,(R u1 Z44 1)⟩,⟨(R u15 Z731 15),(R Z4156 u102 102),(R (R Z7434 u30 30) u94 94),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5048,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2540 113),Z5868,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3514,Z6905,(R u65 Z237 65)⟩,⟨Z937,Z4514,(R (R Z7704 u30 30) u94 94),Z937⟩,⟨(R u104 Z1857 104),Z5440,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2738 113),Z6107,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3706,Z7049,(R u1 Z411 1)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z4747 u112 112),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2095,(R Z5583 u112 112),Z2095,Z2095⟩,⟨(R u113 Z2956 113),Z6283,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z590 u44 44),Z3886,(R (R Z7244 u30 30) u94 94),(R Z590 u44 44)⟩,⟨Z1377,(R Z4917 u112 112),Z1377,Z1377⟩,⟨Z2330,(R Z5724 u102 102),Z2330,Z2330⟩,⟨(R u108 Z3113 108),(R Z6563 u118 118),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u127 Z3294 127),Z6784,(R u1 Z100 1)⟩,⟨(R u79 Z750 79),Z4330,(R (R Z7567 u30 30) u94 94),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5112,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2576 113),(R (R Z5985 u30 30) u94 94),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u22 Z267 22),Z3566,Z6936,(R u22 Z267 22)⟩,⟨(R u20 Z986 20),Z4552,Z7735,(R u20 Z986 20)⟩,⟨Z1894,(R Z5499 u112 112),Z1894,Z1894⟩,⟨Z2806,Z6147,Z2806,Z2806⟩⟩,⟨⟨Z470,Z3761,(R (R Z7120 u30 30) u94 94),Z470⟩,⟨Z1262,Z4814,Z1262,Z1262⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5615,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u106 Z2997 106),(R (R Z6408 u30 30) u94 94),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z612,Z3996,Z7271,Z612⟩,⟨(R u20 Z1402 20),(R Z4970 u102 102),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2357,(R Z5758 u102 102),Z2357,Z2357⟩,⟨(R u127 Z3153 127),Z6616,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3224 u118 118),Z6716,(R u1 Z9 1)⟩,⟨Z671,Z4064,(R Z7341 u118 118),Z671⟩,⟨Z1433,(R Z5003 u102 102),Z1433,Z1433⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5802 u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨(R u20 Z153 20),Z3393,(R (R (R Z6837 u30 30) u94 94) u118 118),(R u20 Z153 20)⟩,⟨(R u79 Z789 79),(R Z4388 u102 102),(R (R Z7639 u30 30) u94 94),(R u79 Z789 79)⟩,⟨Z1788,(R Z5153 u112 112),Z1788,Z1788⟩,⟨(R u20 Z2654 20),(R Z6024 u118 118),(R u20 Z2654 20),(R u20 Z2654 20)⟩⟩,⟨⟨(R u79 Z334 79),Z3633,(R (R (R Z6990 u30 30) u94 94) u118 118),(R u79 Z334 79)⟩,⟨(R u22 Z1083 22),(R Z4617 u102 102),(R Z7794 u118 118),(R u22 Z1083 22)⟩,⟨(R Z1945 u40 40),Z5534,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2860,Z6198,Z2860,Z2860⟩⟩,⟨⟨(R u106 Z504 106),Z3832,Z7179,(R u106 Z504 106)⟩,⟨(R Z1311 u30 30),(R Z4855 u112 112),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2215,(R Z5663 u102 102),Z2215,Z2215⟩,⟨(R u127 Z3045 127),(R (R Z6494 u30 30) u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 Z3248 127),Z6739,(R u65 Z31 65)⟩,⟨Z715,Z4112,Z7392,Z715⟩,⟨Z1492,(R (R Z5025 u102 102) u112 112),Z1492,Z1492⟩,⟨(R u113 Z2527 113),(R Z5832 u112 112),(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3452,Z6878,(R u1 Z195 1)⟩,⟨Z910,(R Z4454 u112 112),(R Z7685 u118 118),Z910⟩,⟨(R (R Z1844 u40 40) u44 44),Z5186,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R Z2695 u84 84),Z6071,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u88 Z382 88),Z3668,Z7024,(R u88 Z382 88)⟩,⟨(R u88 Z1158 88),(R Z4710 u112 112),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2029,(R (R Z5555 u102 102) u112 112),Z2029,Z2029⟩,⟨(R u49 Z2926 49),(R Z6228 u118 118),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z555 79),Z3874,Z7223,(R u79 Z555 79)⟩,⟨(R Z1340 u94 94),(R Z4898 u112 112),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R u108 Z2293 108) u112 112),Z5711,(R (R u108 Z2293 108) u112 112),(R (R u108 Z2293 108) u112 112)⟩,⟨(R Z3094 u44 44),(R (R Z6532 u30 30) u94 94),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u63 Z3265 63),Z6766,(R u65 Z64 65)⟩,⟨(R u15 Z736 15),(R Z4176 u112 112),(R (R Z7443 u30 30) u94 94),(R u15 Z736 15)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5052 u112 112),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2544 49),Z5872,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z247,Z3534,Z6909,Z247⟩,⟨(R Z965 u84 84),Z4522,(R (R Z7711 u30 30) u94 94),(R Z965 u84 84)⟩,⟨(R u104 Z1863 104),(R Z5460 u112 112),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u113 Z2745 113),Z6120,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3733,Z7069,(R u1 Z426 1)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z4754,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R Z2104 u42 42),Z5587,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2966,(R (R Z6307 u30 30) u94 94),Z2966,Z2966⟩⟩,⟨⟨Z599,Z3915,Z7248,Z599⟩,⟨Z1389,Z4953,Z1389,Z1389⟩,⟨Z2340,Z5740,Z2340,Z2340⟩,⟨Z3119,Z6572,Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3316 u112 112),Z6808,(R u65 Z116 65)⟩,⟨(R u79 Z754 79),Z4348,(R (R Z7582 u30 30) u94 94),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5118 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2595 49),Z5990,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3578,Z6965,(R Z294 u86 86)⟩,⟨(R (R u20 Z995 20) u24 24),Z4572,Z7742,(R (R u20 Z995 20) u24 24)⟩,⟨Z1912,Z5506,Z1912,Z1912⟩,⟨(R u63 Z2815 63),Z6159,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z481 u42 42),Z3765,(R (R (R Z7126 u30 30) u94 94) u118 118),(R Z481 u42 42)⟩,⟨Z1282,Z4818,Z1282,Z1282⟩,⟨(R u106 Z2172 106),(R Z5623 u102 102),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3004,(R Z6442 u118 118),Z3004,Z3004⟩⟩,⟨⟨(R u15 Z621 15),Z4007,Z7287,(R u15 Z621 15)⟩,⟨Z1406,Z4978,Z1406,Z1406⟩,⟨Z2364,(R Z5764 u112 112),Z2364,Z2364⟩,⟨(R u127 Z3164 127),Z6628,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3228 u94 94) u118 118),Z6721,(R u65 Z19 65)⟩,⟨(R Z692 u30 30),Z4078,(R (R (R Z7351 u30 30) u94 94) u118 118),(R Z692 u30 30)⟩,⟨(R Z1442 u84 84),Z5009,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R Z5807 u102 102) u112 112),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩⟩,⟨⟨Z159,Z3399,Z6845,Z159⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4408 u112 112),Z7643,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1808,(R Z5159 u102 102),Z1808,Z1808⟩,⟨(R u20 Z2662 20),Z6035,(R u20 Z2662 20),(R u20 Z2662 20)⟩⟩,⟨⟨(R u79 Z343 79),Z3641,Z6997,(R u79 Z343 79)⟩,⟨(R (R (R u22 Z1098 22) u24 24) u30 30),(R Z4634 u112 112),Z7812,(R (R (R u22 Z1098 22) u24 24) u30 30)⟩,⟨Z1977,Z5540,Z1977,Z1977⟩,⟨(R (R Z2883 u24 24) u40 40),Z6203,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z517 15),Z3849,(R Z7186 u118 118),(R u15 Z517 15)⟩,⟨Z1318,Z4862,Z1318,Z1318⟩,⟨Z2235,Z5671,Z2235,Z2235⟩,⟨(R u127 Z3056 127),(R (R Z6500 u30 30) u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3252 127),Z6748,(R u1 Z36 1)⟩,⟨(R Z721 u94 94),Z4132,(R (R Z7412 u30 30) u94 94),(R Z721 u94 94)⟩,⟨(R Z1496 u94 94),Z5031,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2531 113),Z5836,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3458,(R Z6883 u118 118),(R u1 Z207 1)⟩,⟨(R Z914 u84 84),Z4468,(R (R Z7689 u30 30) u94 94),(R Z914 u84 84)⟩,⟨Z1848,Z5190,Z1848,Z1848⟩,⟨(R Z2699 u84 84),Z6087,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R u88 Z391 88),Z3682,(R Z7034 u118 118),(R u88 Z391 88)⟩,⟨Z1168,Z4724,Z1168,Z1168⟩,⟨(R u104 Z2075 104),(R Z5562 u112 112),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u49 Z2932 49),(R (R Z6252 u30 30) u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z565,Z3878,Z7232,Z565⟩,⟨Z1363,Z4906,Z1363,Z1363⟩,⟨Z2313,Z5715,Z2313,Z2313⟩,⟨(R u108 Z3100 108),Z6539,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u63 Z3269 63),Z6770,(R u65 Z68 65)⟩,⟨(R u79 Z742 79),Z4314,Z7458,(R u79 Z742 79)⟩,⟨(R u88 Z1649 88),Z5056,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2548 49),Z5960,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z256,Z3540,Z6916,Z256⟩,⟨(R u20 Z972 20),(R Z4537 u112 112),(R (R Z7722 u30 30) u94 94),(R u20 Z972 20)⟩,⟨Z1874,Z5470,Z1874,Z1874⟩,⟨(R u22 Z2763 22),(R (R Z6126 u30 30) u94 94),(R u22 Z2763 22),(R u22 Z2763 22)⟩⟩,⟨⟨(R u65 Z441 65),Z3741,Z7079,(R u65 Z441 65)⟩,⟨Z1239,(R Z4764 u112 112),Z1239,Z1239⟩,⟨(R u106 Z2110 106),Z5598,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z2980,Z6327,Z2980,Z2980⟩⟩,⟨⟨(R u108 Z604 108),(R Z3938 u102 102),Z7256,(R u108 Z604 108)⟩,⟨Z1394,Z4961,Z1394,Z1394⟩,⟨Z2344,(R Z5747 u112 112),Z2344,Z2344⟩,⟨(R u63 Z3128 63),Z6588,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3320,(R (R Z6818 u30 30) u94 94),(R u65 Z127 65)⟩,⟨(R u15 Z760 15),(R Z4356 u112 112),(R (R Z7587 u30 30) u94 94),(R u15 Z760 15)⟩,⟨(R Z1736 u42 42),(R Z5129 u102 102),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2610 49),Z5998,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3593,Z6972,(R (R Z298 u86 86) u102 102)⟩,⟨(R u22 Z1026 22),Z4580,Z7747,(R u22 Z1026 22)⟩,⟨(R Z1922 u102 102),(R Z5512 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2829,Z6171,Z2829,Z2829⟩⟩,⟨⟨(R Z485 u42 42),Z3774,Z7131,(R Z485 u42 42)⟩,⟨Z1287,Z4825,Z1287,Z1287⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z5639 u112 112),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u106 Z3008 106),Z6456,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u15 Z632 15),Z4020,(R Z7292 u118 118),(R u15 Z632 15)⟩,⟨Z1410,Z4983,Z1410,Z1410⟩,⟨(R Z2371 u42 42),(R Z5783 u112 112),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3177,(R Z6667 u118 118),Z3177,Z3177⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u63 Z3234 63),Z6728,(R u65 Z23 65)⟩,⟨(R Z696 u30 30),(R Z4088 u102 102),Z7359,(R Z696 u30 30)⟩,⟨(R Z1446 u84 84),Z5015,(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z5811 u102 102) u112 112),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩⟩,⟨⟨Z185,Z3420,Z6853,Z185⟩,⟨(R u113 (R u65 Z847 65) 113),Z4420,(R Z7650 u118 118),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1815,(R Z5163 u102 102),Z1815,Z1815⟩,⟨(R u20 Z2667 20),Z6052,(R u20 Z2667 20),(R u20 Z2667 20)⟩⟩,⟨⟨Z353,Z3647,Z7005,Z353⟩,⟨Z1129,Z4676,(R Z7817 u118 118),Z1129⟩,⟨(R Z1999 u40 40),Z5546,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u88 Z2892 88),Z6212,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u15 Z525 15),Z3860,Z7193,(R u15 Z525 15)⟩,⟨Z1328,Z4867,Z1328,Z1328⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5684,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u127 Z3063 127),(R (R Z6512 u30 30) u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3256 127),(R (R Z6753 u30 30) u94 94),(R u1 Z40 1)⟩,⟨(R u15 Z727 15),Z4148,Z7419,(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5042,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2535 113),(R Z5863 u112 112),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3467,Z6893,(R u65 Z226 65)⟩,⟨(R u20 Z923 20),Z4496,(R (R (R Z7695 u30 30) u94 94) u118 118),(R u20 Z923 20)⟩,⟨(R u108 Z1852 108),(R Z5422 u102 102),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u49 Z2707 49),(R Z6096 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3697,Z7041,(R u104 (R u88 Z398 88) 104)⟩,⟨(R u88 Z1216 88),Z4740,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),Z5579,(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R u113 Z2947 113),Z6264,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z586,Z3882,Z7237,Z586⟩,⟨Z1370,Z4911,Z1370,Z1370⟩,⟨Z2318,(R Z5720 u102 102),Z2318,Z2318⟩,⟨(R u108 Z3109 108),Z6555,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩⟩,⟨⟨⟨Z88,(R u63 Z3273 63),Z6778,Z88⟩,⟨(R u79 Z746 79),Z4322,Z7478,(R u79 Z746 79)⟩,⟨Z1659,Z5104,Z1659,Z1659⟩,⟨(R u113 Z2569 113),Z5967,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨Z262,Z3559,(R (R Z6921 u30 30) u94 94),Z262⟩,⟨(R u20 Z979 20),Z4542,(R (R (R Z7730 u30 30) u94 94) u118 118),(R u20 Z979 20)⟩,⟨Z1886,(R Z5478 u102 102),Z1886,Z1886⟩,⟨(R u22 Z2771 22),Z6135,(R u22 Z2771 22),(R u22 Z2771 22)⟩⟩,⟨⟨(R u65 Z450 65),Z3756,(R (R Z7107 u30 30) u94 94),(R u65 Z450 65)⟩,⟨Z1254,Z4799,Z1254,Z1254⟩,⟨Z2135,Z5605,Z2135,Z2135⟩,⟨(R Z2990 u42 42),(R Z6344 u118 118),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z608,Z3976,Z7266,Z608⟩,⟨Z1398,Z4965,Z1398,Z1398⟩,⟨Z2350,Z5751,Z2350,Z2350⟩,⟨(R u63 Z3139 63),Z6600,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩⟩,⟨⟨⟨Z139,Z3325,Z6826,Z139⟩,⟨(R u15 Z764 15),Z4364,Z7593,(R u15 Z764 15)⟩,⟨(R Z1761 u102 102),(R Z5139 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2624 113),Z6007,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3614,(R Z6980 u118 118),(R u15 Z305 15)⟩,⟨Z1049,(R Z4600 u102 102),(R Z7766 u118 118),Z1049⟩,⟨Z1931,Z5521,Z1931,Z1931⟩,⟨(R u127 Z2841 127),Z6182,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u106 Z492 106),Z3820,Z7139,(R u106 Z492 106)⟩,⟨Z1292,Z4838,Z1292,Z1292⟩,⟨(R u106 Z2181 106),(R Z5648 u112 112),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3013,Z6472,Z3013,Z3013⟩⟩,⟨⟨(R u79 Z646 79),(R Z4034 u112 112),(R (R Z7321 u30 30) u94 94),(R u79 Z646 79)⟩,⟨(R u20 Z1414 20),Z4989,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u106 Z2381 106),Z5787,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3194,(R Z6695 u118 118),Z3194,Z3194⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3203 u30 30),Z6713,(R u1 Z4 1)⟩,⟨(R u79 Z659 79),Z4049,Z7334,(R u79 Z659 79)⟩,⟨Z1427,Z5000,Z1427,Z1427⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5793 u102 102),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩⟩,⟨⟨(R u20 Z149 20),Z3372,(R (R Z6833 u30 30) u94 94),(R u20 Z149 20)⟩,⟨(R u79 Z785 79),Z4378,Z7631,(R u79 Z785 79)⟩,⟨Z1783,Z5146,Z1783,Z1783⟩,⟨(R u113 Z2636 113),Z6019,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3619,(R (R Z6986 u30 30) u94 94),(R u15 Z320 15)⟩,⟨(R Z1074 u86 86),(R (R Z4607 u102 102) u112 112),Z7775,(R Z1074 u86 86)⟩,⟨Z1942,Z5530,Z1942,Z1942⟩,⟨(R u127 Z2852 127),Z6194,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u106 Z501 106),Z3829,Z7173,(R u106 Z501 106)⟩,⟨Z1303,Z4851,Z1303,Z1303⟩,⟨Z2204,(R Z5659 u112 112),Z2204,Z2204⟩,⟨(R u63 Z3025 63),(R Z6488 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u63 Z3243 63),Z6735,(R u65 Z28 65)⟩,⟨Z708,Z4104,Z7376,Z708⟩,⟨(R Z1471 u30 30),(R Z5021 u102 102),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2524 49),(R Z5816 u102 102),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z192 u84 84),Z3437,(R Z6861 u118 118),(R Z192 u84 84)⟩,⟨(R u22 (R u20 Z875 20) 22),Z4440,Z7675,(R u22 (R u20 Z875 20) 22)⟩,⟨Z1828,(R Z5179 u112 112),Z1828,Z1828⟩,⟨Z2687,Z6064,Z2687,Z2687⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3661,(R Z7014 u118 118),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1153 u24 24),(R Z4696 u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 Z2007 104),(R Z5551 u102 102),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2912,Z6223,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z545 79),Z3866,Z7215,(R u79 Z545 79)⟩,⟨(R Z1337 u94 94),(R Z4875 u102 102),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u108 (R u106 Z2283 106) 108),Z5706,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3086,(R (R (R Z6527 u30 30) u94 94) u118 118),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u127 Z3261 127),Z6761,(R u1 Z45 1)⟩,⟨(R u15 Z732 15),Z4160,(R (R Z7440 u30 30) u94 94),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5049,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2541,(R Z5869 u112 112),Z2541,Z2541⟩⟩,⟨⟨(R u65 Z238 65),Z3515,(R (R Z6906 u30 30) u94 94),(R u65 Z238 65)⟩,⟨Z960,Z4516,(R (R Z7708 u30 30) u94 94),Z960⟩,⟨(R u108 Z1859 108),(R Z5450 u112 112),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2739 113),Z6110,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3716,Z7050,(R u1 Z414 1)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z4748,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2096,Z5584,Z2096,Z2096⟩,⟨(R u113 Z2958 113),(R Z6287 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z591 u44 44),Z3894,(R (R Z7245 u30 30) u94 94),(R Z591 u44 44)⟩,⟨Z1381,Z4918,Z1381,Z1381⟩,⟨Z2331,(R Z5728 u112 112),Z2331,Z2331⟩,⟨(R u108 Z3114 108),(R Z6564 u118 118),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u127 Z3295 127),Z6790,(R u1 Z101 1)⟩,⟨(R u79 Z751 79),Z4332,Z7568,(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5113,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2577 113),(R (R Z5986 u30 30) u94 94),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z269,Z3572,Z6937,Z269⟩,⟨(R u20 Z990 20),(R Z4556 u102 102),Z7737,(R u20 Z990 20)⟩,⟨Z1896,(R Z5503 u112 112),Z1896,Z1896⟩,⟨(R u63 Z2808 63),Z6148,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z471,Z3762,(R (R Z7122 u30 30) u94 94),Z471⟩,⟨Z1264,Z4815,Z1264,Z1264⟩,⟨(R u106 Z2167 106),(R Z5617 u102 102),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z2998,Z6412,Z2998,Z2998⟩⟩,⟨⟨Z618,Z4000,Z7279,Z618⟩,⟨(R u20 Z1403 20),(R Z4975 u112 112),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2358,(R Z5759 u102 102),Z2358,Z2358⟩,⟨(R u127 Z3154 127),Z6619,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3225 u94 94) u118 118),Z6718,(R u1 Z12 1)⟩,⟨Z676,Z4068,(R (R Z7343 u30 30) u94 94),Z676⟩,⟨Z1436,Z5004,Z1436,Z1436⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5803 u102 102) u112 112),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨(R u20 Z155 20),Z3394,(R (R Z6838 u30 30) u94 94),(R u20 Z155 20)⟩,⟨(R u79 Z790 79),Z4392,(R (R Z7640 u30 30) u94 94),(R u79 Z790 79)⟩,⟨Z1789,Z5155,Z1789,Z1789⟩,⟨Z2655,Z6028,Z2655,Z2655⟩⟩,⟨⟨(R u79 Z335 79),Z3635,(R (R Z6991 u30 30) u94 94),(R u79 Z335 79)⟩,⟨(R u22 Z1086 22),(R Z4620 u102 102),Z7795,(R u22 Z1086 22)⟩,⟨(R Z1946 u40 40),Z5537,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R Z2880 u40 40),Z6199,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z506,Z3842,Z7180,Z506⟩,⟨(R Z1314 u30 30),Z4857,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u108 Z2217 108),(R Z5668 u112 112),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3049 127),(R (R Z6495 u30 30) u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 Z3249 127),Z6745,(R u65 Z32 65)⟩,⟨(R Z718 u94 94),Z4116,(R Z7395 u118 118),(R Z718 u94 94)⟩,⟨Z1493,(R Z5026 u102 102),Z1493,Z1493⟩,⟨(R u113 Z2528 113),(R Z5833 u112 112),(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3454,(R Z6879 u118 118),(R u1 Z200 1)⟩,⟨(R (R Z911 u84 84) u86 86),(R Z4456 u112 112),Z7686,(R (R Z911 u84 84) u86 86)⟩,⟨(R u104 Z1845 104),(R Z5187 u112 112),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2696 u84 84),Z6072,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R u104 Z383 104),Z3670,(R Z7025 u118 118),(R u104 Z383 104)⟩,⟨(R u88 Z1159 88),(R Z4712 u112 112),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u104 Z2062 104),(R Z5556 u102 102),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u49 Z2927 49),Z6230,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z556 79),Z3875,Z7224,(R u79 Z556 79)⟩,⟨Z1341,(R Z4899 u112 112),Z1341,Z1341⟩,⟨Z2295,Z5712,Z2295,Z2295⟩,⟨(R Z3095 u44 44),Z6535,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u63 Z3266 63),Z6767,(R u65 Z65 65)⟩,⟨(R u15 Z737 15),Z4180,Z7444,(R u15 Z737 15)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5053 u112 112),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u49 Z2545 49),Z5922,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z249,Z3536,Z6913,Z249⟩,⟨(R Z966 u84 84),Z4524,(R (R Z7719 u30 30) u94 94),(R Z966 u84 84)⟩,⟨(R u108 Z1864 108),Z5462,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z2750 u118 118),Z6123,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u65 Z434 65),Z3735,(R (R Z7071 u30 30) u94 94),(R u65 Z434 65)⟩,⟨Z1235,Z4757,Z1235,Z1235⟩,⟨(R Z2105 u42 42),(R Z5589 u102 102),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2969,(R (R Z6308 u30 30) u94 94),Z2969,Z2969⟩⟩,⟨⟨(R u108 Z600 108),Z3918,Z7249,(R u108 Z600 108)⟩,⟨Z1390,Z4956,Z1390,Z1390⟩,⟨Z2341,(R Z5743 u112 112),Z2341,Z2341⟩,⟨Z3124,Z6579,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3317,Z6815,(R u65 Z117 65)⟩,⟨(R u79 Z757 79),Z4350,(R (R Z7584 u30 30) u94 94),(R u79 Z757 79)⟩,⟨Z1712,Z5124,Z1712,Z1712⟩,⟨(R u49 Z2597 49),Z5991,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3579,Z6968,(R Z295 u102 102)⟩,⟨(R (R u20 Z996 20) u24 24),(R Z4573 u112 112),Z7744,(R (R u20 Z996 20) u24 24)⟩,⟨(R Z1918 u102 102),Z5507,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2820 63),(R Z6163 u118 118),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z482 u42 42),Z3767,(R (R Z7127 u30 30) u94 94),(R Z482 u42 42)⟩,⟨Z1283,(R Z4822 u112 112),Z1283,Z1283⟩,⟨(R u108 (R u106 Z2173 106) 108),(R Z5624 u102 102),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u106 Z3005 106),Z6448,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u15 Z622 15),Z4008,Z7289,(R u15 Z622 15)⟩,⟨Z1407,Z4980,Z1407,Z1407⟩,⟨Z2368,(R Z5775 u112 112),Z2368,Z2368⟩,⟨(R u127 Z3165 127),Z6659,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3229 u94 94) u118 118),Z6722,(R u65 Z20 65)⟩,⟨Z693,Z4080,(R (R Z7352 u30 30) u94 94),Z693⟩,⟨Z1443,Z5010,Z1443,Z1443⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z5808 u102 102),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩⟩,⟨⟨(R u20 Z160 20),Z3412,(R Z6846 u118 118),(R u20 Z160 20)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4412,Z7644,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1812,(R Z5160 u102 102),Z1812,Z1812⟩,⟨Z2664,Z6036,Z2664,Z2664⟩⟩,⟨⟨(R u79 Z344 79),Z3642,Z6998,(R u79 Z344 79)⟩,⟨(R (R u22 Z1099 22) u24 24),(R Z4636 u112 112),(R Z7813 u118 118),(R (R u22 Z1099 22) u24 24)⟩,⟨Z1989,Z5541,Z1989,Z1989⟩,⟨(R (R Z2884 u24 24) u40 40),Z6204,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z518 15),Z3854,Z7190,(R u15 Z518 15)⟩,⟨Z1322,Z4863,Z1322,Z1322⟩,⟨Z2241,(R (R Z5676 u102 102) u112 112),Z2241,Z2241⟩,⟨(R u127 Z3057 127),(R (R Z6503 u30 30) u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3253 127),Z6749,(R u1 Z37 1)⟩,⟨(R Z722 u94 94),Z4136,Z7413,(R Z722 u94 94)⟩,⟨(R Z1497 u94 94),(R Z5032 u112 112),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2532 113),(R Z5853 u112 112),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3460,Z6884,(R u1 Z213 1)⟩,⟨(R Z915 u86 86),Z4472,(R (R Z7691 u30 30) u94 94),(R Z915 u86 86)⟩,⟨(R u108 (R u104 Z1849 104) 108),Z5191,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨Z2700,Z6090,Z2700,Z2700⟩⟩,⟨⟨(R u104 Z392 104),Z3683,Z7035,(R u104 Z392 104)⟩,⟨Z1171,Z4732,Z1171,Z1171⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u112 112),Z5564,(R (R u104 (R Z2077 u102 102) 104) u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112)⟩,⟨(R u113 Z2940 113),Z6255,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z567,Z3879,Z7234,Z567⟩,⟨Z1364,Z4907,Z1364,Z1364⟩,⟨Z2314,Z5716,Z2314,Z2314⟩,⟨Z3101,Z6540,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u63 Z3270 63),Z6775,(R u65 Z69 65)⟩,⟨(R u79 Z743 79),Z4316,(R Z7459 u118 118),(R u79 Z743 79)⟩,⟨(R u88 Z1650 88),(R Z5093 u102 102),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2549 49),Z5962,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u22 Z257 22),Z3542,Z6917,(R u22 Z257 22)⟩,⟨(R u20 Z973 20),(R Z4538 u112 112),(R (R Z7727 u30 30) u94 94),(R u20 Z973 20)⟩,⟨Z1875,Z5471,Z1875,Z1875⟩,⟨Z2767,(R (R Z6128 u30 30) u94 94),Z2767,Z2767⟩⟩,⟨⟨(R u65 Z446 65),Z3742,Z7095,(R u65 Z446 65)⟩,⟨Z1247,Z4765,Z1247,Z1247⟩,⟨(R u106 Z2112 106),(R Z5599 u102 102),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z2986 u42 42),Z6328,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z605,Z3950,Z7261,Z605⟩,⟨Z1395,(R Z4962 u112 112),Z1395,Z1395⟩,⟨Z2345,(R Z5748 u112 112),Z2345,Z2345⟩,⟨(R u63 Z3136 63),Z6591,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3321,Z6819,(R u65 Z128 65)⟩,⟨(R u15 Z761 15),Z4358,Z7588,(R u15 Z761 15)⟩,⟨(R Z1737 u42 42),(R Z5134 u112 112),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2621 113),Z5999,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3595,Z6974,(R (R Z299 u86 86) u102 102)⟩,⟨(R u22 Z1027 22),Z4584,(R Z7757 u118 118),(R u22 Z1027 22)⟩,⟨Z1923,(R Z5517 u112 112),Z1923,Z1923⟩,⟨(R u127 Z2834 127),Z6172,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z486,Z3793,Z7134,Z486⟩,⟨Z1288,Z4827,Z1288,Z1288⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5643 u112 112),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3009,Z6459,Z3009,Z3009⟩⟩,⟨⟨(R u15 Z633 15),Z4028,Z7295,(R u15 Z633 15)⟩,⟨(R u20 Z1411 20),Z4986,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R Z2373 u42 42),(R Z5784 u112 112),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨Z3182,(R Z6668 u118 118),Z3182,Z3182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 Z3235 63),(R Z6729 u118 118),(R u65 Z24 65)⟩,⟨(R Z697 u30 30),Z4092,Z7361,(R Z697 u30 30)⟩,⟨Z1447,(R Z5017 u112 112),Z1447,Z1447⟩,⟨(R u49 Z2511 49),(R (R Z5812 u102 102) u112 112),(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3432,(R Z6854 u118 118),(R Z188 u84 84)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4424,Z7657,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1817,(R Z5164 u102 102),Z1817,Z1817⟩,⟨Z2668,Z6056,Z2668,Z2668⟩⟩,⟨⟨Z354,Z3649,Z7006,Z354⟩,⟨Z1141,(R Z4680 u112 112),(R Z7849 u118 118),Z1141⟩,⟨(R Z2001 u40 40),(R Z5547 u112 112),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6218,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u15 Z531 15),Z3861,Z7194,(R u15 Z531 15)⟩,⟨Z1329,(R Z4870 u102 102),Z1329,Z1329⟩,⟨(R u108 Z2276 108),Z5700,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3068,(R (R Z6519 u30 30) u94 94),Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 Z3257 127),Z6754,(R u1 Z41 1)⟩,⟨(R u15 Z728 15),Z4152,(R (R Z7423 u30 30) u94 94),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5045,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2536 113),(R Z5864 u112 112),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3508,Z6898,(R u65 Z227 65)⟩,⟨(R u20 Z924 20),(R Z4500 u112 112),(R (R Z7696 u30 30) u94 94),(R u20 Z924 20)⟩,⟨(R u108 Z1853 108),(R Z5427 u112 112),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u49 Z2712 49),Z6100,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3699,(R (R Z7042 u30 30) u94 94),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u88 Z1217 88),Z4741,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R (R u104 Z2081 104) u112 112),Z5580,(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R u113 Z2952 113),Z6271,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z587 u44 44),Z3883,(R (R Z7238 u30 30) u94 94),(R Z587 u44 44)⟩,⟨Z1371,(R Z4912 u102 102),Z1371,Z1371⟩,⟨Z2319,(R (R Z5721 u102 102) u112 112),Z2319,Z2319⟩,⟨Z3110,Z6556,Z3110,Z3110⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u63 Z3274 63),Z6781,(R u1 Z89 1)⟩,⟨(R u79 Z747 79),Z4324,Z7483,(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5105,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2570 113),Z5970,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u22 Z263 22),Z3560,Z6929,(R u22 Z263 22)⟩,⟨(R u20 Z980 20),Z4544,(R (R Z7731 u30 30) u94 94),(R u20 Z980 20)⟩,⟨Z1891,(R Z5479 u102 102),Z1891,Z1891⟩,⟨(R u22 Z2772 22),Z6136,(R u22 Z2772 22),(R u22 Z2772 22)⟩⟩,⟨⟨(R u65 Z452 65),Z3758,Z7115,(R u65 Z452 65)⟩,⟨Z1259,Z4802,Z1259,Z1259⟩,⟨(R u108 (R u106 Z2163 106) 108),Z5606,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R Z2991 u42 42),Z6348,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u108 Z609 108),Z3980,Z7268,(R u108 Z609 108)⟩,⟨(R u20 Z1399 20),Z4966,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2351,Z5752,Z2351,Z2351⟩,⟨(R u63 Z3140 63),Z6607,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨Z141,Z3326,(R Z6827 u118 118),Z141⟩,⟨(R u15 Z765 15),Z4366,Z7594,(R u15 Z765 15)⟩,⟨Z1765,Z5140,Z1765,Z1765⟩,⟨(R u113 Z2632 113),Z6008,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3615,Z6981,(R u15 Z308 15)⟩,⟨Z1063,(R Z4601 u102 102),Z7767,Z1063⟩,⟨Z1932,Z5522,Z1932,Z1932⟩,⟨(R u127 Z2846 127),Z6184,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z496,Z3823,Z7142,Z496⟩,⟨Z1296,Z4839,Z1296,Z1296⟩,⟨(R u106 Z2182 106),(R Z5649 u112 112),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3018,Z6480,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z647 79),(R Z4036 u112 112),Z7322,(R u79 Z647 79)⟩,⟨Z1421,Z4992,Z1421,Z1421⟩,⟨Z2384,Z5788,Z2384,Z2384⟩,⟨Z3198,Z6700,Z3198,Z3198⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3209,Z6714,(R u1 Z5 1)⟩,⟨(R u79 Z660 79),Z4052,Z7339,(R u79 Z660 79)⟩,⟨Z1430,Z5001,Z1430,Z1430⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5794 u102 102),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨Z150,Z3380,(R (R Z6835 u30 30) u94 94),Z150⟩,⟨(R u79 Z786 79),Z4380,(R (R Z7633 u30 30) u94 94),(R u79 Z786 79)⟩,⟨Z1786,Z5147,Z1786,Z1786⟩,⟨Z2645,(R Z6022 u118 118),Z2645,Z2645⟩⟩,⟨⟨(R u79 Z328 79),Z3620,(R (R Z6988 u30 30) u94 94),(R u79 Z328 79)⟩,⟨Z1075,(R (R Z4608 u102 102) u112 112),Z7791,Z1075⟩,⟨Z1943,Z5532,Z1943,Z1943⟩,⟨Z2855,Z6195,Z2855,Z2855⟩⟩,⟨⟨Z502,Z3830,Z7176,Z502⟩,⟨Z1304,Z4853,Z1304,Z1304⟩,⟨(R Z2212 u44 44),Z5660,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3036 63),Z6492,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u63 Z3244 63),(R (R Z6737 u30 30) u94 94),(R u65 Z29 65)⟩,⟨Z710,(R Z4106 u112 112),Z7385,Z710⟩,⟨Z1490,(R Z5023 u102 102),Z1490,Z1490⟩,⟨(R u113 Z2525 113),(R Z5824 u112 112),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3439,Z6862,(R Z193 u84 84)⟩,⟨(R u22 (R u20 Z876 20) 22),Z4448,Z7682,(R u22 (R u20 Z876 20) 22)⟩,⟨Z1834,(R Z5183 u112 112),Z1834,Z1834⟩,⟨Z2690,Z6067,Z2690,Z2690⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3665,Z7015,(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1154 u24 24),Z4704,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 Z2009 104),(R Z5553 u102 102),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2920 49),(R Z6226 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z550 79),Z3868,(R (R Z7216 u30 30) u94 94),(R u79 Z550 79)⟩,⟨Z1338,(R Z4890 u112 112),Z1338,Z1338⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z5708 u102 102),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R Z3092 u44 44),(R (R (R Z6528 u30 30) u94 94) u118 118),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u127 Z3263 127),(R Z6762 u118 118),(R u65 Z62 65)⟩,⟨(R u15 Z733 15),Z4168,(R (R Z7441 u30 30) u94 94),(R u15 Z733 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5050,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2542 49),(R Z5870 u112 112),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3525,Z6907,(R u65 Z239 65)⟩,⟨Z961,(R Z4518 u102 102),(R (R Z7709 u30 30) u94 94),Z961⟩,⟨(R u108 (R u104 Z1861 104) 108),Z5451,(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨(R u113 Z2743 113),Z6112,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3719,Z7053,(R u1 Z415 1)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4749,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2099,Z5585,Z2099,Z2099⟩,⟨Z2961,Z6298,Z2961,Z2961⟩⟩,⟨⟨Z593,Z3898,(R (R (R Z7246 u30 30) u94 94) u118 118),Z593⟩,⟨Z1382,Z4919,Z1382,Z1382⟩,⟨Z2338,Z5730,Z2338,Z2338⟩,⟨(R u108 Z3116 108),Z6568,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u127 Z3297 127),(R Z6791 u118 118),(R u1 Z104 1)⟩,⟨(R u79 Z752 79),(R Z4334 u102 102),(R (R Z7578 u30 30) u94 94),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5114,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2593 u118 118),(R (R Z5987 u30 30) u94 94),(R Z2593 u118 118),(R Z2593 u118 118)⟩⟩,⟨⟨Z275,Z3575,Z6943,Z275⟩,⟨(R (R u20 Z991 20) u24 24),Z4560,(R Z7739 u118 118),(R (R u20 Z991 20) u24 24)⟩,⟨Z1897,(R Z5504 u112 112),Z1897,Z1897⟩,⟨(R u63 Z2811 63),Z6155,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z473,Z3763,(R (R Z7124 u30 30) u94 94),Z473⟩,⟨Z1265,Z4816,Z1265,Z1265⟩,⟨(R u106 Z2168 106),(R (R Z5621 u102 102) u112 112),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3002,Z6420,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z619 15),Z4004,Z7280,(R u15 Z619 15)⟩,⟨Z1404,Z4976,Z1404,Z1404⟩,⟨Z2362,(R Z5760 u102 102),Z2362,Z2362⟩,⟨(R u127 Z3162 127),(R Z6623 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3226 u94 94),Z6719,(R u1 Z15 1)⟩,⟨Z682,Z4072,(R (R Z7349 u30 30) u94 94),Z682⟩,⟨Z1439,Z5007,Z1439,Z1439⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5804 u102 102),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R u20 Z157 20),Z3395,Z6840,(R u20 Z157 20)⟩,⟨(R u79 Z792 79),Z4400,(R (R (R Z7641 u30 30) u94 94) u118 118),(R u79 Z792 79)⟩,⟨Z1791,Z5156,Z1791,Z1791⟩,⟨(R u20 Z2656 20),Z6031,(R u20 Z2656 20),(R u20 Z2656 20)⟩⟩,⟨⟨(R u79 Z340 79),Z3637,Z6992,(R u79 Z340 79)⟩,⟨(R u22 Z1095 22),Z4628,(R Z7796 u118 118),(R u22 Z1095 22)⟩,⟨(R Z1948 u40 40),(R Z5538 u112 112),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2881 u24 24),Z6200,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z512,Z3847,Z7184,Z512⟩,⟨Z1316,Z4858,Z1316,Z1316⟩,⟨(R u108 Z2223 108),Z5669,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3050 127),(R (R Z6496 u30 30) u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u127 Z3250 127),(R Z6746 u118 118),(R u65 Z34 65)⟩,⟨Z719,Z4120,Z7396,Z719⟩,⟨(R Z1494 u94 94),(R Z5027 u102 102),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2529 113),(R Z5834 u112 112),(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3455,(R Z6881 u118 118),(R u1 Z201 1)⟩,⟨(R (R Z912 u84 84) u86 86),Z4460,(R Z7687 u118 118),(R (R Z912 u84 84) u86 86)⟩,⟨(R u108 Z1846 108),(R Z5188 u112 112),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2697 u84 84),Z6079,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R u88 Z385 88),Z3672,Z7031,(R u88 Z385 88)⟩,⟨(R u88 Z1161 88),(R Z4716 u112 112),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u104 Z2063 104),(R Z5557 u102 102),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u49 Z2929 49),Z6232,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z557 79),Z3876,(R (R Z7227 u30 30) u94 94),(R u79 Z557 79)⟩,⟨Z1343,(R Z4900 u112 112),Z1343,Z1343⟩,⟨Z2300,(R Z5713 u112 112),Z2300,Z2300⟩,⟨(R Z3096 u44 44),Z6536,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u63 Z3267 63),(R (R Z6768 u30 30) u94 94),(R u65 Z66 65)⟩,⟨(R u15 Z739 15),Z4184,Z7450,(R u15 Z739 15)⟩,⟨(R Z1629 u30 30),Z5054,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2546 49),Z5955,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u22 Z250 22),Z3538,Z6914,(R u22 Z250 22)⟩,⟨(R Z967 u84 84),Z4530,(R (R Z7720 u30 30) u94 94),(R Z967 u84 84)⟩,⟨Z1871,(R Z5464 u102 102),Z1871,Z1871⟩,⟨Z2761,Z6124,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z437 65),Z3737,Z7072,(R u65 Z437 65)⟩,⟨Z1236,Z4758,Z1236,Z1236⟩,⟨(R Z2107 u42 42),(R Z5594 u112 112),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2976,Z6312,Z2976,Z2976⟩⟩,⟨⟨(R u108 Z601 108),Z3922,Z7254,(R u108 Z601 108)⟩,⟨Z1392,(R Z4957 u102 102),Z1392,Z1392⟩,⟨Z2342,Z5744,Z2342,Z2342⟩,⟨(R u63 Z3125 63),Z6580,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3318,(R Z6816 u118 118),(R u65 Z118 65)⟩,⟨Z758,Z4352,(R (R Z7585 u30 30) u94 94),Z758⟩,⟨Z1724,Z5125,Z1724,Z1724⟩,⟨(R u49 Z2598 49),Z5992,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3589,(R Z6969 u118 118),(R (R Z296 u86 86) u102 102)⟩,⟨Z1023,(R Z4575 u112 112),Z7745,Z1023⟩,⟨(R Z1919 u102 102),Z5510,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2821 63),(R Z6164 u118 118),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R Z483 u42 42),Z3771,Z7128,(R Z483 u42 42)⟩,⟨Z1285,Z4823,Z1285,Z1285⟩,⟨(R u108 (R u106 Z2174 106) 108),(R Z5628 u112 112),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨Z3006,(R (R Z6452 u30 30) u94 94),Z3006,Z3006⟩⟩,⟨⟨(R u15 Z630 15),Z4012,(R Z7290 u118 118),(R u15 Z630 15)⟩,⟨(R u20 Z1408 20),Z4981,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R Z2369 u42 42),(R Z5779 u112 112),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u127 Z3166 127),Z6660,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z3232 63),Z6723,(R u65 Z21 65)⟩,⟨(R Z694 u30 30),Z4084,Z7353,(R Z694 u30 30)⟩,⟨(R Z1444 u84 84),Z5011,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R Z2477 u44 44),(R Z5809 u102 102),(R Z2477 u44 44),(R Z2477 u44 44)⟩⟩,⟨⟨(R u20 Z161 20),Z3417,Z6847,(R u20 Z161 20)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4413,Z7648,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1813,(R (R Z5161 u102 102) u112 112),Z1813,Z1813⟩,⟨(R u20 Z2665 20),Z6039,(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨(R u79 Z346 79),Z3644,(R Z6999 u118 118),(R u79 Z346 79)⟩,⟨(R (R (R u22 Z1100 22) u24 24) u30 30),Z4644,(R Z7815 u118 118),(R (R (R u22 Z1100 22) u24 24) u30 30)⟩,⟨Z1990,(R Z5542 u102 102),Z1990,Z1990⟩,⟨(R (R Z2885 u24 24) u40 40),Z6210,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z519 15),Z3858,(R (R Z7191 u30 30) u94 94),(R u15 Z519 15)⟩,⟨Z1323,(R Z4864 u112 112),Z1323,Z1323⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z5677 u102 102),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u127 Z3061 127),(R (R Z6504 u30 30) u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 Z3254 127),Z6751,(R u1 Z38 1)⟩,⟨(R Z723 u94 94),Z4140,Z7415,(R Z723 u94 94)⟩,⟨Z1499,Z5033,Z1499,Z1499⟩,⟨(R u113 Z2533 113),(R Z5857 u112 112),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3463,(R (R Z6890 u30 30) u94 94),(R u65 Z221 65)⟩,⟨Z917,Z4476,(R (R Z7693 u30 30) u94 94),Z917⟩,⟨(R u104 Z1850 104),Z5192,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u49 Z2701 49),Z6091,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u88 Z393 88),Z3684,(R Z7036 u118 118),(R u88 Z393 88)⟩,⟨Z1174,Z4733,Z1174,Z1174⟩,⟨(R (R u104 (R Z2078 u102 102) 104) u112 112),Z5575,(R (R u104 (R Z2078 u102 102) 104) u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112)⟩,⟨(R u113 Z2943 113),Z6256,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z576,Z3880,Z7235,Z576⟩,⟨Z1366,Z4908,Z1366,Z1366⟩,⟨Z2316,(R Z5717 u102 102),Z2316,Z2316⟩,⟨(R u108 Z3105 108),Z6547,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u63 Z3271 63),Z6776,(R u65 Z71 65)⟩,⟨(R u79 Z744 79),Z4318,(R Z7466 u118 118),(R u79 Z744 79)⟩,⟨(R u88 Z1652 88),(R Z5098 u112 112),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u49 Z2550 49),Z5963,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u22 Z259 22),Z3543,Z6919,(R u22 Z259 22)⟩,⟨(R u20 Z974 20),(R Z4539 u112 112),(R (R (R Z7728 u30 30) u94 94) u118 118),(R u20 Z974 20)⟩,⟨Z1879,(R Z5473 u102 102),Z1879,Z1879⟩,⟨(R u22 Z2768 22),Z6131,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u65 Z447 65),Z3745,(R (R Z7096 u30 30) u94 94),(R u65 Z447 65)⟩,⟨Z1248,Z4766,Z1248,Z1248⟩,⟨(R u106 Z2113 106),Z5603,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R Z2988 u42 42),Z6336,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u108 Z606 108),Z3954,Z7262,(R u108 Z606 108)⟩,⟨(R u20 Z1396 20),Z4963,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2347,(R Z5749 u112 112),Z2347,Z2347⟩,⟨(R u63 Z3137 63),(R Z6594 u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3323,Z6820,(R u65 Z129 65)⟩,⟨(R u15 Z762 15),Z4360,Z7589,(R u15 Z762 15)⟩,⟨(R u106 Z1752 106),Z5135,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2622 113),Z6000,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z300,Z3596,Z6978,Z300⟩,⟨(R u22 Z1031 22),Z4588,Z7763,(R u22 Z1031 22)⟩,⟨Z1929,Z5518,Z1929,Z1929⟩,⟨(R u127 Z2837 127),Z6174,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u106 Z489 106),Z3794,(R Z7135 u118 118),(R u106 Z489 106)⟩,⟨Z1290,(R Z4829 u102 102),Z1290,Z1290⟩,⟨(R u108 (R u106 Z2178 106) 108),Z5644,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u106 Z3010 106),Z6460,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u15 Z634 15),Z4032,(R (R Z7296 u30 30) u94 94),(R u15 Z634 15)⟩,⟨(R u20 Z1412 20),(R Z4987 u112 112),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R Z2374 u42 42),(R Z5785 u112 112),(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨Z3188,Z6672,Z3188,Z3188⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z3237 63),Z6730,(R u65 Z25 65)⟩,⟨Z702,Z4097,Z7367,Z702⟩,⟨Z1464,Z5018,Z1464,Z1464⟩,⟨(R u49 Z2514 49),(R (R Z5813 u102 102) u112 112),(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨Z189,Z3433,Z6855,Z189⟩,⟨(R u113 (R u65 Z856 65) 113),Z4426,(R Z7658 u118 118),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1818,(R Z5168 u112 112),Z1818,Z1818⟩,⟨Z2678,(R (R Z6059 u30 30) u94 94),Z2678,Z2678⟩⟩,⟨⟨(R Z374 u24 24),Z3654,(R Z7007 u118 118),(R Z374 u24 24)⟩,⟨Z1148,Z4684,(R Z7851 u118 118),Z1148⟩,⟨(R Z2002 u40 40),Z5548,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u104 Z2902 104),Z6219,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u79 Z539 79),Z3862,Z7196,(R u79 Z539 79)⟩,⟨Z1334,(R (R Z4872 u102 102) u112 112),Z1334,Z1334⟩,⟨(R u108 Z2277 108),(R Z5702 u112 112),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3071,(R (R Z6520 u30 30) u94 94),Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 Z3258 127),Z6755,(R u1 Z42 1)⟩,⟨(R u15 Z729 15),(R Z4153 u102 102),(R Z7432 u118 118),(R u15 Z729 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5046,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2537 113),(R Z5865 u112 112),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3510,(R Z6899 u118 118),(R u65 Z232 65)⟩,⟨(R u20 Z925 20),Z4508,(R (R Z7702 u30 30) u94 94),(R u20 Z925 20)⟩,⟨(R u108 (R u104 Z1855 104) 108),Z5429,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R u49 Z2713 49),Z6103,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z406,Z3701,Z7045,Z406⟩,⟨(R u88 Z1218 88),(R Z4742 u102 102),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u112 112),(R Z5581 u112 112),(R (R u104 (R Z2082 u102 102) 104) u112 112),(R (R u104 (R Z2082 u102 102) 104) u112 112)⟩,⟨(R u113 Z2953 113),Z6279,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z588 u44 44),Z3884,(R (R Z7240 u30 30) u94 94),(R Z588 u44 44)⟩,⟨Z1375,Z4915,Z1375,Z1375⟩,⟨Z2326,(R Z5722 u102 102),Z2326,Z2326⟩,⟨(R u108 Z3111 108),Z6558,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u127 Z3291 127),(R (R Z6782 u30 30) u94 94),(R u1 Z91 1)⟩,⟨(R u79 Z748 79),Z4326,Z7485,(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5106 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2571 113),Z5983,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨Z265,Z3561,Z6934,Z265⟩,⟨(R u20 Z984 20),Z4546,(R (R (R Z7732 u30 30) u94 94) u118 118),(R u20 Z984 20)⟩,⟨Z1892,(R Z5484 u112 112),Z1892,Z1892⟩,⟨(R u22 Z2773 22),Z6139,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨Z459,Z3759,(R (R Z7118 u30 30) u94 94),Z459⟩,⟨Z1260,(R Z4804 u102 102),Z1260,Z1260⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5608 u102 102),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z2992,Z6404,Z2992,Z2992⟩⟩,⟨⟨(R u108 Z610 108),Z3990,Z7269,(R u108 Z610 108)⟩,⟨Z1400,Z4968,Z1400,Z1400⟩,⟨Z2352,(R Z5756 u102 102),Z2352,Z2352⟩,⟨(R u127 Z3151 127),Z6608,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨Z146,Z3327,(R (R Z6829 u30 30) u94 94),Z146⟩,⟨(R u15 Z766 15),Z4368,Z7596,(R u15 Z766 15)⟩,⟨Z1770,Z5143,Z1770,Z1770⟩,⟨(R u113 Z2633 113),Z6014,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3616,(R (R Z6982 u30 30) u94 94),(R u15 Z309 15)⟩,⟨(R Z1070 u86 86),(R Z4604 u102 102),(R Z7768 u118 118),(R Z1070 u86 86)⟩,⟨Z1933,(R Z5523 u102 102),Z1933,Z1933⟩,⟨(R u127 Z2847 127),Z6186,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z497,Z3826,(R Z7150 u118 118),Z497⟩,⟨Z1297,(R Z4845 u112 112),Z1297,Z1297⟩,⟨(R u106 Z2187 106),Z5650,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u63 Z3019 63),Z6482,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4040,Z7329,(R u79 Z648 79)⟩,⟨Z1423,(R Z4993 u102 102),Z1423,Z1423⟩,⟨(R u106 Z2393 106),(R Z5790 u102 102),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R Z3199 u30 30),(R Z6702 u118 118),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3215,Z6715,(R u1 Z6 1)⟩,⟨Z669,Z4062,Z7340,Z669⟩,⟨Z1432,Z5002,Z1432,Z1432⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5795 u102 102),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨(R u20 Z151 20),Z3392,(R (R Z6836 u30 30) u94 94),(R u20 Z151 20)⟩,⟨(R u79 Z787 79),Z4384,(R (R Z7634 u30 30) u94 94),(R u79 Z787 79)⟩,⟨Z1787,(R Z5148 u102 102),Z1787,Z1787⟩,⟨Z2647,(R Z6023 u118 118),Z2647,Z2647⟩⟩,⟨⟨(R u79 Z331 79),Z3632,(R (R Z6989 u30 30) u94 94),(R u79 Z331 79)⟩,⟨(R u22 Z1082 22),(R Z4616 u102 102),(R Z7792 u118 118),(R u22 Z1082 22)⟩,⟨Z1944,(R Z5533 u102 102),Z1944,Z1944⟩,⟨Z2859,Z6196,Z2859,Z2859⟩⟩,⟨⟨(R u106 Z503 106),Z3831,(R (R Z7177 u30 30) u94 94),(R u106 Z503 106)⟩,⟨Z1308,Z4854,Z1308,Z1308⟩,⟨(R Z2214 u44 44),Z5661,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3037 63),(R (R Z6493 u30 30) u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u63 Z3247 63),Z6738,(R u65 Z30 65)⟩,⟨Z712,(R Z4108 u112 112),Z7387,Z712⟩,⟨Z1491,(R Z5024 u102 102),Z1491,Z1491⟩,⟨(R u113 Z2526 113),(R Z5828 u112 112),(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨Z194,Z3451,Z6871,Z194⟩,⟨(R u22 (R u20 Z877 20) 22),Z4452,(R Z7683 u118 118),(R u22 (R u20 Z877 20) 22)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5185,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2694,Z6068,Z2694,Z2694⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3666,Z7023,(R (R Z379 u24 24) u40 40)⟩,⟨(R u88 Z1156 88),Z4708,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u104 Z2010 104),(R Z5554 u102 102),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2921 49),(R Z6227 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z551 79),Z3873,Z7217,(R u79 Z551 79)⟩,⟨(R Z1339 u94 94),(R Z4894 u112 112),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u108 Z2288 108),Z5709,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3093,(R (R Z6531 u30 30) u94 94),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3264,Z6763,(R u65 Z63 65)⟩,⟨(R u15 Z735 15),Z4172,(R (R (R Z7442 u30 30) u94 94) u118 118),(R u15 Z735 15)⟩,⟨Z1606,(R Z5051 u112 112),Z1606,Z1606⟩,⟨(R u49 Z2543 49),(R Z5871 u112 112),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z244,Z3528,Z6908,Z244⟩,⟨(R Z964 u84 84),(R Z4520 u102 102),(R (R (R Z7710 u30 30) u94 94) u118 118),(R Z964 u84 84)⟩,⟨(R u108 (R u104 Z1862 104) 108),(R Z5455 u102 102),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u113 Z2744 113),Z6119,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3722,(R (R Z7057 u30 30) u94 94),(R u1 Z421 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4750,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2102,Z5586,Z2102,Z2102⟩,⟨Z2965,Z6304,Z2965,Z2965⟩⟩,⟨⟨(R u108 Z595 108),Z3902,(R (R Z7247 u30 30) u94 94),(R u108 Z595 108)⟩,⟨Z1388,Z4920,Z1388,Z1388⟩,⟨Z2339,Z5731,Z2339,Z2339⟩,⟨(R u108 Z3117 108),Z6571,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u127 Z3299 127),(R (R Z6807 u30 30) u94 94),(R u65 Z115 65)⟩,⟨(R u79 Z753 79),(R Z4336 u102 102),(R (R Z7580 u30 30) u94 94),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5116,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2594,(R (R Z5988 u30 30) u94 94),Z2594,Z2594⟩⟩,⟨⟨Z284,Z3577,(R (R Z6960 u30 30) u94 94),Z284⟩,⟨(R (R u20 Z992 20) u24 24),Z4568,Z7740,(R (R u20 Z992 20) u24 24)⟩,⟨Z1911,(R Z5505 u112 112),Z1911,Z1911⟩,⟨(R u63 Z2814 63),Z6156,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z480,Z3764,(R (R Z7125 u30 30) u94 94),Z480⟩,⟨Z1268,(R Z4817 u102 102),Z1268,Z1268⟩,⟨(R u106 Z2170 106),(R Z5622 u102 102),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u106 Z3003 106),Z6428,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u15 Z620 15),Z4006,Z7282,(R u15 Z620 15)⟩,⟨(R u20 Z1405 20),Z4977,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2363,Z5763,Z2363,Z2363⟩,⟨(R u127 Z3163 127),(R Z6624 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3227 u94 94) u118 118),(R (R Z6720 u30 30) u94 94),(R u1 Z18 1)⟩,⟨Z689,Z4076,(R (R Z7350 u30 30) u94 94),Z689⟩,⟨(R Z1441 u84 84),(R Z5008 u112 112),(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5806 u102 102),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R u20 Z158 20),Z3397,Z6844,(R u20 Z158 20)⟩,⟨(R Z810 u112 112),Z4404,(R (R Z7642 u30 30) u94 94),(R Z810 u112 112)⟩,⟨Z1796,(R Z5157 u102 102),Z1796,Z1796⟩,⟨Z2661,Z6032,Z2661,Z2661⟩⟩,⟨⟨(R u79 Z341 79),Z3639,Z6993,(R u79 Z341 79)⟩,⟨(R (R (R u22 Z1097 22) u24 24) u30 30),Z4632,(R Z7806 u118 118),(R (R (R u22 Z1097 22) u24 24) u30 30)⟩,⟨(R Z1950 u40 40),Z5539,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6202,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z513 15),Z3848,Z7185,(R u15 Z513 15)⟩,⟨Z1317,(R Z4859 u102 102),Z1317,Z1317⟩,⟨(R u108 Z2224 108),Z5670,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3051 127),(R (R Z6499 u30 30) u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩⟩,⟨⟨⟨Z35,(R u127 Z3251 127),Z6747,Z35⟩,⟨(R Z720 u94 94),Z4130,(R Z7397 u118 118),(R Z720 u94 94)⟩,⟨(R Z1495 u94 94),(R Z5028 u102 102),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2530 113),Z5835,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3456,Z6882,(R u1 Z206 1)⟩,⟨(R (R Z913 u84 84) u86 86),Z4464,(R (R Z7688 u30 30) u94 94),(R (R Z913 u84 84) u86 86)⟩,⟨Z1847,(R Z5189 u112 112),Z1847,Z1847⟩,⟨(R Z2698 u84 84),Z6080,(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3680,(R Z7032 u118 118),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u88 Z1162 88),(R Z4720 u112 112),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u104 Z2066 104),(R Z5558 u102 102),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u49 Z2930 49),(R (R Z6250 u30 30) u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z562,Z3877,Z7230,Z562⟩,⟨Z1362,Z4903,Z1362,Z1362⟩,⟨Z2301,Z5714,Z2301,Z2301⟩,⟨(R Z3097 u44 44),Z6537,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u63 Z3268 63),Z6769,(R u65 Z67 65)⟩,⟨(R u15 Z741 15),Z4188,(R Z7451 u118 118),(R u15 Z741 15)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5055,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2547 49),Z5959,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u22 Z255 22),Z3539,(R Z6915 u118 118),(R u22 Z255 22)⟩,⟨Z969,Z4536,(R (R (R Z7721 u30 30) u94 94) u118 118),Z969⟩,⟨Z1873,(R Z5469 u112 112),Z1873,Z1873⟩,⟨(R u22 Z2762 22),(R (R Z6125 u30 30) u94 94),(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R u65 Z440 65),Z3739,Z7078,(R u65 Z440 65)⟩,⟨Z1238,(R Z4759 u102 102),Z1238,Z1238⟩,⟨(R Z2108 u42 42),Z5595,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2978,Z6314,Z2978,Z2978⟩⟩,⟨⟨Z602,Z3934,(R Z7255 u118 118),Z602⟩,⟨Z1393,Z4958,Z1393,Z1393⟩,⟨Z2343,Z5746,Z2343,Z2343⟩,⟨(R u63 Z3127 63),Z6587,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3319,Z6817,(R u65 Z126 65)⟩,⟨(R u15 Z759 15),(R Z4354 u112 112),(R (R (R Z7586 u30 30) u94 94) u118 118),(R u15 Z759 15)⟩,⟨Z1735,Z5127,Z1735,Z1735⟩,⟨(R u49 Z2607 49),Z5994,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3591,(R (R Z6971 u30 30) u94 94),(R (R Z297 u86 86) u102 102)⟩,⟨(R u22 Z1025 22),(R Z4576 u112 112),(R Z7746 u118 118),(R u22 Z1025 22)⟩,⟨(R Z1920 u102 102),Z5511,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2826 63),Z6168,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z484 u42 42),Z3773,Z7129,(R Z484 u42 42)⟩,⟨Z1286,Z4824,Z1286,Z1286⟩,⟨(R u108 (R u106 Z2175 106) 108),Z5629,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u106 Z3007 106),Z6455,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4016 u102 102),Z7291,(R u15 Z631 15)⟩,⟨(R u20 Z1409 20),(R Z4982 u102 102),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R Z2370 u42 42),Z5781,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3175,Z6663,Z3175,Z3175⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u63 Z3233 63),Z6727,(R u65 Z22 65)⟩,⟨(R Z695 u30 30),(R Z4086 u102 102),Z7354,(R Z695 u30 30)⟩,⟨(R Z1445 u84 84),(R Z5012 u102 102),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R Z2478 u40 40),(R Z5810 u102 102),(R Z2478 u40 40),(R Z2478 u40 40)⟩⟩,⟨⟨Z163,Z3418,Z6852,Z163⟩,⟨(R u49 (R u1 Z831 1) 49),Z4415,Z7649,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1814,(R Z5162 u102 102),Z1814,Z1814⟩,⟨(R u20 Z2666 20),Z6044,(R u20 Z2666 20),(R u20 Z2666 20)⟩⟩,⟨⟨Z349,Z3645,Z7000,Z349⟩,⟨(R (R (R u22 Z1102 22) u24 24) u30 30),Z4648,Z7816,(R (R (R u22 Z1102 22) u24 24) u30 30)⟩,⟨(R Z1998 u40 40),Z5545,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u104 Z2891 104),Z6211,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u15 Z524 15),Z3859,Z7192,(R u15 Z524 15)⟩,⟨Z1324,Z4866,Z1324,Z1324⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z5683 u112 112),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u127 Z3062 127),(R (R Z6511 u30 30) u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3255 127),Z6752,(R u1 Z39 1)⟩,⟨(R u15 Z726 15),Z4144,Z7417,(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5034,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2534 113),(R Z5859 u112 112),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3465,Z6891,(R u65 Z225 65)⟩,⟨(R u20 Z922 20),(R Z4480 u102 102),(R (R Z7694 u30 30) u94 94),(R u20 Z922 20)⟩,⟨(R u104 Z1851 104),Z5421,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u49 Z2706 49),(R Z6095 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3686,Z7037,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1181,Z4737,Z1181,Z1181⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z5577 u112 112),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u113 Z2946 113),Z6263,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z579,Z3881,(R Z7236 u118 118),Z579⟩,⟨Z1369,Z4910,Z1369,Z1369⟩,⟨Z2317,(R Z5719 u102 102),Z2317,Z2317⟩,⟨(R u108 Z3107 108),Z6548,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩⟩,⟨⟨⟨Z87,(R u63 Z3272 63),(R Z6777 u118 118),Z87⟩,⟨(R u79 Z745 79),Z4320,Z7467,(R u79 Z745 79)⟩,⟨(R Z1655 u94 94),Z5101,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2551 49),Z5964,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u22 Z261 22),Z3553,Z6920,(R u22 Z261 22)⟩,⟨(R u20 Z978 20),(R Z4540 u112 112),(R (R Z7729 u30 30) u94 94),(R u20 Z978 20)⟩,⟨Z1880,(R (R Z5477 u102 102) u112 112),Z1880,Z1880⟩,⟨(R u22 Z2769 22),Z6132,(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u65 Z449 65),Z3746,Z7104,(R u65 Z449 65)⟩,⟨Z1251,Z4767,Z1251,Z1251⟩,⟨(R u106 Z2115 106),(R Z5604 u112 112),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z2989 u42 42),(R Z6343 u118 118),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u108 Z607 108),Z3970,(R Z7263 u118 118),(R u108 Z607 108)⟩,⟨Z1397,Z4964,Z1397,Z1397⟩,⟨Z2348,Z5750,Z2348,Z2348⟩,⟨(R u63 Z3138 63),(R Z6595 u118 118),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3324,Z6825,(R u65 Z130 65)⟩,⟨(R u15 Z763 15),Z4362,Z7591,(R u15 Z763 15)⟩,⟨(R u106 Z1753 106),Z5138,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2623 113),Z6006,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3613,Z6979,(R u15 Z302 15)⟩,⟨(R u22 Z1032 22),(R Z4592 u102 102),(R Z7764 u118 118),(R u22 Z1032 22)⟩,⟨Z1930,Z5519,Z1930,Z1930⟩,⟨(R u127 Z2840 127),Z6176,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z491,Z3810,Z7137,Z491⟩,⟨Z1291,(R Z4834 u112 112),Z1291,Z1291⟩,⟨(R u106 Z2179 106),(R Z5647 u112 112),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u106 Z3011 106),Z6464,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4033 u112 112),Z7304,(R u79 Z645 79)⟩,⟨Z1413,Z4988,Z1413,Z1413⟩,⟨(R u106 Z2380 106),Z5786,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3189,Z6691,Z3189,Z3189⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u63 Z3238 63),Z6731,(R u65 Z26 65)⟩,⟨Z704,Z4098,Z7374,Z704⟩,⟨Z1465,Z5019,Z1465,Z1465⟩,⟨(R u49 Z2515 49),(R Z5814 u102 102),(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3434,Z6859,(R Z190 u84 84)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4432,Z7663,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1821,Z5171,Z1821,Z1821⟩,⟨Z2681,(R (R Z6060 u30 30) u94 94),Z2681,Z2681⟩⟩,⟨⟨(R Z375 u40 40),Z3656,Z7012,(R Z375 u40 40)⟩,⟨(R Z1150 u24 24),Z4688,(R Z7852 u118 118),(R Z1150 u24 24)⟩,⟨(R u104 Z2004 104),Z5549,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6220,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u79 Z543 79),Z3863,Z7198,(R u79 Z543 79)⟩,⟨(R Z1335 u94 94),(R Z4873 u102 102),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u108 Z2278 108),(R Z5703 u112 112),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3073,(R (R Z6524 u30 30) u94 94),Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u127 Z3259 127),Z6756,(R u1 Z43 1)⟩,⟨(R u15 Z730 15),(R Z4154 u102 102),Z7433,(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5047 u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2538 113),Z5867,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3512,Z6901,(R u65 Z233 65)⟩,⟨(R u20 Z926 20),Z4512,(R (R (R Z7703 u30 30) u94 94) u118 118),(R u20 Z926 20)⟩,⟨(R u104 Z1856 104),(R Z5439 u112 112),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u49 Z2719 49),Z6104,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3703,Z7047,(R u1 Z408 1)⟩,⟨(R u88 Z1228 88),Z4746,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2083,(R Z5582 u112 112),Z2083,Z2083⟩,⟨(R u113 Z2955 113),Z6280,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z589 u44 44),Z3885,(R (R Z7242 u30 30) u94 94),(R Z589 u44 44)⟩,⟨Z1376,Z4916,Z1376,Z1376⟩,⟨Z2329,(R Z5723 u102 102),Z2329,Z2329⟩,⟨Z3112,Z6559,Z3112,Z3112⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u127 Z3292 127),Z6783,(R u1 Z92 1)⟩,⟨(R u79 Z749 79),Z4328,(R Z7486 u118 118),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5111 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2575 113),Z5984,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u22 Z266 22),Z3564,(R (R Z6935 u30 30) u94 94),(R u22 Z266 22)⟩,⟨(R u20 Z985 20),Z4548,Z7733,(R u20 Z985 20)⟩,⟨Z1893,Z5486,Z1893,Z1893⟩,⟨Z2774,Z6140,Z2774,Z2774⟩⟩,⟨⟨Z460,Z3760,(R (R Z7119 u30 30) u94 94),Z460⟩,⟨Z1261,Z4813,Z1261,Z1261⟩,⟨(R u108 (R u106 Z2165 106) 108),Z5614,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z2995,(R (R Z6406 u30 30) u94 94),Z2995,Z2995⟩⟩,⟨⟨(R u108 Z611 108),Z3992,(R Z7270 u118 118),(R u108 Z611 108)⟩,⟨Z1401,Z4969,Z1401,Z1401⟩,⟨Z2356,(R (R Z5757 u102 102) u112 112),Z2356,Z2356⟩,⟨(R u127 Z3152 127),Z6615,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3352,(R (R Z6830 u30 30) u94 94),(R u20 Z147 20)⟩,⟨(R u15 Z767 15),Z4372,(R Z7610 u118 118),(R u15 Z767 15)⟩,⟨Z1773,(R Z5144 u112 112),Z1773,Z1773⟩,⟨(R u113 Z2634 113),Z6015,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3617,(R (R Z6983 u30 30) u94 94),(R u15 Z315 15)⟩,⟨(R Z1071 u86 86),(R (R Z4605 u102 102) u112 112),Z7770,(R Z1071 u86 86)⟩,⟨Z1934,(R Z5528 u112 112),Z1934,Z1934⟩,⟨(R u127 Z2849 127),Z6188,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u106 Z498 106),Z3827,(R Z7170 u118 118),(R u106 Z498 106)⟩,⟨Z1298,Z4849,Z1298,Z1298⟩,⟨Z2189,Z5651,Z2189,Z2189⟩,⟨(R u63 Z3023 63),Z6483,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4044,(R (R Z7332 u30 30) u94 94),(R u79 Z657 79)⟩,⟨Z1424,(R Z4998 u112 112),Z1424,Z1424⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z5791 u102 102),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R Z3200 u30 30),(R Z6703 u118 118),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37460 ok37460)
