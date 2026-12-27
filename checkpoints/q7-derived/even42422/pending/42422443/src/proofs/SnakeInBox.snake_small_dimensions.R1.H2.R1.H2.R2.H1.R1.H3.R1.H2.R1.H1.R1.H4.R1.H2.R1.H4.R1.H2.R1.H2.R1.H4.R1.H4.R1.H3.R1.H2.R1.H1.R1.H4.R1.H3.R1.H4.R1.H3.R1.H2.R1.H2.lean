import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s10640 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 7315693637) (lf 1135039060579942512) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 2105583) (lf 105014366879780) (lf 88859811084653856798556166)) (node (lf 16980074653) (lf 3482023) (lf 4563861524) (lf 16980074653)) (node (lf 7583965201) (lf 981880387217866798) (lf 134148203790404) (lf 7583965201))) (node (node (lf 13624500363) (lf 16175194319) (lf 1080959575597105192) (lf 13624500363)) (node (lf 26941189349415) (lf 3219847) (lf 105015306715186) (lf 26941189349415)) (node (lf 96718788228421268019740704) (lf 3506559) (lf 801730898994544676) (lf 96718788228421268019740704)) (node (lf 8191345281055680184474) (lf 107214866661434) (lf 134148204101700) (lf 8191345281055680184474))) (node (node (lf 1269787) (lf 16309182643) (lf 1135039055815114792) (lf 1269787)) (node (lf 837769598262853778) (lf 3359031) (lf 1098955282677137420) (lf 837769598262853778)) (node (lf 7315529803) (lf 131954482479120) (lf 97860293378096) (lf 7315529803)) (node (lf 68725987057693) (lf 1080971125838446656) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 122058542629006) (lf 8389615707) (lf 122604942622732) (lf 122058542629006)) (node (lf 1107989974220161190) (lf 3408215) (lf 9002920912068589207564) (lf 1107989974220161190)) (node (lf 7315431437) (lf 107212853674012) (lf 134148203872304) (lf 7315431437)) (node (lf 12986944728738600452128) (lf 13087211604) (lf 12986944728738600452128) (lf 12986944728738600452128)))) (node (node (node (lf 1597587) (lf 7047274567) (lf 6442778640) (lf 1597587)) (node (lf 57727112241189) (lf 1958079) (lf 105014367191076) (lf 57727112241189)) (node (lf 2072733) (lf 3449251) (lf 134148203773972) (lf 2072733)) (node (lf 102158438020455122562727954) (lf 1080971124630487086) (lf 111057922768964) (lf 102158438020455122562727954))) (node (node (lf 3154255887) (lf 62129722499121) (lf 102262634922024) (lf 3154255887)) (node (lf 35737416622121) (lf 3457297) (lf 12818645060) (lf 35737416622121)) (node (lf 680003) (lf 107214866432016) (lf 90165322743844) (lf 680003)) (node (lf 1810525) (lf 107214866939962) (lf 8117513259410799607882) (lf 1810525))) (node (node (lf 14698127515) (lf 8389566549) (lf 8855274920576303972398) (lf 14698127515)) (node (lf 3825623077) (lf 3350935) (lf 76970377805836) (lf 3825623077)) (node (lf 5033730061) (lf 138551552344080) (lf 134148203675696) (lf 5033730061)) (node (lf 139103053766813) (lf 1135014321366990912) (lf 139103053766813) (lf 139103053766813))) (node (node (lf 4362346513) (lf 16846119099) (lf 105015306240020) (lf 4362346513)) (node (lf 66524816023607) (lf 3318163) (lf 8117513225325939146764) (lf 66524816023607)) (node (lf 100949364644900102929465358) (lf 105564055535656) (lf 1098999263142838320) (lf 100949364644900102929465358)) (node (lf 106994141370981130044981282) (lf 13087211606) (lf 106994141370981130044981282) (lf 106994141370981130044981282)))) (node (node (node (lf 4765048839) (lf 7315742763) (lf 1080959575597105168) (lf 4765048839)) (node (lf 57728185999397) (lf 8658034801) (lf 1098983323579875366) (lf 57728185999397)) (node (lf 516151) (lf 3375485) (lf 134148203872276) (lf 516151)) (node (lf 51132995510293) (lf 878304194132918326) (lf 6979977284) (lf 51132995510293))) (node (node (lf 10035389081661512728588) (lf 1974510) (lf 131948912214056) (lf 10035389081661512728588)) (node (lf 62126769446959) (lf 3522845) (lf 122609103142986) (lf 62126769446959)) (node (lf 5704818693) (lf 113262784528400) (lf 990882084149657636) (lf 5704818693)) (node (lf 6241869909) (lf 107215269298240) (lf 1098989367538319434) (lf 6241869909))) (node (node (lf 10478164982626875818004) (lf 16443654372) (lf 131949449314400) (lf 10478164982626875818004)) (node (lf 7852154917) (lf 3547567) (lf 76971183210508) (lf 7852154917)) (node (lf 6241787973) (lf 878301993364799516) (lf 120952453627952) (lf 6241787973)) (node (lf 16913244316) (lf 113260637192270) (lf 16913244316) (lf 16913244316))) (node (node (lf 319523) (lf 14020102025499227553884) (lf 12818677780) (lf 319523)) (node (lf 66524816023593) (lf 3473761) (lf 1098955282677858316) (lf 66524816023593)) (node (lf 6510223439) (lf 13087211560) (lf 4698177592) (lf 6510223439)) (node (lf 1876131) (lf 119859854639194) (lf 1876131) (lf 1876131)))) (node (node (node (lf 10403029131) (lf 8389533805) (lf 131949449314320) (lf 10403029131)) (node (lf 1400973) (lf 8657969217) (lf 12818677808) (lf 1400973)) (node (lf 1564855) (lf 3539325) (lf 90163711967268) (lf 1564855)) (node (lf 1794139) (lf 864793393975787578) (lf 115455969345604) (lf 1794139))) (node (node (lf 5570453523) (lf 1990771) (lf 1080983764853276712) (lf 5570453523)) (node (lf 62125695639569) (lf 3195173) (lf 14966161488) (lf 62125695639569)) (node (lf 1053955576127045770) (lf 119859854393360) (lf 91264834207782) (lf 1053955576127045770)) (node (lf 68725987057749) (lf 981891934036115520) (lf 134148204101712) (lf 68725987057749))) (node (node (lf 270351) (lf 66528306077753) (lf 860285394758287372) (lf 270351)) (node (lf 31339772796967) (lf 3408207) (lf 1098955282677530636) (lf 31339772796967)) (node (lf 6241787917) (lf 107212853379100) (lf 111057922768944) (lf 6241787917)) (node (lf 778319) (lf 1135020368882270286) (lf 778319) (lf 778319))) (node (node (lf 1400995) (lf 1007727) (lf 105014366699556) (lf 1400995)) (node (lf 1581243) (lf 3162467) (lf 115454224236564) (lf 1581243)) (node (lf 53331750412305) (lf 864786796906020910) (lf 5369282616) (lf 53331750412305)) (node (lf 1990851) (lf 13087211616) (lf 1990851) (lf 1990851))))) (node (node (node (node (lf 1204363) (lf 7852564549) (lf 138551552344184) (lf 1204363)) (node (lf 100067236438178) (lf 2105535) (lf 909832139095752740) (lf 100067236438178)) (node (lf 1581213) (lf 3506545) (lf 5369167892) (lf 1581213)) (node (lf 62128917192721) (lf 981891932828155950) (lf 111056043720772) (lf 62128917192721))) (node (node (lf 1155085) (lf 16175194287) (lf 864791188308672552) (lf 1155085)) (node (lf 855780147877691534) (lf 3293443) (lf 1098983324385181746) (lf 855780147877691534)) (node (lf 17181450430) (lf 107212852920336) (lf 90164517339172) (lf 17181450430)) (node (lf 9224371956933029675162) (lf 981891933633462330) (lf 1098999263142838342) (lf 9224371956933029675162))) (node (node (lf 3959660571) (lf 68727597867093) (lf 138546787581992) (lf 3959660571)) (node (lf 1089973376620322978) (lf 3506487) (lf 76970377740300) (lf 1089973376620322978)) (node (lf 5436432397) (lf 10939727888) (lf 990889780730806320) (lf 5436432397)) (node (lf 8389369941) (lf 105564055994432) (lf 8389369941) (lf 8389369941))) (node (node (lf 2214830097) (lf 8389615675) (lf 105014366601236) (lf 2214830097)) (node (lf 4362543159) (lf 3359067) (lf 990868890010124300) (lf 4362543159)) (node (lf 7315628045) (lf 1135014318951071772) (lf 990907372917112880) (lf 7315628045)) (node (lf 12987084341976450695200) (lf 138551552344148) (lf 12987084341976450695200) (lf 12987084341976450695200)))) (node (node (node (lf 106663500726410) (lf 7047274535) (lf 131948911853584) (lf 106663500726410)) (node (lf 57727649128487) (lf 8658067577) (lf 1098983323445657636) (lf 57727649128487)) (node (lf 138551351525532) (lf 3539321) (lf 111056043720724) (lf 138551351525532)) (node (lf 64327135158341) (lf 95668451344430) (lf 1098989367538040900) (lf 64327135158341))) (node (node (lf 5301739535) (lf 62129454063665) (lf 105559559241768) (lf 5301739535)) (node (lf 26941189333009) (lf 3490065) (lf 12818677828) (lf 26941189333009)) (node (lf 1663171) (lf 105564055535632) (lf 90167201792036) (lf 1663171)) (node (lf 53332555817045) (lf 1135014320964337722) (lf 9002956974950468698186) (lf 53332555817045))) (node (node (lf 14698373275) (lf 138554908754148) (lf 8855301942174068244526) (lf 14698373275)) (node (lf 3825623061) (lf 3408193) (lf 76971183112204) (lf 3825623061)) (node (lf 7315628107) (lf 89620666974236) (lf 111055641018416) (lf 7315628107)) (node (lf 16913244378) (lf 113262784577614) (lf 16913244378) (lf 16913244378))) (node (node (lf 6509830161) (lf 2072701) (lf 12818350100) (lf 6509830161)) (node (lf 4362543145) (lf 3375457) (lf 990868891083964428) (lf 4362543145)) (node (lf 130856783569098) (lf 119859854393384) (lf 7248609328) (lf 130856783569098)) (node (lf 1925349) (lf 138551552344150) (lf 1925349) (lf 1925349)))) (node (node (node (lf 2885787659) (lf 7181262891) (lf 105559559241744) (lf 2885787659)) (node (lf 57728186064937) (lf 8658034785) (lf 105014769516586) (lf 57728186064937)) (node (lf 516143) (lf 3391869) (lf 1098999263142838292) (lf 516143)) (node (lf 64327135043605) (lf 107214598307894) (lf 7248412740) (lf 64327135043605))) (node (node (lf 82209907429036952849072140) (lf 17181843694) (lf 8053751848) (lf 82209907429036952849072140)) (node (lf 62125695688721) (lf 3490079) (lf 1004423676739420234) (lf 62125695688721)) (node (lf 11953940565910645915652) (lf 13086916624) (lf 90166933454884) (lf 11953940565910645915652)) (node (lf 8389369947) (lf 105564055715904) (lf 1098993765584617552) (lf 8389369947))) (node (node (lf 10478164982626875817996) (lf 16913440996) (lf 105012755857420) (lf 10478164982626875817996)) (node (lf 7852154901) (lf 3342661) (lf 990868890010025996) (lf 7852154901)) (node (lf 7315529797) (lf 878304192388087836) (lf 7248314416) (lf 7315529797)) (node (lf 794719) (lf 113262784675918) (lf 794719) (lf 794719))) (node (node (lf 352291) (lf 16980549853) (lf 134153237331988) (lf 352291)) (node (lf 1531963) (lf 3490145) (lf 90165322481684) (lf 1531963)) (node (lf 7583965263) (lf 138549404860456) (lf 5369266232) (lf 7583965263)) (node (lf 1892547) (lf 1135026965952036954) (lf 1892547) (lf 1892547)))) (node (node (node (lf 13624254603) (lf 7584211023) (lf 1080949679992406044) (lf 13624254603)) (node (lf 1351821) (lf 8657838145) (lf 134153237332016) (lf 1351821)) (node (lf 1564847) (lf 3359103) (lf 90165322580004) (lf 1564847)) (node (lf 104576584825608357357961242) (lf 878307492936286266) (lf 120953527566404) (lf 104576584825608357357961242))) (node (node (lf 14161436819) (lf 7718199347) (lf 131948912312360) (lf 14161436819)) (node (lf 62126769446929) (lf 3326245) (lf 122610311331932) (lf 62126769446929)) (node (lf 1053962173196812426) (lf 10939531280) (lf 91266445082662) (lf 1053962173196812426)) (node (lf 53332555767837) (lf 105564055797824) (lf 990907373990936658) (lf 53332555767837))) (node (node (lf 221207) (lf 13872528070710259515496) (lf 105012756250636) (lf 221207)) (node (lf 93696104730989123407855638) (lf 3457359) (lf 909804095912099852) (lf 93696104730989123407855638)) (node (lf 7315529741) (lf 107212853395484) (lf 120952453726256) (lf 7315529741)) (node (lf 1827035) (lf 119859854393428) (lf 1827035) (lf 1827035))) (node (node (lf 1466531) (lf 115457138689183988937637950) (lf 860285396368900132) (lf 1466531)) (node (lf 16980123835) (lf 3309923) (lf 120952453464084) (lf 16980123835)) (node (lf 62127843434513) (lf 878307492130979886) (lf 6979977272) (lf 62127843434513)) (node (lf 1990819) (lf 138549404860512) (lf 1990819) (lf 1990819))))) (node (node (node (node (lf 1335435) (lf 7852564517) (lf 95660598951952) (lf 1335435)) (node (lf 1035927981531652258) (lf 2056439) (lf 945860936114782244) (lf 1035927981531652258)) (node (lf 2072769) (lf 3375481) (lf 7248216084) (lf 2072769)) (node (lf 1728595) (lf 95668451147822) (lf 945866977925742660) (lf 1728595))) (node (node (lf 1946296333) (lf 16040714415) (lf 100063611633704) (lf 1946296333)) (node (lf 1071961176664260774) (lf 3482023) (lf 12818366532) (lf 1071961176664260774)) (node (lf 1597507) (lf 10939072528) (lf 90167201693732) (lf 1597507)) (node (lf 9224371956933029609626) (lf 107214866743354) (lf 990902974870585418) (lf 9224371956933029609626))) (node (node (lf 6107144219) (lf 8389599349) (lf 819750795330633774) (lf 6107144219)) (node (lf 1089973376418857106) (lf 3359035) (lf 76971183046668) (lf 1089973376418857106)) (node (lf 6241738821) (lf 13087211536) (lf 4563861552) (lf 6241738821)) (node (lf 6241820701) (lf 107215269593152) (lf 6241820701) (lf 6241820701))) (node (node (lf 4362346525) (lf 8255135803) (lf 105014500835348) (lf 4362346525)) (node (lf 3825655849) (lf 3391835) (lf 76972793921548) (lf 3825655849)) (node (lf 12249124504285802479628) (lf 95668450738216) (lf 1098993765584617520) (lf 12249124504285802479628)) (node (lf 106390194929471084095471648) (lf 13087014998) (lf 106390194929471084095471648) (lf 106390194929471084095471648)))) (node (node (node (lf 2483200005) (lf 6912794663) (lf 8053391376) (lf 2483200005)) (node (lf 31339370061861) (lf 8658067553) (lf 860285396503117862) (lf 31339370061861)) (node (lf 532543) (lf 3187075) (lf 1098989367538040852) (lf 532543)) (node (lf 46734814781461) (lf 107214061633582) (lf 115454224498756) (lf 46734814781461))) (node (node (lf 5301985295) (lf 111225898279995991998988336) (lf 1080969471201902632) (lf 5301985295)) (node (lf 62125695688745) (lf 3391773) (lf 14966161476) (lf 62125695688745)) (node (lf 1728707) (lf 107215269134352) (lf 909817290051633188) (lf 1728707)) (node (lf 6510321755) (lf 927847087293972544) (lf 990902975944425546) (lf 6510321755))) (node (node (lf 1286173) (lf 138554908754148) (lf 864791192066850870) (lf 1286173)) (node (lf 7852204083) (lf 3506497) (lf 76973062160396) (lf 7852204083)) (node (lf 6241738765) (lf 107212853018652) (lf 5369266224) (lf 6241738765)) (node (lf 14832844956) (lf 113262784593998) (lf 14832844956) (lf 14832844956))) (node (node (lf 6510092321) (lf 114852675792889672658419804) (lf 115461539381268) (lf 6510092321)) (node (lf 8120705081) (lf 3408225) (lf 9003001976861882023948) (lf 8120705081)) (node (lf 130856783569038) (lf 10939531304) (lf 97861904039986) (lf 130856783569038)) (node (lf 1990885) (lf 119859854442586) (lf 1990885) (lf 1990885)))) (node (node (node (lf 5033517067) (lf 16846250187) (lf 1080969471201902608) (lf 5033517067)) (node (lf 10994736874783047434250) (lf 8658034753) (lf 1098983323848310826) (lf 10994736874783047434250)) (node (lf 1581247) (lf 3416479) (lf 134148204101652) (lf 1581247)) (node (lf 12544308438262509879316) (lf 107214598504502) (lf 134148203872324) (lf 12544308438262509879316))) (node (node (lf 10035389090458612408334) (lf 17181843694) (lf 138546787287080) (lf 10035389090458612408334)) (node (lf 35737416572945) (lf 3522847) (lf 122609103372362) (lf 35737416572945)) (node (lf 6107553867) (lf 10939449360) (lf 90167201890340) (lf 6107553867)) (node (lf 68725718605853) (lf 107215269314624) (lf 120953527566416) (lf 68725718605853))) (node (node (lf 14832345229) (lf 8121147479) (lf 860277698176778252) (lf 14832345229)) (node (lf 3825508373) (lf 3391821) (lf 76972793823244) (lf 3825508373)) (node (lf 5436383245) (lf 878307490923020316) (lf 134148203774000) (lf 5436383245)) (node (lf 778331) (lf 1080977171206242382) (lf 778331) (lf 778331))) (node (node (lf 1351843) (lf 1056879) (lf 860278799299035172) (lf 1351843)) (node (lf 11585104751532957909018) (lf 3514795) (lf 4563795988) (lf 11585104751532957909018)) (node (lf 5436465169) (lf 819750800632234030) (lf 6979878968) (lf 5436465169)) (node (lf 1990891) (lf 131952334995552) (lf 1990891) (lf 1990891)))) (node (node (node (lf 13624270987) (lf 7584210991) (lf 85769960357916) (lf 13624270987)) (node (lf 11409850508) (lf 17249050865) (lf 105015306387506) (lf 11409850508)) (node (lf 11806492703664705568800) (lf 3383707) (lf 990882084149395492) (lf 11806492703664705568800)) (node (lf 104576584825608357357895706) (lf 927848738104918074) (lf 1098999263142838340) (lf 104576584825608357357895706))) (node (node (lf 5704491029) (lf 16443662515) (lf 8053850152) (lf 5704491029)) (node (lf 1466419) (lf 3211559) (lf 134153237332072) (lf 1466419)) (node (lf 5436432453) (lf 13087014928) (lf 9003001991155533185062) (lf 5436432453)) (node (lf 8389402717) (lf 107215269396544) (lf 9003002015344788996178) (lf 8389402717))) (node (node (lf 86441664369572614215221262) (lf 13872528070710259515448) (lf 122604942295052) (lf 86441664369572614215221262)) (node (lf 104465887019174) (lf 3293523) (lf 8117477196528920117260) (lf 104465887019174)) (node (lf 7315628101) (lf 107212853477404) (lf 6979977264) (lf 7315628101)) (node (lf 1827023) (lf 13087014996) (lf 1827023) (lf 1827023))) (node (node (lf 10773348921001831055364) (lf 2105595) (lf 105014366765092) (lf 10773348921001831055364)) (node (lf 1532061) (lf 3211625) (lf 134148203610132) (lf 1532061)) (node (lf 7584096337) (lf 107214061338670) (lf 7248412728) (lf 7584096337)) (node (lf 7047258149) (lf 138551552344160) (lf 7047258149) (lf 7047258149))))) (node (node (node (node (lf 1597579) (lf 6778560549) (lf 105557411561488) (lf 1597579)) (node (lf 26940786663461) (lf 2056431) (lf 990896932388569124) (lf 26940786663461)) (node (lf 16980123805) (lf 3424633) (lf 5369266196) (lf 16980123805)) (node (lf 50033618231379) (lf 107214061436974) (lf 990902974870536260) (lf 50033618231379))) (node (node (lf 10470137994) (lf 62129722695729) (lf 1080966172666970152) (lf 10470137994)) (node (lf 8781505959233624260750) (lf 3383707) (lf 111063492804676) (lf 8781505959233624260750)) (node (lf 565315) (lf 95668450738192) (lf 909817289648930852) (lf 565315)) (node (lf 9224371956382669815962) (lf 1080971125435793466) (lf 111057922818122) (lf 9224371956382669815962))) (node (node (lf 6107389979) (lf 8121131093) (lf 8855256906177794457646) (lf 6107389979)) (node (lf 8929061901273685835922) (lf 3506491) (lf 76973062094860) (lf 8929061901273685835922)) (node (lf 7315480645) (lf 138549404860432) (lf 7248216112) (lf 7315480645)) (node (lf 8389369885) (lf 1135012670153392192) (lf 8389369885) (lf 8389369885))) (node (node (lf 6509830173) (lf 16980599003) (lf 12818186260) (lf 6509830173)) (node (lf 8120639543) (lf 3473755) (lf 76973062357004) (lf 8120639543)) (node (lf 61028197556295) (lf 102265520603176) (lf 120953527566384) (lf 61028197556295)) (node (lf 12987084341976450596896) (lf 131954482479190) (lf 12987084341976450596896) (lf 12987084341976450596896)))) (node (node (node (lf 4630814725) (lf 13282160193960349040680) (lf 864786790262095888) (lf 4630814725)) (node (lf 57727649128485) (lf 8658067521) (lf 105014500982822) (lf 57727649128485)) (node (lf 516155) (lf 3219847) (lf 7248412692) (lf 516155)) (node (lf 64327135158293) (lf 1135002774548742190) (lf 120952453726276) (lf 64327135158293))) (node (node (lf 13892968591) (lf 17181843694) (lf 105561169854504) (lf 13892968591)) (node (lf 35737416622097) (lf 3490077) (lf 134153237332036) (lf 35737416622097)) (node (lf 6778691653) (lf 113260637044752) (lf 909817291930681380) (lf 6778691653)) (node (lf 68725987057755) (lf 927848738507571264) (lf 9003002010946742485066) (lf 68725987057755))) (node (node (lf 85837127537679366701088780) (lf 16913441010) (lf 1080969471202164800) (lf 85837127537679366701088780)) (node (lf 3422855189) (lf 3522881) (lf 909804095509397516) (lf 3422855189)) (node (lf 7315480589) (lf 783715955829489692) (lf 115454224400432) (lf 7315480589)) (node (lf 138553297944732) (lf 981897981551394894) (lf 138553297944732) (lf 138553297944732))) (node (node (lf 303139) (lf 14020102025499227619420) (lf 120959097602068) (lf 303139)) (node (lf 8120639529) (lf 3440993) (lf 76973062553612) (lf 8120639529)) (node (lf 1071978770998050958) (lf 131952334995496) (lf 9003001997752602951730) (lf 1071978770998050958)) (node (lf 1876163) (lf 1080983770423492698) (lf 1876163) (lf 1876163)))) (node (node (node (lf 9597722763) (lf 15772246187) (lf 8053850128) (lf 9597722763)) (node (lf 8633913991695749628042) (lf 8657969249) (lf 12818350128) (lf 8633913991695749628042)) (node (lf 1564859) (lf 3441021) (lf 747687703466000420) (lf 1564859)) (node (lf 12618104422856248672278) (lf 1135014320695902262) (lf 990907372917112900) (lf 12618104422856248672278))) (node (node (lf 1204243) (lf 2097393) (lf 131948912230440) (lf 1204243)) (node (lf 62126769446953) (lf 3178789) (lf 122610311200848) (lf 62126769446953)) (node (lf 981897982089117834) (lf 13086933008) (lf 90167202086948) (lf 981897982089117834)) (node (lf 6510321749) (lf 981890282822516800) (lf 7248609360) (lf 6510321749))) (node (node (lf 270359) (lf 8121147447) (lf 105012756086796) (lf 270359)) (node (lf 7852040213) (lf 3359055) (lf 76973062258700) (lf 7852040213)) (node (lf 7315628113) (lf 927848736091652124) (lf 990902974870536240) (lf 7315628113)) (node (lf 778327) (lf 113262784872526) (lf 778327) (lf 778327))) (node (node (lf 1368227) (lf 1007735) (lf 860280998322323492) (lf 1368227)) (node (lf 9224227823600260169882) (lf 3539297) (lf 5369102356) (lf 9224227823600260169882)) (node (lf 62128917192783) (lf 837765199141748782) (lf 7248314424) (lf 62128917192783)) (node (lf 1925315) (lf 131954482479200) (lf 1925315) (lf 1925315)))) (node (node (node (lf 13624369291) (lf 7449731119) (lf 864786790262095912) (lf 13624369291)) (node (lf 1433647) (lf 17248952513) (lf 990896933328093234) (lf 1433647)) (node (lf 11806492703664705503264) (lf 3408255) (lf 90167201628196) (lf 11806492703664705503264)) (node (lf 9224371956933029675210) (lf 107214866645050) (lf 7248609348) (lf 9224371956933029675210))) (node (node (lf 5838921751) (lf 16846315699) (lf 131949449314344) (lf 5838921751)) (node (lf 3959873587) (lf 3195179) (lf 134153237332076) (lf 3959873587)) (node (lf 6241787979) (lf 131952334995472) (lf 9003001993354556440618) (lf 6241787979)) (node (lf 6510321693) (lf 1080969474624847936) (lf 1098999263142969436) (lf 6510321693))) (node (node (lf 1269903) (lf 2056315) (lf 1004423672578670604) (lf 1269903)) (node (lf 135252682399922) (lf 3424597) (lf 909804097791148044) (lf 135252682399922)) (node (lf 6241689613) (lf 1080971123422527516) (lf 7248412720) (lf 6241689613)) (node (lf 12987084341976450695248) (lf 131954482479188) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 15302172834) (lf 2105591) (lf 105014366863396) (lf 15302172834)) (node (lf 2072763) (lf 3457393) (lf 97861903990804) (lf 2072763)) (node (lf 6510223377) (lf 107214061355054) (lf 7248609336) (lf 6510223377)) (node (lf 7852630117) (lf 131954482544752) (lf 7852630117) (lf 7852630117))))))
set_option maxRecDepth 524288 in
private def p10640 : Prog := (q (q (ReplayFast.packedGroup 6 0x33c23940c188e2033c25040bd819e057424f4095822e045402a8273021500ee001847f08fa115401d80bd022e045404a810b00aa121a05ec47b012a121c13980cd091502560c8846280ff07ac120403b88f6115404180d90232046c04c847708f20284222403780d2170a001c095017a01fc22a803b090a11fc08b81190236030406180370006118c11c81f5012e11dc24482110252049c0418071031208342404129831a0b740948199028e04ec24140bd817a080c0ff84aa817b04cc10081e9097d025605e8095040e081410b4095841e02540f680d703d212f2105c003004d07b601d846d03d211cc0c58467001e020c043824c83d3045c08c81ec826702f410b4095841e00ec08b811903d211b404a818b03da11ca04ac00f02660b4c15d809508cd07a6107800f0106082c08b81190236035c06080c3000608e40fa823d012e12540f48095093507a6093808300e20adc0f48211097d083e05e821701ae11aa104c209041d0936190806e8107020c232424183ea093210bc117023212bc0f6849c8043085c010809681d7011c13280ea8077045c08c803b0482031a0f6c23d018501fe08b8119018607b403f446588ea123423280cb091d11d608b8119018607b411e846500fe124406b84748107046408d80828633043c13182a285330a6403480bb0631029603c8077014916b60c38135036216a2138c26304e103ae05980ea8ad701ac01585cd03cd14de025826903450ac614682b08a3f010c13180f4881f06b409a81710b49024603581790b8902360488093011a14da048c51f012215aa189c313081d114612a825c88331374172858702c216b20b6c225005e05b220bc451082e05f420c445182fe06042284285854e00ca028c28d00a108fe142823f01bd17360b482ff85b60bc2158c40f03830bfc13741a1825a04ac0d040538562014a028c1c100a10c3e036830e8b930b5c17642af80a60abc16645c5805600ca190c32102650a7614e823285b30b5c16c45c3851e0c622e0c135043e05a20a6c5c102be05342a545c18aa205242ab44f5805202bc01944d185d60782261c1c1051a0792212c0290069108e021805309b60bb40f0432185760b4a18fc265026a067218ec269034d0c6e05780290633047c18d803285630ac418c41a58092069218ac315059a0bcc0f3431b85560b3218ac29b023d0c4e2e18052861f0a6c08f82fd03c90c3602180528613054c261430380a6170c0f2430185e60c0a17fc2e305d90bee15182ea800300040c442f9831613d2111c22301490bd601d8241018903ae0d680ea80af095402b404f80ce013a0f1c29303c50ba618782fe833707540cd42e5829e1722056c0b90159043608685c485a3075421242818282108a04ac1fd050101ce0398094849f01a412741e583a60792040c07101010b3e08685c0823b043408e419d83aa06720b4c1d902d1034e16880d285930b44167405d85ea0172157c2f5055d0aae17a82aa85770b2415d400185d2000216ec2e905b90b6e18082da85bf0c2416f42e3862a0c4a16bc31505c90b5618a82d485470c7415142c5863a0b8a160c31d05ad0ad618e82c485670c7416041e9861a07a213dc31f04f50ab6190827a85470c6c13d41e985f207a20c4c2fb03d10176159805c81a70ad402e400185460002028c06703a607941768315055a010c028831304c609bc175831d058a034c07ac10f01e904a60948188881f074c0f141df83a6077a0f0c1d303c1065e036819685c301ac20741218536048209bc12b026d04ee095813a847f01ec11f4253825613420ebc1c904a5029608d80a4814f046c053407f80ea01fa0b7c1dd02dd067e0ed819e82d707740b5416d83ba05b2070c11901c103de08b80f6810b01dc04240c180f60302041c0770105037e08c80de818f01ec06340c380f6030a062c07b0189025e03c8096827304ac09c41a783b6069a0d1c1db034506860ed81a0834b076c0d24133824e04ca0cbc1d30536078a02bc29303ae066c0c382e305ca0c7418a82eb05c2078c02b81968aab0a4c0dd855500ce0bdc02882b185a20ac20cdc04704ca061c0cd41e783a6079a06ec11901b91596177830786120c1a2aac1d300ce06ec0f144e1828e058427045138a2616740c685bc89fb155427e818d0ac9172e145824504dd137626e85cb09a6051c27545cb89ba172c0a284d68b97052c26ec4df09ba057426745c9829a05242cd45c784e603922e2c28f0239103e0e9829703060792056c0ad016e103a06dc11101b504860868120826f006c09b404f83a6079402785c385da136e18a82ac89a3006c09c444d889a164c2118582889b11340a4814709cd11362d3816109b5048e08a8122884b01140ce4423829e051c268413b803604ea187c30f0b26057c273430f82ba058c26842ff89c616d40b0858e85fb0b34179c2f505e5048603681208467088c1194281811e01ba11fc23f04d2031211bc221046508c61188281046d0af60a5855085430a8417e42a9861e0af2051c11b01450a9e17882a586020aa2129c2670092068a127c029015e00d208fc10d023d03ae10e817d052e0754014806b03ca0bac17882a7054a0b8c15482ff033a00cc0a7822c81cb094c0f6824e80fb01f407680e301d6109203ec07d089a0394217407d81ce03bc211406f80de01f22e0c06d0239) (q (ReplayFast.packedGroup 6 0x98c0294099822e037a02ec009025604b4020804500860e8c1c8823f034d00fe0b7805d01f204ac0968111007e0104022804307460eac1ce81a704be09f41d4828b04ae172c18882a3043608cc1d3405d83a607641e9403f81f2018c0b780d305ee0c2c02e803f04da0fac02d83f901320f5a02ec30b0222017416182c7040a09b61d583a901ce0bf2102c2d30806039c10240d3822203e403180d3007e0fac1d0805b07d108e6082803084570cf40818323045608e407c8051065108e60b782ba845704141a441678062040c0b34207840e0fe414b83fe840f0a4414983f68407016c1c941a382560f641f9840f07f905a60a385a482cf001c0138122818304ac09680c080630ef4196816f075e05d40fc81ef025604b403581a30352080c1dc801b073605a401883c9051a098c0f282ed05c6081c0b383c50762092c121826d028e1602114c0250619081e0d181a9065a05bc1d7817500d600c41e4828d03ca0bac096812b04060ee400d839b03b20c641e28255076900c614e803082d3068c0d4832d00d605bc1d781750056081c13a816905821342103c32d02de0ebc0ba81a3035201ac1038203077200c40f282ed09b604b4095801b073606a41868355012a088613e8232840f04ac0118086840705bc1d781a303520cb403581750056081c0f2820305d5081e14983c4840705bc1d7813505820b140b481eb04f20e6c16880fd06a9068e0b783af065a05d4003812b081e0ee40248355004e08e20d0c049077100c61e0832d02de0ebc10d817b005604ac1de806b052e06840d183c9037a021c0118030834705bc1d7812d00e603fc1dc839b035a01620d0c0070256009c043416f844a05ba0cec39b04c2006c1dc416f825600bc0b74159844205aa024c049034105460e181b107e5048e09582e482430a4c06d411986d20c940578364822f09fc09140b5816a14ac09e852e816b054c0a08526815b02b41158206815b1644114859e81030204277808109ca02040a984d4814f02b405380ab01521052053c411016a112a02cc13504ca011c0f580a705ce016416d8168817f06b409a80a783ca17240ce40a1828e0af204cc1790345014e0128052811702d40788120810705640ab84d6810302040aa81610b6d02062cf815b0b2100860a98150802701e405340038026000c24e849700420284255811705120a0c08c811b095208bc1138449017e111a009c4970106004c04584a88027008424984ab092e028400982bf0552020c04084a48043026422d811b022e0084253814f0955028604180a109250546174815502a213aa06cc4b70406036422f815b0975080e25984bb028212da02dc0e7017e095c131820305660ad402d425d80ce0c4a029c05304dd03a60748317060e09720fdc1d10a6d07c60f881fb0495099e20481810875093613381a68037012c18e400b8036002a0d5c1ab07c6091c20141ab849209141f041a5851a06e412482630382077a058c0b10842102c057842c832709340c940b1834a02ec0588404834b107c0598406832710cc1248442814f01dc053411f80d2047a02bc1ab00ad063e13381a4810f1134043815302b6050426741438286063c0a9815b0991063e26581610ae5050e2be857702aa1332093c3e707de061c1ef4087810e050c0aa8588810f135c09e84de80e3021c0384089831e0be427e40718a3615740448538802b0a5c09340118a6a051c2964001802201c400a8000831f13f40c781930a9d0be617c84f8824f049c0f0430180da0ac614d8314842f0094211420184920ac2094c293040204a207ac04301b705fc10b405b81b6016c07a421780d6085a17fc24303720ac2172c4dd08320b940b1815f0b110aee0b88330805b00b417f82ba842f009410b42b783620ada101c305040508f6035823c85fb095c10142e185c609b216ec17d082900c601881e485b30cfc058832a85a702fc28f42cf800a009a157c2190b7d0476285850f028e141a04ec07900ea027200cc065055e047200bc019002e0182107c07900f60edc1078398857705c40f0411d80ca04720f3c06b02f2079a15bc1d903d6099416b827a84bb0a2c121825c854f091c01e802509810646076819084ef0a3413b428584c6090c13740c38526091c0db80c284ef06f40ef424d848e091421a4241852609140ef82ef05da0c1c171825d04ee172a0e4c1eb05b200b2061c0c303bd021e0e48533010e14ea0e4c08f0116145a0d2c1c9034908f614981e6847306fc01284e2845b0a4c21f4217837e0c0a018c2a7006102061068080801b00340374211807a1552107c04b01ed081e1138592840b02fc06d42038516091412e4191832e0bf40c842018aca079a0ffc5a10b62052427841f582f215aa0f6c069063504ee035813a805b00b42e041eb808e0c7a0f4c06909e9078e0e981e283af0a7c09141a380ce130a0c8c29b059d01ce0ed81d68027004c108807281b7095c06d41898092068a09dc0b30052060c14282e082670194186412985261142093c301045903660ed81dd026d03360ed81cb02120732061c56504b9020600880808183099c0cf40bd839601240e840958092069a01dc03b0006049c01d81290006025406180cc812b025406080bd01b211ba094c03b00061274067846a824f1164067845281b3057423840cd88d2035c25140c381a2) (ReplayFast.packedGroup 6 0xe8400d804102a2092c08381cb00610106019802d0002095407f83a08073006c0398053008200041a98009042200ca016c001007201240be80330012041401680ed0185012607f83a4807f06dc0d883ec807300cc148800903f207bc095812d0496005400d8151039600c41fe817d03be0bbc1838039044e06ac12d4039825a04a2018c243055d00560fc81ef049600cc1488009000204ac1d283ab037a090c10c85b10b4216fc01581cb04be02f2004c001073e002407f83e2801300041cf8033051604b4095801b07b606cc13583dd03960b940048023008a0972004c0fd06b1000600a81f903de092c018803f000206ac1ee81bd06b200240958055007100ae0de813d028e034c13b400982560162000c03f03f207bc00a824b01e600cc004800703ee04940f9812b025a090c0e18057018e01240158097010a017400040498092039c1458049050a03a41c9405d802a074402b803f0066040c0168049040500e60ff84e10b16053c26c40018b5e16f42ce85a30ade14fc29e823b007204bc098820d0426000202bc057002a002411f80bc80af00fc0e18033048607e40f78015049604ac02b80598b5e16740a385be80af00540e5404984c601b417f4047835201240a8403f802a0ff400a803307c600fc1f9805707d500fe019829303a600540188363007e041c087812b025a0254024804704fa0a1c0d483d902e2077c17582a3043608d42004047802a00c41b1812b025a0254143816a807f04ac096825f04ca02541f94035838e07141f14031800e01340138015009a07440914015802a04b4039803106ba0c8c0bf803301be0d6406180ef069900c60188007002a04b4039802700a6010401981f903de09441538211067900c600a8053008200cc1ee81210665005600a803107da00cc08882930672019c1e781e705ee0b24045836a806300540188111035a065c17582c503d6019c019803f079500c600a811100660a5403383d300b2087c14e8386802b00cc00a83df07ee0fbc02b83e6802b005402e816f040e043c019803103aa099401a80e707ba031413d81b105ae066c1f2403584ca07540b78207021e00cc0d6817d03be0bcc01a82ad043a0df402b837e806b09541bf80eb066d00c61ed83ed07060ce40db817d03be00a4059806b05e20a9401a4015840e011c0158031043605cc02c83db07da0e0c19c81b7016601ac0fa813b002a008c1404047840e011c02c83db07da0fbc19c81b702e2077c03680bb03ea0bc400a82a5012100c61fb83ef071205c40184059813206b40b880588133043c01980e7056e0f72023c27904360fdc1f7806d02e2011c05f405d80660f2c1e983cf007f015c1e6403387f20f840db81f903de001c0968345007e092c0198361004e074401284d309d2062c276403381320d1401983f902fe0f840db806b03c20bc4099838d007e100c14682a505da0b8c095812d015e07a413883a90036072c0a6403f82660e341a2803302ca00fc01680af00b900fe1a2803f02cb0d14099838d07f205fc1f081b700d6078417882a503d20442099c34500660fe40bf83e1036e01ac0f082ed05c60b5426d812b025a05bc01583d70536059c0b2813507e2006c1d4813304e20d840c7840282cf0d14012836102120d14012836100560fe414d803302fe0f840db806b03c20bb4171840304e2059a02ec12b0aa605242ac4033868a0664019805d071900ce1fc817f07c206dc03581e105e20a940958029006605840a7854a83330d1402e838d01560dc202ec34500ba0ffc110829d02de0f5c1fc834502fe0f840db806b03c20bac1628007025602f40e583f1083207ac013816781fa0ea205ec12b025a069c05e819e80bb017405980bb02cd01761fc829700ba05fc1f081b700d6078417882a503320e340b783d703ea02460a78090833305fc03581e105e20a94212416780560e320acc12b025a16b2094c5bb0b36062c2df403f804a00fa08bc06d01da04a2088c1050059041e12a83ea81cf09541f240df84aa0d6a069c2e105d9031610d821d07a605bc1c3404f82fe013a04cc1030059017610e821b07ae05bc1c64031835a0722016c3bd00620f2404c80c107720174011802b005a0f041bd832d035a04ea04cc05d004600b41e0832d00560dec0d4813b077901761de802d07820cb4015837b024606a409d832d00620f240968099077201cc02e4099833200ac1bd802d07820cb401883c9039a03ac080839a80bb00941aa402d805a0172029c12b025a0932016c32d077a02640358053035200ac1bd80c5005a0ee2062c0310792026403581a9025604b400d80730736085c1aa4053824600c41e480070212009a018c0c50062014c12483b080630ef40188355035206bc0d040c5877a0cb404cc18302f20f0402ec067075d014e1de828d00a6070402e40678256056202ec2770779014e095812d04c60672018c3bd00ce0a340e3804d04d6001c095812d065a009c0bf82e503ca073c176801b09b608a41cd402b8062059c0158053020608ac0eb835f02de0d5c0bd81a900ba0d741b080e704810176082836280a700ac018810303f200241a880f9018a026201fc10706c100ae0188167047203e4115816f007e00ac1ec839d00a6016c1eb403f81f208ac0d4803f00a7018c0d481f90012031402e8099072a0e5c1c8828b048a))) (q (q (ReplayFast.packedGroup 6 0xbbc21682df032a03ec0c2818703f610e2012c42b0462104c2278025030200a2007c43d006a10740078429008600dc221828d01b61032007c035001d00de082842f0536103401a841d01fe03d42144035806a0424221803701fa10a201bc1a5086500d60bf840c801f03fc20e84330326039401e800e805300dc01a80290a3500de2e3854d0ab605742af40358136006a018c5030a02054c282402382ba054c2984019803200e2006c4e5044e139a004c2270019000e00180088027000c00940198062169c0a285b48007008c00c80028047008c01a401985120a0c08d8115045e001a001c019000500c60a98036801f144428a81530a11003600781fd011e00c2005c1fd0016003201dc03b052e08b201dc43b052210f201cc5930b06052c2c7403782ba05a201ac09b007500460088528803f007c09c4033811a151c2bf808f0a49005600a84f301961482018c00b00dd00160bf82dc800300141058000804f085412940098012009a017c537005d008617480210106166c0ad84d2805f0624085402d820604140e8402b84ce05fc0be840a805313dc06b8560804b02e405b84128037006c26383090989006e00d854d02c2157a00dc15b02aa154a00cc49902c2115a00bc5b904b216da00ac01501aa032427f40158a06033c2b640098012005a009c00900c1002e15c82a10411002600480cd01b10026004800b02ae052c258400b896a04fc25c400983b6077409b8009095a058c22e400982ba057c23040058012006411b80048013001400a807b00ee09fc14f800901c20092004c009013e002a002c02b0062027400d8005004e0424009402580fa01ec03a85490a3203442a04015804a07c2009c029013a008c02a802d005e0054009402987ea0cec01483ba804b0424012402d80f601d427d802d0a3900c6018833f02fe0fd2018c18102fa0cea00cc019006205d40bf83d080630cbc00c8171067500ae081802480530024014802b0531006601281030062006419d83010655006600c8033060204241fd403382120f1a00cc009006a074c1468037075a006410f8032806f06f4187403580120eec147811f059a0aac12740318012040c01880af075a0eec0ec821f01fa04241cc83c704c60a34019c00902260ecc1e1825505f608f2018c33b065604241a383350686091408b400b80160464054832a8017002404f80ab02310006000800a805f06f41e3402d819e150a00dc009003602bc05983be80370b64004401984be0984131820e802b06f4004833b005200da009c29b00120d1c0bf81ec801300240168019002a004c0bc801b067d006600c8325005e00b400c800900f601dc03c80a501460a1c02f80f706ce0da40818105069601441b9402f805a01ac00c8009005e006c1b74013802601dc03c822307a900be05d82b0805b00641b6401b80ee01e41114019801201dc03c82230012004c00c801b002a0cfc0bc83d4803701dc03a8070803301d403b83f500e2005600480130032005419d40198012004c0c1817b07a100560bb832e802700bc112801280130e140188015069e006c1bc829b00120e3c07f8377013a010c011802d0031002600a826b071e0d3c00d8008806300541a781bf07090096167809c802b0e1400a8109037a0e3a00ac0fd06ee04241c7832704c6006c1bc828f00d2009416582e3002a09ba004c03107020024085403180360de4032802505960b8c0da82610b960e2a016c01b06f203b41c5402580360de403d8077021a038c012402b8046027200dc07b00ee006c012c0dd06e9006e1c580f906ee016c082838e802b09141c54009809601ec03c826901ed001e05380b080030024012803103f207bc1258015000e019c0008033025604b4015801b0396068c0168243027a1672012c015000e019c000812b025a0094015801b009100ae1d2817107390096003802b004a04f40a0859a804b030400a800700ce00940b883cf00560024095812d0b52061c1e64025802a019c060800907da0f4c0ac83e4800f002401280070012000401981f903de04ac0968035049600b40e5801b0756090c2d5858b031a143201ac009000200cc07f83a50222091c08b83a0805b04ac09685870b52062c2d7402b804a0022003c009000e00960d4803f018200c2003c001025604b4003801b074a0094096812b007100960198001025a04ac003801b074a0a4c00481f903de092c05e83ab04be090c0158594800f00540338001000e0e740128009006607e40f7812d04a2091c2894007826a001c00083a3004b00b40e6400780020e8c003812b01fa009c20c4015800204ac0968015074e006c0938024805b04040e54025825a04ac01285850b1a05042cc40258066002400a8001074e009401a81f903de0944016403584860404200402d825604b42d5813d0b65009600a83f7002a04b40958001074e006c1f7835f008a00240d88033000e0a4c0e68027068200b401284d3031a013a018c0350386011c1b1402d825604b42d48597029213a200ac009000200b4020801500a603041d181b100610056020801480a700b4004812d04e60222020c02d01fe0102024c10103990106020812d0256006c0e54041825a04ac00d800903f207bc07f824b02a204b42b4856303161542018c12b0ace02842ab402d8012000401981f903de04ac096802d04aa) (ReplayFast.packedGroup 3 0x41400081d100310016011809b003a000c005801f020603c400280248047054c04d8033003d004601c8535002200ac0114029812600a2015c055000100161188004803f08c4015401d8462105a009c139003e0074009400b8a8a15d42bb8523011e089c018800b0ae1001e1188006802302d40084009801200a2006c02909ca003404984ca801b00a4118800d006900e601480390ae600a40498590807308c40568034800f001c014403784e601fa01ac431006a106c21d8109088206e4205806b01fa109c1318200806b102c01a8427008610ec01d80da806b003c2188247007a10dc2058063009a10ec0dd81e30322)) (q (ReplayFast.packedGroup 2 0x24c00d4003803e00040a18001000600a40404003800a000c003816d0002003c0068039010e05840098037002d001600080208007000401680208003001401c809b002200042bd857d001215e2000c0050002001c0b6809b0022000c0058027026e03f400a810905ea0154017400b81aa0472000c0050206) (ReplayFast.packedGroup 0 0xc00080810286))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10640 : (runProg 5 (evenMask 217) (s10640,get4 s10640 0) p10640).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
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
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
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
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h68 h76 h86 h88 h90 h94 h100 h102 h106 h108 h118
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u67 := (R u100 (R u76 (R u68 Z176 68) 76) 100)
  have u66 := (R u100 (R u76 (R u68 Z182 68) 76) 100)
  have u72 := (R u100 (R u76 (R u68 Z185 68) 76) 100)
  have u84 := (R u100 (R u76 (R u68 Z187 68) 76) 100)
  have u75 := (R u108 (R u76 (R u68 Z600 68) 76) 108)
  have u74 := (R u108 (R u76 (R u68 Z606 68) 76) 108)
  have u80 := (R u108 (R u76 (R u68 Z609 68) 76) 108)
  have u92 := (R u108 (R u76 (R u68 Z611 68) 76) 108)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u100 (R u68 Z1853 68) 100) 108)
  have u98 := (R u108 (R u100 (R u68 Z1859 68) 100) 108)
  have u104 := (R u108 (R u100 (R u68 Z1862 68) 100) 108)
  have u116 := (R u108 (R u100 (R u68 Z1864 68) 100) 108)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u100 (R u76 Z2277 76) 100) 108)
  have u112 := (R u108 (R u100 (R u76 Z2286 76) 100) 108)
  have u124 := (R u108 (R u100 (R u76 Z2288 76) 100) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s10640 := ⟨⟨⟨⟨⟨(R u1 Z18 1),(R u49 Z2547 49),Z4728,(R u1 Z18 1)⟩,⟨Z940,(R u127 Z3250 127),(R Z6198 u99 99),Z940⟩,⟨(R u94 Z1536 94),Z3830,(R (R (R Z7108 u74 74) u92 92) u98 98),(R u94 Z1536 94)⟩,⟨(R u38 Z2046 38),Z4350,(R (R Z7740 u98 98) u99 99),(R u38 Z2046 38)⟩⟩,⟨⟨(R u65 Z239 65),(R u127 Z2840 127),(R Z5219 u84 84),(R u65 Z239 65)⟩,⟨Z1130,Z3320,(R Z6442 u118 118),Z1130⟩,⟨Z1631,Z3885,(R Z7220 u104 104),Z1631⟩,⟨Z2343,(R Z4492 u107 107),(R (R Z7768 u98 98) u118 118),Z2343⟩⟩,⟨⟨Z618,(R u113 Z2958 113),(R Z5311 u84 84),Z618⟩,⟨(R Z1282 u90 90),Z3572,(R Z6900 u74 74),(R Z1282 u90 90)⟩,⟨(R u38 Z1927 38),(R Z4040 u72 72),(R (R Z7489 u88 88) u92 92),(R u38 Z1927 38)⟩,⟨Z2364,Z4544,Z2364,Z2364⟩⟩,⟨⟨(R (R u79 (R Z757 u75 75) 79) u80 80),(R u63 Z3127 63),(R Z6096 u118 118),(R (R u79 (R Z757 u75 75) 79) u80 80)⟩,⟨(R Z1393 u75 75),Z3718,Z7015,(R Z1393 u75 75)⟩,⟨(R u38 Z1943 38),(R Z4184 u124 124),(R (R Z7551 u88 88) u104 104),(R u38 Z1943 38)⟩,⟨(R Z2476 u44 44),(R (R Z4668 u106 106) u124 124),(R Z2476 u44 44),(R Z2476 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u49 Z2597 49),(R (R (R Z4780 u72 72) u84 84) u112 112),(R u65 Z32 65)⟩,⟨Z974,(R u127 Z3261 127),(R Z6226 u118 118),Z974⟩,⟨(R u94 (R u86 Z1546 86) 94),Z3861,(R (R Z7136 u74 74) u98 98),(R u94 (R u86 Z1546 86) 94)⟩,⟨Z2108,Z4360,(R (R Z7746 u98 98) u118 118),Z2108⟩⟩,⟨⟨(R u15 Z308 15),Z2875,(R (R Z5256 u84 84) u124 124),(R u15 Z308 15)⟩,⟨Z1187,Z3395,(R (R Z6558 u98 98) u116 116),Z1187⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4004 u72 72),(R (R Z7250 u98 98) u104 104),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2348,(R Z4508 u124 124),Z7804,Z2348⟩⟩,⟨⟨(R u79 Z648 79),(R u26 Z2984 26),Z5451,(R u79 Z648 79)⟩,⟨(R u26 Z1290 26),Z3613,(R (R Z6972 u92 92) u98 98),(R u26 Z1290 26)⟩,⟨(R u38 Z1931 38),(R Z4048 u72 72),(R (R Z7511 u88 88) u92 92),(R u38 Z1931 38)⟩,⟨Z2384,Z4552,Z2384,Z2384⟩⟩,⟨⟨(R u15 Z766 15),(R u127 Z3166 127),(R Z6118 u74 74),(R u15 Z766 15)⟩,⟨Z1401,Z3756,Z7023,Z1401⟩,⟨Z2001,(R Z4210 u84 84),(R Z7563 u88 88),Z2001⟩,⟨(R u49 Z2524 49),(R (R Z4688 u107 107) u124 124),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u49 Z2707 49),(R Z4810 u72 72),(R u1 Z104 1)⟩,⟨Z985,(R u63 Z3269 63),Z6290,Z985⟩,⟨(R u63 (R u15 Z1572 15) 63),Z3873,(R (R Z7157 u74 74) u104 104),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2154,Z4424,(R (R (R Z7751 u98 98) u104 104) u116 116),Z2154⟩⟩,⟨⟨(R Z375 u4 4),(R (R (R (R Z2908 u88 88) u104 104) u116 116) u118 118),(R (R Z5295 u84 84) u106 106),(R Z375 u4 4)⟩,⟨Z1191,Z3458,(R Z6604 u104 104),Z1191⟩,⟨(R u38 Z1730 38),(R Z4020 u72 72),(R Z7274 u104 104),(R u38 Z1730 38)⟩,⟨(R u38 Z2353 38),(R Z4528 u106 106),(R Z7817 u118 118),(R u38 Z2353 38)⟩⟩,⟨⟨(R Z694 u30 30),(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R Z5869 u112 112) u124 124),(R Z694 u30 30)⟩,⟨(R u26 Z1297 26),Z3620,(R (R Z6994 u98 98) u104 104),(R u26 Z1297 26)⟩,⟨(R u38 Z1935 38),Z4140,(R (R Z7527 u88 88) u98 98),(R u38 Z1935 38)⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),(R Z4634 u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z3201 u30 30),(R (R Z6162 u74 74) u118 118),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1412,Z3761,(R Z7036 u118 118),Z1412⟩,⟨(R u38 Z2032 38),(R (R Z4248 u84 84) u124 124),(R (R (R Z7643 u92 92) u98 98) u99 99),(R u38 Z2032 38)⟩,⟨(R u113 Z2529 113),(R Z4704 u124 124),(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R u38 Z2767 38),(R (R Z4901 u72 72) u124 124),(R u65 Z225 65)⟩,⟨(R u94 (R u86 Z1110 86) 94),(R u63 Z3273 63),(R (R Z6394 u88 88) u118 118),(R u94 (R u86 Z1110 86) 94)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z3879,(R (R Z7203 u88 88) u92 92),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2295,Z4470,(R (R Z7757 u98 98) u118 118),Z2295⟩⟩,⟨⟨(R u1 Z426 1),Z2912,(R Z5304 u84 84),(R u1 Z426 1)⟩,⟨Z1201,Z3489,(R (R Z6648 u104 104) u118 118),Z1201⟩,⟨(R Z1920 u102 102),(R Z4032 u72 72),(R (R Z7313 u88 88) u104 104),(R Z1920 u102 102)⟩,⟨Z2360,Z4536,(R (R Z7832 u104 104) u118 118),Z2360⟩⟩,⟨⟨(R u15 Z728 15),Z3086,Z6050,(R u15 Z728 15)⟩,⟨Z1343,Z3682,(R Z7000 u98 98),Z1343⟩,⟨(R u38 Z1939 38),(R Z4164 u106 106),(R (R Z7544 u88 88) u118 118),(R u38 Z1939 38)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z4648,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R u63 Z3238 63),(R Z6178 u88 88),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u94 (R u86 Z1528 86) 94),Z3765,(R (R Z7089 u74 74) u88 88),(R u94 (R u86 Z1528 86) 94)⟩,⟨Z2039,Z4326,(R (R (R Z7653 u92 92) u99 99) u104 104),Z2039⟩,⟨(R u113 Z2537 113),(R (R Z4716 u112 112) u124 124),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u49 Z2549 49),(R Z4732 u124 124),(R u65 Z28 65)⟩,⟨(R (R Z964 u67 67) u84 84),(R u127 Z3252 127),Z6202,(R (R Z964 u67 67) u84 84)⟩,⟨(R u94 (R u86 Z1540 86) 94),Z3831,(R (R (R Z7111 u74 74) u92 92) u104 104),(R u94 (R u86 Z1540 86) 94)⟩,⟨Z2050,Z4352,(R (R Z7741 u98 98) u104 104),Z2050⟩⟩,⟨⟨Z247,(R u127 Z2841 127),(R Z5236 u84 84),Z247⟩,⟨(R Z1176 u88 88),Z3325,Z6446,(R Z1176 u88 88)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u92 92),(R Z3980 u72 72),(R (R Z7228 u92 92) u98 98),(R (R (R Z1657 u80 80) u88 88) u92 92)⟩,⟨Z2344,Z4496,(R Z7793 u99 99),Z2344⟩⟩,⟨⟨(R u15 Z621 15),Z2977,(R (R Z5312 u84 84) u124 124),(R u15 Z621 15)⟩,⟨(R Z1283 u90 90),Z3578,(R (R Z6949 u88 88) u98 98),(R Z1283 u90 90)⟩,⟨(R u38 Z1928 38),(R (R Z4042 u72 72) u124 124),(R Z7497 u88 88),(R u38 Z1928 38)⟩,⟨(R u38 Z2365 38),(R Z4546 u124 124),(R u38 Z2365 38),(R u38 Z2365 38)⟩⟩,⟨⟨(R u15 Z760 15),(R u63 Z3128 63),(R Z6102 u74 74),(R u15 Z760 15)⟩,⟨(R u26 Z1395 26),Z3733,(R Z7018 u104 104),(R u26 Z1395 26)⟩,⟨(R u38 Z1944 38),Z4188,(R Z7553 u88 88),(R u38 Z1944 38)⟩,⟨(R Z2477 u44 44),(R Z4672 u106 106),(R Z2477 u44 44),(R Z2477 u44 44)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R u49 Z2598 49),(R (R Z4781 u72 72) u84 84),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z977,(R u63 Z3265 63),Z6230,Z977⟩,⟨(R u94 (R Z1549 u90 90) 94),Z3864,(R (R Z7145 u74 74) u104 104),(R u94 (R Z1549 u90 90) 94)⟩,⟨Z2144,(R Z4362 u124 124),(R Z7747 u98 98),Z2144⟩⟩,⟨⟨(R u15 Z309 15),Z2878,(R (R Z5264 u84 84) u112 112),(R u15 Z309 15)⟩,⟨Z1188,Z3397,(R (R Z6562 u98 98) u118 118),Z1188⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4006 u72 72),(R (R Z7255 u98 98) u118 118),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2349,Z4512,Z7807,Z2349⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z3012 u106 106) u124 124),Z5461,(R u79 Z660 79)⟩,⟨(R u26 Z1291 26),Z3615,(R (R Z6975 u92 92) u104 104),(R u26 Z1291 26)⟩,⟨(R u38 Z1932 38),(R Z4122 u84 84),(R (R Z7523 u88 88) u98 98),(R u38 Z1932 38)⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),(R Z4624 u106 106),(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩⟩,⟨⟨(R u15 Z767 15),Z3177,(R (R Z6130 u74 74) u98 98),(R u15 Z767 15)⟩,⟨(R u26 Z1405 26),Z3758,(R Z7032 u118 118),(R u26 Z1405 26)⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z4236 u84 84),(R (R (R Z7564 u88 88) u116 116) u118 118),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u113 Z2526 113),(R Z4692 u107 107),(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R u49 Z2719 49),(R (R Z4855 u72 72) u112 112),(R u1 Z200 1)⟩,⟨Z988,(R u63 Z3270 63),(R Z6310 u98 98),Z988⟩,⟨(R u63 (R u15 Z1573 15) 63),Z3874,(R Z7169 u74 74),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2156,(R Z4456 u112 112),(R (R (R Z7752 u98 98) u104 104) u118 118),Z2156⟩⟩,⟨⟨Z377,(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R (R Z5296 u84 84) u106 106) u124 124),Z377⟩,⟨Z1192,Z3465,Z6616,Z1192⟩,⟨(R Z1736 u36 36),(R (R Z4024 u72 72) u106 106),(R (R Z7275 u104 104) u116 116),(R Z1736 u36 36)⟩,⟨(R u38 Z2356 38),(R Z4530 u107 107),(R Z7822 u104 104),(R u38 Z2356 38)⟩⟩,⟨⟨(R Z695 u30 30),(R (R (R Z3017 u90 90) u106 106) u124 124),(R Z6030 u74 74),(R Z695 u30 30)⟩,⟨(R u26 Z1298 26),Z3641,(R Z6997 u98 98),(R u26 Z1298 26)⟩,⟨(R u38 Z1936 38),Z4144,(R (R (R Z7529 u88 88) u98 98) u118 118),(R u38 Z1936 38)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z4636 u112 112),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R u94 Z3222 94),(R Z6166 u74 74),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1447,Z3762,(R (R Z7046 u74 74) u104 104),Z1447⟩,⟨(R u38 Z2033 38),(R Z4250 u84 84),(R (R (R Z7645 u92 92) u98 98) u104 104),(R u38 Z2033 38)⟩,⟨(R u113 Z2532 113),Z4708,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R u63 Z2814 63),(R Z5070 u84 84),(R u65 Z227 65)⟩,⟨(R u94 (R u86 Z1119 86) 94),(R u63 Z3274 63),(R Z6398 u88 88),(R u94 (R u86 Z1119 86) 94)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z3880,(R (R Z7208 u88 88) u104 104),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2318,Z4472,(R (R Z7764 u98 98) u118 118),Z2318⟩⟩,⟨⟨(R u65 Z452 65),(R u49 Z2932 49),(R (R Z5307 u84 84) u112 112),(R u65 Z452 65)⟩,⟨Z1202,Z3496,(R Z6696 u118 118),Z1202⟩,⟨(R Z1922 u102 102),(R (R Z4034 u72 72) u112 112),(R (R Z7380 u104 104) u116 116),(R Z1922 u102 102)⟩,⟨Z2361,(R Z4538 u112 112),(R Z7838 u118 118),Z2361⟩⟩,⟨⟨(R u15 Z731 15),(R Z3092 u44 44),(R Z6062 u98 98),(R u15 Z731 15)⟩,⟨Z1364,Z3684,(R Z7009 u104 104),Z1364⟩,⟨(R u38 Z1940 38),(R Z4168 u107 107),(R (R Z7548 u88 88) u104 104),(R u38 Z1940 38)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z4656 u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R u63 Z3247 63),Z6182,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u94 Z1530 94),Z3773,(R (R Z7091 u74 74) u88 88),(R u94 Z1530 94)⟩,⟨Z2040,Z4328,(R (R (R Z7670 u92 92) u104 104) u116 116),Z2040⟩,⟨(R u113 Z2538 113),(R Z4718 u112 112),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u49 Z2550 49),(R (R Z4769 u72 72) u84 84),(R u65 Z29 65)⟩,⟨(R Z969 u67 67),(R u127 Z3253 127),Z6210,(R Z969 u67 67)⟩,⟨(R u94 (R u86 Z1541 86) 94),Z3858,(R (R (R Z7116 u74 74) u92 92) u118 118),(R u94 (R u86 Z1541 86) 94)⟩,⟨Z2083,(R Z4354 u112 112),(R Z7742 u98 98),Z2083⟩⟩,⟨⟨(R u38 Z262 38),(R u127 Z2852 127),(R (R Z5245 u84 84) u124 124),(R u38 Z262 38)⟩,⟨(R Z1177 u88 88),Z3335,(R (R Z6534 u98 98) u99 99),(R Z1177 u88 88)⟩,⟨Z1659,(R (R Z3982 u72 72) u84 84),(R (R Z7236 u92 92) u118 118),Z1659⟩,⟨Z2345,(R Z4500 u112 112),(R Z7799 u104 104),Z2345⟩⟩,⟨⟨(R u15 Z622 15),(R u26 Z2978 26),(R Z5436 u106 106),(R u15 Z622 15)⟩,⟨(R Z1286 u90 90),Z3589,(R (R Z6952 u88 88) u104 104),(R Z1286 u90 90)⟩,⟨(R u38 Z1929 38),(R (R Z4044 u72 72) u124 124),(R (R (R Z7502 u88 88) u92 92) u98 98),(R u38 Z1929 38)⟩,⟨(R u38 Z2366 38),(R Z4548 u124 124),(R u38 Z2366 38),(R u38 Z2366 38)⟩⟩,⟨⟨(R u15 Z761 15),(R u63 Z3140 63),(R Z6106 u74 74),(R u15 Z761 15)⟩,⟨(R u26 Z1396 26),Z3735,(R (R Z7019 u104 104) u116 116),(R u26 Z1396 26)⟩,⟨(R u38 Z1948 38),(R Z4194 u84 84),(R Z7556 u88 88),(R u38 Z1948 38)⟩,⟨Z2478,(R (R Z4680 u107 107) u112 112),Z2478,Z2478⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u49 Z2610 49),(R (R (R Z4782 u72 72) u84 84) u124 124),(R u1 Z43 1)⟩,⟨Z981,(R u63 Z3267 63),Z6242,Z981⟩,⟨(R u63 (R u15 Z1563 15) 63),Z3866,(R Z7151 u74 74),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2145,(R Z4364 u124 124),(R (R Z7748 u98 98) u104 104),Z2145⟩⟩,⟨⟨(R u15 Z320 15),Z2883,(R Z5265 u84 84),(R u15 Z320 15)⟩,⟨Z1189,Z3452,(R (R Z6564 u98 98) u118 118),Z1189⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4008 u72 72),(R Z7265 u104 104),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u38 Z2350 38),Z4522,(R Z7813 u118 118),(R u38 Z2350 38)⟩⟩,⟨⟨Z671,(R (R Z3013 u90 90) u124 124),(R Z5606 u124 124),Z671⟩,⟨(R u26 Z1292 26),Z3618,(R (R Z6980 u92 92) u118 118),(R u26 Z1292 26)⟩,⟨(R u38 Z1933 38),(R Z4124 u84 84),(R (R (R Z7524 u88 88) u98 98) u104 104),(R u38 Z1933 38)⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),(R Z4628 u107 107),(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩⟩,⟨⟨(R u15 Z768 15),Z3198,(R Z6146 u74 74),(R u15 Z768 15)⟩,⟨(R u26 Z1407 26),Z3759,Z7033,(R u26 Z1407 26)⟩,⟨(R (R Z2028 u99 99) u104 104),(R (R Z4238 u84 84) u112 112),(R (R Z7571 u92 92) u104 104),(R (R Z2028 u99 99) u104 104)⟩,⟨(R u113 Z2527 113),(R Z4696 u112 112),(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R u113 Z2743 113),(R Z4856 u72 72),(R u1 Z213 1)⟩,⟨(R Z1046 u22 22),(R u63 Z3271 63),Z6346,(R Z1046 u22 22)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z3875,(R (R Z7172 u74 74) u118 118),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2159 u44 44),(R Z4464 u124 124),(R (R Z7753 u98 98) u104 104),(R Z2159 u44 44)⟩⟩,⟨⟨(R Z378 u4 4),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R Z5297 u84 84) u106 106),(R Z378 u4 4)⟩,⟨Z1199,Z3467,(R Z6624 u118 118),Z1199⟩,⟨(R u38 Z1873 38),(R (R Z4026 u72 72) u107 107),(R (R Z7276 u104 104) u118 118),(R u38 Z1873 38)⟩,⟨Z2358,(R Z4532 u107 107),(R (R Z7828 u104 104) u118 118),Z2358⟩⟩,⟨⟨(R u94 Z717 94),(R u63 Z3024 63),Z6034,(R u94 Z717 94)⟩,⟨(R u26 Z1302 26),Z3672,(R (R Z6998 u98 98) u116 116),(R u26 Z1302 26)⟩,⟨(R u38 Z1937 38),Z4148,(R (R Z7530 u88 88) u98 98),(R u38 Z1937 38)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z4638,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R u63 Z3234 63),Z6170,(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1470 u30 30),Z3763,(R (R (R Z7085 u74 74) u88 88) u98 98),(R Z1470 u30 30)⟩,⟨(R u38 Z2034 38),Z4318,(R (R (R Z7649 u92 92) u98 98) u116 116),(R u38 Z2034 38)⟩,⟨(R u113 Z2534 113),(R Z4710 u112 112),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R u63 Z2815 63),(R (R Z5071 u84 84) u124 124),(R u65 Z233 65)⟩,⟨(R (R (R u86 Z1125 86) u88 88) u118 118),(R u127 Z3292 127),(R Z6410 u98 98),(R (R (R u86 Z1125 86) u88 88) u118 118)⟩,⟨(R Z1629 u30 30),Z3881,(R Z7211 u88 88),(R Z1629 u30 30)⟩,⟨Z2319,Z4484,(R Z7765 u98 98),Z2319⟩⟩,⟨⟨(R u26 Z478 26),(R u113 Z2947 113),(R (R (R Z5308 u84 84) u112 112) u124 124),(R u26 Z478 26)⟩,⟨Z1235,Z3500,(R Z6706 u116 116),Z1235⟩,⟨(R u38 Z1925 38),(R (R Z4036 u72 72) u112 112),Z7394,(R u38 Z1925 38)⟩,⟨(R u38 Z2362 38),(R Z4540 u112 112),Z7839,(R u38 Z2362 38)⟩⟩,⟨⟨(R u15 Z741 15),(R Z3094 u44 44),(R Z6064 u98 98),(R u15 Z741 15)⟩,⟨(R (R Z1388 u75 75) u92 92),Z3704,Z7012,(R (R Z1388 u75 75) u92 92)⟩,⟨(R u38 Z1941 38),(R Z4176 u112 112),(R (R (R Z7549 u88 88) u104 104) u116 116),(R u38 Z1941 38)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z4660 u106 106) u112 112),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R Z887 u22 22),(R u127 Z3248 127),(R Z6186 u92 92),(R Z887 u22 22)⟩,⟨(R u94 (R u86 Z1534 86) 94),Z3794,(R (R Z7094 u74 74) u88 88),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u38 Z2044 38),(R Z4344 u106 106),(R (R (R Z7671 u92 92) u104 104) u118 118),(R u38 Z2044 38)⟩,⟨(R u49 Z2545 49),(R Z4720 u112 112),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u49 Z2551 49),(R (R Z4773 u72 72) u84 84),(R u65 Z30 65)⟩,⟨Z971,(R u127 Z3254 127),Z6218,Z971⟩,⟨(R u94 Z1542 94),Z3860,(R (R (R Z7130 u74 74) u98 98) u104 104),(R u94 Z1542 94)⟩,⟨Z2084,(R Z4356 u112 112),(R Z7744 u98 98),Z2084⟩⟩,⟨⟨(R (R (R Z295 u66 66) u72 72) u102 102),Z2872,(R Z5255 u84 84),(R (R (R Z295 u66 66) u72 72) u102 102)⟩,⟨Z1181,Z3341,(R Z6538 u98 98),Z1181⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z3990 u72 72),(R Z7249 u98 98),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2347,Z4504,(R (R Z7801 u104 104) u118 118),Z2347⟩⟩,⟨⟨(R u15 Z634 15),(R u26 Z2981 26),Z5440,(R u15 Z634 15)⟩,⟨Z1287,Z3595,(R (R Z6957 u88 88) u118 118),Z1287⟩,⟨(R u38 Z1930 38),(R Z4046 u72 72),(R (R (R Z7510 u88 88) u92 92) u118 118),(R u38 Z1930 38)⟩,⟨(R u38 Z2368 38),Z4550,(R u38 Z2368 38),(R u38 Z2368 38)⟩⟩,⟨⟨(R u15 Z762 15),(R u127 Z3153 127),(R (R Z6114 u74 74) u88 88),(R u15 Z762 15)⟩,⟨(R u26 Z1398 26),Z3738,(R (R Z7020 u104 104) u118 118),(R u26 Z1398 26)⟩,⟨Z1989,(R Z4206 u84 84),(R (R Z7562 u88 88) u118 118),Z1989⟩,⟨(R Z2479 u44 44),(R Z4684 u107 107),(R Z2479 u44 44),(R Z2479 u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z2670 u36 36),(R Z4802 u72 72),(R u1 Z45 1)⟩,⟨Z983,(R u63 Z3268 63),(R Z6246 u92 92),Z983⟩,⟨(R u63 (R u15 Z1569 15) 63),Z3868,(R (R (R Z7156 u74 74) u104 104) u118 118),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2146,Z4366,(R (R Z7750 u98 98) u104 104),Z2146⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R Z5266 u84 84) u124 124),(R u79 Z346 79)⟩,⟨Z1190,Z3456,(R Z6566 u98 98),Z1190⟩,⟨(R u38 Z1729 38),(R Z4018 u72 72),(R Z7270 u118 118),(R u38 Z1729 38)⟩,⟨Z2351,Z4524,Z7814,Z2351⟩⟩,⟨⟨Z693,(R (R (R Z3014 u90 90) u106 106) u124 124),(R Z5747 u112 112),Z693⟩,⟨(R u26 Z1296 26),Z3619,(R Z6993 u98 98),(R u26 Z1296 26)⟩,⟨(R u38 Z1934 38),Z4130,(R (R Z7525 u88 88) u98 98),(R u38 Z1934 38)⟩,⟨(R (R Z2398 u102 102) u112 112),Z4632,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z3200 u30 30),(R Z6154 u74 74),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u26 Z1409 26),Z3760,(R (R Z7034 u116 116) u118 118),(R u26 Z1409 26)⟩,⟨(R Z2029 u99 99),(R Z4242 u84 84),Z7629,(R Z2029 u99 99)⟩,⟨(R u113 Z2528 113),Z4700,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R u113 Z2745 113),(R (R (R Z4899 u72 72) u112 112) u124 124),(R u65 Z221 65)⟩,⟨Z1075,(R u63 Z3272 63),(R (R Z6362 u88 88) u98 98),Z1075⟩,⟨(R u127 (R u79 Z1595 79) 127),Z3876,(R Z7181 u104 104),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2212 u44 44),Z4468,(R Z7755 u98 98),(R Z2212 u44 44)⟩⟩,⟨⟨Z406,(R (R (R (R Z2911 u88 88) u104 104) u116 116) u118 118),(R (R Z5300 u84 84) u107 107),Z406⟩,⟨Z1200,Z3488,(R Z6640 u104 104),Z1200⟩,⟨(R Z1919 u102 102),(R (R Z4028 u72 72) u107 107),(R (R Z7290 u116 116) u118 118),(R Z1919 u102 102)⟩,⟨(R u38 Z2359 38),Z4534,(R (R (R Z7830 u104 104) u116 116) u118 118),(R u38 Z2359 38)⟩⟩,⟨⟨(R u15 Z727 15),(R u63 Z3025 63),(R Z6046 u88 88),(R u15 Z727 15)⟩,⟨(R u26 Z1308 26),Z3680,(R (R Z6999 u98 98) u118 118),(R u26 Z1308 26)⟩,⟨(R u38 Z1938 38),Z4160,(R Z7542 u88 88),(R u38 Z1938 38)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z4644 u124 124),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R u63 Z3237 63),Z6174,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1499,Z3764,(R (R (R Z7088 u74 74) u88 88) u104 104),Z1499⟩,⟨Z2038,Z4322,(R (R (R Z7650 u92 92) u98 98) u118 118),Z2038⟩,⟨(R u113 Z2535 113),(R Z4712 u112 112),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R u63 Z2826 63),(R Z5211 u84 84),(R u65 Z238 65)⟩,⟨Z1129,(R u127 Z3299 127),Z6434,Z1129⟩,⟨(R Z1630 u30 30),Z3882,(R (R Z7213 u88 88) u118 118),(R Z1630 u30 30)⟩,⟨Z2342,(R Z4488 u106 106),(R (R (R Z7766 u98 98) u116 116) u118 118),Z2342⟩⟩,⟨⟨(R u15 Z531 15),(R u113 Z2956 113),(R (R Z5310 u84 84) u124 124),(R u15 Z531 15)⟩,⟨(R u26 Z1236 26),Z3519,(R Z6710 u118 118),(R u26 Z1236 26)⟩,⟨(R u38 Z1926 38),(R Z4038 u72 72),Z7485,(R u38 Z1926 38)⟩,⟨(R u38 Z2363 38),Z4542,(R Z7851 u118 118),(R u38 Z2363 38)⟩⟩,⟨⟨(R u79 Z748 79),Z3124,Z6088,(R u79 Z748 79)⟩,⟨(R (R Z1390 u75 75) u92 92),Z3710,(R Z7014 u118 118),(R (R Z1390 u75 75) u92 92)⟩,⟨(R u38 Z1942 38),Z4180,(R (R (R Z7550 u88 88) u104 104) u118 118),(R u38 Z1942 38)⟩,⟨(R Z2475 u44 44),(R Z4664 u106 106),(R Z2475 u44 44),(R Z2475 u44 44)⟩⟩,⟨⟨(R (R (R Z914 u66 66) u84 84) u90 90),(R u127 Z3249 127),(R Z6194 u98 98),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨(R u94 (R u86 Z1535 86) 94),Z3829,(R (R Z7100 u74 74) u104 104),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u38 Z2045 38),(R Z4348 u107 107),(R (R (R Z7685 u92 92) u116 116) u118 118),(R u38 Z2045 38)⟩,⟨(R u49 Z2546 49),(R Z4724 u124 124),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10640 ok10640)
