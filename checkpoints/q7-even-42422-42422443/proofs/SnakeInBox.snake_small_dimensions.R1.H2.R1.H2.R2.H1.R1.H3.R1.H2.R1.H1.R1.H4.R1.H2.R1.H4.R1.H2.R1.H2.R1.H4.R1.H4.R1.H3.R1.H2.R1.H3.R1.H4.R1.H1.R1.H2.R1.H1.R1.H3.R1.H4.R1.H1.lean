import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s30496 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178857) (lf 57349) (lf 57349)) (node (lf 270351) (lf 7379535384781250838556) (lf 270351) (lf 270351)) (node (lf 8634058124478159274122) (lf 122606687027238) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194345) (lf 7748515297854340235284) (lf 16175194345) (lf 16175194345))) (node (node (lf 9740205143286557491204) (lf 95668451049518) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 837765199679471754) (lf 864793387331960884) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 51132995510293) (lf 1062972121699680338) (lf 51132995510293) (lf 51132995510293)) (node (lf 141303956283609) (lf 1062957271447273508) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1224996691971768328) (lf 684626316519211024) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 93696104730989123407855638) (lf 9150566947541339553850) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832853149) (lf 972886380290555912) (lf 14832853149) (lf 14832853149)) (node (lf 3227907) (lf 882803388063350834) (lf 3227907) (lf 3227907))) (node (node (lf 7896026202252887867526) (lf 6862972505321892069400) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1630403) (lf 14967046207) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 9002893890470824935436) (lf 16040911015) (lf 16040911015)) (node (lf 3211577) (lf 8560280149878373056580) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1204363) (lf 3375481) (lf 1204363) (lf 1204363)) (node (lf 1564815) (lf 9150566931048665137180) (lf 1564815) (lf 1564815)) (node (lf 15906611397) (lf 1004423674591936554) (lf 15906611397) (lf 15906611397)) (node (lf 16443662547) (lf 9002956945263654748180) (lf 16443662547) (lf 16443662547))) (node (node (lf 1812045835) (lf 10939760692) (lf 1812045835) (lf 1812045835)) (node (lf 11745452175) (lf 981894675969933364) (lf 11745452175) (lf 11745452175)) (node (lf 135804250415303) (lf 7231754255613330292744) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846315739) (lf 134154915053604) (lf 16846315739) (lf 16846315739))) (node (node (lf 5570224147) (lf 783705508321542160) (lf 5570224147) (lf 5570224147)) (node (lf 66524816023607) (lf 105561438453824) (lf 66524816023607) (lf 66524816023607)) (node (lf 843811) (lf 666609714423037964) (lf 843811) (lf 843811)) (node (lf 3408145) (lf 972892980178993202) (lf 3408145) (lf 3408145))) (node (node (lf 119307817394313) (lf 83571205636120) (lf 119307817394313) (lf 119307817394313)) (node (lf 47834057990151) (lf 1044957718224109576) (lf 47834057990151) (lf 47834057990151)) (node (lf 16712081641) (lf 8707908114877520871436) (lf 16712081641) (lf 16712081641)) (node (lf 3178821) (lf 1062968273408983122) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630814725) (lf 3506559) (lf 4630814725) (lf 4630814725)) (node (lf 10805780625) (lf 837765193840148526) (lf 10805780625) (lf 10805780625)) (node (lf 1974479) (lf 122609103093816) (lf 1974479) (lf 1974479)) (node (lf 112434676543674628493180980) (lf 93462246801444) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 7453250302387237781643) (lf 107215269298240) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131954281660560) (lf 119855089664052) (lf 131954281660560) (lf 131954281660560)) (node (lf 136354006220952) (lf 74770549080072) (lf 136354006220952) (lf 136354006220952)) (node (lf 1007735) (lf 9002956955159259398182) (lf 1007735) (lf 1007735))) (node (node (lf 46731190542357) (lf 8855274904083629555728) (lf 46731190542357) (lf 46731190542357)) (node (lf 16845856947) (lf 1080973870054113352) (lf 16845856947) (lf 16845856947)) (node (lf 1925283) (lf 1044912086343516172) (lf 1925283) (lf 1925283)) (node (lf 3522845) (lf 118760543928376) (lf 3522845) (lf 3522845))) (node (node (lf 12550627475) (lf 864774699660869656) (lf 12550627475) (lf 12550627475)) (node (lf 128106595147973) (lf 1062972117002059788) (lf 128106595147973) (lf 128106595147973)) (node (lf 15772246187) (lf 7231871355800711905300) (lf 15772246187) (lf 15772246187)) (lf 3457359))) (node (node (node (lf 9597689991) (lf 783715955561054232) (lf 9597689991) (lf 9597689991)) (node (lf 11745419399) (lf 963865983540953134) (lf 11745419399) (lf 11745419399)) (node (lf 102157552558725185994768402) (lf 1004413780866187334) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577781975) (lf 1062947375842476068) (lf 16577781975) (lf 16577781975))) (node (node (lf 5301723143) (lf 131952334995540) (lf 5301723143) (lf 5301723143)) (node (lf 8929061901273685835922) (lf 1116992771199762486) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029675210) (lf 7305712368694143107080) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658067569) (lf 1062942977796014122) (lf 8658067569) (lf 8658067569))) (node (node (lf 85772108734596) (lf 1116971880478834704) (lf 85772108734596) (lf 85772108734596)) (node (lf 1581247) (lf 1117024657037197396) (lf 1581247) (lf 1581247)) (node (lf 16443580645) (lf 8707664920497642422284) (lf 16443580645) (lf 16443580645)) (node (lf 3391789) (lf 134154915053624) (lf 3391789) (lf 3391789))) (node (node (lf 10537361557) (lf 7084333436405832597532) (lf 10537361557) (lf 10537361557)) (node (lf 15638012041) (lf 1099000914557960212) (lf 15638012041) (lf 15638012041)) (node (lf 16040943791) (lf 7748434233061047418900) (lf 16040943791) (lf 16040943791)) (lf 3178845)))) (node (node (node (node (lf 286727) (lf 3244397) (lf 286727) (lf 286727)) (node (lf 10551816850932691550222) (lf 9150449837458353291292) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1663117) (lf 1004418176765280294) (lf 1663117) (lf 1663117)) (node (lf 17248952557) (lf 8707745989688981749780) (lf 17248952557) (lf 17248952557))) (node (node (lf 10268778631) (lf 1080971124630487086) (lf 10268778631) (lf 10268778631)) (node (lf 2885984269) (lf 102262903357492) (lf 2885984269) (lf 2885984269)) (node (lf 12544200348022960848916) (lf 129757339123820) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1153058410315284712) (lf 1062958370958917668) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1187983) (lf 7084252365015470014480) (lf 1187983) (lf 1187983)) (node (lf 135801968418983) (lf 8043681241621995257920) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827023) (lf 9002956938666584981512) (lf 1827023) (lf 1827023)) (node (lf 3318163) (lf 1044932977064607794) (lf 3318163) (lf 3318163))) (node (node (lf 31337759301641) (lf 783709903683698712) (lf 31337759301641) (lf 31337759301641)) (node (lf 11953940565910847266882) (lf 1004384089891045384) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1908841) (lf 9002902897670079692812) (lf 1908841) (lf 1908841)) (node (lf 3359035) (lf 9003056050843736145988) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597587) (lf 3506553) (lf 1597587) (lf 1597587)) (node (lf 2214830097) (lf 1116978477817331740) (lf 2214830097) (lf 2214830097)) (node (lf 1695823) (lf 1004410480989077554) (lf 1695823) (lf 1695823)) (node (lf 16846315731) (lf 1098997066267262996) (lf 16846315731) (lf 16846315731))) (node (node (lf 5033287691) (lf 900819991971561526) (lf 5033287691) (lf 5033287691)) (node (lf 16040452239) (lf 981897974504865844) (lf 16040452239) (lf 16040452239)) (node (lf 135804116066455) (lf 8707493781512778776584) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846119099) (lf 1062977062656868388) (lf 16846119099) (lf 16846119099))) (node (node (lf 10403094675) (lf 900799095143563280) (lf 10403094675) (lf 10403094675)) (node (lf 66524279119897) (lf 9150666030031676768320) (lf 66524279119897) (lf 66524279119897)) (node (lf 942115) (lf 8117234002149041668108) (lf 942115) (lf 942115)) (node (lf 3522833) (lf 1098997068280528946) (lf 3522833) (lf 3522833))) (node (node (lf 972861642219094152) (lf 819738700702728216) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8486466157489772093634) (lf 122604942032908) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7315742795) (lf 765693303332306964) (lf 7315742795) (lf 7315742795)) (node (lf 3293509) (lf 8707908153360427843666) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10000375941) (lf 878287698908119056) (lf 10000375941) (lf 10000375941)) (node (lf 319523) (lf 7379562416274619760686) (lf 319523) (lf 319523)) (node (lf 1646737) (lf 122610311200824) (lf 1646737) (lf 1646737)) (node (lf 136355885498596) (lf 118758664650788) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1946296333) (lf 1080969474624847936) (lf 1946296333) (lf 1946296333)) (node (lf 92484965266054652776169490) (lf 7379562420672666271798) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1794139) (lf 1044909887320260616) (lf 1794139) (lf 1794139)) (node (lf 2105595) (lf 8707854085975643488294) (lf 2105595) (lf 2105595))) (node (node (lf 83418980732527781374738436) (lf 7600923328666862616592) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 138001260044443) (lf 1080977167783460942) (lf 138001260044443) (lf 138001260044443)) (node (lf 1876069) (lf 972868788372684812) (lf 1876069) (lf 1876069)) (node (lf 3473695) (lf 1098987168514752568) (lf 3473695) (lf 3473695))) (node (node (lf 14698373275) (lf 8043708241229526974488) (lf 14698373275) (lf 14698373275)) (node (lf 13490512009) (lf 1004396185324437524) (lf 13490512009) (lf 13490512009)) (node (lf 8389533805) (lf 6567806583544469602324) (lf 8389533805) (lf 8389533805)) (lf 3227987))) (node (node (node (lf 11208351879) (lf 878307490654584856) (lf 11208351879) (lf 11208351879)) (node (lf 8486322024707295297670) (lf 95665833803822) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1089990970954113218) (lf 1044957722384859206) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2039929) (lf 111055640920100) (lf 2039929) (lf 2039929))) (node (node (lf 11745222795) (lf 131952335093872) (lf 11745222795) (lf 11745222795)) (node (lf 29140480991253) (lf 1080963974449463350) (lf 29140480991253) (lf 29140480991253)) (node (lf 9224371956382669815962) (lf 882780298319167496) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056889) (lf 8560172049193664806954) (lf 1056889) (lf 1056889))) (node (node (lf 3691175955) (lf 981863891926204432) (lf 3691175955) (lf 3691175955)) (node (lf 1581121) (lf 1080981566635507798) (lf 1581121) (lf 1581121)) (node (lf 16443547845) (lf 909804095509299212) (lf 16443547845) (lf 16443547845)) (node (lf 3506479) (lf 1099008059235991608) (lf 3506479) (lf 3506479))) (node (node (lf 88521223348365) (lf 9150368772665060474908) (lf 88521223348365) (lf 88521223348365)) (node (lf 58829979639883) (lf 14965735460) (lf 58829979639883) (lf 58829979639883)) (node (lf 8855513644349823500462) (lf 8707664924895688933396) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3408225)))) (node (node (node (node (lf 1106053) (lf 3457393) (lf 1106053) (lf 1106053)) (node (lf 1826977) (lf 8855337961075482624028) (lf 1826977) (lf 1826977)) (node (lf 15906611403) (lf 1062972118746890278) (lf 15906611403) (lf 15906611403)) (node (lf 2105585) (lf 8560181044298291658772) (lf 2105585) (lf 2105585))) (node (node (lf 110511187370117) (lf 95668451377198) (lf 110511187370117) (lf 110511187370117)) (node (lf 164933992267812) (lf 963875879145439284) (lf 164933992267812) (lf 164933992267812)) (node (lf 65426781003847) (lf 1099000919389798492) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153058410180968664) (lf 118761349333028) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 10805715085) (lf 702640715028725776) (lf 10805715085) (lf 10805715085)) (node (lf 1107989974220161190) (lf 927847081992372288) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 193522637176864) (lf 1098997065461956616) (lf 193522637176864) (lf 193522637176864)) (node (lf 3178761) (lf 972885283597484082) (lf 3178761) (lf 3178761))) (node (node (lf 10330428900450345598996) (lf 819738698689445912) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11953940565910645915652) (lf 1004400582565707784) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282160193960349040712) (lf 9002956940865608237068) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3350935) (lf 1098997069622706246) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3375485) (lf 1409359877) (lf 1409359877)) (node (lf 4362346521) (lf 95663149187118) (lf 4362346521) (lf 4362346521)) (node (lf 1504262753983447054) (lf 122610043469874) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 2007157) (lf 8707908119275567382548) (lf 2007157) (lf 2007157))) (node (node (lf 9597722763) (lf 1080966176089964602) (lf 9597722763) (lf 9597722763)) (node (lf 131403384938639) (lf 117653516222516) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798002144061472918) (lf 666607515399782408) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727329366109) (lf 9002812839971183280166) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14161207443) (lf 1116971880478572560) (lf 14161207443) (lf 14161207443)) (node (lf 11511308765289750364184) (lf 963880277192114248) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1990885) (lf 747674506507878412) (lf 1990885) (lf 1990885)) (node (lf 3326229) (lf 9003074055346641010738) (lf 3326229) (lf 3326229))) (node (node (lf 3959660571) (lf 7084387477402337886232) (lf 3959660571) (lf 3959660571)) (node (lf 8486466157489704943750) (lf 122604942196748) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7181262891) (lf 891794094777729044) (lf 7181262891) (lf 7181262891)) (node (lf 3293511) (lf 1098999269853921372) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1105927) (lf 878307490117713936) (lf 1105927) (lf 1105927)) (node (lf 1400995) (lf 8855301942174068244526) (lf 1400995) (lf 1400995)) (node (lf 50033618231379) (lf 1004411581708681284) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147479) (lf 97860293378084) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537246853) (lf 107215269625920) (lf 10537246853) (lf 10537246853)) (node (lf 102816619585683) (lf 9150449851752004452406) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133398212635) (lf 765686707202113544) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056439) (lf 9002812842170206535722) (lf 2056439) (lf 2056439))) (node (node (lf 83418980840616371656237060) (lf 9150449830861283524624) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1573050) (lf 9150666037728258162766) (lf 1573050) (lf 1573050)) (node (lf 7047258149) (lf 7305676342096147333132) (lf 7047258149) (lf 7047258149)) (node (lf 3195173) (lf 1062960569982206008) (lf 3195173) (lf 3195173))) (node (node (lf 51129505521685) (lf 1116976278525345816) (lf 51129505521685) (lf 51129505521685)) (node (lf 14564270277) (lf 1004411578487455764) (lf 14564270277) (lf 14564270277)) (node (lf 7584211051) (lf 972870987932844052) (lf 7584211051) (lf 7584211051)) (lf 3424597))) (node (node (node (lf 13356032135) (lf 878307490923020316) (lf 13356032135) (lf 13356032135)) (node (lf 1908873) (lf 1116988373421981742) (lf 1908873) (lf 1908873)) (node (lf 8929206034056095482002) (lf 122610043666506) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306077753) (lf 127550328602660) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13892968591) (lf 684626311687372816) (lf 13892968591) (lf 13892968591)) (node (lf 64325255864357) (lf 864793388674187322) (lf 64325255864357) (lf 64325255864357)) (node (lf 6241869853) (lf 990866690986672136) (lf 6241869853) (lf 6241869853)) (node (lf 1056833) (lf 8707755008982864412714) (lf 1056833) (lf 1056833))) (node (node (lf 10268893319) (lf 6420169582758764707864) (lf 10268893319) (lf 10268893319)) (node (lf 1581217) (lf 122604673818632) (lf 1581217) (lf 1581217)) (node (lf 7047274567) (lf 1044912086343680012) (lf 7047274567) (lf 7047274567)) (node (lf 3309875) (lf 972892981386952772) (lf 3309875) (lf 3309875))) (node (node (lf 14832378013) (lf 85767544537116) (lf 14832378013) (lf 14832378013)) (node (lf 12175256455500754599946) (lf 122609640030244) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13577380161132323242088) (lf 909808493555810324) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3277173) (lf 1597573) (lf 1597573)) (node (lf 1826971) (lf 981870486714220572) (lf 1826971) (lf 1826971)) (node (lf 1613965) (lf 1004410480452206634) (lf 1613965) (lf 1613965)) (node (lf 8255332435) (lf 972892978165727252) (lf 8255332435) (lf 8255332435))) (node (node (lf 13490069641) (lf 107215269134388) (lf 13490069641) (lf 13490069641)) (node (lf 11142328850567594852366) (lf 105561438289972) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1540295949585793046) (lf 5460866824533992112136) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 8389615707) (lf 1098993765584617508) (lf 8389615707) (lf 8389615707))) (node (node (lf 1319057) (lf 7379481334988652527632) (lf 1319057) (lf 1319057)) (node (lf 35737953558581) (lf 963875879145603136) (lf 35737953558581) (lf 35737953558581)) (node (lf 827427) (lf 9003056017858387312648) (lf 827427) (lf 827427)) (node (lf 3326217) (lf 8560181060790966075442) (lf 3326217) (lf 3326217))) (node (node (lf 119307280507017) (lf 963853888912785432) (lf 119307280507017) (lf 119307280507017)) (node (lf 1026930679425286276) (lf 1004413776705437704) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16712016103) (lf 1098997065730392076) (lf 16712016103) (lf 16712016103)) (node (lf 3473729) (lf 9003074066341757288518) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2483134469) (lf 3539325) (lf 2483134469) (lf 2483134469)) (node (lf 532513) (lf 7084369475098456277038) (lf 532513) (lf 532513)) (node (lf 13893165199) (lf 1098983324385181746) (lf 13893165199) (lf 13893165199)) (node (lf 66528305913909) (lf 91263223513124) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 11476787339) (lf 900827140743299136) (lf 11476787339) (lf 11476787339)) (node (lf 1974447) (lf 8322187316) (lf 1974447) (lf 1974447)) (node (lf 136903762043033) (lf 8559955857719852957704) (lf 136903762043033) (lf 136903762043033)) (node (lf 14020102025499227553884) (lf 972885282792177702) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 7748434236364146507923) (lf 9150404794865009737744) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104751532957909018) (lf 109959484964936) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1990887) (lf 891789696731217932) (lf 1990887) (lf 1990887)) (node (lf 3490073) (lf 990899676335603768) (lf 3490073) (lf 3490073))) (node (node (lf 10537361555) (lf 7600923333064909127704) (lf 10537361555) (lf 10537361555)) (node (lf 57729259986953) (lf 1004418175020449804) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726059) (lf 1044916484390027284) (lf 15906726059) (lf 15906726059)) (node (lf 3293515) (lf 8707908158857985982556) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4764803079) (lf 1080953530431176720) (lf 4764803079) (lf 4764803079)) (node (lf 10847144912193109418018) (lf 9150485876150976970798) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 50033483997203) (lf 1004423676336767044) (lf 50033483997203) (lf 50033483997203)) (node (lf 16712130791) (lf 945853783786012708) (lf 16712130791) (lf 16712130791))) (node (node (lf 1140973575) (lf 113255335444515) (lf 1140973575) (lf 1140973575)) (node (lf 837769598262853778) (lf 9150485880549023481910) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 138003542139091) (lf 8560054936911655288840) (lf 138003542139091) (lf 138003542139091)) (node (lf 1958111) (lf 945849385739550762) (lf 1958111) (lf 1958111))) (node (node (lf 702645114753925252) (lf 9150485859658302554128) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 532543) (lf 117656066375764) (lf 532543) (lf 532543)) (node (lf 7852564549) (lf 9002776796880513089548) (lf 7852564549) (lf 7852564549)) (node (lf 3162407) (lf 1098993765584617528) (lf 3162407) (lf 3162407))) (node (node (lf 10478164982626875817996) (lf 9150666008041444212760) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 119310502109321) (lf 1004423673115541524) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449960527) (lf 9002776801278559600660) (lf 7449960527) (lf 7449960527)) (lf 3490135))) (node (node (node (lf 13745036271621) (lf 819750800632234030) (lf 13745036271621) (lf 13745036271621)) (node (lf 7181033515) (lf 100061195714612) (lf 7181033515) (lf 7181033515)) (node (lf 64327135158341) (lf 1099000918181838922) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775554793) (lf 945863679390810148) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 18143082815497) (lf 684626313834856464) (lf 18143082815497) (lf 18143082815497)) (node (lf 1499191) (lf 981886979388637242) (lf 1499191) (lf 1499191)) (node (lf 6241820701) (lf 7748515291257270468616) (lf 6241820701) (lf 6241820701)) (node (lf 3162371) (lf 8707854088174666743850) (lf 3162371) (lf 3162371))) (node (node (lf 14429642899) (lf 8855139800492854706200) (lf 14429642899) (lf 14429642899)) (node (lf 581699) (lf 122607492390962) (lf 581699) (lf 581699)) (node (lf 16577798375) (lf 7748515293456293724172) (lf 16577798375) (lf 16577798375)) (node (lf 3424567) (lf 990910678431400004) (lf 3424567) (lf 3424567))) (node (node (lf 14832345229) (lf 85770228891676) (lf 14832345229) (lf 14832345229)) (node (lf 15772278987) (lf 129757338239012) (lf 15772278987) (lf 15772278987)) (node (lf 1657395039200706664) (lf 1044916484390191124) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3228003))))) (node (node (node (node (node (lf 90117) (lf 3211625) (lf 90117) (lf 90117)) (node (lf 221199) (lf 7379562406379015110684) (lf 221199) (lf 221199)) (node (lf 1663173) (lf 1004410480183771174) (lf 1663173) (lf 1663173)) (node (lf 1974511) (lf 972885281584218132) (lf 1974511) (lf 1974511))) (node (node (lf 9740205143287027277830) (lf 107214061338670) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1053944579064422562) (lf 102260219002932) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 64327672045589) (lf 1099000918718709842) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905641238745) (lf 1098986069003108388) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 79724190736521) (lf 6420169578360718196752) (lf 79724190736521) (lf 79724190736521)) (node (lf 93696104730989123407757334) (lf 7600959383852160712768) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14832844956) (lf 8707754990291166740488) (lf 14832844956) (lf 14832844956)) (node (lf 3260675) (lf 891810587452309554) (lf 3260675) (lf 3260675))) (node (node (lf 1253401) (lf 7084333434206809341976) (lf 1253401) (lf 1253401)) (node (lf 1663171) (lf 122610311200831) (lf 1663171) (lf 1663171)) (node (lf 16577781959) (lf 972886380558991372) (lf 16577781959) (lf 16577781959)) (node (lf 3277113) (lf 8707854102468317904964) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1335435) (lf 3424633) (lf 1335435) (lf 1335435)) (node (lf 1826959) (lf 981870488995971100) (lf 1826959) (lf 1826959)) (node (lf 14832672909) (lf 1044957720505810986) (lf 14832672909) (lf 14832672909)) (node (lf 16443662515) (lf 990910675210174484) (lf 16443662515) (lf 16443662515))) (node (node (lf 2885787659) (lf 837769597188259894) (lf 2885787659) (lf 2885787659)) (node (lf 16040452267) (lf 1080973869248479284) (lf 16040452267) (lf 16040452267)) (node (lf 119311441649815) (lf 7305541231908302716936) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846315707) (lf 1044956066809085988) (lf 16846315707) (lf 16846315707))) (node (node (lf 5570256915) (lf 819734300642934800) (lf 5570256915) (lf 5570256915)) (node (lf 66524279136281) (lf 8855401031261475225664) (lf 66524279136281) (lf 66524279136281)) (node (lf 942187) (lf 7231790286609372577804) (lf 942187) (lf 942187)) (node (lf 3440913) (lf 9002956961756329164850) (lf 3440913) (lf 3440913))) (node (node (lf 720660063086346376) (lf 7084369463003828371480) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 98531217785703672605851654) (lf 1062972116733624328) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712016073) (lf 9003056020057410568204) (lf 16712016073) (lf 16712016073)) (node (lf 3195205) (lf 1098997070428012626) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9463472261) (lf 3539327) (lf 9463472261) (lf 9463472261)) (node (lf 12953329817) (lf 8855274920576303972398) (lf 12953329817) (lf 12953329817)) (node (lf 1695889) (lf 122609640030264) (lf 1695889) (lf 1695889)) (node (lf 136355885498596) (lf 882798990016725028) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1155085) (lf 963877535526600768) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 1117024657037197364) (lf 1466419) (lf 1466419)) (node (lf 1117012018962432152) (lf 882780298319003656) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1007727) (lf 1044953871946678310) (lf 1007727) (lf 1007727))) (node (node (lf 46732801155093) (lf 9150422809263519252496) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550758555) (lf 1117002667073142856) (lf 12550758555) (lf 12550758555)) (node (lf 1990851) (lf 1098955282677268492) (lf 1990851) (lf 1990851)) (node (lf 3359007) (lf 990900775847247928) (lf 3359007) (lf 3359007))) (node (node (lf 14698111123) (lf 8855337958876459368472) (lf 14698111123) (lf 14698111123)) (node (lf 110514274869385) (lf 1099000914021089292) (lf 110514274869385) (lf 110514274869385)) (node (lf 9224444023324234301610) (lf 7748380189865518874644) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3490127))) (node (node (node (lf 10134560903) (lf 819744752580083736) (lf 10134560903) (lf 10134560903)) (node (lf 15503581351) (lf 981880382318870574) (lf 15503581351) (lf 15503581351)) (node (lf 102158438002440724053245970) (lf 1004418178912763974) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577781943) (lf 1098976173398310948) (lf 16577781943) (lf 16577781943))) (node (node (lf 5301985295) (lf 131954482479188) (lf 5301985295) (lf 5301985295)) (node (lf 31339638579237) (lf 100063880314934) (lf 31339638579237) (lf 31339638579237)) (node (lf 8191345281055680184474) (lf 972875385174114312) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056893) (lf 1098971775351849002) (lf 1056893) (lf 1056893))) (node (node (lf 1237015) (lf 79173159387152) (lf 1237015) (lf 1237015)) (node (lf 1564859) (lf 131949717749844) (lf 1564859) (lf 1564859)) (node (lf 15638241477) (lf 9002812825677532119052) (lf 15638241477) (lf 15638241477)) (node (lf 3359023) (lf 1062970465587003448) (lf 3359023) (lf 3359023))) (node (node (lf 121506572230805) (lf 7379481341585722294300) (lf 121506572230805) (lf 121506572230805)) (node (lf 128107668906121) (lf 122606686879780) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040911055) (lf 972875385979420692) (lf 16040911055) (lf 16040911055)) (lf 3277149)))) (node (node (node (node (lf 155659) (lf 3285391) (lf 155659) (lf 155659)) (node (lf 1319067) (lf 864776898684125212) (lf 1319067) (lf 1319067)) (node (lf 14832722117) (lf 122610043371558) (lf 14832722117) (lf 14832722117)) (node (lf 17248952557) (lf 9002893894868871446548) (lf 17248952557) (lf 17248952557))) (node (node (lf 110511187370119) (lf 1116988373152940067) (lf 110511187370119) (lf 110511187370119)) (node (lf 7315218469) (lf 900825483422728244) (lf 7315218469) (lf 7315218469)) (node (lf 12544308438262509879316) (lf 134155385634932) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1153058410315284696) (lf 1098987168514752548) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 88520417976457) (lf 702640712344371216) (lf 88520417976457) (lf 88520417976457)) (node (lf 135801968418967) (lf 8855337980866691924032) (lf 135801968418967) (lf 135801968418967)) (node (lf 23623368796) (lf 990910674404868104) (lf 23623368796) (lf 23623368796)) (node (lf 3326211) (lf 1062947375842525234) (lf 3326211) (lf 3326211))) (node (node (lf 31338296188949) (lf 8855220865286147522584) (lf 31338296188949) (lf 31338296188949)) (node (lf 11953868501719538221060) (lf 122604673597448) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 62129454243913) (lf 8560199054298754662412) (lf 62129454243913) (lf 62129454243913)) (node (lf 3391803) (lf 9003074065242245660740) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7158066364012550996100) (lf 3539321) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4362346525) (lf 819750793317351470) (lf 4362346525) (lf 4362346525)) (node (lf 61028197556295) (lf 1004411580500721714) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846315699) (lf 8560280123490093989908) (lf 16846315699) (lf 16846315699))) (node (node (lf 2885902347) (lf 1080963977066709046) (lf 2885902347) (lf 2885902347)) (node (lf 96218744414351) (lf 1080977167783411764) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076798002144061571270) (lf 9002641686692668473352) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1130536563082215610) (lf 1099005860212703268) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 12013707411) (lf 927820693310439440) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023577) (lf 1080969472007602240) (lf 66524816023577) (lf 66524816023577)) (node (lf 106994141370981130044981282) (lf 8559955859918876213260) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178773) (lf 9003001997752602951730) (lf 3178773) (lf 3178773))) (node (node (lf 972865490711134344) (lf 8855256894083166552088) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 7896134315035445444742) (lf 1004393985764278284) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315742763) (lf 801722100888141844) (lf 7315742763) (lf 7315742763)) (node (lf 3342661) (lf 9003056058540317540434) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221601413) (lf 878297594512916496) (lf 13221601413) (lf 13221601413)) (node (lf 352291) (lf 7600923345159537033262) (lf 352291) (lf 352291)) (node (lf 1974417) (lf 127558314950712) (lf 1974417) (lf 1974417)) (node (lf 16443654372) (lf 990885382684229668) (lf 16443654372) (lf 16443654372))) (node (node (lf 9887580933094851559428) (lf 1080971125838446656) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 92487031301390908245950482) (lf 7600923349557583544374) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51133398278219) (lf 1062924286098178056) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105591) (lf 9003074048749571244070) (lf 2105591) (lf 2105591))) (node (node (lf 83418980840616371656237074) (lf 864770298930003984) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 9224227823600260169882) (lf 1117005965339295822) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315726437) (lf 8707610877302113878028) (lf 7315726437) (lf 7315726437)) (node (lf 3490079) (lf 118760812396600) (lf 3490079) (lf 3490079))) (node (node (lf 8043618171440365453450) (lf 9150512885654113337368) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 128107668906183) (lf 1004400583371014164) (lf 128107668906183) (lf 128107668906183)) (node (lf 13429788193594314408036) (lf 765693304271880212) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3277139))) (node (node (node (lf 13355835527) (lf 83568521142296) (lf 13355835527) (lf 13355835527)) (node (lf 1368201) (lf 963865986091106350) (lf 1368201) (lf 1368201)) (node (lf 981902380672499858) (lf 1062972120894373958) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66528440393833) (lf 115454224302116) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 13892706443) (lf 131954482577520) (lf 13892706443) (lf 13892706443)) (node (lf 64324987412517) (lf 1116992771468492854) (lf 64324987412517) (lf 64324987412517)) (node (lf 1810525) (lf 891787497708126216) (lf 1810525) (lf 1810525)) (node (lf 8658034753) (lf 8707746001783609655338) (lf 8658034753) (lf 8658034753))) (node (node (lf 5838659603) (lf 9150666003643397701648) (lf 5838659603) (lf 5838659603)) (node (lf 11806492703664705568800) (lf 1080983765658763354) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1099008067021611204) (lf 945832893065134092) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3522863) (lf 972886384317087812) (lf 3522863) (lf 3522863))) (node (node (lf 10805813397) (lf 783712105391308828) (lf 10805813397) (lf 10805813397)) (node (lf 50033081278475) (lf 122608700391460) (lf 50033081278475) (lf 50033081278475)) (node (lf 1974385) (lf 9002812830075578630164) (lf 1974385) (lf 1974385)) (lf 3440993)))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 1138821) (lf 1138821)) (node (lf 1269911) (lf 9150485866255372320796) (lf 1269911) (lf 1269911)) (node (lf 15906463885) (lf 1099000915765919782) (lf 15906463885) (lf 15906463885)) (node (lf 1990771) (lf 9002902902068126203924) (lf 1990771) (lf 1990771))) (node (node (lf 13490004101) (lf 107214061666350) (lf 13490004101) (lf 13490004101)) (node (lf 164933992218636) (lf 981890277923356724) (lf 164933992218636) (lf 164933992218636)) (node (lf 47834326425623) (lf 1062977070374420584) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056315) (lf 990907372917112868) (lf 2056315) (lf 2056315))) (node (node (lf 1187981) (lf 783705503489703952) (lf 1187981) (lf 1187981)) (node (lf 1107989974220161174) (lf 8855365002464456196160) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 23623368736) (lf 8707854069482969071624) (lf 23623368736) (lf 23623368736)) (node (lf 3211529) (lf 8560172053591711318066) (lf 3211529) (lf 3211529))) (node (node (lf 10330428900450345598984) (lf 864774695634239512) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 15369576645) (lf 122604673761288) (lf 15369576645) (lf 15369576645)) (node (lf 13282196222757368004680) (lf 990910674673303564) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3375425) (lf 9003002008747719229510) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483101701) (lf 3391869) (lf 2483101701) (lf 2483101701)) (node (lf 270361) (lf 1080959575597154350) (lf 270361) (lf 270361)) (node (lf 13893198023) (lf 1004423675128807474) (lf 13893198023) (lf 13893198023)) (node (lf 68727329415253) (lf 9003056024455457079316) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10403029131) (lf 1080971125435793466) (lf 10403029131) (lf 10403029131)) (node (lf 8781505959233624260750) (lf 119852807913524) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798001593970114710) (lf 7231790284410349322248) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672658419804) (lf 118758396330022) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12013756563) (lf 79173159125008) (lf 12013756563) (lf 12013756563)) (node (lf 11511308769138242387992) (lf 981894675970031688) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 1876163) (lf 801717702841630732) (lf 1876163) (lf 1876163)) (node (lf 3375385) (lf 891820483057057848) (lf 3375385) (lf 3375385))) (node (node (lf 6107144219) (lf 837753099212242968) (lf 6107144219) (lf 6107144219)) (node (lf 1646665) (lf 1004410478438940684) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 945837291111481364) (lf 16040960235) (lf 16040960235)) (node (lf 3162443) (lf 1062977069904658536) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1006706695) (lf 927848735286345744) (lf 1006706695) (lf 1006706695)) (node (lf 1466531) (lf 9150449847353957941294) (lf 1466531) (lf 1466531)) (node (lf 63227757764691) (lf 1004413780731969604) (lf 63227757764691) (lf 63227757764691)) (node (lf 8121147447) (lf 882803388063301668) (lf 8121147447) (lf 8121147447))) (node (node (lf 702640716170477700) (lf 109962102210632) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 133603213631667) (lf 864791192335286326) (lf 133603213631667) (lf 133603213631667)) (node (lf 50033349713947) (lf 7231889363602151653384) (lf 50033349713947) (lf 50033349713947)) (node (lf 2056431) (lf 882798990016839722) (lf 2056431) (lf 2056431))) (node (node (lf 86321931657363) (lf 864770301614358544) (lf 86321931657363) (lf 86321931657363)) (node (lf 12886425756) (lf 1117005965608026190) (lf 12886425756) (lf 12886425756)) (node (lf 7852630117) (lf 972870987395973132) (lf 7852630117) (lf 7852630117)) (node (lf 3260709) (lf 118761349333048) (lf 3260709) (lf 3260709))) (node (node (lf 51129505521677) (lf 83571205898264) (lf 51129505521677) (lf 51129505521677)) (node (lf 15638012101) (lf 1004413777510744084) (lf 15638012101) (lf 15638012101)) (node (lf 7584211047) (lf 8117333085738890510356) (lf 7584211047) (lf 7584211047)) (lf 3359063))) (node (node (node (lf 7305658333200028598407) (lf 1080953531236483100) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15570616456) (lf 837769590141796404) (lf 15570616456) (lf 15570616456)) (node (lf 51132995625029) (lf 1004423676739420234) (lf 51132995625029) (lf 51132995625029)) (node (lf 13872528070710259515496) (lf 129749620293668) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 7600842263877932630150) (lf 6715299469142098378768) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64325255864341) (lf 900822185693216826) (lf 64325255864341) (lf 64325255864341)) (node (lf 51133398294557) (lf 1044909887320424456) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249018097) (lf 8560199070791429079082) (lf 17249018097) (lf 17249018097))) (node (node (lf 12282175639) (lf 7084252369413516525592) (lf 12282175639) (lf 12282175639)) (node (lf 2105537) (lf 122605479125012) (lf 2105537) (lf 2105537)) (node (lf 7047274535) (lf 1062926485121597452) (lf 7047274535) (lf 7047274535)) (node (lf 3326259) (lf 8117513256112264724548) (lf 3326259) (lf 3326259))) (node (node (lf 10537312397) (lf 981870486713958428) (lf 10537312397) (lf 10537312397)) (node (lf 12175328513094792527882) (lf 14967046180) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1657386792662171752) (lf 945837291111645204) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3539297)))) (node (node (node (node (lf 1138823) (lf 3309941) (lf 1138823) (lf 1138823)) (node (lf 1237135) (lf 1080949679992766492) (lf 1237135) (lf 1237135)) (node (lf 1941725) (lf 1004411579963850794) (lf 1941725) (lf 1941725)) (node (lf 7718199347) (lf 8117513229723985657876) (lf 7718199347) (lf 7718199347))) (node (node (lf 13490135177) (lf 119852807651363) (lf 13490135177) (lf 13490135177)) (node (lf 11142328850567594819598) (lf 927851479636181044) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 119311441748167) (lf 630578717038575624) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389615675) (lf 120960775323684) (lf 8389615675) (lf 8389615675))) (node (node (lf 1204243) (lf 783705505637187600) (lf 1204243) (lf 1204243)) (node (lf 31339772813337) (lf 981890277923520576) (lf 31339772813337) (lf 31339772813337)) (node (lf 876647) (lf 666609713080860684) (lf 876647) (lf 876647)) (node (lf 3244301) (lf 9002902918560800620594) (lf 3244301) (lf 3244301))) (node (node (lf 88520954912905) (lf 981868287690702872) (lf 88520954912905) (lf 88520954912905)) (node (lf 1630279) (lf 1004418174752014344) (lf 1630279) (lf 1630279)) (node (lf 16712016101) (lf 8560280119092047478796) (lf 16712016101) (lf 16712016101)) (node (lf 3506497) (lf 8707908148962381332554) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630618117) (lf 3359103) (lf 4630618117) (lf 4630618117)) (node (lf 10805813401) (lf 819750795330633774) (lf 10805813401) (lf 10805813401)) (node (lf 16040714383) (lf 1099000916571226162) (lf 16040714383) (lf 16040714383)) (node (lf 68727329169461) (lf 118758396182564) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13624270987) (lf 927847087293972544) (lf 13624270987) (lf 13624270987)) (node (lf 1581201) (lf 981902372551442484) (lf 1581201) (lf 1581201)) (node (lf 136903761928345) (lf 9002677715489687502856) (lf 136903761928345) (lf 136903761928345)) (node (lf 14020088513050675347548) (lf 9002893904764476096550) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1220629) (lf 819734305340571664) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957843482) (lf 9150566955237920948296) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1892547) (lf 945832893064970252) (lf 1892547) (lf 1892547)) (node (lf 3522841) (lf 1044942872669356088) (lf 3522841) (lf 3522841))) (node (node (lf 10537361547) (lf 864774696976515096) (lf 10537361547) (lf 10537361547)) (node (lf 57729259970569) (lf 122610043158540) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 1062930883167944724) (lf 16040943819) (lf 16040943819)) (node (lf 3342667) (lf 9003056064037875679324) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4764852231) (lf 1080971122617221136) (lf 4764852231) (lf 4764852231)) (node (lf 10847144907794593103878) (lf 900815591307804718) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 63228026216531) (lf 1044957722250641476) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130775) (lf 118759201587236) (lf 16712130775) (lf 16712130775))) (node (node (lf 3154255887) (lf 1080977171206242382) (lf 3154255887) (lf 3154255887)) (node (lf 1089973376620322978) (lf 9150512902146787754038) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 138003542139035) (lf 8707628889501600137224) (lf 138003542139035) (lf 138003542139035)) (node (lf 1958079) (lf 118758664765482) (lf 1958079) (lf 1958079))) (node (node (lf 85772108734610) (lf 900799098633388048) (lf 85772108734610) (lf 85772108734610)) (node (lf 516155) (lf 1080983764853276756) (lf 516155) (lf 516155)) (node (lf 7852564517) (lf 801717703244398604) (lf 7852564517) (lf 7852564517)) (node (lf 3211559) (lf 120960775323704) (lf 3211559) (lf 3211559))) (node (node (lf 10478164980977407000588) (lf 1080947481775046680) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 128106595131529) (lf 1044957719029415956) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449731119) (lf 801722101290909716) (lf 7449731119) (lf 7449731119)) (lf 3539287))) (node (node (node (lf 40133852274697) (lf 837765199141748782) (lf 40133852274697) (lf 40133852274697)) (node (lf 102816082649227) (lf 1080963973643681844) (lf 102816082649227) (lf 102816082649227)) (node (lf 46734814781461) (lf 122610043732050) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775554777) (lf 118760409694244) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1224988445433233416) (lf 8043465042451602014224) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 31339772796967) (lf 1080966172667183162) (lf 31339772796967) (lf 31339772796967)) (node (lf 8389369885) (lf 972885280778911752) (lf 8389369885) (lf 8389369885)) (node (lf 3187075) (lf 9003001993354556440618) (lf 3187075) (lf 3187075))) (node (node (lf 12282159239) (lf 702645113075236888) (lf 12282159239) (lf 12282159239)) (node (lf 614467) (lf 122608834625599) (lf 614467) (lf 614467)) (node (lf 15638257863) (lf 972885281047347212) (lf 15638257863) (lf 15638257863)) (node (lf 3473719) (lf 1044953873959944260) (lf 3473719) (lf 3473719))) (node (node (lf 8117288054694580748428) (lf 7084369465202851627036) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13893197963) (lf 134155384815652) (lf 13893197963) (lf 13893197963)) (node (lf 132507192107241) (lf 1062930883168108564) (lf 132507192107241) (lf 132507192107241)) (lf 3260771))))) (node (node (node (node (node (lf 155653) (lf 3309929) (lf 155653) (lf 155653)) (node (lf 188431) (lf 7600923335263932383260) (lf 188431) (lf 188431)) (node (lf 1810635) (lf 1004411579695415334) (lf 1810635) (lf 1810635)) (node (lf 16175177961) (lf 8117450179329202356244) (lf 16175177961) (lf 16175177961))) (node (node (lf 9740205143287027277828) (lf 981880387217866798) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1053937981793255562) (lf 1080966172666970164) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 64327135043605) (lf 122610312216668) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303956185305) (lf 118760543928356) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 9731956877) (lf 702640710196887568) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730988573316399126) (lf 900825484228100160) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1827035) (lf 9002902895471056437256) (lf 1827035) (lf 1827035)) (node (lf 3285391) (lf 118759201636402) (lf 3285391) (lf 3285391))) (node (node (lf 13745439023113) (lf 7379481339386699038744) (lf 13745439023113) (lf 13745439023113)) (node (lf 1728707) (lf 127558314950719) (lf 1728707) (lf 1728707)) (node (lf 16577781927) (lf 8560181039900245147660) (lf 16577781927) (lf 16577781927)) (node (lf 3309881) (lf 9003002007648207601732) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (node (lf 8191210140627507527822) (lf 9150666010240467468316) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15906611341) (lf 1062972119015325738) (lf 15906611341) (lf 15906611341)) (node (lf 16577880275) (lf 1044953870738718740) (lf 16577880275) (lf 16577880275))) (node (node (lf 5033271307) (lf 864791194952532022) (lf 5033271307) (lf 5033271307)) (node (lf 11745419407) (lf 109959484866612) (lf 11745419407) (lf 11745419407)) (node (lf 135804116164807) (lf 972854494452875272) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846250203) (lf 1062970465587003428) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570453523) (lf 837748699420852240) (lf 5570453523) (lf 5570453523)) (node (lf 35737953542169) (lf 9150548936441364922432) (lf 35737953542169) (lf 35737953542169)) (node (lf 876579) (lf 7748299120674179547148) (lf 876579) (lf 876579)) (node (lf 3457297) (lf 1044953872751984690) (lf 3457297) (lf 3457297))) (node (node (lf 7969714099905612644488) (lf 7379517368183718068248) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 98531217821732469624815622) (lf 1099000913752653832) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9150666052579048063176) (lf 9003074034455920082956) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3227973) (lf 8560280157574954451026) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10000343173) (lf 107215269134371) (lf 10000343173) (lf 10000343173)) (node (lf 864779649611399312) (lf 9150422825756193669166) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 16174932169) (lf 14497079352) (lf 16174932169) (lf 16174932169)) (node (lf 136355885498596) (lf 891806189405683748) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1140957195) (lf 981890282822516800) (lf 1140957195) (lf 1140957195)) (node (lf 32439284441139) (lf 131949717749812) (lf 32439284441139) (lf 32439284441139)) (node (lf 1117012018962432152) (lf 891787497707962376) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 974959) (lf 1062968270456193062) (lf 974959) (lf 974959))) (node (node (lf 46732801187861) (lf 837748703850086416) (lf 46732801187861) (lf 46732801187861)) (node (lf 16845856939) (lf 963883575726997582) (lf 16845856939) (lf 16845856939)) (node (lf 1990819) (lf 6272640659568023879692) (lf 1990819) (lf 1990819)) (node (lf 3408159) (lf 1044943972181000248) (lf 3408159) (lf 3408159))) (node (node (lf 12550627467) (lf 9150485864056349065240) (lf 12550627467) (lf 12550627467)) (node (lf 14564270279) (lf 122605478903828) (lf 14564270279) (lf 14564270279)) (node (lf 1941613) (lf 972868788909555732) (lf 1941613) (lf 1941613)) (lf 3539279))) (node (node (node (lf 11208302727) (lf 837759151089598488) (lf 11208302727) (lf 11208302727)) (node (lf 12282290311) (lf 1080959575597416494) (lf 12282290311) (lf 12282290311)) (node (lf 102158438020455122562727954) (lf 122610043633734) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577650871) (lf 107756703383588) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731956875) (lf 1117012565295038554) (lf 9731956875) (lf 9731956875)) (node (lf 31339638579221) (lf 8855401025763917086774) (lf 31339638579221) (lf 31339638579221)) (node (lf 9224371956933029675162) (lf 8560090965708674318344) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658067521) (lf 7305793452179133595690) (lf 8658067521) (lf 8658067521))) (node (node (lf 3691192343) (lf 963849493416689680) (lf 3691192343) (lf 3691192343)) (node (lf 1564855) (lf 136347764326484) (lf 1564855) (lf 1564855)) (node (lf 16443613413) (lf 882782497342423052) (lf 16443613413) (lf 16443613413)) (node (lf 3408175) (lf 1098999263142838328) (lf 3408175) (lf 3408175))) (node (node (lf 10537361549) (lf 783712102706954268) (lf 10537361549) (lf 10537361549)) (node (lf 8560262138234951729288) (lf 122606955348004) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040911023) (lf 8117369114535909539860) (lf 16040911023) (lf 16040911023)) (lf 3318163)))) (node (node (node (node (lf 286739) (lf 3375473) (lf 286739) (lf 286739)) (node (lf 1319063) (lf 900805693018800156) (lf 1319063) (lf 1319063)) (node (lf 15906463941) (lf 1004423674323501094) (lf 15906463941) (lf 15906463941)) (node (lf 1974509) (lf 972886381095862292) (lf 1974509) (lf 1974509))) (node (node (lf 13490004103) (lf 1116988376039227438) (lf 13490004103) (lf 13490004103)) (node (lf 7315218445) (lf 927847081589604404) (lf 7315218445) (lf 7315218445)) (node (lf 12544308438262509764628) (lf 1044957723861254236) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1121531563521933528) (lf 1044946171204288548) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 9731940489) (lf 8855139796094808195088) (lf 9731940489) (lf 9731940489)) (node (lf 135801968320663) (lf 9150485886046581620800) (lf 135801968320663) (lf 135801968320663)) (node (lf 23623073824) (lf 1044953869933412360) (lf 23623073824) (lf 23623073824)) (node (lf 3350935) (lf 1098976173398360114) (lf 3350935) (lf 3350935))) (node (node (lf 31337759285257) (lf 9150368770466037219352) (lf 31337759285257) (lf 31337759285257)) (node (lf 11953940559313576148996) (lf 1004393985495842824) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66528037642313) (lf 972892977628856332) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506491) (lf 1044953874094161990) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (node (lf 270365) (lf 864786790262145070) (lf 270365) (lf 270365)) (node (lf 43435743043599) (lf 1004413779524010034) (lf 43435743043599) (lf 43435743043599)) (node (lf 16309182643) (lf 8707854076080038838292) (lf 16309182643) (lf 16309182643))) (node (node (lf 5033385995) (lf 864793393975787578) (lf 5033385995) (lf 5033385995)) (node (lf 131403384971431) (lf 1117005965339246644) (lf 131403384971431) (lf 131403384971431)) (node (lf 8191327264458147414166) (lf 666607514057605128) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 70926889558109) (lf 1099008059235991588) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 14161191059) (lf 79170474770448) (lf 14161191059) (lf 14161191059)) (node (lf 11511056563710617616408) (lf 1116998269026631744) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1892581) (lf 8707529812508821061644) (lf 1892581) (lf 1892581)) (node (lf 3277077) (lf 8707908135768241799218) (lf 3277077) (lf 3277077))) (node (node (lf 972865490711117960) (lf 9150404799263056248856) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 8486430125394151096454) (lf 1004396184787566604) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449960523) (lf 81367618846740) (lf 7449960523) (lf 7449960523)) (node (lf 3162439) (lf 9003074072938827055186) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221666949) (lf 837759150552727568) (lf 13221666949) (lf 13221666949)) (node (lf 417827) (lf 864786791604420654) (lf 417827) (lf 417827)) (node (lf 131955221397648) (lf 129757338239032) (lf 131955221397648) (lf 131955221397648)) (node (lf 16645005540) (lf 1044928579017981988) (lf 16645005540) (lf 16645005540))) (node (node (lf 10537246859) (lf 1116999922857476160) (lf 10537246859) (lf 10537246859)) (node (lf 92487031319405306755432466) (lf 864791189650931766) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51133398278171) (lf 1098953083654012936) (lf 51133398278171) (lf 51133398278171)) (node (lf 2105583) (lf 801734195918815274) (lf 2105583) (lf 2105583))) (node (node (lf 83418980840614172431630340) (lf 7896071233846752313360) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12953542813) (lf 113258019848270) (lf 12953542813) (lf 12953542813)) (node (lf 7852597349) (lf 765688906225369100) (lf 7852597349) (lf 7852597349)) (node (lf 3522847) (lf 990902974870536248) (lf 3522847) (lf 3522847))) (node (node (lf 1286173) (lf 981868287690965016) (lf 1286173) (lf 1286173)) (node (lf 119310502125705) (lf 122605479067668) (lf 119310502125705) (lf 119310502125705)) (node (lf 131957302051044) (lf 7231889370199221420052) (lf 131957302051044) (lf 131957302051044)) (lf 3342675))) (node (node (node (lf 11208417415) (lf 783715955829489692) (lf 11208417415) (lf 11208417415)) (node (lf 1908903) (lf 9150666020136072118318) (lf 1908903) (lf 1908903)) (node (lf 1089988771729391762) (lf 1099000917913403462) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528440295481) (lf 14495973412) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 11745222791) (lf 5756068777307456864272) (lf 11745222791) (lf 11745222791)) (node (lf 64324987412501) (lf 7379562422871689527354) (lf 64324987412501) (lf 64324987412501)) (node (lf 6241869909) (lf 945830694041878536) (lf 6241869909) (lf 6241869909)) (node (lf 1056881) (lf 9002893906963499352106) (lf 1056881) (lf 1056881))) (node (node (lf 5838921751) (lf 1080943083728535568) (lf 5838921751) (lf 5838921751)) (node (lf 1441222253865320480) (lf 1117012562677792858) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1892455) (lf 118756651499532) (lf 1892455) (lf 1892455)) (node (lf 3162419) (lf 8707755023276515573828) (lf 3162419) (lf 3162419))) (node (node (lf 121506840682645) (lf 864776894657495068) (lf 121506840682645) (lf 121506840682645)) (node (lf 58829174300683) (lf 122608834625572) (lf 58829174300683) (lf 58829174300683)) (node (lf 70926084186217) (lf 882786895388934164) (lf 70926084186217) (lf 70926084186217)) (lf 3473761)))) (node (node (node (node (lf 1204357) (lf 3506545) (lf 1204357) (lf 1204357)) (node (lf 1269903) (lf 900805695703154716) (lf 1269903) (lf 1269903)) (node (lf 1810629) (lf 93462716678186) (lf 1810629) (lf 1810629)) (node (lf 7852679251) (lf 8560199058696801173524) (lf 7852679251) (lf 7852679251))) (node (node (lf 10268844169) (lf 105557411659811) (lf 10268844169) (lf 10268844169)) (node (lf 1433647) (lf 1080969471201902644) (lf 1433647) (lf 1433647)) (node (lf 1540295949585891398) (lf 1099005867393450088) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 8389615731) (lf 1044950569250865188) (lf 8389615731) (lf 8389615731))) (node (node (lf 10805715081) (lf 6862972500923845558288) (lf 10805715081) (lf 10805715081)) (node (lf 1107989974220062870) (lf 9150512907644345892928) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 843877) (lf 9003001974662858768392) (lf 843877) (lf 843877)) (node (lf 3227913) (lf 9002893911361545863218) (lf 3227913) (lf 3227913))) (node (node (lf 84122774184073) (lf 900803493190074392) (lf 84122774184073) (lf 84122774184073)) (node (lf 13490495621) (lf 1004410478170505224) (lf 13490495621) (lf 13490495621)) (node (lf 13282196226605860044872) (lf 1044953870201847820) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3408193) (lf 8707908146763358076998) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (node (lf 4362346513) (lf 1116988373152989230) (lf 4362346513) (lf 4362346513)) (node (lf 16040714443) (lf 1044957721042681906) (lf 16040714443) (lf 16040714443)) (node (lf 68727597867093) (lf 9003074038853966594068) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11476770955) (lf 1116994973108994106) (lf 11476770955) (lf 11476770955)) (node (lf 1581231) (lf 131948912214068) (lf 1581231) (lf 1581231)) (node (lf 136903762043081) (lf 7305577260705321746440) (lf 136903762043081) (lf 136903762043081)) (node (lf 14020102025499227619436) (lf 1062940778772758566) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14161240211) (lf 7084369458605781860368) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 1080973869248577608) (lf 1531963) (lf 1531963)) (node (lf 1876131) (lf 76969572335628) (lf 1876131) (lf 1876131)) (node (lf 3424537) (lf 945863679390810168) (lf 3424537) (lf 3424537))) (node (node (lf 6107127819) (lf 8855274908481676066840) (lf 6107127819) (lf 6107127819)) (node (lf 57729259987013) (lf 1004411577950584844) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846266603) (lf 118757188206612) (lf 16846266603) (lf 16846266603)) (node (lf 3244363) (lf 1099005866923688040) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1543577607) (lf 89619862028304) (lf 1543577607) (lf 1543577607)) (node (lf 10773348927598900822020) (lf 864786794288775214) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 47834460741651) (lf 1004418178778546244) (lf 47834460741651) (lf 47834460741651)) (node (lf 7986667575) (lf 891810587452260388) (lf 7986667575) (lf 7986667575))) (node (node (lf 1171471) (lf 1117002666804314147) (lf 1171471) (lf 1171471)) (node (lf 133602945163411) (lf 900819986669961270) (lf 133602945163411) (lf 133602945163411)) (node (lf 12765696388745191374874) (lf 7305676339897124077576) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2023663) (lf 891806189405798442) (lf 2023663) (lf 2023663))) (node (node (lf 86321931657349) (lf 8043681215233716191248) (lf 86321931657349) (lf 86321931657349)) (node (lf 1523868) (lf 981902372551442516) (lf 1523868) (lf 1523868)) (node (lf 7315693637) (lf 8117333081340843999244) (lf 7315693637) (lf 7315693637)) (node (lf 3309861) (lf 990907372917112888) (lf 3309861) (lf 3309861))) (node (node (lf 51129237020685) (lf 8855419023669752184856) (lf 51129237020685) (lf 51129237020685)) (node (lf 13490495625) (lf 1004418175557320724) (lf 13490495625) (lf 13490495625)) (node (lf 7584211023) (lf 8560054943508725055508) (lf 7584211023) (lf 7584211023)) (lf 3424599))) (node (node (node (lf 1122313) (lf 1080971123422527516) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 864791188308672564) (lf 1400875) (lf 1400875)) (node (lf 64327672045651) (lf 1044957722653294666) (lf 64327672045651) (lf 64327672045651)) (node (lf 13872528070710259515448) (lf 134148203675684) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1187857) (lf 6862873421732043227152) (lf 1187857) (lf 1187857)) (node (lf 64324987297813) (lf 8855337977568157040698) (lf 64324987297813) (lf 64324987297813)) (node (lf 68725718605853) (lf 1062924286098341896) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249018049) (lf 990910676686569514) (lf 17249018049) (lf 17249018049))) (node (node (lf 14429659287) (lf 7600761203478323494936) (lf 14429659287) (lf 14429659287)) (node (lf 1597507) (lf 14965792804) (lf 1597507) (lf 1597507)) (node (lf 6912794663) (lf 1098955282677432332) (lf 6912794663) (lf 6912794663)) (node (lf 3424565) (lf 8560235113882099269700) (lf 3424565) (lf 3424565))) (node (node (lf 121506572181645) (lf 1080949679992504348) (lf 121506572181645) (lf 121506572181645)) (node (lf 12175328519691862294538) (lf 122610311200804) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1657395039200723052) (lf 118757188370452) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3162467)))) (node (node (node (node (lf 1204359) (lf 3342709) (lf 1204359) (lf 1204359)) (node (lf 1564823) (lf 1116978477548601372) (lf 1564823) (lf 1564823)) (node (lf 1810573) (lf 1004413778987139114) (lf 1810573) (lf 1810573)) (node (lf 16577896691) (lf 8560235087493820203028) (lf 16577896691) (lf 16577896691))) (node (node (lf 7379382255801213173892) (lf 131952334995508) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 91277957943849737030778894) (lf 109956800512052) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 135804250415315) (lf 6272523563778688778248) (lf 135804250415315) (lf 135804250415315)) (node (lf 8255266907) (lf 127557845188644) (lf 8255266907) (lf 8255266907))) (node (node (lf 3422724115) (lf 8855220860888101011472) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136309) (lf 1080969471202066496) (lf 66524279136309) (lf 66524279136309)) (node (lf 942183) (lf 6272559594774731063308) (lf 942183) (lf 942183)) (node (lf 3326221) (lf 8560199075189475590194) (lf 3326221) (lf 3326221))) (node (node (lf 119307817394325) (lf 1080947480969248792) (lf 119307817394325) (lf 119307817394325)) (node (lf 47834058006599) (lf 122610043125768) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638241481) (lf 8707854071681992327180) (lf 15638241481) (lf 15638241481)) (node (lf 3522881) (lf 9003074068540780544074) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483200005) (lf 3383707) (lf 2483200005) (lf 2483200005)) (node (lf 10805813393) (lf 9150404811357684154414) (lf 10805813393) (lf 10805813393)) (node (lf 8781650092016033906830) (lf 122608700391480) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 112434676557187077582389332) (lf 1062940778772611108) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 11476885643) (lf 927848738507571264) (lf 11476885643) (lf 11476885643)) (node (lf 1974465) (lf 1080983764853276724) (lf 1974465) (lf 1974465)) (node (lf 136354006221000) (lf 765686706262540296) (lf 136354006221000) (lf 136354006221000)) (node (lf 14020102025498824900700) (lf 972886382303821862) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 46730922074131) (lf 7084387473004291375120) (lf 46730922074131) (lf 46730922074131)) (node (lf 12550824107) (lf 981894678251782216) (lf 12550824107) (lf 12550824107)) (node (lf 1892515) (lf 118756651335692) (lf 1892515) (lf 1892515)) (node (lf 3391773) (lf 1062957271447273528) (lf 3391773) (lf 3391773))) (node (node (lf 12550643867) (lf 8855301930079440338968) (lf 12550643867) (lf 12550643867)) (node (lf 13490512069) (lf 1004423672578670604) (lf 13490512069) (lf 13490512069)) (node (lf 16040943787) (lf 1098959680723779604) (lf 16040943787) (lf 16040943787)) (node (lf 3359055) (lf 9003074078436385194076) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4764917767) (lf 89619862355984) (lf 4764917767) (lf 4764917767)) (node (lf 10847144912192639614982) (lf 927837186387722286) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 50033618214931) (lf 1062972120760156228) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130743) (lf 990889780730806308) (lf 16712130743) (lf 16712130743))) (node (node (lf 5301739535) (lf 117653516222531) (lf 5301739535) (lf 5301739535)) (node (lf 1089971177395601554) (lf 981884780365381686) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 138003407855819) (lf 801715504221143048) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445859000902036996286) (lf 990885382684344362) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 83572884127876) (lf 981863889644453904) (lf 83572884127876) (lf 83572884127876)) (node (lf 516151) (lf 1117012562409111636) (lf 516151) (lf 516151)) (node (lf 6778560549) (lf 972875385442549772) (lf 6778560549) (lf 6778560549)) (node (lf 3309863) (lf 127557845188664) (lf 3309863) (lf 3309863))) (node (node (lf 10478164982626875768844) (lf 1116976278794076184) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 15638143177) (lf 1062972117538930708) (lf 15638143177) (lf 15638143177)) (node (lf 16175194319) (lf 7231925398996240449556) (lf 16175194319) (lf 16175194319)) (lf 3359067))) (node (node (node (lf 9739988966106397196292) (lf 864786796906020910) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 129205167055019) (lf 1116992771199516724) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327135158293) (lf 1004423677276291154) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775456473) (lf 990899676335603748) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1224996691971784716) (lf 8855121781696298680336) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 31339772796951) (lf 1116994970223018042) (lf 31339772796951) (lf 31339772796951)) (node (lf 68725718556701) (lf 8707745983091911983112) (lf 68725718556701) (lf 68725718556701)) (node (lf 3195139) (lf 8707908131370195288106) (lf 3195139) (lf 3195139))) (node (node (lf 14429642887) (lf 783709901536215064) (lf 14429642887) (lf 14429642887)) (node (lf 680003) (lf 122609103093823) (lf 680003) (lf 680003)) (node (lf 15638257831) (lf 8560172032700990390284) (lf 15638257831) (lf 15638257831)) (node (lf 3506487) (lf 1062968272469459012) (lf 3506487) (lf 3506487))) (node (node (lf 270363) (lf 8855256896282189807644) (lf 270363) (lf 270363)) (node (lf 15772377291) (lf 1004396186532397094) (lf 15772377291) (lf 15772377291)) (node (lf 16175194349) (lf 1098959680723943444) (lf 16175194349) (lf 16175194349)) (lf 3309923))))) (node (node (node (node (node (lf 155655) (lf 3178861) (lf 155655) (lf 155655)) (node (lf 516111) (lf 864776895999770652) (lf 516111) (lf 516111)) (node (lf 1941707) (lf 1004413778718703654) (lf 1941707) (lf 1941707)) (node (lf 16175177961) (lf 8560172037099036901396) (lf 16175177961) (lf 16175177961))) (node (node (lf 84122371432583) (lf 1080959579020197934) (lf 84122371432583) (lf 84122371432583)) (node (lf 1053944578863022218) (lf 1116994970222805044) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12544308438262509879364) (lf 127558315868264) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9445854497302812360920) (lf 1044943972181000228) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 9731956873) (lf 6715317483540607893520) (lf 9731956873) (lf 9731956873)) (node (lf 100617327796375) (lf 7896107289032050409536) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827031) (lf 972892977360420872) (lf 1827031) (lf 1827031)) (node (lf 3293443) (lf 990889780730855474) (lf 3293443) (lf 3293443))) (node (node (lf 31337759301653) (lf 7600842268271616311320) (lf 31337759301653) (lf 31337759301653)) (node (lf 1613893) (lf 1004379691844468744) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 8707754992490189996044) (lf 15503777959) (lf 15503777959)) (node (lf 3326265) (lf 8707908145663846449220) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1335443) (lf 3473785) (lf 1335443) (lf 1335443)) (node (lf 2214830105) (lf 1080949680798302236) (lf 2214830105) (lf 2214830105)) (node (lf 1062970471896088716) (lf 122607492333618) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16577880243) (lf 1062968269248233492) (lf 16577880243) (lf 16577880243))) (node (node (lf 2885804043) (lf 878307492667850806) (lf 2885804043) (lf 2885804043)) (node (lf 16040452263) (lf 113255335444532) (lf 16040452263) (lf 16040452263)) (node (lf 118211661586583) (lf 8559919828922833928200) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846250171) (lf 1098999263142838308) (lf 16846250171) (lf 16846250171))) (node (node (lf 10134659219) (lf 864770297587728400) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023605) (lf 963875881695756352) (lf 66524816023605) (lf 66524816023605)) (node (lf 942147) (lf 972858892767887372) (lf 942147) (lf 942147)) (node (lf 3490065) (lf 1062968271261499442) (lf 3490065) (lf 3490065))) (node (node (lf 972865490711134356) (lf 7600878297068635340824) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 118211393167559) (lf 1004384090159480844) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925227) (lf 747678904554389524) (lf 1925227) (lf 1925227)) (node (lf 3260741) (lf 9003002015344788996178) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221568645) (lf 734172510832263184) (lf 13221568645) (lf 13221568645)) (node (lf 303139) (lf 837765196524503086) (lf 303139) (lf 303139)) (node (lf 1974473) (lf 14967046200) (lf 1974473) (lf 1974473)) (node (lf 16645005554) (lf 945849385739436068) (lf 16645005554) (lf 16645005554))) (node (node (lf 1140957189) (lf 981891934036115520) (lf 1140957189) (lf 1140957189)) (node (lf 63225610018867) (lf 136347764326452) (lf 63225610018867) (lf 63225610018867)) (node (lf 136354006106264) (lf 118756382900232) (lf 136354006106264) (lf 136354006106264)) (node (lf 14093889000144529899582) (lf 1098997067475222566) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 83417800140907063963435012) (lf 7379562399781945344016) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16845856923) (lf 981897974504915022) (lf 16845856923) (lf 16845856923)) (node (lf 8929278100447367282850) (lf 7305658327697637818380) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440927) (lf 1062958370958917688) (lf 3440927) (lf 3440927))) (node (node (lf 14698111115) (lf 927825091759816728) (lf 14698111115) (lf 14698111115)) (node (lf 15638012103) (lf 1004393986301149204) (lf 15638012103) (lf 15638012103)) (node (lf 7584194667) (lf 9002758786880050085908) (lf 7584194667) (lf 7584194667)) (lf 3162451))) (node (node (node (lf 13355786375) (lf 864780748853870616) (lf 13355786375) (lf 13355786375)) (node (lf 15503646887) (lf 1116988373153251374) (lf 15503646887) (lf 15503646887)) (node (lf 133605361344659) (lf 1004423676470984774) (lf 133605361344659) (lf 133605361344659)) (node (lf 9150697582724241866934) (lf 108856349229092) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13892722831) (lf 1117024659922944112) (lf 13892722831) (lf 13892722831)) (node (lf 64325255864371) (lf 9150666024534118629430) (lf 64325255864371) (lf 64325255864371)) (node (lf 9224371956933029609626) (lf 9002812823478508863496) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658034801) (lf 972885283060613162) (lf 8658034801) (lf 8658034801))) (node (node (lf 5838675991) (lf 9150566924451595370512) (lf 5838675991) (lf 5838675991)) (node (lf 1564847) (lf 981902374833176662) (lf 1564847) (lf 1564847)) (node (lf 15906676933) (lf 891789696731381772) (lf 15906676933) (lf 15906676933)) (node (lf 3457327) (lf 1062977062656868408) (lf 3457327) (lf 3457327))) (node (node (lf 14832345243) (lf 8855220867485170778140) (lf 14832345243) (lf 14832345243)) (node (lf 1663051) (lf 122607492284452) (lf 1663051) (lf 1663051)) (node (lf 16040714415) (lf 8560090972305744085012) (lf 16040714415) (lf 16040714415)) (lf 3375457)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408241) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1319055) (lf 8043681221830785957916) (lf 1319055) (lf 1319055)) (node (lf 13624713357) (lf 1044957720237375526) (lf 13624713357) (lf 13624713357)) (node (lf 1974505) (lf 8117459186528457113620) (lf 1974505) (lf 1974505))) (node (node (lf 10268778629) (lf 1116988373153112110) (lf 10268778629) (lf 10268778629)) (node (lf 7315169293) (lf 105558753935412) (lf 7315169293) (lf 7315169293)) (node (lf 1761367) (lf 1062972122370768988) (lf 1761367) (lf 1761367)) (node (lf 1153058410315186392) (lf 1098989367538040868) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 9731940489) (lf 9150287701274697891856) (lf 9731940489) (lf 9731940489)) (node (lf 855784546461073558) (lf 900825486912454720) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 193522637176864) (lf 1062968268442927112) (lf 193522637176864) (lf 193522637176864)) (node (lf 3482023) (lf 7305793456577180106802) (lf 3482023) (lf 3482023))) (node (node (lf 10330320810210796666888) (lf 783709906368053272) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 97926681115941660810297348) (lf 1004396184519131144) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282196226605860044900) (lf 8560235083095773691916) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522875) (lf 1062968272603676742) (lf 3522875) (lf 3522875)))) (node (node (node (lf 872488965) (lf 3219847) (lf 872488965) (lf 872488965)) (node (lf 2214797329) (lf 900815587817979950) (lf 2214797329) (lf 2214797329)) (node (lf 1504262753983479822) (lf 1004418177570586674) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 9224480056519836713138) (lf 9003001981259928535060) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5033517067) (lf 878307492936286266) (lf 5033517067) (lf 5033517067)) (node (lf 131403384971407) (lf 113258019799092) (lf 131403384971407) (lf 131403384971407)) (node (lf 9076798002144061571222) (lf 6567707497755597504520) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 70926889492573) (lf 8707628905994274553894) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 12013723795) (lf 1080943082922737680) (lf 12013723795) (lf 12013723795)) (node (lf 11511308769138242404404) (lf 8043708267617806041160) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1925349) (lf 9002677717688710758412) (lf 1925349) (lf 1925349)) (node (lf 3293461) (lf 9003056040948131495986) (lf 3293461) (lf 3293461))) (node (node (lf 1269787) (lf 819738703387082776) (lf 1269787) (lf 1269787)) (node (lf 8486466154191170060422) (lf 1004400582834143244) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8255266891) (lf 882786895388770324) (lf 8255266891) (lf 8255266891)) (node (lf 3227975) (lf 1044956074325377116) (lf 3227975) (lf 3227975)))) (node (node (node (lf 882786900221427845) (lf 864780748316999696) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1368227) (lf 7896071250339426730030) (lf 1368227) (lf 1368227)) (node (lf 1728595) (lf 134155384815672) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 1098971775351734308) (lf 2023543) (lf 2023543))) (node (node (lf 10537279629) (lf 105564056027200) (lf 10537279629) (lf 10537279629)) (node (lf 92487031319406406267060242) (lf 8855301946572114755638) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 67626206978123) (lf 7748380183268449107976) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105567) (lf 8707664936990316838954) (lf 2105567) (lf 2105567))) (node (node (lf 83418980840616371454885892) (lf 8043645186436697161744) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12886425756) (lf 981897976786665550) (lf 12886425756) (lf 12886425756)) (node (lf 7047258181) (lf 7231889365801174908940) (lf 7047258181) (lf 7047258181)) (node (lf 3178789) (lf 1044946171204288568) (lf 3178789) (lf 3178789))) (node (node (lf 51129237069837) (lf 1080947480969510936) (lf 51129237069837) (lf 51129237069837)) (node (lf 128106595147913) (lf 1004410478975811604) (lf 128106595147913) (lf 128106595147913)) (node (lf 1957999) (lf 7748398204264028389396) (lf 1957999) (lf 1957999)) (lf 3391829))) (node (node (node (lf 13355901063) (lf 819744752848519196) (lf 13355901063) (lf 13355901063)) (node (lf 15637733513) (lf 1080959576402952238) (lf 15637733513) (lf 15637733513)) (node (lf 1089990970752647314) (lf 1004418179181199434) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 70926621122665) (lf 120952453529636) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 13892706439) (lf 6420151563962208682000) (lf 13892706439) (lf 13892706439)) (node (lf 31339638464533) (lf 7600923351756606799930) (lf 31339638464533) (lf 31339638464533)) (node (lf 8389369947) (lf 118756383064072) (lf 8389369947) (lf 8389369947)) (node (lf 8657969217) (lf 8560181056392919564330) (lf 8657969217) (lf 8657969217))) (node (node (lf 10268893331) (lf 1116971880747565072) (lf 10268893331) (lf 10268893331)) (node (lf 11806492703664705568800) (lf 1117024657305698416) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7986815079) (lf 990868890009927692) (lf 7986815079) (lf 7986815079)) (node (lf 3277107) (lf 9002902928456405270596) (lf 3277107) (lf 3277107))) (node (node (lf 10805813389) (lf 900805692213329948) (lf 10805813389) (lf 10805813389)) (node (lf 12175328519692063694914) (lf 122609103093796) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13577380161132323242088) (lf 891794094777892884) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3490145)))) (node (node (node (node (lf 1335429) (lf 3539313) (lf 1335429) (lf 1335429)) (node (lf 1564827) (lf 7896134290838605381660) (lf 1564827) (lf 1564827)) (node (lf 1941701) (lf 122606955462698) (lf 1941701) (lf 1941701)) (node (lf 7852679219) (lf 9002920916466635718676) (lf 7852679219) (lf 7852679219))) (node (node (lf 110511187435657) (lf 105557613084724) (lf 110511187435657) (lf 110511187435657)) (node (lf 11142112669538808283150) (lf 1116998268757737524) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1540295949585891350) (lf 1099008066416705644) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 8389615723) (lf 1062964968028782628) (lf 8389615723) (lf 8389615723))) (node (node (lf 1187977) (lf 7084333429808762830864) (lf 1187977) (lf 1187977)) (node (lf 9076653868811560468630) (lf 927847084676726848) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942181) (lf 8707908112678497615880) (lf 942181) (lf 942181)) (node (lf 3293449) (lf 972886383109128242) (lf 3293449) (lf 3293449))) (node (node (lf 119307280507029) (lf 83568521281560) (lf 119307280507029) (lf 119307280507029)) (node (lf 15369543813) (lf 1004411577682149384) (lf 15369543813) (lf 15369543813)) (node (lf 13282196226605860028488) (lf 1062968268711362572) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3440961) (lf 9003056051943247773766) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1409392645) (lf 3506557) (lf 1409392645) (lf 1409392645)) (node (lf 270353) (lf 95665833541678) (lf 270353) (lf 270353)) (node (lf 16040714439) (lf 1062972119552196658) (lf 16040714439) (lf 16040714439)) (node (lf 68727597867061) (lf 765703198936973348) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13624254603) (lf 102265521143866) (lf 13624254603) (lf 13624254603)) (node (lf 1433745) (lf 136347495596084) (lf 1433745) (lf 1433745)) (node (lf 119311441666201) (lf 7748299118475156291592) (lf 119311441666201) (lf 119311441666201)) (node (lf 14020102025499227619420) (lf 7748515307749944885286) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14161436819) (lf 8855256889685120040976) (lf 14161436819) (lf 14161436819)) (node (lf 11584834533905444192282) (lf 1117002666804412488) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1925351) (lf 882782497342259212) (lf 1925351) (lf 1925351)) (node (lf 3473689) (lf 118760409694264) (lf 3473689) (lf 3473689))) (node (node (lf 6107389979) (lf 7379562404179991855128) (lf 6107389979) (lf 6107389979)) (node (lf 40136939708425) (lf 1004413776973873164) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726091) (lf 990873288056274964) (lf 15906726091) (lf 15906726091)) (node (lf 3260747) (lf 1099008065946943596) (lf 3260747) (lf 3260747)))) (node (node (node (lf 2617319431) (lf 981891930814890000) (lf 2617319431) (lf 2617319431)) (node (lf 1368103) (lf 900815588623450158) (lf 1368103) (lf 1368103)) (node (lf 63228026200147) (lf 122610043617348) (lf 63228026200147) (lf 63228026200147)) (node (lf 16712130803) (lf 909824986230177828) (lf 16712130803) (lf 16712130803))) (node (node (lf 1140973579) (lf 1117002666804314179) (lf 1140973579) (lf 1140973579)) (node (lf 133603213598867) (lf 8855337975369133785142) (lf 133603213598867) (lf 133603213598867)) (node (lf 12765696388745191309338) (lf 972870987127537672) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2023647) (lf 909820588183715882) (lf 2023647) (lf 2023647))) (node (node (lf 702645114753925252) (lf 8855337954478412857360) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1573020) (lf 1080981565829988436) (lf 1573020) (lf 1573020)) (node (lf 7315693605) (lf 8560054939110678544396) (lf 7315693605) (lf 7315693605)) (node (lf 3326245) (lf 1062964968028782648) (lf 3326245) (lf 3326245))) (node (node (lf 10478164982626875818004) (lf 981868289972715544) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 128107668906181) (lf 122610043224084) (lf 128107668906181) (lf 128107668906181)) (node (lf 7584210991) (lf 8707628896098669903892) (lf 7584210991) (lf 7584210991)) (lf 3473751))) (node (node (node (lf 13745036271623) (lf 95668450787374) (lf 13745036271623) (lf 13745036271623)) (node (lf 3959808043) (lf 900819985864507444) (lf 3959808043) (lf 3959808043)) (node (lf 51132995624981) (lf 1062972121162809418) (lf 51132995624981) (lf 51132995624981)) (node (lf 13872528070710259417144) (lf 891820483057057828) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 9346855575561) (lf 7084234350616960499728) (lf 9346855575561) (lf 9346855575561)) (node (lf 11363716796102272647188) (lf 927843783457488954) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 8389369941) (lf 1098953083654176776) (lf 8389369941) (lf 8389369941)) (node (lf 141303889133760) (lf 1062968270724628522) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 12282159251) (lf 702645110390882328) (lf 12282159251) (lf 12282159251)) (node (lf 565315) (lf 122606687084582) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 7305793435686459179020) (lf 16040927463) (lf 16040927463)) (node (lf 3359031) (lf 9002956971651933814852) (lf 3359031) (lf 3359031))) (node (node (lf 14832345237) (lf 1116978477548339228) (lf 14832345237) (lf 14832345237)) (node (lf 14698537163) (lf 127558314950692) (lf 14698537163) (lf 14698537163)) (node (lf 1657395039200723048) (lf 990873288056438804) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3195235)))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (node (lf 1826967) (lf 85770229153820) (lf 1826967) (lf 1826967)) (node (lf 1941645) (lf 1004418177033715754) (lf 1941645) (lf 1941645)) (node (lf 16846332147) (lf 8707809040083765051412) (lf 16846332147) (lf 16846332147))) (node (node (lf 1138699) (lf 131954482479156) (lf 1138699) (lf 1138699)) (node (lf 11745452199) (lf 963880277192015924) (lf 11745452199) (lf 11745452199)) (node (lf 119311441748119) (lf 630578718380752904) (lf 119311441748119) (lf 119311441748119)) (node (lf 8255135803) (lf 129756868476964) (lf 8255135803) (lf 8255135803))) (node (node (lf 5570207763) (lf 9150368766067990708240) (lf 5570207763) (lf 5570207763)) (node (lf 35737953558553) (lf 1116998268757901376) (lf 35737953558553) (lf 35737953558553)) (node (lf 843843) (lf 6567707499954620760076) (lf 843843) (lf 843843)) (node (lf 3375377) (lf 9002920932959310135346) (lf 3375377) (lf 3375377))) (node (node (lf 119307280490633) (lf 1116976278525083672) (lf 119307280490633) (lf 119307280490633)) (node (lf 56630687948871) (lf 1004423672310235144) (lf 56630687948871) (lf 56630687948871)) (node (lf 136905372803273) (lf 9003001976861882023948) (lf 136905372803273) (lf 136905372803273)) (node (lf 3547567) (lf 990910679370924114) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3408255) (lf 4630683653) (lf 4630683653)) (node (lf 12953329821) (lf 819750798014988334) (lf 12953329821) (lf 12953329821)) (node (lf 1695945) (lf 122608834625592) (lf 1695945) (lf 1695945)) (node (lf 112434528969722038816768052) (lf 801734195516096548) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 13624500363) (lf 105564055699520) (lf 13624500363) (lf 13624500363)) (node (lf 1974417) (lf 1117012562409111604) (lf 1974417) (lf 1974417)) (node (lf 119311374549144) (lf 801715503818375176) (lf 119311374549144) (lf 119311374549144)) (node (lf 1056879) (lf 8560199068592405823526) (lf 1056879) (lf 1056879))) (node (node (lf 29139004497941) (lf 837748701165731856) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550824091) (lf 9150666034429723279432) (lf 12550824091) (lf 12550824091)) (node (lf 1990891) (lf 990868890009763852) (lf 1990891) (lf 1990891)) (node (lf 3490077) (lf 1098986069003108408) (lf 3490077) (lf 3490077))) (node (node (lf 14698127515) (lf 9150449835259330035736) (lf 14698127515) (lf 14698127515)) (node (lf 119310502125765) (lf 1044957718492545036) (lf 119310502125765) (lf 119310502125765)) (node (lf 16846250155) (lf 747678905762365460) (lf 16846250155) (lf 16846250155)) (node (lf 3440975) (lf 9003074085033454960744) (lf 3440975) (lf 3440975)))) (node (node (node (lf 4765048839) (lf 107212048400400) (lf 4765048839) (lf 4765048839)) (node (lf 12282355879) (lf 9150512897748741242926) (lf 12282355879) (lf 12282355879)) (node (lf 102158438020456222141603906) (lf 1099000917779185732) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880247) (lf 1044932977064558628) (lf 16577880247) (lf 16577880247))) (node (node (lf 5301723147) (lf 119852807913507) (lf 5301723147) (lf 5301723147)) (node (lf 1089973376418857106) (lf 1080963973643927606) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 138003407855771) (lf 7231925392399170682888) (lf 138003407855771) (lf 138003407855771)) (node (lf 8658067577) (lf 1044928579018096682) (lf 8658067577) (lf 8658067577))) (node (node (lf 85771907383428) (lf 1080943082922999824) (lf 85771907383428) (lf 85771907383428)) (node (lf 516143) (lf 119855089664084) (lf 516143) (lf 516143)) (node (lf 15906709733) (lf 8560090967907697573900) (lf 15906709733) (lf 15906709733)) (node (lf 3326247) (lf 129756868476984) (lf 3326247) (lf 3326247))) (node (node (lf 86322065875085) (lf 783712100559470620) (lf 86322065875085) (lf 86322065875085)) (node (lf 14564270217) (lf 1098983322371915796) (lf 14564270217) (lf 14564270217)) (node (lf 16040943823) (lf 7305712375291212873748) (lf 16040943823) (lf 16040943823)) (lf 3391835))) (node (node (node (lf 9740205138888510980100) (lf 878307492130979886) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 129205167022219) (lf 100063880069172) (lf 129205167022219) (lf 129205167022219)) (node (lf 64327672045637) (lf 1044957723190165586) (lf 64327672045637) (lf 64327672045637)) (node (lf 141303956283625) (lf 1044942872669356068) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1224996691971784712) (lf 9150269686876188377104) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 65424767508519) (lf 102262903570490) (lf 65424767508519) (lf 65424767508519)) (node (lf 12839492372788973043740) (lf 9002893888271801679880) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3219847) (lf 9003074050948594499626) (lf 3219847) (lf 3219847))) (node (node (lf 14429905047) (lf 6715398552731947221016) (lf 14429905047) (lf 14429905047)) (node (lf 1614019) (lf 122609640030271) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 8707745985290935238668) (lf 16040911047) (lf 16040911047)) (node (lf 3522871) (lf 1098997069488488516) (lf 3522871) (lf 3522871))) (node (node (lf 270359) (lf 9150404801462079504412) (lf 270359) (lf 270359)) (node (lf 14698504331) (lf 1004400584578973734) (lf 14698504331) (lf 14698504331)) (node (lf 16175194349) (lf 7305793440084505690132) (lf 16175194349) (lf 16175194349)) (lf 3342691))))))
set_option maxRecDepth 524288 in
private def p30496 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27c01085490a6614c43ac8f5b08fe00941c487a10df61ecc7598d6d016e40447a547598eb210147a547598206406c7b0840b0c2a3d4c2938523013e00842a485330a6200943ac87a10df61ecc808c3f5099211ba759d01b1ec2102c30b8f05020600847598f5f20460a3476d440b88163d7c2b38f3706ee39b4123810320363d842a480250eb21e8437d87f51d6635b405b80b51e963b6c2d8903a9d67152480d8f610206159c79b80250eb21ea438487551cda091c81980210a6a14c48098edb04aa0bac8108f048817102c736475986ee0e3401d8d6d01664042382c5330a5a0f241d6440ba032040e80d8f610a9214d429987591cda091c81c90371e6e159c0238f5f0056040c6fa803d207e09ac7598573205a1d3c3a986fb0e0a1fd440c903d1eb6102c1bd85a90a5540fe30a86171ea604dc782503d8d62120c320440b88163d2a081ce6d0eb214d429990371e6e011c015856702063d7a81dc52b0ae609ac7594103988a311c14781031ad940e629a853305ea0bac6fa8f05008a04ac01550379cda01041bb824720363d842a49037008a37d417a900d0f521c243aa8254a06f39b402082470eb2406c7b085490a6a14cc01590350f521c243aa825505ea0bac6fa812b1e0940d61bb900d072237d423c812d1ea540c611d81a68207042c0f981270206034a3acc7591cda00e48188d6ca067159c73680411e6d3fde1a182249013207c40447598eb23fdc736503180c601840088c45188e40c2085c1ef0216034a818c10d01a607bc0f282249fef0194759824900c6018400e801120363d842a485350a623114623825505ea0bac6fa8f0505be0cf419f8edb044a0a240cd81eb1fee35b2816c24920363d842a485350a5e159c7368f5f04aa0a2c3d6c2eb205a3b6a3acce6d003a01440338f410f5a3cdc2b38f5f0eb240961458eda8f5b1d5438487a90e9e1bec3d6857106f2406c7b085490a6614c41da83a5071e123c23c846d1ea51d66297853500ce3d042b880651d661d3c37d875900a2092412d82950509406e2a485691cda3cdc1bb804120364094817c7550e121ea41c6502b8476090c1a75025a04a39b42b48f370082091c2b28f5f0a9214d4299852f188a311c147828b1ada3b6c142828705420cf4782825505d237d402481f31fee034c7e88241021a06aa80dd0251cda15a479b8041048e15947af85490a6a14cc297852d07660ed41dd902b1e8233bc6fa8067075a10cc7a585a920360a2c76d825505d240b6143833d1e0900961d98024a0371d5438487a91cda15a479b804106ee152480d8df5071a40ae2b48f370ac23d7429a85330a5a311462383b3076a0eec7a08cef00ce0eb402284390056049c0cd81150139406e3aa87090f521d3c37d87b31cda15a479b804106ee15847ae85490a6614b480d8f4b07220e3424083b3076a0eec7ad8f4119de019c1d6842907e6029420e8d6ca03715a479b902b0902406a815ce6d0ad23cdc02083770ac23d742a485330a5a0e3c1d983b507763d04677843300ce0eb2814c28f1cd9409e332817f0625408e29a853120430cf416f4025804a3d2c05f80b71db635b4809c2891cd90096810901320461ea438487550f421bec3d983770a9214b404f80250036004c6228c47076a0eec7a08cef075a0ebc21480eb07e614942d885a91db63d7c05e85651cda3d8408b809d02ea095411282f5033637d2809cc45188e00ec01f80351ada37d467780b32025408e8118f61204b159480f502386ee15241c8900d08fe11e46fa8f5b1ea640948118f40a04b0094298802108de071c236852d0036004c6228c47075a129c075822503da057a811c3b520433d742af901f9cda40647af501d8f6620b43d0501b880a3d6a80cc28b051e3b6c05a8d6ca02f0a3c6b65015804a004c1cc50138036004c058810f201e0272808c377201a37d40108013188a311c1c4838d08fe00ec01a8f5b1ada33bc0fa80b102b2403e0cd8195044940362ac803f090a0e42805c62b0d520b7a804c47d023e053a803c66502fe12ba802c22d0412143c3a1883d0fcd1d163a9872d90161cb226bc4d704121f7c41a87448e7319e433f86dc82c31ce43f8882882b7058400a815aa00702d4069500187ba16947ffc67d0d0a1b727fec37f07ae0e627fdc0b51ff30a7c1424ff782ae0084093811101a5049e094812704493f2628485e708791d7e1298fc88e1b1c343af4ff58eba1ec63f287b09fe71b1c2fb883b1fe320f44064fef905a1eca7f6c6fb0f593fae010815e9fd305d411247878e1a1e1a3e5c7050f953f9e2b883a29fcb1bfc401476f8e0a1dba7f1c37f07313f861bf83d307313f7e37085f68eb720bc3ad470f8bea204438787ed0a253f76095815e8f731c243dc4fdb8dce19d27ecc82d0eb13f5e096815e9fab1fb4392c8130e4905f60bc817d00553f4e0bd817700553f460b8816f00553f3e06d80fe840f081c101869b06761ae4568c789107a20c24d6c35906d9193609582dc8c8f19342988646934726b45688329063a268a568c9ad15a20c6c4df49ad864e0c6419289ac9f9b093c15582809f970ebc21f83b09f9304ac31182dc9f8f08ec0b981aa9f8b11fc2398f589a030ed41dd8d009f87093c29c82d304d13f06034806d044932667e08c99005e00cc68d4c999f8232b401c8c989f8300c401b803d1935) (ReplayFast.packedGroup 6 0x1c1a408c81310211f0640987c08ecf204c3b347d1904a1f423bac8250ee91f5641287d4903320d441947df906a1f7a3e7c8350f9d1e2e41a878a8ec320d43b047fb907a1fea385c83d0e151f7641e87dc8fa720f43e947bd907a1ef23c4c83d0f111dde41e87769017202c40c47e390161f8a3c1c80b0f051ed640f87b48e37207c38d4781905e1e023fac82d0fe91be641686f88f8f20b43e346c790861b1a3ffc83f0d8d1ff642086c68ff720ec363452b8ff614aa3fcc7f90a551fde3fb852a8feb1fd4295474d8ffe14aa3a5c7fd0a5508263a582088e931d2410447478e9a08223a1c74704111c2e3a18208801f1c2c00747078e0e003a381c703001d1c06380800e8dfb1bf400746f98df2003a19bc35b066d0ce61ad833886770d6c19d43f186f60fc21fac37b07e90fbe1bd83ee88cb0df4232508784a2421a75bc2391d6d0e661bf8398a0d309448345061870a4182288c2370a210dbe378836ea04718b4811500d86ee4032382c0670e09402e129900a8f670d6c3d9470986f21c2284cc5631ff90ace1b382b2887b142421e428184a20a02142c25105090a0e128828289c31414270440187061002326c2530c990c461b28310862b0d9418a431786ca0c5a234c38508d10d2e1b1834a84d3093c134428784a20a1a7e6c0b91f990b6612982d885bb094c16e4471870a11c2235c38508d50ebe1c083ae8967141c25944b18a0e12c2257c507095d0c3e1b2830e86270d9418942e184a60b8216dc25305b50b7e12982de87630e041d843ad87020eb21d4c38107510eae1c083aa88df0e1423744ab8a0e12aa256c507095913a628284e889cb141427244e38a0a138a273c50509cd420e1c09082a0bb0e1482e504f84a2413a803c507200d1eb612987aca04f0d94813509783ee056a84ac19121271fac39ac8250e69370e6e18ec6a12313dc83d508f83c20892846c03f071d422e81c838e8c8b14e432247d98fe21f623bcc8250ef142260348224903718fc1c787a910353aee08e8ec09b83370475d5087854202e414245858e5e206a2bec5850afa1a22842c06500e20f92158c6dd05620892841c0710b0e0ec2074c0ed01d200aa1c7c377071d42061b2865d02e60c4a75bc6f10a1d37166e2847d08f2380a6e2ce19090a3dc2236c38508d9370e75c84851b8937066e08dc3090a3ada6e0c47d08f2370283fc4f920f53dce23e8f72a0fb121423e8f748e831e7c3a0507b847241aa83cc1b70d3e135622884d4a0af415c73c8daf08ee39f21ccc047073141de28384bca0eb0d940b9830ea0e71fac411c825104541c611684f90a1d41be14f82829f4f38bc7c2847b1f4d3b061bb803f029a40e41c7446d8c5a11b275dcdc71d8211ec75d506d97c2320c23d8c5e88db04dc236506b8de2143c67789aca0d30e0c2e08546a0cf012480150658416084c0d150638422087c0d15061825a11ba82fc50709814176282850708d1416e2c285810db90b2e12682caa0b308ec0d14d0b870a04b42364d079a1611dc6835057a0ae36cc2398db6a0af120423d8e92a0ab0e1423650538ae201642c98081100a1c5e3f287169fe309040d547639fe21d8a828c0db0535413e2e080bf050d413636f86370d6d412e2a785928bcb17942f0854687170ddc1c5504787ca10dc1d84f6ba08e3dec1dc8f6aa0933f2c1f2504787760edc7c64a7d9ada0634693499f8776153c1c74991934626444cf8a75065629f24cfc31f06462a5a4c8c9a3133e26441908992a08b1b44364868ea0870d8c30f86230695410601d903f8aaa0e423d4c7e50f5140f6105821303551cbe3f2872ea0771594322475986ee0754806875920731eac398c7910e6140de29b85390d5540d62eb835f01b60a62819c833106a203a1b6c6e306b208e41b6502f8bae17242fa502d8dca0daa288c6ed0a2140a61c085090a0e0ec23b6c82d0ed906b60d6855b0aae3e2a0d6ce810aa63a0a0d4c1a9041a06b2811c13708e10c061ae8300a043040c3d1436f86b20dba80fc03507190b560158fd305aa0c4a80dc50702fa00ac0dc8224a03320f43b150138fd21cf641a873ca023090c7fcc17503553d2e37685d5086217dc759cff10f7916ee2dd85e899df1e6c3f7c7f10fdd0dbe11c836e900705cc12181aa8f671a7c0db83388f5b18b409b82dc8eb30bb4242811d029d1c4e2a882548e1315d402f83a48dff09041ee81aa8df71d44081c82f0e25009608187550e121ea40128f5d0ac63cdc2b0855f1ebe40a46b683771cda01047b08549201a37d402481f3206a057a346c12b081701240f9815e820700947ae85631e6e39b402082470ac23d842af8f5f0a9214d42978255051640643d640258b1200941398e6d0206159c7af85350a5e0a2c80c8ff91db5040e0128cef1cda091c205901b1ec2152429a85310d1a040c12a82f505d637d4782812b05be0b7419e817f1db60a246b6804903e6055c0d5869184860d5a081c02519de3cdc1dd840b02063d2c1bd8549205d1a360128cef1e6e0eec2c4901b1cda091c20581031e960dec7b085490d1a0e347a083e50f461ea42b886ff0e12200c3aa859304aa18dc31c8b388d1b14cc29680711f95149e34886cb0d19102e0198e6c8207040c2018f368207406c1c38589080e15aa012c103004a3cdc2b3901e804b406c7b0840b0c2a3d4c29385230206)) (q (ReplayFast.packedGroup 6 0x8dc4a4510b8c56442a8a7c69b0d7119ce3288672a263162489883e4a21b038c88647d7846e03748a785128f8303743eb87d30f821f9c21886bf8d7e44428cec0330ab60bc48cdc0810df609528ccc057006a0204810838aa32f059c37491958466064439a87eb0a25464e0e486a909c945063719140a3231a6c19c518f8dc613bc287511b846e446a181c65502da0c0a8c6c1670ca2125a8c5c5d50be942c611681b309e242c2880c3232201462619181650ca60c0a8c3c5c90d7946160bf84b2a3071a6482951818ca219d2880c165220145fe09a8131044945f60228158a2031ba41199100a2f708c4372832506d545e61b181bd04490ff60df83fd09cd445e03d9116a22b3f0c88a4a35946a1e5a864c1bb01d6432289dc16d227545de13b90daa2eb1694139517383d6049a8b8c0b522d945be895838ca2db16e414250bd847242f219dc789067545ae18c89388f17188c324469f8d3e1e2a8b4c0dd0452210642091679faa03f23a4c74901f943de11b90f701fd459602180d2a05b059c8168512a2af455c0e182d8a2c7015c12e51578f5a455c16d51618b7e0a1a8afc13f044e075a8aec22d1081456e34c86b8a2b31b4432f86651a1613928abc62b09c94556368900b0625454e022809ca2a305dc187514f885e45363e087ec8f670b143d9514b89ee08cc8a0514982560b628a3c17f096145160ba84b0a28713dc85551418a1e44fe82886b6840f09dc10350538dc6414a89ec3850706138a3c5c277206a1e2c19d513b8caa0c0289cc3ff226f071c2735135803a055a3dfca350f7d44ce3a387c4a26301d407f4b018d361a64580478b8f161d923a1c7350e8542ae2e490aaa25f0124069512d9fca1fda867c431085e15c486783f48e031ed4380512b8b2644a67f287a2a24f011480f802aa24b414428751238b060eba890c173034d447e297853f0c91437614282810b82437288ec5610c911f7e3ef87e8a237037407e5119a1fa0e3a3b7c7d30fce144a381c76f0e0506e60dc81bb0055445e0b28192a22b0c1c16e47498e4a1d22889c7bd101a17d2888c2370a25443e28991078bae036c3f387ed20321c944089035220e03f2886c5db085d442e31386dca213176c14c5107851a17d2882c5931fca1d42867c7b90e953f9e06d85d71fcd3fa685180fc958f036c07e4ac38dc6143a55fc5b905052ab62b48fe2952f141c7f44a8782aa054c01549319262431454b4931857a24c251ac7d5093127de03d80fe933f06fc8674931958e2b0c4fb893105762a5c11c899f09d613bc55f81bf219642bc556499fa0f62a5a498cac7158624c411b8a35133e2a5a51ac9f7069a2a1c41882b51469440e11b807b2203144c8498192a1ff095487ec7570f5543ee03d90f9820243de7ea8512a1eb036c13b80fd206a406438f50f38436068a878cfd3062943be071843093ef27dc563835705760ad415e8931146a2b0c11480c901b6175c37090ed8b923f9a875c4fb202543a635484e8a02708b4064851120261fb4101872501f9439e1ce865502da126285bc5d5216d439606e8431077217da871c0db218f26b486380fca1c31a8c0e082d70695437e3d6834aa1bb072427347418e8220e286dc1b70d3e0cea6a9cd53051e3bda86cc2d1061d435e0b98314a1ab0fdc27150d3837e139a868c587075d433e1fb84e6a02708b4809499f933e41aa556cac70dc20d442e486a90bea139c2ea8aaca17742ec21750c987f60302855c6e121921442418c69b1066175c13b880d20321e248558298840f1a6c35c82071062406414c50cd87ee17e60e486a909cd17ce2fc86bf0be543263f487ed1032204486450cb8dde26b2864c6b90d8617d2863c7270f35431611c90c38de226b4860c79b217f1fbc28950bd8de226b285dc3e7084d404e288901303b142e63f78768a16f037421750b58e4a03fa859c8110bed2ab61fb8aaca1630764809850ea15f1e7440b50ad8df21e82855c203067513560d9869909a942a628790a78fde2052852c72901fd428e3de871ea143176c14d509f8f961e9a84ec5d50bdd426e81986b8a0df086c0d550538a1e1ae4828c8190fd140fe7ea80fea05f033c0fd502d8e161f9a80fc06100c608927fdc2090ff93f9e07e85f50e531ca440b4fcb8ab2206a55bc80b0a55267e27b8ab69087037407f48418dc613ec287483f8fde143a3c7c78f0fe520f609b862d05bd0a463b082909077004400e815e85630d9c15842d586ca0b5237fc3b920a5025e04b86fe906b1ba428748338dc240ba417c035133d20b6127906e904b0d7c828481f86b240b2409c377207d1fc61bb901e8eb300fc3ac47e586f23f9a389c2470e25042e021810a8f8709447fd42c9849a0b2214cc35f05310e961bc83a486070d74181425d8492097212cc24904b1096e124825a85370d7c14d429786be0a5a1f9c37b07e50c161ae8304853b0d7c14e4255848e0952167c24d059d0b3612682cc86d70d641b5479f87023f2a1c6c37707190e261bb838887230ddc1c8446386fa118a1d1c3790745117e1be845e88c30df423047478f3e1d1a3cec79f0f391e3e3cf878e8eff1e7c3bf476b8f3e1daa39dc79f0e751ca63cf872884131fc4104473f8fe21cfa3c8c7f10f851c9e3f88726801f1e4400747578f221d5a38ec7910e391c663c887188ee71e443b947078fca) (ReplayFast.packedGroup 6 0x32349528c9517b600dc8e48c7f1e961cb43d3900d11b93d2e08f8f4b006e14140a492bf839a140a8e4cf4b0a0e14141c2902308d630d408d82ed0842053462d872d0f4e40327a5c48511bb108462d40e19926038401d841718b5038664a91c9082e038464a8c5b08fe15641c887a10f8e3fbc94e8c75014a1854265922907e211942d78123253a31d42658c9518b611fc46e8b850d9e141c36b8f4b190e4af634484bc9e971414223844916b62574376823701ba4acc7a551c997b607542418bf70ab60bd48e48150a4b349643d552bb8a0a287c2788b5ea573141428480bf0b82100295bc12b256b188c16f5041806e047c1be847b253e4102959c493092210b42158ffaa54f006c069486b990e141c25f92a718ea21ac1e28c68a54f1014953486b91ba4ad463f92b718b64acc5df8507190e12fc1d992a710d6106c649486b814a00ec1be85550b520e343d087a91fde496c1fa839f08a2116c435874aa56f105495352b5a56a4acc5df52b58a0a417429f85090a0e11ac010840118ea0dec29c801d205231a494b8bdb0c4232542368c3505da093408d8531254e140c0e68c87006e02940a3872b0e5a1be43d38059201a2e848d88c5aa567107495340e1a52e31fa06fc0df01c21be2958c33d06a14abe2838505251d4ab6095815ca54f1b3c36b92a725431a2495050c7846e037486352a7a54e3234282899aa54f312c9538bf705de0b8c5ed8c3503e6188c0958bbf05be4aae19e828918454aa6311864aa54f2fdc62582ef02b62f6a950c5070982321a884c0e322112376950841518b6237438d8bdb254b141494652a3879a4a2a46ed2a111ba316c20a92a1991a2d9e9508b66a53b10242038bbf253a324a46ec8dd2537101463a48dd89d614142838b550a122d1446e83eb25462d5c2ea841b083a324c5df904100761eac38e929b0dda032c11692990a1d4a8e28384eb20f60af458c52a18a0e141427784f716a92d9e283850516b213b45b3529fa072052294ec28f17ed1c6e242847b192a4a5463f47158e361c52859d0b306d54a6e37685112533429c2fb50b3a1661e62944d289177d4a5e283850525214a56310905ca52304b4235528f870a408a946c1f70a054a26947928d0a9e0e343d18fe525124a445d8529385ea0952948c6690ce2191c5e14bb5976a420c5d5528f80822ea2946c5070a120ecc1dd83b5170e2ed4945c06707554a262a785070a1247145da9083175615cc2c983b307760eac0338b868d7b1b8c35e5287943e4a162778a18a1a301c4868528389ee18d441a9281a0e619d293fc6f30d1d49f608a844ca4f7153c22685eb071249e68948590a4ef45fc82a5275866a0a1a939c05f04b548a6052922899b70a2466d4caf995e0bac1768cac995f32bc17a8cbea4e3148c232526f8af60eb2936c53f050d49ae2318007074949a619e8286a4cf0a7c8b6526583061302928d251059902861be812301421be2931c4c724c21bcc36e5261898e196c25f525f867a0b7a92dc0a524b549762b883b900b20e8a92dc5a907e51d6e2b991628dfb1d6c37e52598e620532261c48f0cd2130a8c2c6652309495e01c80331941427e84f8390a4a3494412a52558aba494e0208254a4a31db43a747938e161e4a927c441058148b62ae8041245949368e4814ea497049430d8464a49315943254773877602023a6c2cd0ee61d32923c82b0f3a0daa922c14f0e5a1e9c1c85243899611928ebc36306c2475a386c70d0f55490637c872aa47f06341dd8ec0a47b0104177922da45a095291dc57b246d48662af9218a3e30734069481da3e2207291cc25704e548de30785a4a46b015c04052338ce218fa918c015003a46b2917c47b072148b63aa922b8f520e42914c4cb07e9489e1dc920ea44b0f447f152238ae21642910c0111fc5487e31090549ffb15847fe50fd84aa43f41c6521da0420e3a90dc035071e408403f52198c0a169290bc0350f561e8c38c8fe501020c8c82551f3850647cc14052158776412a909c1250df14846022819f07be02720b0c167230205840c851a5a34a1d8c4124ebb890a3aea903c041240e0952907c059010148363388930a41700f40c6919aa413004400e815ca40f1d447f291c4a40b446412a520380b20634040520185b60b6429c91ff803a09a28fec3b90eaa1ea43f851fb8fb21ff2896d12d0b2542fe3a782548efb42fc3be51058aa2441438951f991e60c8447b51d1823a0ba48e851f78b0e01c413451f5807a0bbc0c691d0a3e714dc00d8268a3e31d5c12a51ef8cd2131a8f6c49b23d7019c1d751e9815e16c41fa51e7893612fa8f2c56907aa0e628f1c6210c85478609b862d05c142660269098a3bf2ca41918acea3bb183c16051db8ed61b1a8ecc36306ce2afa2c2c14d0b0a18fa8ebc1f3069d475631182daa3a702d414051d1829a1d1438951cf877215c402c83a4a39b15a41cc51cb807a05348e4c74504a9471e8d98272a38b0ed42b8904aa3870d9c1b082c0a3831a0c32351bf8936342a8dec49b079646ee2bd83aea373186c0928462a36f09c434751b5825a05724cdc99b09de26828d9c56923630f641cc51af94ee265418f8a8aa35b045c04e51ab808a15a41ec8fe2a3530d8c1b0835087b70f6c2b18398a34f3f5488851a58bae17d21adc35b0d361fea8d1c6ef234308d4863519f8472))) (q (q (ReplayFast.packedGroup 6 0x1b5c1e882098d1241da070c0e1082e3162070c209252e31f430a80e10a9a31cc052837b043e1b5c23c83910f421f1c3fa85a70b6210b4610924b08ca30cc08d833d105a0c5416c442da52e31f41bd85070a1211741f48b4481c3141c28485730ae230348418c66801f030c0019295085a038422d837b014a003c63e8c590a9e00ec21382090f7632143d78b9f07760e343d087a31fde3f943e683f508ae11643fa86f90ae21ccc63347cd8aca146c2d385910bd617323ddc0c3000610b4070845b001e3164213803b0a9e4a5463e80a507221e847f787c70f760fd492585b118664b1c61047bb8412159494a8c7d06f611743dd8125255230ca3ddc7c7252a31f400186cf0a0e1b5c37c84630e66186c6338c33076a01643c58b31173e0f7c347445d88ba1be43998c6700b232143d78b9e8e670144283850921060eac60683c900ae2e7a104c24717e9003e0618427001e1ccc23982088f5f141c0cf83df097d08262b28beb0512082460c4733a52a1cca007c0c3084e116c94a800f09961cce2b28bf10512307c104c60d015716e42e6400f8186109c2b2845b014a4a540078c550a9e00ec1c887a11fde0fd42d380aa801f030c213845b041214142838b5511be14245a38565014a0dec5f5864b007214e43118c29036a04943e6800f00a20e848148c50841314242828b470186109c2b285c508b60294318854f00760e443d087ab0f4e3fbc3e3871d0fc648a40da85230b5e119409081230e6613fc06586e301ba08dc35a864b106e188c5bc82088e67073427d92ba8e371bb43874491a14e17d222dd29518de31cc629854f007611cc1c887a10f8e116c63b85650922492c9548c2c892331cc94a8c6f08e631dc639856509de2fbc55c864b0c4630b41718c4088b7030c2e2842681c3000c2b4804d1fc60ecc20b83d107aa0ef4224844718e24a541bd80a5190a31ec2488c89173a31942d4802f00b215c491480e10f761ebc1d2845508b6003a070c7b501c1124605285070a0a14242658b4711be2d544ae8b5b046e03742ea86ed18ca0dec2488b811912144c2a585a90fce1ef43fd8619219d116e1238bf2885b4a540618211043214145ec8bd303f62f54265845b085a286222dcbd317b24a545ea84cb0a0a116c38ac4fb16bd135e5ee828f1789116e94a8bd5085b11cc5e78bd707d715a48d89063212906d6265924a831304ac16f40e18b5248a41478bf0815718342e640a78f4a202411980a72565016e38a807e8007321c001929d18b5000e070929518fe1414001871b08e62f6c9468c8c8007016c001804117ed016e2ae8bf68007038494a8c7f0006060c02d811b023e04945ed8c350c460b7c0ae8049177e4aac5fb405b990e4b0c950838f0f424b1463480e10a0e4a5463f837d0a0a142402d8b4711be2d5406f83a10df2062405580ad19290626282850716aa000c1198b85205a1bb42238b5a80b7321c961838f0f424b1463480e1252a31fc02d81b500064a8411980e118964a5463f8b8507d6132c216850d07be1f9c5d081890e150fae00182330f8e3fb4070929518fe0df45c28c752572308c12580df07d6118c28e83a508b6186402e84d688b7141c2778b5887d70df422d83ea80b7321c95080031896016c5ed818d07be2e82053c6ed0dc6172a02dc0e1252a31fc2848507168a000c0b38c87258a31a41198b850276029c02d8059031e1ccc38581b5899a410464640a78276000c2848507168a059c46c92c3071e1e8411980e1252a31fc1be8b850df206d4965818f0e661c2c05480a7192b325463a52cb8a12141c5a2800304664b0c5c2921b01ae40b437686f116920af458852c980be15d41d152c5878a4a821f5c5050a120e841cf86f90fea027c1f585a7080231d2950c0030306141c95052c38006060c28383b3254312fc643529d8006060c84ac50721294a6e283850508d6417400e8539205142561e884bea083134c94d4c95a572308a435d0730ced1f2684a850e81c3000c0c186cf0dae4a82001d29d18ea03842d4886b18b6410464692c318fe132c23980030f92325430a8465001600141fa901d10251f269628bf6800716a43e487cb0f6a1e9c1fa800310254b169628bdb10d6316c8208c8d258631fc239929d18ea132c07085a90082204c3d08fef0f8e0fd492580af186a308c963c6230256497a962c86b18b6410464692c318fe11cc070803f023e204c3d58731029a2fdc1778c4aa587410464680e110d6316c2838505070a408c61a929717b600fc240811d10261eac398814d05d22fda8e4c067205141064358c5b0a0a140c820871b03ee2f6a820c5050a0607344358c5b083a2efc01d80e10a0e204c3d5873103ee2f6c820814918fe046c235486b882a21ac63f91c9192a038494e8c750a0a323423a84cb25831ac45af486ba52e21ac10f850704221414235905d002a14c47f183d507a206928e4c56910d6321c8d890631e9715a4649c04d2449303e28385091e9503860708bbf083e324a070cc93253a31d4435821f0a0e1b5c282850901c2159420d8c8d082e316c01d929518fe132c46e847317b6321c0cf8c4b174247241db8c692106303c18a875f15ba0bec61a51c9a52a31fc282838b16661e8425d87c70f16492c61a4f4b80ce0f0c1d548dd8186084410c8505027607540fd84cb08ee2862070cc9301c2) (ReplayFast.packedGroup 6 0x16a42d58bd325722f22324c3b300a62f3c0258fe2892b12545e2800f174e000c324869d88322f3a343c40917a51926123855102460df4020838d0f421fd430987a31fca412c33486488cdf141c28286150c2e19ae5ea928f179518fe26683888c7b0ed462b45d9975a4ae45db45af833e417a2d6c1f306ad149616e834a8a3731dc2658c8088574a2420b8bb2801f003c203842a892b4a545ea442b892a10ac00792b909af0a345f244cda252412a24ac42b17f1073e28385090ae615c40e7445d8042055a029c053076a2f42215c00f257210ac216c28f05123092215c407001d0e8e2b292a883a70eec3f841cf98d6420c608405d8776485a007c00f254a01720b4c5b9050d05862b9857102432f8c8418bec81c308e4378836b19de3ada02ec00f0836135a029c5070a120ecc1dd83ab00ce2e22007c0c30006141c10882190a12003c0298bd917a62dcc0fd8be106f602942a680e1179e00ec23f83910f421eac3d18fd91fde1c6438e8fe517ae048c02e83f50a4a16b42d7812117a2420c22f8bc71712015c1dd81d30df2412c040825d02d219ac338866f0d5a0642090cbe117b22f3c0618211043207ec02e8be117b22f3c23f83b50186084410c81fb0a0a286459984490192257202ec12308fe153401d83910f4e202c3d08fed06f62dcc28385050996133c5ea838520462f2c1268617024219ac33787f50b5a0fa43fe87d902c2125424b83b500ba0e8a0b0c5070a1213c450b41238a0e14242b98571178e420c5e841218c2e18fc1738bcc81c32f840018bd70a9a03845ea861508ea0f440918bd10ae20482091c5070a120ea42b68121801a105c2d48bdc81c3141c282905d08d614c402dc0152449014e070800f00a6016c94b842d1916141463d84750996105c9608c8880b710b4638405381c2003c001845d252e1edc1bb854f0076016c0298c6f18f211cc30a83910f4204843fa824717dd048628385090ae615c4603908318c1014e01d80030a9e0ddc94b85070a1202940b08b7f1906048c23f83bb105e014c3d087ab0f463fb47ec8fef0e321c747f283f507e6074c267812118c6420c604857300ae1d6c12d91990b26164432985d702ca19bc34341218ae20164215812082c300ec2399229203a0e42091c0030a9e4a5c2838c83173611fc0cf845f0722318c3d18fe507be1314065c6692389016e070800f08ba1edc00192970a36016c6378c83014a16a42d685af1902032c0b08b9a819700ec2a7847f07221e8c7f287ab0e321e847f6929716fe14241dd80cb01ea183422683c518c60164090c3a50b260204335866f23f64632065c47f00a600ec2a783910f561c740e983bb0f463f945bf80cb039e485490d866b0cde01547fd40538776153c02986c680b7148c070800f08ba1edc01d80030a9e11cc1c887a10f563fb43e3871d00b62df463c870b17320eec26684650016001c09081230c7a17640e9869d0d8f03dc90d469da26610ba0e9c03b03a603e4065463d8a0a142492e86c7165d13361dd8b7d0076153c23983910f463f943d08fd91fda146c28385090d3a133431e925d18c2420c60380570eb6096c8cc85932436164432985d702ca19bc07b80f91ff518f65be863c8d8f0f14630463d8bb21a7401d854f08e60e443d3880b0a4613bc31e866b0cde1fec3fe87e70d8e0804289470b801e058422e46c78f2210ba356c73b0d8d05861ef819f0d9e141c36b816088bf141c28492a280b70384007845d0f6e00ec001854f08e60e443d087c70a46146c36785070dae0294265845f08ca001c3568bfb00b62e940cf83df02c31a24262405b8f463f943d587570e3200ec2a783bb242a1c4c2c8805b01021b9c19481608d5b148c00780e108ba1edc239803b0006153c1c887a10f8e132c232812308be05ac08d80071fde02941f881b50b621e8c7f287a710161eac38e85a70a361ee446f870b0c7e0bc43b9921517222e3c356833d00260a1a3b9c0030d9e1b5c28288d90d122e4c1dd8b3a8e17153c1c887ab0e3219c438581830ee62e4a385c66f0ce219a428384c508920ecc282919711f6037411b851301021f9c5b8870a91bf02942838075008a067c46f86ad8c7a1ab40ab81cd01962d1606e90f68f73148c00780e108ba1edc239803b0006153c1c887a10f8e132c232812308be05ac08d8fef014a0fc43d3880b0f561c743dc8045033e2d1431e86ad02ae073406580dd046e144c3f38b750e152d160cf850711bf19a41ef84c48f73003c07087b708e6000c26585050f722e2c1dd8b328f73003c07087b708e600ec001854f07221e843e387a31fca146c1d987b90b25236625d8b5c8f73000c337866b0a462dd446f8b8a8f6f000c6298c5f11b219c461e400d89960dec91487b70f721f2c3a5800d08c92cc628385090ae615c4601908318a1237e2d685af0ffa1fbc1d984cb014a1194003851300b7074c07c805b0195236662f929718aa11d426586cf0dae1a2446c445d88ba315a46cc50516b91a1e26884cf1ff5117636b800f0d9e1a1c0708003191611743388c468fc72e743e6c0590ae20ed42a7850924f603d490d47bb8a0e1424605908318c91cce28385091826420c636445d9916141423f8b5d09de2d92070c00f01c1116e08b844c88b32e7c6078c6681c3038401c8bf481c3324400180c301c2109c642842d8d9e)) (q (ReplayFast.packedGroup 6 0xfae09d8c0b07d6302c36785070dae16241e892bc8eb7302c3ad877307a2300a3b9c75b0766141c282838520462ffc238805b1816153c1f6929520ba304c30982ed10363b0433492648eb7016c60581210e96300c2a783ed076a1d2c60185070a0a0e148118bff097a4a5482e86691826184c176881a8e97141c282905d08d614c438ec0151fc511c62838505023e0474604928f17fd0fb60208be280b7016c38e83ed08e20bbc61e92950dff11ec621447187da4a5438e805b02421d2c2388c5508ee316437f8c5688e34a5401e855108f611c463d474b87da4a5438e85510242141c3ad847b18f6481c334874a8eb71c7401e855100b6315c12a87730cd21d6a3b9c7511fca154406f85090b26163c1d985eb08b51d6e283874b8982026c25e43ed8e3a016c1f68c5f05ea317c36786d70b121a249068c3c87db1c7401e855100b604ec09080df0a0e1414284848520da322c1c2902308d6417461d811b0042184c29f82e9080231e49038669098212f41f6809b17490fb62a8824706f2016412a874f1fda1be43fa83ed24b91c7602d871d17d612145fd471d8e3a1cce94a8bf088e3310c09d8b9b20c611c238ec05b08f62faa37fc6ff0a96106c62e46ff972a00c409d9063187a11c682f818d0cd21bfa02dc05b0a6241742b484150e39016e20a813b08e2016c1f5871d8e3a324423e8c7c8e3b120c23b8c8280b711c4283850500b611aa238c471252a321428fc483191511c6642847718f5062e36785070dae418c3ad41218316141c284812088bf169c2d486ad180d062e0c58589001e1c7402985070a1210ac22f908318d60a2c0f98c1b0226419a22fc5890316014c007871d009230441458bfd077f044c0f99002845707cc7ee418b8a0e14243dd818b08e208ac23e847b08ee1ccc22f908318060efc2b49221075511c62838505252a11ac82e8733003a14e424184852052117e6338c510846108438e828f18d5062e22f811f023a11c4115862d0315117e22f87b723ea1d2a22fc45f11b111c628385050236047c238822a88c707cc897445f87921a1a17ec03d252505863b6824d0fea0b342d39274824707cc0ad40df8ada15cc2b880df0f6e472409184630e95048e2b9857102460584177874a8317141c284818a81bf15c42b98123043e141c36b85090b121d2c22f873301be014c0b082e308c6420c18a81cf8ebe2ffa06fc5710ae61d2c03a813b20c606342b8857308be1ccc3dd82fd16620eec01a81cf0a2a147c29085050a124a5482f822b0cd211ec08f838f138e27343d087ab0f46037c39887191fca05240408597036613c402a86ed20090bf62b885730ada0bf43a5845f0e66118c2b7c13b07d5118e09185710ae6162400780530e3a0584171868d1855117e09182f102c10bf62838509077e0ea20e7c5070a122dec8418b76824715c42b981230f75062e615908317fd048e2b985710e9614540e792af02461edc0c5813b20c608ac17e909516610bf608f847b247d08ae28385091812420c631418b8ae615c40e78589001e014c346871c829b141c09d90630981048e0a681cf0ae208ac09185730e9616241048b31255e15c422f8c630ee60bf408f8b7b0ade145428e851f0a421cb41d9838f1d821e843d5818b030e1f1c398846508c6053c24c81b30fb61d1c06f8509154d1cb628384be829b073c957857108be318c11581230ee60bf408f85150b12060c0a6872d0f4e08241c88b3084130f6436786d7236608223b9c5710ae611ec23e8b3123661cca115c19f0ee5073e0e7812304560bf601e8160845705840e781230ae615c43a585150ada141c28482550eaa1c5c115908308be2e340c687d8845715cc2b8874b0a2a09543a88fe50ea61e0c3aa87170e5e1d3c3b681cf0f72048c28e850716f630ac08e82cd05960bf446f87b7031a051c82f84bf036219a41d985970666021490586ef045603643c989ac91bf15cc2b888d984d630123dcc1230dae15c436785890306418c22f8c2b013605848e890770d124a548d98c6308f62cc20e7c21f0dae0c4c2b985710a2a15b42c4813b001e058438e87730306067c3db803304aa1d5438b87d9180a073c46c83bb0f7123662848081010a014407a8269057211320e7c5730ae215b42c4813b02c2060c0cf87b700661f64602800f0e3a0ecc040805104d20a7c60d828b083e073a3ecc5070a120ea481483b300a202023dbc5070a122e5c8418b8c8ee715cc2b8858902760584007871d0a0e1dcc25f87b7008200cc59883bf23562e5a3dbc3b30a2a09543aa87a90f6e1ee620c8b308f6f14541c647738b121b3c28386d70eb71a24260474b8a0e142461f908318011c76283850917691c2e020920482c3141c28481608d8f02d4142469da52e310c171868d185d1a1e2838509251519be2398c568857003c20f842a8b5700cc02b919a892b010487e4259a5122eca029c00f174e014c20f8bdc80a7003c5d386870006003c5d3825900a61a7212ccbc5048e16ac12c8be10cde000c091855106f61d2c3d48495179e1926020838c892b003c20c8ba684b3003c5d3800304b2014c3248569179d09662d58003178a15441238123001e2e9c24a852f0ad22f3c1bb8041071a1e843d58fd90fea1d5c1458bc90f862f1c12a80b5050e0a1414a833d17960b1c12c46ad8a0a142405b84008b57) (ReplayFast.packedGroup 6 0x2e5e01080d290d721ac2894b9584be435a5c8c6530ced2e3e01a8b8e879f0f3c033926e971f01fc5c6d0210fe12e268398512970f1fb440885ee970b0ab42f44b81a482053a5bfc01b01392df609782dc96f7019c1d64b798c2e04741664b77a4f20e32386c70d07192dd608e845296e708b455d4b71a52a49da5acc2332059150e11790fa85ab150c16a4b3b8a9a48ca598c03f245d2cbe36f9282957713bc8c14a178bae46924e6c54f240d271e177920a933f01b488a48fb8dc2461a46fc6e322952376117911691b308d48714591846e164244dc10d22c90efe01e83be905f15942e640a788ee029a02dc54f00b5206e1ef927c901300ec1c844f3846e41aa26ac4f309a919262ae86488d1b05ec34647e38082495a1fec50107f91f6e280899e8fb30ddc41747cd86a20d5c0de834a83a7153c0e947bb824e057a3dcc045033e05723dbc54f24a51ebe33291468f4f15dc2bc86dc8603194c18047a58a1e45342184793837e13923b7c2ef05e633323adc06f07551d36109820d03f51abe2bf83ac8d3b01ac112468d84ca0c52337c47f090a38aa31ec63d05d60ba4709463d9bbe0bd478d461b8c363cbc17a8de68c370bac1748e328c33442c16f45ed8baa03743cd87990e4e1e4440890e501fd16be2ef85468b23036c8b385108adf172437085f48a4703742ea843088e302d414344619fa2068a22bc6e92301114e30b82ca88571ba4119876f23190fbe17a82ed17cd016e1da908c8013002402d929507de2eec63d84150b12003c64288dd080631c21f7c41900b5029e08f924280b704841cd858900120fbc02d800f00a64a5c053842b04d60f92215cbbb18f618f406f8509083a321433787cd24f6043c5ce405b80b609ac053405b87de0024090839b0b120f9402d80090fc604821f7c00918ad0fae08f91ca8013162400483eb07de317421583eb00122fac2a8929518aa016c08f84531766115c22f82ef1879117e01e924c88af14140e681d50a063162229c00907d60fbc20f8c5c87df00241f58beb0aa24a5462a80a702420de406f83ef023e091c147828b1766306405a829f0f860a042d38335067a30a430d82e90e990fbe2c4800f00a62ecc089828b18320fb60f9906687d715bc2b485891926014a065c33d050100261f580090b12115c229845f07d6032c0048121076a153c06f805b007e047c1c787ab0f461cc43ab8fe5077e164c1f683ee88bf1ebc02944578242153c2c4803508ae003c029842b17522f048fe825505c60a2c5d792c71759115e01a8121076a153c02d921d2405114e09083b50a9e16245c38b8b001e00dc1df805b22310fbe0a48329029d0fb628281cd0a062ea40ea8bf487d7002409083b50a9e037c2c48be900822ec4007805b071e1e8c7f2828f051216446268c170bd60e262b280aa8197002494a8bb918861624007803702420ed42a7805b071e1eac3ab803707d5002609083b50a9e4a5400480cb00b600fc1c787ab0eae0e241f5cbf1077f0bbc12a4389801208ae94a8c428197153c283858900a64a5c5f880410d3a095490391fd0cd22e6c0cf84c0801304842c480090456014c2158bf9189a032c171868d186d08ae004803f02420ed42a7805b071e1e8c7f280df0b26164433485eb041204841da854f007e016c1c787ab0eae2fe412a82ef189908262b2903b0a7e1732065c3b50a9e141c2c4805308562fe40208255240e1d5433487170982060c0cf920f1745002609083b50a9e029c06f85090b1200240658053007e0e3c3d587190eae08245f4811324f60f7c9018b8a8413095417782e90516309c60b833d016a073e14f828081970ed42a780cb0e16073c01a87af1715073e1da854f01be0e3c3d587a30e323f942c9866920be1ebc0c1920f1715032e1da854f01be032c5f483890f561e8c38c8fe50b260ca43d78b8b006a483a065c049076a153c06f8041071e1eac3d187191fca164c145866920be060c0cf920f077e2e3a004c1210b12016c23980530092032c00481cf254a3124171822b1865073e9528bf4819700d40208b8b17ea067c0fa815a80130ed42a7837901be141406581cf1fda08243fa8009074a114444d42098a0e141422984571575073e3d0838c8197153c2d385a90d5a2fbc90382550cd247f42d78b98814f04841bc80df043e1b5c2c480a7001e014c5d58be3252e091c2a88c090196073c10483150ebe2ffc30d83eb18060fb4215825518221d3c22f87f487d716240538c0b00a6003c5d592971812073c8e38209982611e423a8c03084630320e7c1cf0b12029c0298be301961544090820918060ed41f69204841316248e38c0a839f302c2c480a700a62f8c06585510242304c6008671240e300c10482728197032c60982f11801032e10f86d718020c5417181ce814f016c09083eb18060ed41f6854f071e11c43d587310a0a032c0a481cd014e140c60640cb80b604841f58c03076a0fb42a7838f0f463f9460581830196417a0e8c33d06a9029e02d812107d6300c1da83ed0a9e0e3c3d288090f561cc43d087c71fde1d6c604847116ee1e4c3d38c070996118423285230c320fd41f780ad083e3044053814903a24acc2f686af0b951e9e02d875b18120fac60183ed02420ed42a7838f0f423fbc3e384090f2711c45d58773180e4ae45fe828917c51dce26592712451)))) (q (q (q (ReplayFast.packedGroup 6 0x327c1dd8d64a44b11fc1c84ca399460ed46534f9787760edc7cb46dba15e489236cc6db0db249da95ec5591d554ace6f68dfd08f237ca760c11f08f63b02955c4791f953d662aa854f1d5134262a885570aba3e1a67fc0351f9533e667c848508f63d6267ccf3f08fa3cd265bccf9196632dc23c8cba99f333e4242847b1a1133e667f847d19f14a9e23d8e988c83185c3205079809241e2951c7a11fde0fd2950c6150c814a7673c8daf08fa3a0a66dc4c7097a05d42594c9d993a0a2c64d49a78642269a665c2891df932a66548cdb1995354e1458d52855b0ab489252939b6a0634736528f9fa206aa607c7f1006a303a944cf7d1f6e11e47d05283807e12147e551fd8c5a47f2940c55704a949f62aa81aca4f733441458cc0a4f33b4c1458e64a4eb1bb494c527387ba09ca938c2770fce40648845265896e3fe292bc1a3035205d425e4acb86462b2a929d17f08d5493663f858d2531492e2c685f69c37386c23c8e0498171574605436b8dde0daa921cc77214f429c2f94d85876e3612920c2330e3548fe2b99104a46742bc865522f85123a6a912c6ef0be9488e1c0837f07c948862b2878aa43b13a4584521b8c764502603c6e9180d2e263748b8908ad485e1db8d7aa417084c10d80c11fa1481e31a84f722811dee02f825c874f0e9c25947678ece1dea902ca99063a2b4a901c2390a25445e40c86b2a1131b6c36c9117211209a28efd1df136d47f609b846ea3f333dc1db8f3e94570c9c1908a2aa2d70c6451e4c4ba2d6312c4a8516ba2d60c9c1908922a2d745ac49849398086027247fc8ff23f20cac191893491ff254447f831f127147ee31b863912c547d61db8f90a3bf0ca454551d19b060ee46ca429d81c60a728e4c3b524453d766da80391a4d3d067a08f5d076a3cda8e3c4c7004946ae020803d1c05469629e85410bd141e6096815895032a445408a9320f22a3a8cdc62305b946664d583211379323664691dea22f01b488b5197847208b4119897298a7314c74e5189932200928c3c4f109f22cca615cc2b1529460e2bf83a8a29714b48a551819d0a331c1dc8e9c85ab1a3416a501d8956407275ec5731d792656195832713292b661938ad8a08f411c2bf83e4a29b157c2f1514b8a5e17a25c7c555171d445e36d86d30db21b3488b4f859f0a3eec1da8f92a28f02cc05882248097012c0694ff78db61b648728ffb1fed44ce008801301e544a6099833f05b144962de8284a23302f41125117a0b609a288ac47b0fb143f63388fb091bf1a6c46f50dfa326437486f50fb864628aa872c5bd0505438e03181808f1f191c7db4337845a06c463f878f066d1f2637187c8a19f0e74289914d21dd42ee04a81731fe1424e29c853f0bd14236192893083af13f40eb50058dbe08b480247c98466050c27b87c8a0db084c1a5506b8b66173282ec24f04a60c42802c4fb0c6e401428745e38aee16922d7c5e30b5d410636f86350ce940b627c81410a1a2086849818e80e70984039430386062082814c04902b112ae1c283810955408e1768e5aa0433a1c1db8e7ea03b05f42584b91837e07ea484c0f3044921ae11689088eef194c5c882c510d620840ff8777060140163f587e91046206433a86c120993fee05c82849f2b41542744f6d96862ce431c8aa48f7f050c0a089de8e83038c0b687be83af1adc3a081d69cef39dc5338f6b8c7624c273bc6370c6a28c2680c823103218dc68047bf873a19543df4e2b8282076a706c1bf0a02139a68cc33d0505343637485129a0b1fac3e8848a99f7008400e80f2862f05fc18b46bda24a1af2612c16d092d30266128c0913e9309609f8141156930260a18a1a8c37186c6128cfb1d5507f60fe8c089a031ad43608674832304fc0c84cfb85da0bd472f4caf8d9a1b54344475d8eba315a64ac6e309ee143a3dfc7bf08613236195831f15cd1d0e1198742990f380c70683b51c4932160b283009903139c27081c320a931fe376851298ef1bb42854c258c3636e231ec63d18492ade55b86408efb1df48c44c059ed6301263ac3bb077239da638c04107212e1e3638efc8e871bb45c385128a671d0c0c844618a6a14cc2304c6b839207042374c6982fe0c52630c01d0139316e68b8f87076e3e5262bc57524e51e463f787910a16144c27582012175314e71282e91e492ff60998bfc83fb32bc65d82e919cd077660084e683b7076c0fe81dc98a313a42814c4b926a0c744934ad796162b5c18f89c286071ddc1814c35986a312c478831d11e5312e1918329124530d649c8931063623fa617cc2d126229ec191899c985b30b4194831d135530b6573831b13b130ae4de8329165130a613d8350984b3a2c6d882ed1ca92e660598b98984711c41a69002983f011c04e4c1b80c612ca60cc6e910d530460e4834a981f40840424c0b80ae2e3a604ccaf19992b960b3816515c9301e31b92810a2530166868d0119f5300e6828d19076a33fa600c1c9037e0d525ffc06f09460eba5fec33f05bd2fde703866f1c652f8e3748bdb8466144a5e4c011254d2ebe7328baf19812e660f280d28f6301245cc475d8eba1ec43844b7f80262dfa5dfcccd076e3a2a5daccc71cf60edc7424baf876e399a5d6c343050d2eae1ce8498974308e45d04ba5824e055a5d1c3b907763db25d0c6f121820dba5ccc1f302ae) (ReplayFast.packedGroup 6 0x185408f858498e7049c0ae815f032e423a624c33f05c11f3e23987ce936732344ec47cf8aba2022080c04525f103ee07d820102011dde37687768e8f0d740b28746891b143c24687cf0fd125de62482bb11f226cc4bb90eb13a5319e5e283ef17f526ce4d98c4898b314b429c864a9367274c1a689b3056a20c44c44511a14e1442624c2bd139d30ce14080b92231308632e868e981b175c5fac6ed25324baa5ecc6ed221d2ef626c8468973f33e49594b83a3fa461240fc5990b36151a409cee51e2a0ba470547f18aba154479d47b18a9e4af23cbcf371ea611ec6fa47498a6e14bc2d2474184a24b7a37ec28f03091a1e2d0927e8c0b197418944598cba435a166c09b0351096e6a78eeb1d020a246bf41cf8dfa096a0c2ce271efa11ec7d041618bb61d02003c57305f6164c4008fd90eda097400382ca815b175424840a997ea091c0b081cf18b20ddc020855d059a18145cf868718e602a45de8459001e02943cb87f1102642b2054c68718e618145cf82cd039e31642ae804106ee05841238b830186107c64787f10f421eac38c8813022602045c78183045e1ec45ec8797030a1be405680a90e91204e02b815104da3032343d2b918420a2c1448c8f08262ef2302c5090c0a319c28383c9251518160b0860502a2017c00180df059a073c62c855d0c9212543d087a31fb23f9412e8593063a3122302c3e10a1211645de810f0c1e113222cc1610ac20a3c1448c8f1842181405542cd839e31641d982cd173e1a1c63383b504e2000a166c3b30a0e14241dd83b700064c1c63341cf88322ef41478417191d05860b08c2105160a2468041619922156c95c8c73262200f417a8161177a0a3c0528c8f039e316424290ff1011073e2dc82f5007a1e5c40f855b048e42fc95c8c7306f61db437c81cf105a303402f805708b1073e19a833d059a30ca0b0cc9126220bd43cb92b918e60dec40f855b016a204c9898c33262a1db40b082cd0ada494419a81cf18194c5617a803d0ab642fa989c0b505ea00f495c8c7306f6207c2ad8247067a0a1c14085a70a6e0a7c60692510fea42fa928c5070a12037c2ba800318ce0f041d44813816a324498882f5007a156c62c848524a230cc19e8169102549469888c91090a0bd401e8797103e156c9288813991e43fc409525185ea00f42ad8169066a4942988d31300064c44950c5b918f920762ad881d25414c465ec8c8f051e4c42989cbd90b12003c988cbbd261f02d4986c1f3022644ba680cbbd083e323a63ec55f0c0e17323cbc11f023a1e5a40fc6170c2a1e5e61992af18f91e563728327103e1e5c68087948d7b1b8c35e4de1823e11f4232c61508c933be6778deb08f23782677c48508f63c8a1b5d2eb19de0daa983c57b0751071e0e39306a5f7010c97d530b8476069241cc8390d694c2630f86210f2520e641c879d13594c1e0e1802aa1d3072487446018c02178a982c6a10d4a151a7f1c04d1fc54c0e15e8b1a88bb004c22e53018bfe1b728f6c3cd23d94bfe1e692fd808a067c04e52fb816e00aa3f0cfef0fc14be6096802a810f021c7f851638b520fd203fc02f00fd01762b980570f4201747ec916288cf12e423352f786ca197436e52f580e24bda810c65b0d113f067e082689dcb4bd417a82eb1bb9334e7728ee90772334a662cd7b1b060ed46ca4c75998a31d481052f78b0e0eb2662ccc919860ed466246618cc212c28b0c34522c14bd66d782ed1ca53db67b68f6b153a18dc59b4f6b8c6a3daa312c6290c4a1b7273cc4751cf14bce23c8e9295a32b4435b513f8c3e187436e41d9845203240ec50a18dc613dc31d869b227e142a623c0e3214131166238c4504494bc63cd87ef22214bbe2af85a4a5db196432b8546a5d71bb488852478dd20c9c9238456a5d33c147b082eb1cd9119e32d84b0810b119c2744083810a000404152e78ac63f8a972c5830db94b8e3d385a4a3f3159c7f151f59efe47d46884f49a3f23d227d5c47308fe3eaa970c15502a60d9c074822503762a1a96fc24f05654b7682782b280e7022403952db87060dfc213406b80d60eaa96cc74d034d4b5e11a89ac8bdb08d437785ed13591d8e2eb85f50ec60a6a925c6e72495476e1af85db23b60a6a96ac17303451d1601e82550e8a051a969c271034545d6127853d0a6a45d288ec5610b4a14e488e52d18c4211a2770cee11f11468e06e91a2a59f14b429b85cca59b16d42e6524d8dce49321f5c26b0345054600480028297157423d83ea800b0544002814a9f233ed41dc8f90a4fb1bb43718b2a933f04bc4cf4b858b7a2e127acc55d1eb141e60fa9078a29b171493e45fb8bf64532642c323190943be2ed90eea4eb00cc3894c698cca31a21fec6a507f941269119048a08f488c8234c1b80ce306a721d27518fd1abe21b86ae9b430a3c7204821846620826a7cd4f051e0a347214d4f9a9e0a2c69b4ccb9d52332c6d052cb80ce1aba953c5770bd13bde2b38398892b157424a4d7988fa35e2770cfab08f638ca6d9cdb3254e36f26d9c479090a36ca6a9cd531ded31de7708cbc89231bb42488c76a1531bb485485f4970b16045c252c59ce20a2c76f4ee19c820a3469a4cbd9ce635cc1448ee0993b32f464e4d539aa639241468d3c997b0a341478cbc9def3bdc6cb82891d3d4b0e2bf84370bd11b6e36d90caa4ef)) (q (ReplayFast.packedGroup 6 0x22140d98027002e224427a8699113e21840ab915f027e1cfc41b889110ee1514129853504a22204325863b10d236f414586ba913f224443b834d10da15140138535002e2204325815f028a18ec1298deb049e371c83a887905f637f20e4c1c9113d2e3629a85450c9517862f082b288630e743de87d308621b145d5470d876e156401a82fb0e1a0bfa540c49b21a123ae4ce85c91341182633d86810db917f62fe8609227d238e240847b1ea922ce01f929f071d227e12982510d520d2a449c019043603ac07781ab0202069a377c6ef2165222673690251ebd220e11b8fe690eb0ee4799485f9ae20ed46b3485b833e46b2429cceb076a33ca425c3b707763d1203cd27b19e901de32a8852805310f42264019a18a006415d80291106217c42580790b921242014c01900ee0aec014885b11c608dc44488eb192a1fb43928ac7019221d41a6889f214222ca441c07710ae220c8a1889291bb408425f852691a309a413948b98bae22e2466cc9d19511e063c0875091970eec77748c78dea1bcc16048c38c624502460c7ed222122f63f391109173095c14d48af8cba0c523fbc03507091a5e34b86950fed229e329831d208122668a790511d6d214e2288c24909717542eb8853264a212a43fc239248d21c61938ba090d336a46e482eb1bb1215e11b8bd890a31b5421e48498dc64c7a422c2390dc643041b647fd8bb6433a3efd1170fd11df610981a681cf039c21e477b8dde17da3aec65d0d151d1e73a8ee3051235d237cc2190db906d6020855d03691b7e6c68d7a836b427c0da46b98cba0c420ebc1d725d51a1e08f87448b273c141758f60874304941c587a11fde1f1c37c83f3074246e229dc05d03a513560f980d288971974343442f88f21c2a1c2cb8d01010e0636886c90d150dd626591e885ff15d43bd41b1815e16c4951416b9b8a3dfc714847b1f4501e627584fb09de164a014c2bd00330064468401f846e03f200cc6b90dbe112c014801f0dc60062014c6b909aa007e014887109d613bc0b5401990a208dc28787eb0e6a1fcc3f3875d0f7a214411b807710fe036c371802910e206c41af801f0a7600641c0838500f214043fd88c70882111c1ba88bd1172233421790cf118646145408269114e21a404e88dd0e8e01ec17f84d3199d1d7635c86df8b92232a26ac5c50dc601dc43f92db01861b7c26a88508dbf00a406788708d73230401488710d7244f446384ef0dc606c428587e910321b7a35cc6e3036213ac46086b90dbf1acc31d88988d7313ac37188370fde142a26ac0db095708dc8b3850e8707175c854437f89d61ae20d8c383070a1a6c873402980f200a446686df06ea01dc43f835f07060e1411684fb0a1e1f9c3f787fd06b6439a03cc07710fe175c2ed88cb088222f2014c22d0dc60e0c1c288c1005243a445781b10d3601e444c4029918213ec11681cd00520dfc00c8381070a231c28184d51186461432d8a81114e12ac434815902ca12d40a08e0f1c0a22e41db902c89ab13ec11686e309aa1f7c2874077856e01da388c6e90a15164e424913d10ad01de15a807689133a9c72e82e71cdd11562ea871a86eb0e041c286530ca2229c8c288c283af1fb4392911a82d744f44634077857201da03cc1450c76075a03bc8cb264a22f44288295265a1134376823700ea1754422837506fe0e0c1d9816b0cd2168c91184b50976144c38787d7118621a446087eb0fce1fb42e2807700f21f443de87251022148c88d85f7073e030c052854b0b261334213880109d61be409e8455091105ae1d986ed046e17544228375119a1d740c1877d1186194428987d70fd61f9c3f687d50f7a1c94291911b00b2029401780810e22230437c816b08aa125a3bec381070a05d425b84ac8ebb23341d986ed046e175406e837f07020e144348be30fce1fb43de87251022148c2fb91310982123c8c2875d0efa229a996c85111964c9445e932b81ba4ca611b80ff264f1c943f692eaa64b179c99250e7915e1a6487488c68f830e743e090e6a64b0e041c180f108794c8e7cf8f7908f23ec2990c6f1263d44f60df913c9f9303c47e4531fa5e24b5a98ec2b905094c6e11d9178972308ec5c85319802a004c0f381caa62f1b7426e8fa0a62b08cc11c89bca6274c4c18a5133887244ca989c5830cca47aa988d00f03f54b2e27d822d20a53b962c1865b23d517762ee92ca90273b9440945b58b6616d436e4909a28e242297cc63b25bd378e7148db505d6378a96fc4f70d794af66048979028a267294cc137200d446688c9299063e0c6c54a510f9cf63a4423d8db482f305e48874f598c4211ba740c6d50d9a1a3a684cd091eb23a042a58e7ea5673a743388ea098431bd46105299933a0c644de4a3d863628f2928c23b25c2069a257c179095d446653d89ab064a2b3a6c6cd8d08f23662887c65b095d43fe2a7857316ed26ee4bb89ba8e17157438550bf907a409a540c1750cb612e425747dd8fba2a02686c2371a19422e81985f0800f185c1738006800b422c00243178cca0c5a266c3bb099a074a409c8131d0542b612192d48eef16343bb50a78b0e409c134508f8036004c8d645c1817e17041424fa18c4a11ba7a9c52f246d3bae29c85310b4935fe2b4864a9a9f12ec1664d018a5e14fc3254cf988fe2022648c2710355323e88582e08b0b) (ReplayFast.packedGroup 6 0x21062838505252e4abc9688c6684b3084410c81fb04b204ec007476582ce46521f7c3ef17c22f141758bca87df0fbc61d82e917f5048602b805902411aee37191028c17182c98045419b4a0a2477f44d583de400a0e4c7ad21d1005e0e48017114107260e4843f039206cc22084d510b2175c42382390b921b6a26ac237002e135444e453d8192210226ac5350a82173437081b304a6094441885c910663f9c50b8815101a030c39390191f9e40d403a8289197a45d473082fb0cd221f44318884802f217400b42919a6a35d41758d5a802f005c5c6825305223c3473a853d05d213544264291802e094c14884d50d760bb417a8e50852314d42a085cd052114f612887468523005c43c8bd880470bd46ed40178a7a213c0e481b304a6008c1278251002e1d9417c86b906220c3c47386d104260d2c442869f052223943ed80d28ecb2e340d9825304a221fc3b288ab058a09dc46282f11c7d1d9643f8335110d0a464278b8d036609dc4329035118a17143b282f10521221e0d98295058214d42a0888706a922a632d868a90ff06cc14a85350a820b0443f834d1162221e2e6886501863f4243fc5350046150400b80d30b9a2196129825110ca0bc41738d3310e738fc1468e6090cb2e344628865051221be1468eac90cb2e3412988c91ac5218e0d9829501920b041a6886e8a7b213c0d9825304a221cc193831d0652221c29e863705e20b9c1798e3f1b5609dc26a886510fe34cc064886e8a7b21cc18e8329171a06cc462827710ca22ac29e831d0652218c1278273116e026c2c688a890cb094c1278251062241d418786d120da219229ec54118fa21cc334853d0a6a16945c688c504a622ec4648e6305163cc2464cb8d05ca0b8c6de84d51a85231612982511da20b8c72748bb84a2030c1ee8d52916f094c79782e31d5522b611b8b8889ab008c00b84d490e72e34129802304a2005c4398f0d1cea1d1c17480d303e637f2439c1b3171a0a54160887304ee14d40118541002e18dc43c887f01a617345ec487f869a22da43ccb8d10e6094c011801705120bac17a8d5b09aa1aea439c25304a23b3472082eb1dc5213e862884e90bb11040e44777863a1dda42ad0110cb646da2fbc6ed0bed213e42c884710b921361298dbd1bd60b8c6fe41c9909a072442b81b2909b21740e48873108e215483d48478366213c426884722ba1fb4408883290e707240d985d7046e172438d484d83660d3442641d98e7a07620e4c1c9057a21ca0e4c1c9109e41ec42a885c8393072486288ce8393431411b81b3117621e445681c9118a463c55d87e70fda40643929109051a446a43cc6e3046e21e493881b290ef18dc43f48739fee21cc0d988db11d21b8c43b88c9069a22c444e869b04ee44243b28819193a238243bc87711d13fde42c88db11d203248b44fd3857a0d5a7e8c1b3069a3f4442e884d906221327e8c34d046e06cc56390f50e4e22dc40a88329d6f14040df8eb69ec315843254f458abe173234ec06f0d393cce06491a09ddf33ac0fd4ecf837207ea75bc23d205d3abe077802a9c6f08dc903429d8bb60a72707ca2d15162a3453a81611521381634c84ef0ff61f9c5614597845e01ec852924a8b2b01348da45158b2e14542ca457f8afe4b926e2c26d0565006600c925082030064080481f8032207a6c6c01925f5358600c9304838f00640e341b9803206e26a5c01925d9351600c92e09a6300648784cf980324a3a679c019241516be00c85ae950f006454345e580321792675c019224d333e00c901a995300647e948a580323f420bec01902f900ae00c802a8a8f00642a346738b1a19ca443c253049e221c4524c9d8c7613dc35b4c7785160a3c6a24c499a620a3471b4c259d5e0a246a54bd984a231da451c03b07151be610b86f891331b9444c41b588e606d23bdc5d70ef50dae03890a681db08e41b5407381da01ca2a2c2a311450b562a282d4977b1bc490146298c522ef25d5c13318912dc62ac8cf88f6315743d841c38aa20efa043c171010d02160e18084917f1bc493e48b5816a4582074c019052a06cc07448a38b7a3fda16ac65f05a91d0e2ea8742912318845b8488d8b02422234fc1b70d3d220e3768882910f41d44334885914621f445a4881847208cc433470f8dc21c3a43ec253049e1ae2387d08b22b506ce0d982b70e1d119e0ba846690f736ec1728e608e1f4314387474180ea1624139470f83661d0415a887b109e22ec2ea82370dda1c3c2e488ce90f706cc15c885903660ae415a9321119121e643c850e90ab13dc42a487989ee22fa43bd07b09ee23823a0c0f10bce1d020d9c8770366430c43e4877836608e443e486d8c1a0b02434c11301a521862d18272836721dc0d9886d10f106ce129824f0d7222444468869036621ec34d82bd110e1ad44408861106e1fbc5f1488184a6093c440907510f1220643688768d6b1b842e486b490db06cc43d82c510d2094c2a082bd0576221c4368e63105e2214730486d910e21a429a854110da0bbc44285cd1101227e1448d62910b1724448488184a6008c1288de91d9e0a242318d6090db094c2a082511e1a3b34417828b1e1521a643b88910c6e22340d9887b04a614d42a0824f0d7221e416282bd110e17342e4873f9e160bc473046bb84a6376c1758dac836721dc1a6886d0392))) (q (q (ReplayFast.packedGroup 6 0x37c2c48097015204ec0078ba908462fac26681ff0ce22fea1f7c097083a02a21c7c42d17d6153c1dd8ec117e24a549578bfb02422f9a1aecbf3012e02a420e841b17760a3c644418b8a0e1414335405d97e24a5c5e240098446087c1088219071e04ec0d1800907660172004c211043e0e3c09d81a304460864004805d8e5a3112004c211043e0e3c09d81a3085a088c28382190a0a31141e88c3d00120d74627905f0cd20172004c13b000600240c5438f97d22e4c0198223043e141c1088219179a31141c784bd09820ecc0c1842f187a0fbc627851b073e30fc907842d02061d4492a451b885a000c0a8851b24e910be5e680970152426428f43efa52e310c1d9842d085d0e3e5e69297188600cc2168669071e1a0c1cf9099189e30fc61e8615076e4aaa1c7c033085a025c0548003001e037c5d8910508460eec61e41218ab20fba02ed2830c2618542348c428013084410f81a30012037c94a8507007e153c02e8b9b173a11ec25f84c107660e3a02ec03f0422087c0d180df0a0e04841dd805d098219a482588050e2e1ea404087d9031a1bfa02ec223043e084410c8c4518f6017488a45d9812e1054054451b8df6146a1c7c66922560e3a28dc0332469135e2a78b30885b10b428d8c4f17d20bd426b451f801e108c5d8451b885a146c613821f0dae188c28f815104ae0c5416d8be9067a305c95485650516313228fc561085a146c6138223043e084410c88590f15146e28d842d05d22fa228dc42d09af10345e644d1802244d2232c8f3063223da216c465081a10b2232c46502a221742068bd705de2fca232c40d085a119417782e300a62f2c2b092a888cb1b5c10f8257062a1034232842d178a0b945f386230d9e1b5c3238f610d1d119604b80a9085a141432386830a06014c0fc82ef05ca2ea45f3862324920b6c5fc833d09ad10b62168bfb05e62f12216c2ef05e22f82206c097254a02a21f7c2ed1d750fa67f787c70ee50f8e2ae923c871700fc0a790390715002e8b1800b08c90e7e283850907964c1a1b6c55b05d6190212cc6150c2e2fc49578be68457403401f925883ff000c29d8150812f025c11581ff257508ae276850509f213dc51141ff812e141427d9284836317543769113216d025e282809704b2133c0d88097073e31e40ff82f31881025e0d881ff09d60864108809703f64a541158477090231bc2078c54845713ac10c8211012e07ec20f84eb0432084404b81fb252a06c40ff80cf01a2030c28483e306da08ac1f483ef0812146a1f7c28b1a022c843568c23183908ae27582190422025c0fd81b108122fba0d8c1ff09d60864108809703f6033c06880c30a0a1424115840d085a0fbc5a3895d06da03743718d012342106420f8b1b17d62fe4611803f0aaa0e440d88be4885b08ac2068505085a2104267cab309de2ae2216c22b081a0f9c27582190422025c0fd8bfb108e0db4358841f17f110360ff84770e6609660ff82590a3d0fbe11583e7252a211a115c3ef09ee0fbc27681ff08ee120c282822b15810fbe1f1836d07c607fc27582190422025c0fd80cf0186142426584cf09a20fa41f7834d15722d344b18aff05d20ce43c6872722350fbe54782f504570bbc1158c4e87d31bc41f48aa7218e24b21f4c2ef06de1e6c3938b4d2236258a1f1c4eb0432084404b81fb019e030c282850909de1b8c5a3895d01ba08dc1eb8b5b23424c0a1ebc0dd0baa43b20ffc4eb0432084404b81fb019e142402981ff0c8e168c2d0844c86db14145af41ff812e0db45ea81ff09d6086410881fb0a0a2f841cf8bd30996107c9608bdc873f025c2758219042210240fd436d83fe13ac10c8211012e07ec28385050a124abc968846925362f2c5f086130a7e2f4412686ad06f22f4c1f78bc515622acc553855b09de0e7c1f48ab683ff13ac10c8211012e07ec06885070a0a0db45ea92d103fe2f5a1b6c05308ea11cc5f08bd71ffa2f3a1aec21f04221a0c82f907707c6068a12cc4eb0432084404b81fb03fe120c240841918bd07fe0298be108ea11fc5ea8bcf07ae1d2a04bd29703e604ec2828097001e07fc12c836d06ba15a42b38bc325822f021b6c40d0bb10d766498bba84b313ac12c41ffa52e04ec0078bb908ea11cc5dd8bc3176605442b491b12471025e0f9835d0c1e13dc27680970a1214145a78589043e2dac37685d50bee20543f7879117b6444484c83db13ae3fc44b4409796ce14242828b4f0b12087c2e2860716d617543a185f30e36275c406820103fe08dc2188969012e2cf21aed29703e60d7427785d906da203440b87890f3a42f410f86d7157231f4590853f069a062457f83130f662b8a1b6c1f3252e0d742ec86070b8a13bc2c48509169a2d8c376909c86bb14142848b470a0e2d542c4821f0dae2d7c371835d0b8a31f4303853f16b617542f7880d102e1e741b68b1b069a2be40c4835b0626195456e435d8a0a2d7c3718ab30a122d1c2838b550b1207cc10f86d704da0c5456e835d0caa21345ad85d50b923fcc6268bf917821a6c171842d15f20cf461b484d857a168458d887716b91036007884d09d6003c12c840d176d217634183dd20ed21663418c44909f257427b89688bb3176442792b9085a135c5fc484f8a360a3c42345d997822ea45dc828b09961762426c4cb1771211e5f784cb17e1) (ReplayFast.packedGroup 6 0x2e2e6c086711af92dde23d84851b212dd61cf8b6b842241525b3cd231a5e11e46924b5d83e209125aac34303ca0d4a5a7cb1d139e0c7c56f4b3d967a12042418f3e967b3ce42428f64967711fc6fb4ae396ca13ec50e4add89ee28a256dc48509063de255bcab71c0e32e41db8e10956f2adc1dd83b519692ade65983b91bfd198e331865f0a8d0d9e14a81b306ce09ec1a188a5012d2a862b98d46904320845ed4a9f90162cea50bc2e91e15275e24284831f0526ce7328e71076a399a284c23b0a11261674e8e7b076a3a124b4ccc71d3a0eec73d461b902607f41dd861a910b087c0f581e1110925761a180bd02d124261a180968d5718ac35548e995920c7458648e7a5ea236a254cc9f1aca0edc6b3406f80de12a2472c0b901e5236e62d8ba319fa0ed468148cb99a6236c4658cd491b70ed41db8cd8919f352c34448c98192280a462c197033a025a45dd2771ae1001e338854d000d22de05980d29163063471348ab99ae06346e848a1a352025c654835c913b3da47b184831bf5221e36886c90d1122160c0809690ff08ec54b487d8ae221e21d5c4a3075521e62a78b7690ef06640d0809690cb29244c2832b14b1218e2d086f3208a112c0a6826890bb49fc29385651a9521660dc8096909b04ac01548478222041404b4141908e0504478814511d905060a081431209211e47c892d027e242a420c23d037a07ea40bc8a52061203649890fb12f91fe61908930896705f425944e5838e13923ecc2ef05e63a823e5cc8d233226ca3ddcb15063e2b6a3dac8af062a15e42d242fd8ab60bf23a1c5b91a3114ae11182dc89bf1d0c26f8d8705123bc226fc28b051e35421f4c4df0df10dee6b084e6829f047c0ea803707d21cac0a7400b8aa616a41bd84cb0c2a1fe429587b50f96002a1ffc1c707fe03023d3cde305ea0ba4794479b9a6a39bc0ea8dac8ee7396c1728db48e970ba41778f048e8734e4744828d1c891ce67258d3f051a3a92399c28b1ccd1cb627d84ef141d1c0e0e281c100551bfe345865705b912a625491228df719a47b584f71f611b7610790f286cb0d940b9809681cb03ac072844c8daf08f410c46cf86ce05d411d83ef152e068c04781b88d5b02a400186ae8d3b1574638466b81d20aca32ac29f0b8102061e28a8080db01b40348096806301641dc818d00620202320c02102b918960ef80968c3f187c3128e2108fe3802312c47308ea382a30fce1b1c5d18762d1926e8c3302f404b46178cba1a222f7c5652492340430e861f0bde1732305c65b096a1a3a304d293198d000e001869c8aff000c2bf45fd80063bba2f7c0030c15176600185fc8b6b000c304451f80062e9228dc0031211142600193108a0f000c2da450580064c5a26bc0031f411336001931a8033000c00c445b800631ca229c0031ffd11460018c32885f000c647442d8006494a206c0030c31100600192e287df000c6a243ad8006451a1cfc0030c490e3e001913e86bb000c7e0432380064bda165c0030f750ac6001900e84b3000c3d342258006498a111c0032215087e00191728433000c8bc4211800645fa0ffc00319d5062e001901e82a3000c158414d8006416a093c0030e710486001900081bf000c09340a980061b7204bc0030449017611d92d880a7478420185f88013000c34e83ac800b00e401b8dac8007025c206835d0a12141c004800507664a2c02e842d0d9e1b5c0298003007e0ed425f907703061a2494a8c6308f6047c92c84d6812f00141d980090a12183c22d400f8c46497a002c05d001210b4111821f04220864002814d07920f84632800301be153c0908c7b001e3b0423d805b0f421e8c7ec8fe5012e0544622904b06460bfa04bc18b1915003e04b80a9001e10745dd418b80ba11e402d87ab0e62062a090c005001205341f080030792319402e8075085a4a5494b92af19162f5c618848500b6048430b87a125061db48808b74829b00141ef8008800b001428384bd029a2fca0c5c05d007e10b404b80a90a0a4afc804412180ba4a549578c8b024230c2002c259030619a402e8009085a025c05486cf0dae0e3c345819f000a062c76085550ab2106c64b418b80ba10b45f084790c2a0fbc0ff40058012096436b86cf071e1a2c0cf8689030619a42848507251601741bb842d0a0a0014957846b08d2046c01086130a7e09bc20082cb17c22f345e8818b178e2f4c1f7824d05f6017c5d3845300760e7a165c5090a0e0024945805d06ee10b401f928318da313c61d8c1318f20fbc12682fb00be2f0c165839f814a1c0a002c05d085a025c054850519062f542ac803f090a4afc002438f84b219a402e80090d9e1b5c1c780030d1e037c2a7819f00a600fc8b7438fa52a10b428385050d0631ec54f8aa108a22a7212cc0090d9e1b5c39691b683ff2e9c01d8fca80bb17641f78bb317d6025c054841b00b9002600483b306ba025c05485070a0a12fc9469062801300240a6c42d092a025c05485d9083a106c5d9805d851e3172004cbf31716002410f8211029a017409d818d03464254334842d17d60e3c001839f0d062fb45fd83b704b24a0a02ec14d0cd22e2c2168bc500ba07fc001839f0d0642645f68bfb17d6096423c83b719fd053636b842f00060e7c0a68bc5252e0f7466d442f843e141c10881ff034613020ffcb8b0012)) (q (ReplayFast.packedGroup 6 0x12742824fb59f6a12a2564c01d01e62eca46dc8db11960a2c63a49a5a35e26944db831b1591232646489469f8301ec11b903f17b520e637288389e7717042134b3d846e2b0a4e2cc69097d265679d8995138a24c259dcb3d1bda2cec6fe4f3ba3be2c3243acf3b10ea33a27dac28f175d3e9e30782729f434b147b34c7d843631f27c1c2b90b813dde4e0832916593dce11b822d11d93cf693c8f3c9e433ce424a8e6e895f0b848f084ae9e2306e428d4f0999ee0bd46584ccd9ca60b9c7414cbf999a0bc41738cbe999b339c1718ccc9e0b3c0473282eb1e7d3bde07980de8f030ccc3c0825487534bd41d44ef597660b72037c06f08793bc6009815e9ddf0dcc5ee80a89dd3083c8374e978af62f3a723d0c5161934ee7238d3b051a3a5a760c5e71f9203c496e4ebb81b640fa66bcc67012d1d6e1448cd6875331a41d4875b0b060c52759c5e71d650b2608e82c89d73331c1dc8e849d6703c41594445888a0f92331c66306213a262218119001121be6a1886f1c9d399e2a785551ecd39862fc91fc9c9b16f42df81269c9707dc22e4e4586e60dc45ee91f321ca3f34054830d121130c60f98105809230c40ac81050222037a71ec04d25cd148e8c58eb30a45386e40885f29c23148c06e8fe89c07340c9244e01854644926f1c67f1bc537fe32d927e9bc70e3c7b04dd19ba215ba2f9c5c90be5374636186b49b8b172435a90330be536ce2eb871a9b432ecc16f4a2389f213dc5114d95823a047c7904d939c0639ec1748f109b23380c70c84731c4531166ca8c451f65340e29f8d029aef35dc1d74d8781c22c126c2cdb32539360e7488db508fa3a826bec55b1f7d35de81b857e83e307c40f380969737139c23741c183822e6a6b3c1ef03ca025a5f4c6d517d1355e5c184c0991f0b7c849840c976704bc6474bb181be057230fcbb10c3e120c5d94d519bf239c41748f0899ff2e845454c6b98d64612633c3e919192fde8cd8623026704cc0978c6705b519be5fb866f19fd352e849838e9a8f0cac8464d238082348a337cbf70cde12047dd4d45a0aa05aa69ccf7b1c4a12147da4a1589f213dc50a4c73807631ca691c039007a348a317c6d50da618bc2d74d3188e63e8a692c5d72481340e29885cc99ff3e242418f8099fb198c64e4ceb9eba00dc69e4cdb9d1a3c741748e149127083c44943ef84760fba66ac5e71b8919ce3738672991718ac6454cd382ee436265ec6e920e101ce0b8807299730f5477b40858d42021265ac2bf002d0266049808d0132005c01541cf8492073a2c2c47d0b0932ce7bc8f7f0906380a651c6e90dc62cb25d9c47717663dda635c62d18d620f2650c30f062a094c3314c9da0ba34c264bc329163d2b66193832513a1271619289c491d323a418c8ad8934b46bc18c83251349323e09980968a4b00840e2852497633e9c5d88f730c3d323610884d68fbf1b8c3ef850e99170d0416d46d786ae1b5c1a84c8986ca2ff483a4c5d837231720a6d1a90299210642083509907071c271414f88ee053a63ec213018232a263dc0e323b5283627d8a0c98f30b743e642cf89f61af2092c125059d31ce01f8d1a98e33bd49178d9298df3b4c6b282891cc931b61448ee698cf0d8c04b472d8e5a461c50a4a2389da288a612cc251c79319602090fe98c70a2c1478d5698bf1a248d9868e98bb1c0c1a946458a5a191260ecc1d19f1136e26d850298b7229401580df034d31562df8282989f327c660828f19e931361478f3c988b0a3c74e4c439a820a3472643ab80060eac04b4c41a18a2c3a61fcbb711960a3446d4c3d998e0a3c6524c3b997a30ec1468da0987734d41458d4c8df33d7c80b8e6c8ccf05d4333434986921be20c0c65b030130de1688350986743144df4c3188ba118a5d6c04d23f128f605e8bac92ff0cf416d853f08e108ae242822a901b20344bf8329147925fe4bf898c984f02f41434c238abe2fb260ec049035119de37386768f7f1efc4b8814512f92e4e2ac855d229a3ab2351c34b0d462e4a504c16b12ed18f631e8813076e07f24ffc327063227fa4fdca0913da0c744fd4c17994a485c6c14c13a59e4bba608c5c91575302636a86cd0d151a9e35186a7103d301e94c902697f71a8c1a54be98da22fa2484c90908a12fe643b8b7e97e70d1c26d931897e319c47744bef8aca2fb628385cc97d715f4344865d04d125fe18e897e97bb16fc5ee4be98b86198a5f3c6a918212f968018be1816a0d3414045d98aca17643254a4f8dea182a3e0ca390f82293a5eec34505052f661cf905497af302495e89ce97ab14b41ae4bd3878a420c85f900697a303244fa46178dea185a5e7c003075d2f3601080f2979708f40fd4bc7829a0d725e2d1ff05b92f0e6408468978315443a24bbb8da20d041894bb99cea39441768dac976f2edc65183bb1b09285e7398a171bf52ea65d48d36976f35dc6be83b91941275e4eb8fbc9767120430f4bb18c3e12147d349238ca60c7460340079efe3cdc7888f7b000e3ae23d3cde30f4e408c75048f1924e23c418f8922975334e41da8d40974f131c81084be965f08cc97c46c1846e38dc3608b2e974b47446524445888a420a253c4a7012d213e42784ed09de258a5d1c23311ed2e7627b9052973743841a58b938d4e151a5c6d0e106961aa423448b19162343a53eca7d1949) (q (ReplayFast.packedGroup 6 0x25412082b7057642840a9884d03ee04247b78365010e18f42cd815511a6305c5da91f505122adc0558c7109523b9c178901e91a70e044268ab70156101c2738cf3252234c44694ab79e76354a31eceeb212641546988ae125d240020fec61b012a090496990a120ca2f2c20a841b03520f740ba84bd0d0606b474b92d50dba0aec15b84430c360f7425e86830d0a1054275824103060afc07a8ae703fa18f46e041fd83fa370230dc09502262adc850861b089232dc7e3903d056e2f5265bccb7156e40f48508fc704820adc139835d0a5a14e43258644996f2adc85d82b7196e33fe8fb8272996f186c15d82b7156e42ec22482bf010e149c8498c0511d24ba467f4ab7a142186c0aa82410212116a30dc1a9219212e485082410dba41945e5841b08863adc20a842d0dba09042249065075612e415d82b70c36316485382728c370adc8509065179613ac12092d50346060c15f80f506a22adc62090b90b923eec6e08cb7133e186a6e0d07b1c1d32de70e8e07196e370431d853b1f153eee5cf8fbaa1931124120925683db07b473d4bd584822f547f1464b8c96149a2bfc57f075d41ce27c89ec8cef41cc33b4ed387b6317a5c9c5d717252ac65588a79146205845534b93845a49325c1cb83204d12a62548baf05123b5476983b719a106b65c981aca18f3b74737828b1ec5430e2b48fe2a18314fc0c44feb80263faa85fcf3911c637da85cd0c516152ade6018ab7109542ce62c835ca14f46a496a906506b94296466825b0776310a77acc6908b212f2644ca5715e62cd44188b3898d731ac8134c0fa0f62a5230dc7b10c3607f2573cbb31de929ee83a90d70c4e3222409c319064e2b9a3fcc7f914f507f64098c0f03f9424e468864c9deb3bd4849852aa1430aec1ab509f919a096c1db84de976f0bcc90648cb98ea232c1448bb69d23212c63a82f1180512962528e90a13b43441598eb323053c9615b85c09e2f1b443648bee97ab2f541394eb9988623341dc84de91a314e429885a511a1338e74b8ccba1a209ca631cd111996318c74e4ccb9d720bac67183b91e2d318e1758f249887332c6218c63199535f612a92811af92e8e11c8ba28273086c09c80eaa0470a2c6ac4cc78dc6144a3adc75b198d2e8e11b8ba28f77005c01587bb01a514ae811852a82af07840ab5095816203ca846c69b20a5269e4d389b89ef311dc79a4e9b9c463ec47ad8e9b1ef22b6c3ec870aa1173cfc1758f00a11336646ae82eb1a793e460a682689f0319741894445888a3e9a155c2ab11c93dd67ba8f809def181c42e4cd5823e11dc22f4acb98ce12b2276c5a30a4d056622e8ef702b1133e27684ce8f7706e409c43d795961eea0e0c6e107ad009e01381c0826b11b409a4bd3819a43225c6c6e513592d7e0788cd4855f16f4157484d87a638f2129c2531099238600b82bf11c10e861bc83a091432f4c1d4424f849e2282005c475001504d609a8b8c9447288c9434b47909e4a1c27880c9168e45a45af4b6d9f2214c46854a2196da28a42778a2095970cac5654c678426086c6334afd94ce2bf45b2883116c141f61ef9272a0ef38040544b6d89f613c45b650718b6e3d12837cfc51e7d0c4e63e8312a0db1c6c7b9c2331ee5418e12f82c0855f0abc7fd505f84be31a24bec97d1261416e11b892690d708dc4354ced99ee33a423c8ceca0a31e847f783f0a08309b481fd08504d140e663e830ea06309b4634502f87a609ca4becf97065625f2816cbb305b103060dd80c09cc3398441e5025991644a45e3500b97fa07ea7cfce231f6211f47cf4f91a52206fc8054d119f2234427c4c1eb03c2062a630c01518c11ec67c487b11d06153473f4cd7893e127466b463f8a9e18fa811c36305b1129e10884a6a03f11fc9164ce1876a33820e4c1c905b52b8e36190a895bb2b8c27c8adc8ceb1ba433a4b3396662ce280dc0ef04d1405e0f184d0a023434480391f6a017342c948853906f540065d08a8e9f772e845824fa58dd21b8c3768b6e9d5f3e9405440eb81d63aba748c507258602a2217cbb3085d07b674884791d41021604282d883c707b40f180968c83004c3204fa5829a17a2633c0c102f9129e25386d5094a2f62253c50725862f6463384a69f131ec42ad85511f1139e67d290011cf13eae1cf8d0a9eeb3eac7ba4d319a624c8a73cce791d053dd67ba84751f113e9675392f31cf93e067dd8f8108f23e927b8d00b0f2534c6698847f1ee134c66988f7e89db13b427b8ac0966713bc599500f837e138a014c4070051400623f84731d313fd67fa82fe826704cc16e4f7188ea3dc27f9d0b9188d3e5e5168a530652260a7b7c1e120c93b868628a8a956f2adc17990c51c1d387683d8b049c0f3b8483e8e1d08f2381a601cc031f2e3dbc1dc8f889af33f4482c4ae19af23fcc193831915c10e1601a805707092dde9028b2c96cf2ddc5b34d799fe62b3418e8b1e96ef2ddc6bc8d809fff036c29ec2370a793ff67ea8d0c9fef25644948327128d3fce4988a8f064229e27f8c0b91189002621c80089fd30d8c5ec90e894ef229482c48e991d229da30cc0b90c3129de4988a7706422a2a5cbc015172d3f9e7fd89089fa3034406688a49f9b065c7e5c3ad225d2746095840c90eb27444dd8327132d119623288f090a729a413b8afe909721d442588528a0b) (ReplayFast.packedGroup 6 0x5cc5e348939e36224c79446eb9cc60a3c1448f31157e3b42198c08702a62e5a02ace6300aa021c19881f320ce3b442c3c28b083e3cc2198c0551e1a09ac673826d1e5e398c6f581a903861d5438b803111263c6a02acf0d04da3cbc731826b19ce15444b38deb03860bbc0c687550ea61c5c3c180311e36161c03891f706d60be41d78999065a0cc41d986510dd6271c0418055146a4b5a4b3cc391861234e0438fcc9127161c038836b078a0eba43ac26b19cd21466f5884f822e4842004c1ef0012359a399c0431732118c05882b116fd1b661e284c68bfb25f47cb8327064a2632195c87506562b6464b432b92620cac54744ad8bae390a253ced50e663d1a157c471055d0ffe13082c081df03bc16042af947a07ea0e2c92d14622acc55a869f1505056610e809681df0a9413940c1a2c20abc054406f843601ba012c85106e2071415a888502b2106c060841f01de00941ff80c102b50ffe2af827304ca18340ac8885089a106c2b280c1083e159c1ff8c0721a22b2c74d8bd30e590ffe2b3804f0a6a00ac07584a7219a2afc1ff44a78aca159c298846f20222b2c3968e9a804b15942af85270ace14c45bf826b18c245b463488a1004a25dc36c8add18e103be3068885080e106c2b2855f0a4e030420f85c512ce0ad444281c502b21834060841f0836113420380ef16fe45b48e185650abe159c2e284ad00ce10e404e80450bfa0dcc25345fd804a34c436c8a08895b31848e1844d0a6217f421e82150436009425688a112ee1b661948a20895b12c425686cb0da2139c26b45fd8b9e00942938f730e3630ba077d1c30aca157c29385670a6214b42e2827306ba47dc4698269042a2b2c00d801d087a03bc2e788a1004a17f47b9871b185a28822fed06d167d071615a860d110a470c2af852d0486071413988030bf9071615a860d110a470c0ac8407083615942af85270182107c2e2826b011e02240e289670486056430686d920ea29ec0b980e504a6069a36cc60d02b22214203844d083615942af80c1083e159c29a86d922da22940158c5b034e224c0958d31190631c4510884f1446032484446d9830614c42a4802101ca0b7421e86d5228a1b64450815f004a4acc3d38e251b2a472a0e2c243089a14d429691eb08722a5c62d81c506a9288601292b315ce48b41448d7a92cf24c41aa85f914422d1c4b3890f144a42ac5144967819225bc5b98966968f35bc6cf82f11a7d0566060815916670ad41ab4a5f85123b7a252c5d50bae297a0acc60d110a0b042b2855f0a5a159c599837306e2470c21f914b08360ecc0608531094a0234049815917a62d1c698846f179a32325a3cb471d352f4e203841b01823702252c60d110a0b042af856706e6470c21f853107ca09cc8fb9083180e05fc80384a522aa11ba599c09b100641041394acb8abe159c60248a1a0aa34c2252c7af094a401a442c2bb10a30d5c060c5670aca157c060808710a2110c2248527022e09cc97a8c05132a0092428c2bb01811b265998d868bfb40f41ae40c18aca157c30685670182107c20d84070d920ad41a6852f05060d3411f83610a4e14d4298826b110a10fc5e988a118c221442fe8213037e07845fe846f061e34c450480250f4e32244968afd0b2e2032450cc2900b9214611f83610a6a31842fe8213042a22849898851062922866178024910b09ac1a6823f06c214d42988705089a0234049809b1d9e062481c88a1110a190407948a18a6a46d4565482d846e3f3a364c60d0182107c20d834d080e08fc1b085650abe159c297852d04e60ad441686c9089a0f94450903e8d9314c421f8bd31d6e232c0778f8d037e139c80781fb0d921b4c7d54f8d88d234c464440ef8a6a14b43d78269002203bc428901c9d6f4344808883d06d5334e76082c0818318342af85650ace101c1608527018209cc1538261054a097c7c6853519a63ada7c6c27304be098429385350a5a4124669c6cf2311030630682c1080e106c20f85650abe149c2b3826b1f1a1d3402e8351037a17e40fd820f1f76030466991889f7714c4630844d08de00947e4816b26262b827c6c5351f1a02247b74f8d808a15942af8527255a05748a891889853022454340c1813230a40604f6f832a0fba712cdf51c523894293920c9ec31eb48c991569e77378c139418186460602761c26d1f4d1aee3718ec30d753b9e3f6820521693b0e10290f68b2f036c2eb85969087095c634443181ba210c218871e9a5b3ff400f400b8ae6002a16cc2d905b600849364c4d9cca31346b24d1da2c241da1d0c24d0741346e68e8d2d0516346a639cd2318e51dee919877a9d7b1dec85790bc8967196c2594eb7889a3a5e21e8e0fa376332a6e0c5f906a9352e7ea80fa996f12049164c19a0aa342c09881a6982f022481e4bd582aa054c128802b03723fc25e5c7f71b012de6075844c95cf3b9c9168e4885db0bb45bc4ab780c203ca0fec1fd1d7a3e3209cc2150271234e2dc8abf050a07141ae484da09e109a31ecfe3084d186e2df828489531b1460c449f97ba15140544241846608e44c9421d893e2daa0fec5710aea3b0a04ac6832239021e0438221043a0d8436b4087a142033c224861b057e021c88e861b0cfe0adc15f84431a963d82043c2410c36112485080951ede042454b8e9703fa055422d8097057e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b2636481170f9d1b2636487cf99761f3c71981c917be38a41ee81848f9f107c6978dbd12fa382c1dd87411bfa125414482e31bb229fc01846c992fa382c6de81c90d92107c69787b71c26113420d8407085238bc70b80a5259e38a48f68e210f9e132c82847b792fa382c1388e33076a36f432487a10f561e8c7ec87571fca37f43db82711c6625f470591c5063a0bfc42e4a7f853e1d0a4becab1082e38d20e4c60d1c6a36f443c897d03923b0c7198cbb1b7a37f470583bb057229fc6ec91d3092a2ace171833d006129fe6de860d051638d24bec41912fa34ba43eca7f1c6907260e480671c2621f465c8e35156336f420c8879851e34ba0e4cab11a5e21e40e44ab19b7a21e47058cb9152f0a3c71a4879857e2f7c4be8d2f008621e41d989391c5206840cc83ad057e005c15c80d308823c4243ccdbd04e238cc2f5887892fb25f453fc28f1b7921f66de8e0b008209c471985eb076a21f24bec60d1c6921e6632885d84d6371a3ddc0670542421c8e98537067a47b43dd46c984d641f4714462f9bfa01042ae838d0f423f6424a82ff051e0a2c17182f91a5e37644bf80308bb310147e441c98832382a042c7ad039243a4042420f842a083c0fd45a58c420872035d0d11d6601ac84e45098c5e10f2126c24d24251336841831082f705ec18744798de62faa1b3c36720de3d921b3c3671eaa11e479c43679f8a11d479a43639ed609fe4988a7f06422a62137c48103fb00fc92241f5a0f207d402a41858abe4b3c2ec85a480df01bc13784cd02df09c40d4406f899a09bc0d4808f047609bc26681a7035244842939045043614242d0874d06c63a044be86f3071e35fc93f865909d60cf42f5834d02de05d40de8087002e060c33488a506ce02fc13f835d10ba487c7f48d4f23d601bc0fe81851c3a261455882ef190d061668481851dc2261469182550ea61e0c83d833283fb3d043cb86c8830b061462981fd1b26443c8d5828f198a21e24bec4cd04de06a4047826f047613340d391210a4e411410d8509069a021c1b382c08b43021c00b8fd08a1306f44be40c181720302137c15502a613340de83630476021c00b8a7b003616847b7850908b2197413788c70d1d14261b181bd0b4208ec266815302aa29ec1a68087002e006c7b7850915661a9c29287cd0c46189c463868a8b43142411d8363037a13340a9815514f6021c7e3834d156616842d18a9716be1132559c527208a410c292450984760d8c0de84cd02a6055453d81f7016a02e413d834d06ca142454b8e810a4e42cc79d4a97810e16841604a7b810e005c0ff8cf8946b1d7c37f4a298582288614f827292fb2fdc1a545d98d0a19f461144cd899a1104043834d0bb20b0209ac469026a14fc7fd45d9899a12ec4be84b9037a0d8c11d80f11f9221dc67144cd897625f40de83630476021c266819f032e054c0aa88c501d211347d3844d0b421bcc0de836300da2fac28d85d9218628260fb8426899b12ec043844d0de606f41b1823b099a106c20a841d141221dc7d3857d0572429a2becc590af9282636e81bd047612ec043844d09720d8c945818b057223942d085eb1332310c26f825b0ae231cc43c49999886137c1da825a899b12ec043844d037a08ec00b81fb019a3f4426686dd05722ada4bec1bd06c608ec0438017081210140fd819f02a6055446280e901d602ec079844d00d23e9a4bbca6916c6215c4b1496785464a9a10bc213042e24220abc12902ad234e67b82eb19b9071e0e3846e840f175c2e482068ebb1bd43ae489f8d361b8c2778ad121b5041602a81049127196c60c4875841e086c0d3486d8042004c13d866a90a331f45f483148dd70dac8684629893646ea115c2f30455161e1e292f488bb019c1e1809c868b159c8d840319cc630e401887550f52117479883451e2a1a7432483b30dd6339c0e983b71e5e3ca478d860f0c52214479184731e5610742c348518af604b48df849b08d614c43509307086e0482314c0310eaa1ea473183451e2a19243758ce7076e3c6c79481d31e5e0ecc34e8c391bd633bc240849b1e564c1c314843708a612f2375c6eb1e3e00c43aa87a91cc60d1478a864907661a7422e8f310e9e3fbc08b82711e5e0ed47948f1b00ce48444288cef0902126c795928b083a10a492d8d628dd7398c22e8f310812161e1478d6288bb105c22e841f1ac5117678a845d1da20a247314551852a170222ec0310eaa1ea49508f2f1e52117420d8f2a88bb398c2ae880903a619242408ce7076a21440338f1a806300c47978e6308ba358c1478f310abe183c14480ab1da11176731811308323c542ae841f1e620a2c76880b508c637ac1df8f0c80630d1478a8e6300620ed41dd8f1b1e52339c033885103863c32018c3451e2a398c22e9255008200c475885730aa20e343d087a31fb23f94825858719ce3c340e1831d1bd63ca412e80512421161e0188eb10a763c3222ec0311d62398c07a811719ce0eec60543459cc610646b1828f082e3cc203fc059076e01fa018c031053e3b44731889f00620a7c76885871cc501560ce88d2806321d402a8deb04da3cbc7318f0d03861d5438b80311125015602a8d631cc60a3c1448f311da2499c3208c3900aa358c3758e6305123b441478f310b72499c1a2808710d90d161a28343069a0dc41b9845d1fce) (ReplayFast.packedGroup 6 0x361c48d82371b2a29942e490eb13ca01bc520869b21562aec2758a6307fa36a452686f514623d84162873f0f2612e497584550e3629843f58a5d0d8a05b43ea83f7092e113c807479384764114293868f0f264c24449473f8b9216247a2873f1b8936a66c393211235368640f90449b2b0af44228a4c94f305444cb4861813621824cbc99714cf29946c3891b25d61fb440887e9103229a473b8dd093530af45324003800649ba4cbc2bd14ce29345d0832714610c7e18f89a90632265a18fc325063e29e26c3d0c51b0d364e1928a309b2317248544d8785760adc5264d7d854e0b026bbc2e305e200c26b3cd1b051a0a3c6d44d638e2635f25dcce271a4e0a3c6da4a9b9cd239ac2658e6e8243048454d40239772008c08782e90061008e1758022953724a45458aa323462a6a697c74705ea34766e582891a412b6e56d8f9f021e11d470c4d078c32458256ed1a915b916968d485a4976346a45d84a7ba35229ea5fcd1a917f106168d481848e6746a43994cf9a3523e22082d1a9020900268d480088c3346a430c4cefa3523912673d1a91a39127e8d4849e99c746a4812457fa35215fa5ead1a917a908768d4821c99af46a48164ccfa352335a65dd1a91f55325e8d49016991f46a475741e3a352078a217d1a9085d14168d4850493a346a44e84c8da35235da5ecd1a917b132268d48da0952f46a454b4c87a352378a63ed1a91c992ece8d48bb283e346a40f84beda3522fb2639d1a91e2d2dae8d48b6a98cf46a46474c5ba352359a5f7d1a917dd24268d48908875746a41d54bcfa3522f3a462d1a9118921de8d48876978f46a45e3487fa35221fa431d1a910c501b68d4806c8d5b46a43564847a352211a2f7d1a90bdd000e8d480028b6b46a42da451fa352147a28dd1a90a35141e8d4850689af46a426b445ba352116a229d1a908a511468d48450885b46a4216440da3521032200d1a908010eb68d483ac873f46a41cf438fa3520e3a1aed1a906b90b2e8d482ca856346a41584259a3520962112d1a90449088e8d48222843f46a410f4211a35208420ffd1a903fd062e8d4818a96eb46a46674127a352049a06fd1a901bd02a68d480a8812f46a404b4a23a3522dd20acd1a902b1136626c842684a309445108d010d8d04468d4826906ba04445e447979b221e5c0c68d0684a346a412886471c9a19fc40f838f05461b1a38aca2309e213e438a4c5380b21fda60cc481183130f61da8db098730ed426f4c319b960ba47664c2d85c60bbc6f38ddd076a377a614c2e305de379a611c2f1021d2b268d48c8f00422b22426c47110992eee0648a1093ef106475c4891845e27da0a8c459210221640a8826b215a4adc4484151a352216412186f502e61164840865d067e2eec04b815106460af413686171a0210ec757489184da185c42cc3570feb01bc1a840f3a35248240798bb08ecf205c45283df20b1192661e8d0e895349342c684a88b8f46a430c8c5a8aeb46a411d885886ef46a40d4808f18b500660b98018860346a424d8890858f46a42af867f0cf22fb202fc57500be0104124855506ee19246328bd3092a1e842e3828b1fda3f643fa87e5074a315c17f9109063a0b1c0b687670601306623f810e9817110c9274361a3520a7c1b88bdd06e6053410b835d1c8a0cf481382bd12120d941868361170a10fc2624c07a3523f9a4e5c08903450d661ac835f1499269e9598e6c87af0f5c4d389ca8ceb194c33a4bcd833e2f325efc089011e00aa5e9c54f22dd2f36904921096e70f7c6304b479322021c6254b4389924182573c11d028d2b7612c868e95b73e7c24184771f452b666598adb09023ec2568c2331c852b2e8728360957f15bc2e486e121350df60278c66849b46c429691ec82f305e480382dc84430df412640c1844203020fad1d703e9085e10a821692cf16f44b34055a3ae0152559c54f23912ac630d90dc910b13dc442445d808e11723e7c38718e50aae03482aa8c4b16e484341e9857e1f3a024c04901a607a48eb862490d708e48cb808710d5167e2cf8f448627417418945058a0a2f621b0c3611ddd2a5e2248e8894ff1b8c7024a5fa3ae3f2a4becff5259122161198ac290fb01347eb48798dce1b845a1485da19a1cb23e7c7cf110a02aa3e7d0a1056e45c411e85b904a245b48ec8ffb0026006c20d845b1d9d1eee2dc91d91fcd1ede22a8a8c840f1b8410345b38b6617a23d1ca5f1ce11d0602383d901391ca607f87290bed1b2637486f1161918be27b8b048c530a2c77141c9a34e007a090c929019227ba087ce291b7a043c65d897d1c161b2471a855502420ecc1ee83c50c9238cc70987a30ae201647f28495242a37f419487f6824304843dd81131a5d04863648e3510f21b2471a862912fa382c0878cbb0516376424a81211c661d0414f91d3156637f2090c6c91c6a18a44be8e0b0516376405a8e01116a1edc70b81c917be04842298e130c5e1d243e18dc68c531edc70b897d1c16043c65d83bb076e38cc70987bb1a5e04860e4841d1c5e15ec5ff86c91c6a25f47058bdf0516376405a88b51c020484297908708e2359c19e8bc9006218a40da8e208f771b2454b47b78d9238d42048878821f0f7c3e78d2f021e2f7c3db8e1300ce24e40d08199075a010c6de86c91c6a2f7c14591651bb21eec6b347cf90fa)) (q (ReplayFast.packedGroup 6 0x341c2298749210e28f404b40359bda0d846fd860f07660edc6f78df5080200d41b88119058213341518429086637c4212869d10a22e7a212cded0aba1e843d58fef0eae496c4ae825488270a3c4238d208803183c20983890801104e6e585611bda37d434182891a42259c212841323c61e2c6fb8df11be606d46ed4967851637ea200cdf51bf610041478d2088031a0c2b088b507ba10041b986f6908f36b46f68847092925766908dad108f13541458dca89ab008c0bbc33d08e202d44bf853f14c20b7c5fe8c89002a05dc42384d4910300ec01a804119351dbe3b78ab31e111dbe660876f195921468de849b003a2f6434284bc899b11342c38af28763409c1d8858309991df6569831b13811d863788ca28db701dc54946ad87aa40ba218c26502f5089e0b3822f00f610c20c8c22706520642312c6a7208917ee04d85a310c240f48228bc68bd31b0c36d45d9a06623ea2dec20b0ef902c60228123021a118c5cc80b1056116ee2368c690f590d862dd916d017a006c0f4860d058216e431285cd1e8a159401283730b7a2fac1b045bd84e641f45fc45bb8c1a16e42dd80250b9916ee14f862503d216e483e92a1144216ec0b48c2717f116ee14f841b0c1a101c2dc85cd0aca4b3c83e92a1144207a415a84170c4a17144ae88770bf211345d18fc900ce47b497e861f218a2c6c55d8b208aef3bec6cf82891d4d1016121912086fb067c0308063192d079e2ec844c81eb2acc6db82f31d4d013e027811308860afc4b38d530d9a1b5415f82c70d1617ea027c113057615dc15f85cf0b12021c221896704da013c15b85b3187627143b0404f8576021c4409197057e044c08482710886259c07a9099056e013a07ac0870dae1d34202841506fa12fa027c1130aee0afc2dd85b3084e04648a5826d0bd216f415d91a5152e13ac36986cd0daa09c42c48087057e03d461d88cd04b6079c0fb86ad009e137c428805915ae2e3c9214a97822615dc15f85bb0b66109c2f485bd04e2427c0f38a9690c72a942e48aa288f3352c686417d82fa0af4220847906ae0afc00b80cd1fa22ce223cc447057e2b2a0bec17d1f4d0f3e034909482fb183c3088447057e005c135817d0a4e11e45d3801100362f240248a7682fb0af413586030572183c308838f04a205f4822844b10c6007463c417d84d60ae415f80170cf60f3c0be804920ca35e462c811082fb111c33d83cf05720afc0be8bc918b209a21e7c2bd0c060ae42238441079e184415f868d02a2425425f817d230a09146674b39857e0ae455b852282fb03340688441057e12fc0be8acb1f4d05f615f801702fa316c15f8069054a42521e7c44708824bd415f8fa7079e279494584b924fe3b947d34af3879e3e9a56ad1cd0a4d2076030843c8e3b36d42428ea08a0b3db456a8a9d15e60b1401844afa00e12ba27ac23b24ad0dee38e837a87d300f427a437b8a0a2f6426b837b093a0fa223ac47508ee043a27ac2fd0eaa1cbc3a787c705ea20746f084f520112b2e5bf804312722e64085818a95670bbc6114a798372146a130c26107dd01260cb819d075a005c02a804900d22a1a534c2371d7634322acc5592449295e52b840d004229845d94a65816a4592531ceb318152986150828094bb180c0544929945e24a442b8aa28bcb004400d801d14f648220d9c2950366179252bc2a321c91cd611d81fb0e9a085439a4a4d80c6454a520c1550ae928ee0b9857494633d9473782eb1e0d28566598ad91832388a23cc2b908f1283650a8a0d167100260f2800886030f7c18049e58792019c49c49a9816202cc5fc430189364a2c21c8300932f12e40ad49898c424922163c82f058e1d2248dcc7320d616d410448a5822e2f32449cfe51565216e022885a906f00ec2aa838c8ccf0a0c56584510a6e14fc0b986668f2708646444761810e0afc72191188e7f2efc74147358a464192305c4731c3d0d8e1b18ae083c7021c00b8011003605c40f188168b3f021c00b8155032a15d2291c087002e023c04485748527021c00b843900ce15d2102c8a5012d06c632b868a82db05b44c481b1040a364c526420594d20af45328205132e1bd42e4834d047e361c48d816d131208bc8558abb09d6298c0df8293107a43545644293836229a415e8a65132e0814518834d14821a6c1498d87123605b44c4822f0b922aec53181bf07fa42ac275831b147608fc39f86051842185c10d85a508aa138c1fb8a5c852705b44c48d87123608bc17386b5106e1fbc663420593ca29a45328d8721d6246a0d8d0c5149a361c48d816d131206c452b819325d626a20c9c07b045e1fac3f687350e4a064c10288908363265c8628a4d036212d4149889314d10a4e1498a6309de29a2149c52313ca28c411f84eb02da26245308d87123608bc0df8a690dc6331c3b287e90fda04ec3b08819102207ec15e80c314ca17246e882f50525148e27d8a688363265c8628a4d0dea05b44c48a7903622794518813f0b461d943058a6083631e4c27590c5149a08fc4cb8a791b0e246c0b68989045e06cc53484ef14c60ff40df844714ca172421f8a5d038206c429180c307ce0e6c0fd900f241219040808595084e167c1f247939b0e246c53490ab0f2529e637687929127361c48d82bd215629923c9c44714c9125e0218c1c82db29a453c8a3b132e) (ReplayFast.packedGroup 6 0x2ec201cc7cf03fe105410e826f19321f3c0ff8403236214c48d983db110e12e4640852f048e00e438a81a100de133c157871680730b1c01e80391a510b1e69f80371b6d09be64c87cf03fe087408b840323660f6c65783d904de0b1c3e781ff193208741ec84be858f4084308844c84df110c40e8740848f1f3c0ff8c99068a08767ae803d19d5071e108821d038e025a0ffcd231a6e00dc6d741b58ae22f4a085c489146103e6231801722ca010c40b8aca81ef19ec3408bec814702a48228c870d15028632e8c9c80ff006c008810b021a2e640c54051987601442f7874680a330ec002841718de0fd434e80a305123b7413787a30df22dc43d587190f423fb423f82890c1a0b1c6818fef1fda0a2430682fd1db2014476a83c5080e3b5c05284cb036a0fc4766842907521932028c7c71fda0a2460a8247007604ec1da857124d6124c02887e5014210a40ff8cd100fe03dc90780f90a6507fe08b819f008a206c1ef8b7316fe005c0ab81fe80a3014402c884f19a10bf668591bf091e3b541da8571239e0e946688051109d0b1e30986151db2342c8df848f1daa22948e78cd084df183437c83dd0309028e1fa8e41014630ec2038e690b621a74737860d000a105c63782c71cd6340c13742c7807611cc1ba8fef0f42228c1c885590766153c163874684df04b44c4874708de2dc426492a2800b30ec20b803518761a741fa8c6f000a15741448edd090220243d5875704de0bf43a3426f806a0a2476e848103aa18342b292a91d9a0474174826e800b30ec3068e03000909be137838b0a9e0ecc163c2c70f45001663783f50d3a39bc7208005006a30ec3a385590eb21e847288fef080e39a48f484c923fa2a6a34ec41b18750fd661d841b1876105c46984071ade35d46b2860d1a9a35a447580351a6a16c4057847f0d3a1e847f783f506ea13246b5812d1237340c23748eb9aca35d480687ab0eae0bf469a48d391a634d2471c5651235234e2b284071ad2183420d84171ade31cc6b2906b0df216d43c591e31ab606d46b5419383264442463cbe906250df60cf83df008a0df48d6481d80ce207244ec0cd150d125e0098496911311341fd843c90a3021c0a88b9723351ca62bd8728908f2fc477645b38b0216ca405c17316f90d26121840510ea2fda0b4c507210e18640b482a30692025a3f0c02110da0b7a3cdc4c70df112266bb84888df31e6c37c84190fc23cda3cdc41f1ada1e6c73647e1822639b444483ed083a00d47ad8cb702ee1d2a3cdc28906c23b6a3a6d0bf11c63de23a4c5631fc11ca61e58bfe8e27234c660468386ce35dc73c45e183c207ac04b454588060f9224fc5371ea501f62a285e123ba178434286830cfa183c84c8417082a10642c4807d0e9a08fc1ed8735093e07ec6008717099a233461d818d133a23ac4cd924280fb0da42f08545002e1a0c307909907a610642b1858906aa0f6c1b6844d0b9e19a420b84370e2601f438bc4cd18761004179886e80fb326426684df119a30ec02c818d06661e1438b807d17ea2b145198fff13e91c4e2ef9015050917862a280170c1e0f4c15a835106da179c2264545a13213fe20a8419057621041ab44d58e9a416212cc45304b248da266cd671a3636ec1448dd688030bd4559840088eb02a41a0840c88bf11d47d684831c3d10961ae827288273e9428943e9858209b42f043999ba636dc1458e2c86db1a9c229424d86aa3004354913921bd092611b872880a731dc612400b8016014c20c8d3480a7105420c8053006a002c6b78d6b08ee0fa48f2840080a700d400583d504d60f6c65c91cd080209241268753101610646b784830d620db46ad91fd08da31a4029424d85ea00f46b14249997210646b9400b87aa045c13583db197200d406180370016473420084150492156c17a83990a5e14c41478f671d6a3d8c44e8f5f0e260754126874f08be3d1c7ec8c3b0236315c51e908708de0a545fc8ab08493105465c8e730806002c1ea91cd0802030c08b80351cde1e6c73484830d6202941cc85310492318423784c922c61f8427f424981861cd450f400ba3ca104c13583db080210542018425051e39bc7388e391cd209240054425851e39aa209c03523ca100465c8f57082a100c7b18f51029e0bd473944019cea10646ba8417051e3da201ac035099a37ea01ac4011a42107401a405f876a43fa01ac0351a4236b414784251bf500d6209841f006a0f84135805e806b10646f684130766107c6fd8dad022600d414588471b9602d47008273116a1354510854507ca47dc46383228827107c20944d59b5a37ec139828b1b9602d4700854522c216d2209c4191bda37ec6fa8dad09aa1d2408980170516372c45a80b51c0216d42a282730086299456584131fa202242ba844d05422f94605474984e200d226ac4191bda36b40208df71bf6043c2ac87ab0eae0a2c6e584d524a9151688f87c2806b32c41c38034882736b41358dbf057237e465a82bf0bd6133422084131a42010c20c8ded18ca0ed46f78df500ce4a2c4f289a9034242545ba80d2899b107c6908dad084b0a241b08dca80bf0f246f783d51bda0ecc6fd8dbf1bf2017c6d644139bf610061478dac806b00d46fd8361083e347201ac28b1b96100401a841306c237ea01ac60f1bda0ecc1db8df51bde15ec5ff80350a8a))) (q (q (ReplayFast.packedGroup 6 0x99413f41b982061ba40388083032e01cc1b1804904ae06ec1f7815302aa08ec0438017040a49940dc81df1642254c52a8b270c7222b49028265147603ac1de8b1683bf21c408141b9820618dc11d83ef010e06ec1b182570092020c038819700e6081493286e903be092c27b829d129a19440dc893518960c0c45341b9810e245c1af815302aa005c1328a3b03722a1c5ea80eb017625242ed82610d6620643ff42618d261a6434d894f04c224f214ec23b07de021c0dd836304ae01240418071032e01cc081820524ca077c12584f70c6e08dc35e424b82061ba40388083032e01cc1b181bb07de054c0aa823b010e005c125835902da2c644a58ae10ca208dc1328a3b03722a1c5ea80eb01762c4468685db0fce1fec53f835b0d262c6c57882619f2a3f0c5f342059eda098410281df160909864388b0e840b13dc0ef894714922cf411b87e70fbe4064361882483bf08e43ca41038376391c0388083032e01cc0438204810701c41f780b702aa08ec043801703563fe413083e503be100c2238a2919e50126041804903760fbc323823b02062e84125c08712962a3c58f8b05046e18dc9328b891631040e7b584f703ee3d92041c04903760fbc11d80870106040c5878b211532254c9328639046e2e24593410380922e82041c04917422cb2024c36304ae01c40dd83ef0c8e02dc0a98155010e005c0c183191f8e097c1328049147603ac041824b0ec20a741fd810312de2cb446c8a7082070c9c31c8103161d0a760418087002e054c0aa831906c6099451d80eb04be095c3b0829d16a625bc1de8a70853b021c1b182570632097c1f78fc7002e054c0aa8265147603ac041876107f6092c5ea80490c8e18e414e43fb955e24cc1de8a3684972ae45b283271641020e043801706c60c6413281551476054c07583ef1f8e2f54024825f04ae01c40dd86470106092c14e8f6b0d6241ec58f424b810e005c0a9815504ca28ec075825f04960fec7b5844487f709945ea804905390ef67f99110853b1714147886e84970c9c1259091154d092e11c832704ae021c4248489122632543f39019051a0a72081cd891b4632ac02c854b07a22f2a041c647016e04ec04381830ec20fec2448f6b077a36246d18cab1ab208e48cf83790ae2152c041824b12a2245c081866d0d2e31ea244c92d12c20c9c4a543fb8c8e04ec11b83bd02da0fec358850f0fe61e7496b8b1f088b18dc54743fb9b12368c65580590a961fdc46c8d8107a22c121decf6b09ee36246d18cab091a01642a587f686330d8c03881bb07de02dc09d808711d2312c57082370ec209fc7b584f7192a12343f387ed070e406439283e5032e01cc1c580db003e021c62580db04ae0a3414b427f84fe2ddc18c832715d50d8e1f783fa80e30fbc05b823b06c64994038436386c609841f783bd032e1be21dec23b078a06aa1b1c261078a09841f78fc715c20ef413083ef016e11141f78261016e08ec81e85e5208e3ba432386f7144607dc698426183760fbc25e8fc70b9d06ee1f780b7076606ec038c07104e506f6219842680e343440ba807083770ecc1f78647016e1f947f18531037612f47e38d110df21934631836283770ecc3f28fe30a5e14b40aa91f907de02dc139823b02ea3fe413080490fc60d740dd81bd09111f8e0ba8153010e005c3f147e587de02dc13983b30c8e054c11d8087002e0b1c4258c031d22065c25e83630fc709945c18a8722aa07dc89c407182a60554043801700e24bd40758a40858f0ecc7fc82c687df067c04d8087002e022444e8a8702be0fbc11d861905821e8e3068d528b9f23a437c43fb816e09ca130c087002e0982102c447058102de102823b01360fec81e815302aa29ec1368fc70b46183c2c48087016e477437c8c4b06ea2fd42e7886d06a102de10285a30476026c1fd81ab02a6055481e8a7b0c1e0ad43d187cf016e41c46a947cf82aa021c00b8fd119e51e8e11d834d0ccd0fee1ee820480e7021c00b807307dd08160fb81e102aa183c0a9823b010e005c1028fd116f2025a102c1e102aa4b9c30781530476021c00b87a3084e113407583fb04091e8e3078087002e157c0c28f45015616dc6798c908eb334c45d68ada8a3f067c28f45939aee164a024c08700911d5e0b889ca8e2f04ec56c469d8cb22b72235c29f19dd118e009846283ff1f3c0ff42178416085a09ac13508d506060c080a88d033004271464b9aee422a30acccf1445169610d85a48bff14ac1848474881b0dcc1a6840d05be17fc298906a8c270b9c1798daa855f043c01882e500450a461488d77055e350a29ecc2d1309076629e915d040607643f4459f819242dc851911a8ab31b8c888454f845a13ec2e48d910d864b2a299c4c70486495a264c8cd187606342664493856a09a2247c1a907b6149a244c2871d71118e01080b50cd50fd66a389dd064e26821f8c2f305e236ea0efc0cd102e08ec0ef833114f50f6660692eb0b121f9c80c88b904e50e966158d47133a0c9c4ec4381a0ea197c0c4437586ea0e021c5c38b145645ac498438b947228b418e8a5287032b3c54a831d16510dd640987f885fb36741448ef8858f434460242af85ce34ca137c8810fc6330c0178d36848f0e04643904482bf06545264129813a0ac42cf812902bd08f629685390c950876043815b047a) (ReplayFast.packedGroup 6 0x2c744af8b630dca4bc48bd419796c61b8c1f7895f046e0bf45b08ab5032e273c200806f09d605442808afb0a1e2b7c5ad87e70f121eca0cbcab516c61b8c1dd8b3507de257c5ed807b0d761f9c3f6845f05ca1e24392834d1122065c57d42fd96c61b8c1dd8b3507de257c88887e90fda206439283c105fa273a1e0cb63080213ac2808b5b0d32413455a43bb96c60fbc4af83bb139e08dc20084eb0dc6143c3f387e90fda1e2440c872509122c742808b5b069a2bec8a790db051a446c1e0448987de257c1dd89cf046e111620084eb0dc6143c3f9879d17190eee1dd843f16920fbc4af822f056a05b45b1834d198e49c457d43bb963a060c1dd8ba088032d8c37180490e6a11142008b3488f303c40b6445f846e2f6c7738820888b033406888e10ecd100606680d101860fbc4af88e10a86273c53b80751a9644421fdc15b17ae00d21f7c2bb218a2c721e8c5a3149d0f0621f8b48877b012482c43bb939e0c9455a42319b0e021c1d8860f0b1208c475e89ce8463361c1d8860f0b1208c41dd8b350bae1bbc1928a9c87770ec430783bb169208c46c380870de22e843fe8b4f20622d5a1ddc3b10462361c2c484ac8763183c2c48b1d0762252c0438d871376175c56843b18c1e2c742c48b210be620543f7855887431c5463843818eb632921b1c0491fb90d6e2ca804910f90d662b98bd28643019c2bf4319942a361a181c563078248ea17ec89101b606e2163c3290df10ac63148f68855f0434532429d853a3384672429d876e0eec78c427f809206a213cc60f0ac209e488e86790cfe2fb213cc60f0b460822132c4090879076627d81d884c318ec46f424b802e06640d0808f0112114438188e510ed08f62ea86ed0fad071e97e819f09a1070e024930a82971a843528da08083010408ac86f051e408a083cc6122a633e48be40658dea408202dcc2f0df10106756804107b601940868fb70082019411e8fbf00b6011c00b92fd135224e4087802b0306046c7b48ab323e22f02032c041080601047db84151f7a369411e805b1f3a01947d6814b25fa041c08a414b821e10040a741159f3a01040238fb7082a3ef40328fad0996369402d8115047a46c429a8c830296216c767414b9f6e147c087845f03aa2862032cfb700b6010408a8047236214bc298853500ca071a08ac1a1022a1d02032cda50512421c77f40419f6e08f40d68f8b00ca060c0cf81a1021e3da455983bf02961d547d687a9008209c47df83b51f3247b424d8539251610e45b540419f1601040d6838c80cb3e2c7db805b047a045c97e810f008206b41388fbf1ed2070c3aa87a900ca3e641da838c80cb3edc11e8b3123ce3eb202dc2711f7e0194765805b04c2043c0338f991f6e08f47b48ab303861d3c7f6824b08323e2c1da82651399092e02d826100ca3b2c0338f99030610647b48ab3021e06b47c583bf02961d3c7d68fd905fe0be417d87ad0061016e130805b1f163da45598403049509962618708849709840878da5049613ac00e801b1f6e3e740a78fad051246c477f852f0a62458451e8b9a849710547de405b84c2043c0328ecb00ce3e642ae8f69077e1d3c3aa8fd90f520bfc17d803104ca016c1254265821e11ec2dd8fac84c300743dc8fb6849709c47df423d87be3eda10cd07b20a62c5c22a8b2a84170cac37c42058af648620f0c9910df1077e2bc9218838b01d423c41bb86e20b02011c023055e0bc430941b9856a05b20d5c073099a120412d4197840646420aac0870416084c52f906482a7191c0184103802e29e205bc0491a9d027e024873480bb012402e40839aee0a4443782e710e501ce39c82fd05160a3c6aa404980920ad40418049057a02dc0a98155047607841a68a7b00e6027c7e381ab04e601c48fb846b0a5a1f3c2a28fe280e7054c0aa823b0106078453d8049057a01cc04fc09b020501ce024834d03ee020c0398647016e054c11d8fc71ff209cc8a4807123ee0b1c29c83e511421412041c19700920d34041809f01770e0418a409f8106021c00b815302aa08ec22d80eb0092065c1a6845103c207cc03980b700da2a1c05d809f057a021c323801706e6319c46390270ad60f4425e409f82aa08ec22d8087002e07840368a870176027c041815301d601240cb834d08a207cc0fb819f00e60af405b8d0305be0c4c81383b122b22db404382bd0c8e12f41d981b900621d1c1e8826f0aee133c6bb8e791c9e3a2c7478e991d06299c13c83a0837312f432381b907a2014473c8f751aee48320dcc97715fa18dc0e240838092021c00b815302aa08ec22d80eb033e0af4226926502aa08ec22d8049069a07840fb819f016e021c00b827306e60d74036888d178e2a1c65d90370176320a039c049057a054c0aa823b010e005c03984bb010501ce024815103c21bd415a82bd016e054c0aa823b047a17ec53d807302070394158408396f2116a039c1e1084901263fa804880e30d7460b8268809301c41b180490106065c0398103037206ec04381df151e416c10241df974208e4374825702a6055404380170642077c0758219040a122210cc21902da0ef45534219847208167b592de83bf065c0aa823b010e005c4628575043206fc1328a73099e22620ddc1b902061ba40388083032e01cc1b1825702a60554043801715320fec0758ba10aea)) (q (ReplayFast.packedGroup 6 0x105c20d8407083e394c72e8e571a66053c0ea8e5903fa046c0ee846e821312142418e530842397205bc03904761a4201cc0391a9e04240268039016e0b2a084c0390976026c774403980724204043844d080604240898fe32132067c2968117042a03c42124117a132067c25c90c3195e332c21e4113a18601343a485268213044c0438403089a00e408481172366046208bc4b9022e068c0b88e0e822f00e4043844d0806042484080171f9210f436686d30272470408b8aac827310540438403089a00e4084843d0da612e400b81570232142483284e70859042625c8415010e005c36e8047236246cc1ed81390a62042201cc4ad0072058c247912117ed058e01c8087002e12e425d844d0806058c55685690c46479400885af1d2d058e01c80870976113408c84030972068c03e8087089a05c4657843d0f3e14e44054157810e12ec226811920ca12e42968563072e2f3c657888908c1046620184b923620f6c657852d087a20743cf4039882a21d410a8403097211b42718419041e00e410d81830cd2068c8d891b30016152438a80f502ae04643c041579d4e3a4c2c28db682331c5483d41178022004c00a8248822706a41ed8ad48213221c5e140e39b0a2acc5cf40e18e3a39ea067cae30fbd02b60088156809f131437c400380064284862844305760afc45f80ad0576021c15f8449019e013c88c89bd16164c545898bdb056e1f9c528901901c6176c3fe829b10862c8a027c2bb009e087404385c901c226e42ea856f0f222052070c23305760adc28240ad8576013c10e8117010e0afc54c8b2b1382112422180cf063622fc5878b17056e2b4c5ed85d514aa0ea43f38ad1203216248848275187d000e001821d009e044c26884268007042415d86d709d6000c0b184430576021c15f88bf01c202b429a8b2102860462056c2bb010e0afc0f489bd1372172405641e9857e08cc3e481970b920e0a08cd1950a69000e22482bf03d2218c22182bb043a045c08980510212046400188bb10960a3c11882130dad08c608c81090886112410e8117075625a2001c3510686000c7da41e988860aec0438241057e2e843db8a9481cf09ec673404f823208e415d804f0bde221c0f48109057e340c2218449010e149c25f851f02661f32027c41b014611240278119021208e415d821d010e039c0ad919706321a1430a861f088608c218cc0a30b12087415f8319142a0ec40cb40e7857e101c08c810909ba434c07382111235039e224804f080e13fc073823909ba114c05182bb0eb208c227fc11304720aec04388410886482430e44dd8abe0afc966423985760adc3238449010e131c37c85c5057e0e9419585fd1b6608cc11c89c1137e106c37d42198e361b0c10c4383857e065c1c18d8689b3137426c421d89fe0134084821c8a6b43144e0451f875205fc63580968a0b36cc22a8a4a8303006c010818083db4a2436f828f03d9014e612805318911346792805088bf01ec22f41b9857606e2265c31b0ec90fb608683ec89930a9413444c383e604121b1c36325590cc62058331024512b6026836289370b7429586f31a0512267558e83076a3a2a23cc4f70c763414442445990f639ca222c28f142e100617782e31bd106560448195033601140cf808704d60b042268087002e03c42e38eb2815716e477b80aa8783340477b8e0284f3184437b42499f2200ac0238272829705ac0dc41278c9a21d409940df9cb60b9c75040a38146183c1e0911c8147183c051814b0802049a051c6790cfe037c8e0824901461904700424984f2037c8e0824887631dec1d84127802e321c093826d04e2168c13c8561089a16bc53186210372111420e84c8888b47043cb84190991100600b8c7d103e18841388251238219fc33c80a30546049c2d1827901be0b0470081b90026190497386090dfa29f2124c1231aa5052e2d1804f190d049e06f85a302960aec2c482b7080209244e08867130620c44d886a7009e049a124c239049212b44c742498472110c1244401937a21144ed414b802e168c06f91c10c621134222840113b623f44c58c0b03b225e41a689b504ee227c4ea814b0fb510062d1844d088a037c2c48401120223bc2eb85f7102a1fbc8ae88ed08b22e8c1a6883111e911662c480df088a12b447744018b46113420084458cf219fc8e085e70145100606f86310b12477442b898f0a9e10044b8834d130110062f9869b101e206435a42498dca26b43cc88110ef63f7c2ea898682df175c06d824881bf47040b7827100920f041ab826d0c1e447422c875f0b3219e433f91c11dd240f40248087002e158412180df06aa1a8c7788ce68783168c32342fd80920d5a126c74d0069025637c83dd0c1e025437c412d914234c40968a1483730f0417e824d1ee6065c3769111220e06e217ec3c112160bf44b143c18782065c15a834d02da24fc41889628783065c15a83c087df20c40b6424d849a01240378243002e065c1f78aff127e172411b90ab09de13ac57c8b91037e030c7e881c11106025c23c8af687df0ad40cb816d106225da126c24d056a242c0cb83c190ae05b2126c2fd032e0ad412643bb90761d5a126c151039a258c80984eb049a1c5217ec54f032f2d8c0cb8a1b07de07644af419785fa273c1f7895f032e2c7411a844516c50bf655a83ef032e) (ReplayFast.packedGroup 6 0x2412212c00311e51086001893a8803000c4b743fb800624d21e6c00312190ec600188ec875f000c48343ab8006243a1d4c00312d50e5e0018936871f000c4b6438b800624721c1c00311ed0d7e001894c8687000c4a843378006244218fc00312c90c660018952802f000c00b42b1856239d2161ce6505ea3cfa15fca170802116215dc9bf162a089c59240d3800626a406942b78006113214ec5c905310a6e0018a28853308d4043427b97c20b02130cf6905d63c2a08ac86f022a150212fc29d1e263c3c1dc8cde848305cc04e83bc846b431415e8b0f0c5e0afc15e8947046e11045818b0f158608d43f387bd221a0f9c80c910901b61b8c255824114060a3455d905316121a4c7064241857e0af44a381d9161d08d62f582bd0572292483d8087057208d452d423989f205b211ac087057213dc0b64087810e08d44e190b907f6065c1a68aa304be2d0211ac197010e08e45088241010e2d044e18197047222143f4873d1422270c0cb823505762eec4ab42399386065c5a08239069a2a8c12fc26115e908e64e18b0b064a2a8a043c25f032e08e40438b4109ee01bc57a869b12ae08dc90d8aa284bf2a8c0cb8a11028a065c50884f9010e255c11b8bbb03b61cf43f48c951681092637a84b910a9090683f8b0a8473092459f82410472270a120caa3010e255c0cb8b3f0482284465e87e90e7a13e40a28bbb03b509265a08b3f048228448028aa284832d040cb8b3f0482021c4ab84f71c6e41ec34d8b0b069a2bd2120cb3f13861e6c11cc329154508d627e8e2a83fb183401441ed814609ca0d7c373174d05ee18f89bb159a0c6c547416392fa137a07fc29501fd043608689a922c9047e2fc8ab118aa44da080c0a5023e1c0491440cb8142447a04ec09d013600b204ec447001d017e0cc852280830f7c37c402d8c1e1104007802d0196183415f8c43013a183430780cb188a00b60d7804102c6017c065802d001e0afc03a82bd01120ae40fe810118960e2c41686110e4a05ec3f680231a1a24c2080c2bf002e18340af819b0c32301c57081010a5e3f8c0f641af81961e8c020c05f019618340d780410c1a032c007819f035e13340168163176d06be00781a10332110415f82b90c322adc484405f80be058e00782bd10b1017e15c805f04ea0af40fe802d057e01d4625838b01b620b438f872520321fb435f829880bf003c0b1819f00bd058e06587a280bf183c007808f01120af4065802d057e005c8d981ff00be31740d7887680bf032c135860f02c6017a0d7c60d035e08c42ee861108720e3c3828642846734ac1478e308463354c8d98998843b090c33341fd84d6003c86b86cb20ea05ec306826b001e032c77a8d5282f70cf48158157867a295a065c419019609ac307800f057e005c306815702e622bc86b840917d2191c2b5415785720af401680c3057e05f4625838b01b61d840e440cb80860afc80180b50882032a016c02d00860afc5cc800f01120ae4220909502ad00b601682b90882003c15f824b0df1058e0078ee5088249fc25c928a82af21dc37c40cb801e012415f8017102e027615c824a805b183461d400f857e041c01682bf04d60af43078b7f0c1a17ac565800f013a06bc4c88c690196131468481ff1aa64c7429b91eb130a331412a828f0ea23e3c7d988931ef9032e15f82bd057200b404e8991159609ac5bf860d183e131c0bd80cb1aa5003e15f826b005a183463082bd15961e6c4c88c69098a354c5dc87d905de0b940078e5a813b1e6c016c17d057e183c379866905720af45bf81fd005a177422e806725fe055c04e861b181644cc5bd928b0ada128c0ff860d1a120afc2f5825b1886058c2c781ab245620120fec2bf0c1e0ae415e8c6116fe18346ff844b21c6302c55b81fd1aa617044848b5d084d07f63078ad4805b12fc15f860f0de631845bf80170cb640840fe821d096600b4673860f04d6017e306805f188508763068f5909b2180c2da405f8c1a17ac12d84df00be014a0fec6f318bd07a641f878c8243000c4a340ff835e23a436481e904be26540439075058603fc72381211d6609d486289471616280c4649013066e42c42758aed219a2c22090c121064e251c58588c903ae2c0a07fc8e9132a2e5432f825f20ea05cc11d879301aa431404380ff128d06be0d782b903d3292452c8327145d06be0f488e9035e05cc15f80db01fe08d40fe80751f9e1c943f68bbc83fb07a436480db057e06bc474817301fe3ccc1de8a13064e27ba07fc6c9046e144c3f6872501fe03f403a83bd119107a615f8ff6835f0ae443290c50d922c340f48b070ca226dc15f894706be036c2208b5908562f8c58181af089e1f9c2ed87d70ff60f9c2698693243907a6474905f057e43145868a490882251c63482571606311c3b487ef1a19077686883af0b06435a079c64101e5075602484d482e3012427a416396ba2fcc04b4157879a02a42508320829f30dc8a8413993221e6a08cc36b2105045e26086f882272f444974109a59a1f32018c1090062397c1ee8e5a821300c472f8607030a396a018c5ef0062105c20d81091ca611fc72e41098212183468185ef0062153420b841b080e107c1b08e531cba395c6998e3f101216c43d08fef245247a45a18e588213183468185ef0062153472885891b56008c5db88870212)))) (q (q (q (ReplayFast.packedGroup 6 0x396135826d04c60ad4072812b059a00743d682d7027205e40f04139882e412209acb5f0cd903ce20f80f3004e07b400b40f381e60f0427640f382560b3406581e106e22ecc15a843f0cf1034e3ec8ab31b69032e30680d301960ad409a80f3002a00841688c9d0d960dc421f8642826b18341848025034d03ce01280d3019605a416f834d0272056c0b480cb0c1a0b7c0d788af24422ff418a86cb069a17342db906b259a31a42dd8fe90df203cc56d80f58e2a03d409a41af8c1a0c2c0d3c37317d905a63068d028273026c40140cb81a6032c09c809b02e60ef41ab40cb8c1a0b0430e85650c4607b40d980930fc2032c41741398c1a187463482c109da0d5c6818465029e04e42b3839520d619aa09cc13903ee35141054139825a082a069c41f002e009c2b280a30f163084306861d04e5005e30680d30a4e157c13685cd002e04e4457875d04360fa209cc60d01a6340c2938c0909361eb43268015024e4b9c0a5412784da05a2069c0270c1a049c069861d182609ca069c0d30c1a340c09c834d031104e63068d03047e106c8054127804e183409382b5259e340c90c8bc504e5049e06980270c1a340c5be81c3027103963068d0305b5034e3068d03004e1834609827306ae0dc41b982b519c6099c1848507004a1352013c60d01a6340c0139231211e09ac331812706ae0d5415a916d034e03945fe82dd068231a482a80f323260e820d3c027211e034c0938357056a45b41b983552462183496782711a0615941048bef20d6308477282dd0b72085401441278c1a340c924802704d648c4072840d02d1039613880d30a4e009c08386630046105c49889a70df2389420d83610e2e0f8c0d0402781a6009c024823b034e168420d805c804f009c20d835501ee433438a40278836183406992cf1a0609c41ab8355004e08241b884d91262042c4058bfd034e025c0c5804501ca094a013c3710c1a149c8228c210aca0e242928127004e1a8a0d0cd7b18da39ea07bc60d056d034e069826b04e203dc0d7816881ef0684306856501ed068606984c682d3183415b836114c5034e1d881a1033209ac30692cf01a60ad418f91eb16f6128425c8eb30dee05a2075ca5b08c243ac4f140d3833206843dd860d0582340c047819f011209ac075802317fa16ec77a82db19160d3406980f309ca1c5407a8d2f1cdd03ce2088c5081d7183434980eb0836107c04f40eb8c1a4b3c047819f04e20d1406980eb23d647b425c8931026a2d9c703858d01e504d655c819713e243ac28440eb811e034c30682b708360d54047819f011209c41a290cd0c5221dc075811b03fe2cec30f866f026a133c233920d1f0907fe13883450c1a0b041b4819903421eec0cf818303fe08ac0dc8930845709c41a2860d051201420ffc1ff0f6218341c8922d0f5626cc5d484890f0e03cc11583330b1a36e22a5c6710aed0a264238b8b051203cc2c68e7e89b33d6c87e8fae88cb1d0c15a92b088af13bc85543b18c1a238a1b7c0bd0c350c96306827b203600a218fc60d04f60ada162c58f08ca0c9418d83fa84f7179c0788112823f170408f40b7816e0f920c8ce3f051a34ca0b2c4210322059413d84010762194c4158fdb0a9613fa0c8c319084209ec5d04165884209ec3ce816506de0c620b2c77f084209ec2008165091e13fc37c8191090612dc18f84590a9644ec22b82c510520cdc3f78cbc832306441d8c2bd071d06462548777045a13641a6833682cb100439d877f0842059464282c5066e064427f42c5869a13fc16284d884f7100418e84fe83fb25d44b991a30761000e001827a8227000c0fe40f38006044a055c00301e5005e00b80aa88cb000c23243c1802e0f020a5c00302951a9600192fe8497000c12546a3802e2f7a34bc003183d1a4e0018928820f000c08341c78006071a0ddc0030375040e00181028cff005c46340f9800603e224bc017092d04a600181288c4b005c3124679800633ea1b6c01706d90fa600183e883cf000c0f3466d80064772333c0030e65198e0018aca879f000c1e7437b802e0dea014c0030051057e001815e8cbf000c6be4651800626a22bac0170ae9006600b80188c87000c564462f802e29da1bbc01706ed18a600b87028c3b000c831461b80062fe230ac00312ed012e001804a8c27005c35340ef800603ba22ec00308b90ffe00183fe8c0f000c66945fd80062e8a2fdc00320b517de00b86628bcb005c81c45dd802e3e02272c01709c90aae00182aa81d7005c07545cf80062e5a2e3c0031ee516e600b86a28b5f000c5e44595802e33f22c7c00311e116160018be48b07005c467457f802e1b3a2bcc003116d050600181408a37000c28d456d802e207a2b1c0171b19158600b8d608abb000c47f454b800647ea2a3c00318691516001919e8a83005c5ba45398006400a29ac01719510b0600182c0848b000c122452f800623e2296c00311f9147e00189148a13000c49645058006249227fc003126513f600189268057005c01544e78006250226ec00312851366001894489ab005c2a344d38006240a268c003122512ce0018920895b000c48b44a380062522247c0031201120e001895a88df000c4aa44618006246222cc00312c5113600189608897000c4954449800624ba221c00312b110f600188ee885b000c48f442b8006) (ReplayFast.packedGroup 6 0x6654784fd0032264c117805d152a00dc2ea8a9909ee364201bca8d00b610fc02e8a95006e00640d740379516017454a80650b16264c54c8669151e13f4545805d00f62a5499480db0dc244443f5877901ae036422f8543006e064c0c3822f112a225c27b813d039e1c1c3b88785065e17246c8908d019e1b14176830480cb017454a8a991c3613f402e8a9515321b84460405b80ba2a5427e89310dce016c03b8a8b0b1a06840328993132208bc03d905f1522059c0d1918d034a1cdc413818f0ce611f454741a580ba2a5440885f31531068e27e87d311790686498805d152a13f451685d70b2e264c00c89ed04524932048c4d505a617da02dca8d087e016a045cbf518fe1b1433b405b92622a2c02e805b152901762208a8d00ba01944c984fd00f6069a032ca9909fa00640ec89ec80bb111c545401980322a2c032805d0136012411d85a1034901de21f8a8c80bb019400c8a8b0bf601742758a990dc62b0c3f48819011601dc547408b89d61adc34c8501152501de54c80491a9e3daa032c019151612ec49886e90bf6144c3f587d500ca2a3c25b8a9109fa111c54a807700ea024404581990aea035606a932880ef012411d92d503aa29d428086da80cb006454584bb126213f406180cd01a207140324019803201d40d1401983662a540d080490bf613f428993290fd61fb406a80db0faa1c9451680fb018606e402e85bd03c60064280887f14ea2a4c5478077152106e60d984fd152a4ca406a805f034706841d98049047617ec0d181750b42144c27a81d50fce01bc27585010fb906ce0d38441151906be4f684fd21d62a620d3c1a1168a13f20d0c6e31531061615b84031f9105ee171828b1b9105e627c90128283050495e88570f7d04e627884f2825b0af40dc412998b607c421340ad90ea02b2093c8ab1db504660a1847880ab012402a411380ce1a92085c1830b8d042610685a481ef074401140f5825628d2072c60f07d102b63ab837681571b4c12340a5808a04a2043ccbf0e2501c603d86ba80cb0124317405b8bf612a2027c3b30bce0ada018c61114b9007e993801e804f149c38a84d9143a2d94875844c803b0074002c43f00090076003860d11c618340038185004e09cc20d84170c1a00740038185000a4b3c018827b21a2019430e8a81053e2ffc07880070972019420f804f0bc2265a027c61f02f60142018c027195e1834160861700ca09cc8688324803b013c0188b330c1a021c43c92cf0b8a03ac00e85d704ae17d43b1881504021fbc209404f86c2009c20b860d083e001c0c288cb0c1a4b3c02790d10039013e306804f000e001421b92cf0942016c605801d06d604ac1b9847480b700c4599404f8062009c00384c70d22495a01dc9f50856215c4ef4031804e106c20f800703aa131a014c22d059d005e0ce837103d60912002c0170746005c30682b7000a00a4003860d20fa1874681864c80530dcc00b80050256183415b800720fa0ad42d985fe800b001c30682b707be0f1420b84070836005c20f83610b8a398430f8197000a00a425d81b90bfa431422a8b108053105c20d84071cc2187c340841f000e183401481d5041e340c6ab832b06e204ca014c41b080e398420f8417080e106c1b0860d0d02187c07a8004804b107c1b08050802f03dc003860d0b8a0ecc00b85ef082e0f741ef83c5083e106c2038361004a12ec25a8887259e340c5e18c810062133c014803b0c3a17f410c9118807718340dc86170c3e482424940318c1a1a0c0dc87cc804b005c2f783610836107c00383df082e0ecc30680250c3a00c401d829100a22d1c4d180c903aa43144fd403b80a2264457090c503aa41ca018c60d0b8a042c4988f21181e2d1c2a58510804b005c2f780070c1a107c1ef841704de0f743d8840708360f141d9836906e24b3c6818025030612dc0ea83550bf211a438a802902160ad41dd826905f20cb43c287830f521d4c1c682551cf900a61b38d6f1e9a3d0c7838cf11e723d5401d88a3014a016411087a0804b107c1b08051000e1304813860d259e0dc42e28c2f056a02b41ae880d004630042eb84cf0921005e00383df24e6001e2f7801701be009400383e106c2107c13683c7082e0ecc2f780170df206841c0849500623a14750870d1c750096003855f002e1834013826d004a48642f1820503be0c4415b802904f6035410d8ee90cc2013c02d854707b22032012c4170bde009437a88a902d2183420d812d037100960938007804a01c400b80e5002e17bc0038071004a183404d8023012606ec21f80aa81bf037c37c4007882e01c41d985ef0a4e24c408489a7092a09ac00b8006821301c4012801701cb105c21f83e5023209ca038c41700e2009400b860d004e09cc3758c050d2501c601285ef0a4e005c3068023004e0b0413981bb00e2039496780ac81cb409c02780df8b26037a056c269015a0d72038c60d10064b3c038402581ca009c01240f385fa06a2072c0e5004b0ad401280171442183408440e586c2101c2f78527002e107c15a809b012609ac2f281e0819718fc2b88aa0802f032c00b816905b90076013921904e5005e3068d030196007407982a517660ad4153812b025e039401381a90f5a091408990d102f240ec62d8016803b032c079801d0c1a04e2072c01d0c1a039409cd2cf04d1)) (q (ReplayFast.packedGroup 6 0xa268d58ab3220a48fc6b1851d04d61d4c6e18a9f1d8d09ee334864684d318a41a5425f844a1ae40ea42578366061c18d814684ab029c0648160849711340cb843f26562d2a123cc3b05de1332122c4811165082e15a820a8483090408141d7832e2d340eb8458848313fc0eb8aae8477065c2e490c5164108d614e80648467274c2e48196845f3d241758f02845b0a540e14065890608dc14c8c7f0dda3104883806484574704011403b813a050c0cb400d801a00ea027c00d009d089e006829a828300340a040b7801a02da0c2c00d030900e60068038832b00340ca414b801a052a0cbc00d032d06ee00681ba844b00341d24221801a0dd210cc00d0825079e00681e68423003432f420f801a190a106c00d0c39082e006861481df00340774209801a0ffa102c00d0c0d08060068eea83ff003446841f5801a2bf20f5c00d191d078e0068fa483c300343e541df801a1ed20eac00d2231074600688be839f00345c241c5801a2b920e1c00d058106e600682b68367003429641af801a27d20d3c00d09cd06960068a84834700344da41a1801a28ca0c9c00d1315063e0068aaa831b00345a84187801a11220bec00d079905de00689aa82eb00344bc4167801a29b20b0c00d0751051e0068396827b00341c74131801a0e2a088c00d1485040e0068ac4820300344f340fd801a27f206bc00d137902be0068a26814f0034512409d801a276a04ac00d16d101de0068ae880df00345374059801a2dba01ec00d157900ce29a830e80632acc1f88eac805f430c46e402d85760d0a007c2a10f990036006800f0fe61e7485e400f977a003622382bd001a00bc2fe82b9095a003c0168fa704ae311c3b487ef198e0c62017c2bd001a0ae4256800f088e00b411a802f10d60ef4120817507f605841af402f8c1a183c2238235005a003c15c82bd001a12b403787e7005e0e6c1ce835f0a26119c3748342801b003c06e8447005a08d415c82bd001a183411b8033007a016466391110ec227040be822700f62c9c466865b17ba00c201ec9831f821b8c52a4033801e111c016823505720af4019803d13c2076452a403d877a09040ba87c0806708dc00780dd088e00b411a82bd001a183c306803d00b21434275803300de1c7c07e80c9141501be80c87bd221243bc13a839b13ee236a02cc7e70fda1ef439290ef077220b201ec00f0bb608dc06e8447005a08d415e800d03b21b8c01e87a507722d1201ec4eb09ee281c019c3bd0b420752007c441057a2c5c00784f71621003e15e84410572292c2238235005a128c06d8033140a00f457782770a8a2c5c56187e72032003c14b403d8a8a128c58b8ac30fda1c9444889b9009201bc27a40338946076458b402fa1de1f143b58c47001f095c7d3400d888e110400685eb0532003c307802d1f4e4bd46a0841918e90036006802d1f4d003697a826b001e183c74e80c3006617ac14c800f0c1e183415c86110c063a1c6648c7506f201640178403082a3a3475185a9012a00c40a6803d00ee3a549148fef001a201c6dc85cb1e961ac4755400d820211dc2908529001901de1cf849d178500f675185190a92324c1bd8db902023a52019c00f0c1e1834754400f8066035c01e860f0c1a01dc2208447001e0ae41258fb280ef027403b860f007a183415c8033088e180c20a809f1f660254112409d80ee183c01e860d057210547dc811f0e2901de15c8fa700661834307803d1ece01dc220844711cd00ce15e83570c1e00f4306809d1a2e00cc08882b9027a3e9c06880cd039a3d9c0fc81f303ca07bc7dc8e3100da061c177818d00563bf408d80af0e8a051c28b872b1fde1f1c1f980a708523ea40988102807b183c2ab8167051600f47e981cd013a033406881f303ca07bc7d382b900da00ac08d818702ee3b7a0c3c0d1019a1f0c29b824f08820f3a0bbccd91baa06343a2403d857a0d5c2ab860f02220a3c6b881771a560efc3aa872f007a059c06b82b917ba0f9c0e6809d1c1a329c0c6868715ce363c8fe8d5e82ef04440b3860f01ae0a3c15e82b917ba0f9c1ab81f71c1a133c6cd41678c1e059c17882e305de0a3c306828b02ee035c6ea82bd0b5905de0bb82331b464b1c6af4177a61e05dc6f34167851e35c41458edf02ee4c3c6a841118c1e044430681671f35044608881679f06102406b41118aae183c7a7828f0516362c77982bd0572474c9878b550d8e0cd419e8e150a6e336c78e83bf0e9e1db416482f905f63afc08881ef06b904f62d385b1170d035e307860d188502565ee8c4280ef180c308860f0c1a3e1c754849505c60bbc621823317ba3cb40958031061214aa032c2b514b50096435827f0bf9002e005827100b5002e005805b0007009473287f1189a3cf402183ed016a0abc20e8035039a02740f7807f1e72000c01582a104222ecc79a8f0105d2335202ec2f50069002e02d800b114a1be202dc05b19d2017420b8cf480bb330402d8ce9051e106464f405b80b6007467a405b80b601742e2930f00f101761c380350b8a33a46608c4f00f2019414f91d3067a33741748cb700b901962e28c4f198233a413980950ede48b46748cf719da121423f803519e207d437c405d883a33c202dccc1051e327a01bc2e304bd006627e801913da032401b84fd00ba2a5400c89ed151e037437684f90955) (ReplayFast.packedGroup 6 0xb941778e5c81ef37941718db6810b340423883b103f2003420c905705de0e6420c81f907620214680847101ee0a2c6e640f788e60a2c6e740859c5a182c704403f801a0cc401f8085003a00c2042c331001a07e420c8027004620f430f81970b92082a01fc373019a0344013823f001a0cc401181f9083220f430f8035010a14d462d812d007e0a9418483cf04d60fac29983a7022d00fe00683310046009c11f81f9083220f430f8035010a0344066853518b60b5416f811b058600fc09681cd18d203dc2a483910f561cc40a48183022d03de06680d1193a1b54368823f004e0034198802314ae0b5416f8595056a19e41fc801d0b8502160cb800d05b60b6466b816905620dcc17a82231c8239cc15485c910a5010e1ef810c804f0d342e785af001a009c37a8085205203b4312804301ee0d2c14b919b0dfd03de157825101ed010e37a800d042618a419f82b50c0a010c7c881ed004503b61a685cf010a40a401386f5001a16bc08280ed04260d1c19f82b50c0a3e44115827281db0214082834d001a009c2e7902901da040c08785a304da27141a685cf004e0034042902901da0414081810f045610643d680e381c604b2087c6f50c2e221c657852b069504161ef8662820710641a685cf010a40a401382b502061b4c35483410dea003409684d70a061c540a0824d20ae0b8c6f2410386e20ad40f6834d001a009c2e78085205203b42d7834b0b6a267c28d843b012d03b645a82af016a03dc0f682ad0b69021601386f5001a0d34124815104860ad401c808509760414086812d02aa040c07b80ec820707b462c835c81db173c0769055083a187a076c00d17f618b407140858b9e125c31285790a7221a41a58525233606c2013c027069a173c205402781da009c0d486dd04860d348568647001a16bc042802302660ad4136907d03fd02160768027215a191c1a685af001a008c1398341056a0dcc7c8402781da191c006834d0b5e173c04d8563021a008c1388405010a107420c8a15004e065a076c64701da198c138824a81db191c006834d0b5e03b4081802306820cfc21f907d056a0dc41b98f91060e146a081c647003a1be4070c00d00462acc0188609046603846c18423081e3982076c647001a131c069879a81bb0dc41d640d793d6027642b80ae807b027401e817503b200ea01ec03d01ba41ec06b40dd813a003406e869b069a068a06ec197013a18ec01d8237228200f6120809c8077123c01d88150fde06cc376850b09ee14ba01dc03b036620cc15a843c807743141c140198c7219a40878019007611b408b82e502a500ee33480190982043c09d864702d6105456d4019807a18e408181870fd21fb440c8811003225ec6e88174803303740c7883d069a19a431c810f0c8e037408181870fd6208c00c817702fe063c8fe87d1089e068424384f701da00ea0d0c13b003a0e1c60c850113ae15540d083c51f61068660c83b30f5e0f7c7c98c531a29063e31c8103030e1fac4118019204e05da0bfc17f0cca131c25881b9086610e40f8813b1cc21e9a06ec6690dd218e406e8177063a19d441487ef030e123c27b850a830f08dc9758c95013905de2128177228626ba076c0ed1381043e0878103891e040c31c86e90366142c0a2c7e90fda20644088dd0821f18e40818237106a1fac4118019030e05dc3e8848b089e19a4323810f028a056a0c3c103215618e40818237106a1fac3e8848b089e208c00c86690c8e043c0ad89af028b07dc7d880dd0981040e27b848f013a03b44e08857056a263a076c32701d9037680386d9230900f631c81450cd207340ad8647021d006618e8674801b00340e680190a9e13fc1aa901309d613c456090cd0bf22abc1f3859e803300340c381d9020500360c78019035e040c1a681a50d361b8c06e800d06e60ad40d081b7007a13bc0f49176836f061c3ed83fd0da21a840cb84f71c6e24c42b688c30d11063e0c784ff031e1bb406e800d00320dc400e81b7069a2a2415a8a370d3e43d48838ac10186143c0df84eb07ee07040fd41b793f2063e06e800d0b922aec0c790ab09d606dc4f990cd06a906de00c834d031e450c0db83ef150506de15a8018831f03742e4801908560d34282869b173a142206ec019046e061c215834d09fe0a2415a84d0801b00640068187089610ac2ea834d09fe141434d8abf09ee1422006c1b701ba006415a800c81bb03740c78aaf22862a9a0c7c0dd031e030c0df801906e2007428081fb047a0706271835b084d063e06e8019069a08dc0e08a8921ea0a4206ec019069a06940c7810301ba090627b819681bb1b8c06e869b046e143c25590530fce0a3480c9109056a06820dbc23700320a9c12081a5031e00f4081869b036e0374371918f09de2aec3f384ab051a0cea120c241155e115c55442418baa0adc40a82410ade2b0215bc6ed046e1fbc267850e84831754376878d102a15bc8c58a8921b60a3412042a7869a06bc4f98c1113f100668628018853b026c13f429b8082016a14bc75d01463082148c2b5146d0a264188504836b09bc84f84df188606d412d4037806e31d211ec3e70479092e1ea83df0512269c29383df01c201d4125428980820f7c1d9828907aa2acc1488671092a3dfa148cab305210a260208ab307be00141d983d505120a4669c870b1ef5))) (q (q (ReplayFast.packedGroup 6 0x29c48a181f4803f036c00f4069885a1004418834d09b901760e68017004a017403480c7018a01b4538888b111e263437085c9046e156422f80711f821f9c38d820301b21e24361834d148a0ce48a1811d05ca2e02036c85700d310b4200803b0b92349202ec0c3002e009404f834d09d601742168401040e137202ec0c3013e13ac00b802510ae42ac538402582c2059c11b80db004a01640f18fc1007a0724061809f069a13ac2808b0103ea3dac8a0402582c2029c0ec8058802f01b400b8235003a0174051802500620032012c025009201a400e82351ce616642cd8011134a1ae40ef83512562086c072809080d3028c0128235003a0034034800d003a07cc9588c3b05e20452034cd7704c101760368017004a004413981c3046a0074008800d00ba0afc958807880bb012408340258dea0d3400682b5047e08d400e8011004a01740f6803103e601a404190e518aa0a040c0845080d30074006823500221bd41a6802500ba07b401881f703e60ad411f91490256055c41e8f71041e0be4634865d0d1a014c646842902c501760068107246200c495a82be804b003400e8151009200c48ea82be802f017403282350c620a6401282b501d6005c0dc4025853221ac034401780ca0a640128833002e1762034c0690bd220e2034c0690531017602e806d04e2149c00e823500e700340e3803080bb01b403980810b120d5c15a823500b9020e0418c3a80bb13ac14c806501d61b842eb85f1101e206447d800d0c7604b2018c0311ce601747b44081802209ca03cceb3037101ce00882730b12028c11a829906ae0ad407585d700f2047c506801d00223a946898ec91ec63ef403980570ab60cc44e3839880f3019411a82990e5a1c3c50790eb08dd01b659b8443046e235c46a8299046a019427b85111b22033c2e985d10a9a18cc89640698a9e280a012c2991062153c500401789d62172008c01100da00740128149001a01a40e18211041a0a941318c3b099a0b941798017022a188c6458b7d06ae170c094856909a901a6034800d002201b400e80251876133412382e505e6005c08a8623014635fc12d8647025a09ac23d8141010234ea034c06d003a00946a94017848e064415f401180da00740128d53002e0dc41b9806d004a0524008806900f20d8c2ee857d092501e6034801706e200740128149002200340368045009a30ec2139097097612e40a890d1092616640a04069802e0dc400e8025029200441b9800d00da01e40348045009a30ec323810f04da05041e286ae80d300741b1831308b6409c33f86d10daa085465d84bd09820e4c27480490a06109a008c01100d2116a03cc01706e201e408684930022116a03cc01700da00742c08645021d005e006806d003a00940a481c304120834136826b054a098c61d8079002e116c0268427214a050484b879f078a12e4474407984da083403680790a4e41143af87cc80f301b400e80251876083417e899080db0a7c13581c317ba085c0dd837308d605341ae834d067a409c036807902b6200c1b282ab087e12f203cc15102b501b614f81bb03860dcc5ee814d042e0d74235833d204e09ac13690ad00da0c8c61081cf087e12fa036c29f038611ac19e800d003a0afc13581bb06e62f740a6821706ba42b40aa806d204e1e7c1368025223e301c18681eb087e08d42628ba5088a4602012c0b3004e00941aa404b851602a4618402581c209ac02580b306e2107c013846b004a106405181e5019a03dc06880791f423cf40e987a11fda03bc081824f085210e492e84a681df316402540e1856a02ce20f804b03860a940a98419004a130c14f835703f2316c084800d057e08ec82b824d01530a2c17182ef1b91009620c804b014602cc1d9908501c2070c13582a5053e098c1f2839b01520d3c21f815317ce03cc012841f0186048c077803d007638440fe89b902722722077c609024e0a2c15f88b1092a3cf2054c1ef0f3e034405440e18166106402580a304d60ad41f291f71842191a059c04b083e028c13580b3053e089c01391d28167012c051826b01c2411405980ef02a61f32059c0e10096028c15a8c2101650386323804a8167009c198800d04d6106402580a323aa47dc15f88db046902a60668540809709ac136804b041203bc05481f318b60554097802b81a2033401540a986ae012e15a804b079e10ec1988155056a0dcc02580a9061209b40348beb04d61b7401382230166041409b803f095e0074070811681670cc40aa83730b9e17fa054c0272401012e198815506e20dcc01382b50096025c183888d085d012e20e81e5066205541b88bb3004e02cc0e5826d06e6012c0a480a90da620f427040a986620554013842f04ce0c240548561083e15aa0aac0230019054e106835703de2fda0a4c26b001a101c32a840904da30ec20181410866161c6a9414184b6310c46681d30f561c6413784df036a0ca4913410f86620dcc61d800d021e04ac041410f987600342ff8082820b0dcc00685ff0045040e13983cf049d03de01f823f0662009c323812d010b3404238864718b20ec40fc81e5001a1064042883d0c4204240ac82bf0c0a03dc081810d02f6106408183b1057e47046d78db91b4e14ec0828cac821b01a42644105a38236e41ef8301187a08d2081c2e505de120472940f781ee) (ReplayFast.packedGroup 6 0x44024819d05960d8c02a819f001a09cc051849f210e0074041405f8e7e2ebc1738e548017007c005405d8cd2000a02dc3dd00a7005c0e1405187be0202027c0d7066d011e18d800c804b05d442b803a801300441a68009008e000c012866905060a0410e849f211e09ca023c34d00120dcc11f8a57001a00441ef82b503da0a0401180490c81002615a8047001a0d341b98009047e00740088c3b00a6020c08a820f05e610a4266804913a245240c482f90a62013c1d983df12fa09cc1e584de809f004400181070cd2180413940478146004413983df005f09ec0014009856a0024138802e8013011c1d980030cd2009c8e98419003a00bc07b803f0cc63cf47d0864503320ed400484a6808f009c8e98419003a011c07b8f3c808f009c8e98331039a0074008802f01ee41f41388069083a198c01a90c71cce046c0c18244805f00440f6803e803f004483e4017804a0ad40018669002e0074008802f003e354c622858d0df24ac412f9075044100b60168e5a803f00bc012801d1aa6000c3348201093e007c051802501be0032017c047009e048c017404f856a09c401285ad0351011e01280170022020407c804f08c500be05180030cd2127c1008155003e2d7c0dc4025804a0ad4017800d0146000c3348201093e0a8400f8a3d0046231484c9097008e09e493080e6808f0074426401f8546004400f4039803a37a46d5828f1a3d005e15a8017000619a407f86f8802f06e4001866901fe005c5d080030b120a6409082370115005e0088016805f00440dc80179d6602041508b3300be002e8f780038006002c42c8016805b0074793828f1ab90086782864b1999005e00181c30016005c01680a304e20084017876f001900be008930d098630242314021800600b413880170016166c2cc80a30386007432488cd0d0a19f4151825919ce039c05f802106a605540fb863c805b000c0e1800b003a0044006802f04e6198c847802d0546458401c81550b6a1be45dc82e50e96396a01cc003256100b6001802c805f00440838272802f004403a8273001a000c0e1800b06a2184c01782a32562005a017c003026a06e2010c5bf0ac21aaa00bc00b0146114c06f400380060cc400e802f1aa600e4017802100060cc41b8800b0dea005c00e8271213e1ca40dc84330b3610dc21c842704b2178426d80968073005c0018331004200bc01c801d04b6002c37a8689214a310c7728c388073007405190a50462044c6a9402f8042000c198837100161bd400b8011005e028c0068157007202ac3478273008e196c1904047803a3d044c28cc505c60a3c79340398cf6339c060801308b500be01080030662002c37a801d005e1a24293856b0cae1964834842706fa0204017c02100060cc400586f5003a09c4017867d19ce030405e80bf118a392c213402f8006002c3ae86f50d16195c32680ab0d3a22a40108371002e0ad410b8bcf176a00ae2c9800c8043000c1b8800b0dea00e471e802e80070dc400586f5000600840ab81548043008400d40038042000c00881ed0832007461d84cd022a0bcc006402186e2002c00180390dea005c00e801104e2011c769869708ba198c84780a10cae018c030818b056a24245d5823102a9000e00586f5002e007402d80a300ba0034010800300561a3c6a980670cc607e4428402b8042000c006805d0016016c0518017003a04b462c841d048e133412d823108f647b469d4021801a017402d80a306e2002c37a801702ae019c347805119cd000e02e800b00b6028c1b8801d0056008491880ad025a06ac01385cf010a000c01a8481218d00ae051800b0dea00740158ee50d1e01a40de81b880d3198c32886a28057028c00b801d046201fc013802b06a9019e33d8ee50a7a3d0202ec01b00b7002c008800d0046016c10988af2251016e00583710dea00340118157002206e4759805b0c5a038a02dc37100161bd402d800d0046055c00b801d002209c42cc805d0266322404b875d004e2ffc84f405d8ada086c45787ad05ba0b6c0a586790bbe0db202dc37100161bd400e8caf110e15ac0aa858303720fe40ab85c280a302e41b7401f867a1f84143401b802207b2005c01f06ae006c00581708037006c0dc4033831a17245a9401b8066006c005801f038600447598ec1067a014418b899100b5014600f81c3003600cc00585e701e2099400e84c50c9100ce00f8017006601ec6194033803e43141a1401b803e070c005801104e6127c00d857b246e26448e3401b802231a40358e0f003649a4218400b803e002c1ab402d8386009600880788017007c0e1800b01120094016809f0372079c078850104f215fc646402d811e070c0dc85e701e209942d08292804b002c00f8049038600b40dc400b803e070c008800b008a0d4401281b8805b0044012ceb3067a191c0aa400b8cc6423c138801f00ea005c00891ad00ce33e40128033003a00344c8800b070e217c22289b2804b46b4331801f003a0094016833d132230ea016c0670cc6423c918801f002e0044170820523c214fc3138c1b050e00b402881e10aba17b41eb4025a35a018c00f81c3246203a40338011062a1b54159833d040a06e200fc2b5002e009400f805d0756153c200405d802e007c02e88570049017601289e90472404a00fc01700ba0094034834d003e)) (q (ReplayFast.packedGroup 6 0x9fc0d681a91dd2014c2ce85a3006200a40b98ca1017601140724007801a003c02d80530b461be40038225005617241fa8f76801f0084003800f00a500c61d9829b007e0e140184019852a013a00bc0170031012e14a821c800b0014304404584fa006201fc0051cc900e60028e72806b00147244031800a38e2017c0051d4100b60028e84801f020403a804107be026c1358093005a149c0558e810c62003c01a802f2562354a017c00500820f7c3b9800c805b0204049826b013601044c8802d029e0572016c0810c8e092a015c0051d3d00a65a3803313fe27ea011c0051c75006e0028e7a80273a74002c00d0056004c0058005003600a2009c0130046028c028402b800a162404040298026164a010c01f00a5004e0108363002600a419e90c1050d00a60108331001600a2013c5a300050086002801b004200c4013805b01da007c00180090cd2173c10082de804f0204002c00501620034015807505360b8c1ef802d008a0d8a002c02b00ea0a6c0068ab30c8e00ac2d183df000a02c474080ab001a01d414d82e304d6003c37a8c2101ea00b2007c08d008a070c1ab835110da0264129800f043d0016015809b0056168c1ef85271d02003403a829b05e200141358093005e00d40138c21056a16148ea80a9057d00d6061800d0386118c05085fd058a075407d87210e4a1c9c40c8799102a432c6e8877c805f00ac006807505360bbc1718005048e00e4958833d0dea0dc452b402b8056199c00e800d0cc600bc07c80b50042014c1a4804b057d0086010800c805f01740158647008600fc029402b806a00bc083819b02be002c00e8195056a00ac6a9861900bd00ae017804500160d8c0154035805e09ac0af800b015622bc08382710a4e1d7c024835510b2011404482b5014a09a46808ffa805f00bc018c01d001a2acc018803505ea0a3c6ba405fa23e0a12028cc291aa100ce030801104e600cc02f8051003e032400a80a30662107450a81d903ad011e15a80468067017c064806100a2007c008801d045207341ab82b500322b1c38f872520321fb413986ad1aa6168c6cb82750b824424213803309d61c42030c075019208a407d87250fda0864028809b00c2014400e801f0b46308437a8669039a0f4415a8019008e0104347864f00c6173c44d90e301b9018e03a80c901f61c7c80c87230faa076400f83b307aa0f24031809500ee071424c831b188a34f44e68d7a80c701d40648011206a16440b7827509f2032c12d406180ea032411481d121f1017e21f805080af0ad400c40518192005c00c80db1a5a000a023c047007a00ec42b8018808f0144023801f0136200c14e805f014e015c07e405f808e026c00f82cd00360cc44018011003a0ecc02f8059027a01dc06486f91b2e36646a48ca5063a154c2d58d3c80bf007c166813b053a13ec02f825503b61cf43f4915c80bf026c00f880303b2051c02bc0630df1011e00c8047013600741d98011003e172400d86f91d8a343c7db8057233a3a7a023c09b003e200c42b8164805300746a94019838600a402f834d0cd2003400c806f13d61bb40238003003e263c1e885a3184204fc53584cb147d006602f8047003200a41a68971032643ac01d40518b46054425d809b19fe02da00cc029004e0d3419a805f021600642d1816d0766060c371800d09ee050c442863b02322cbc0ad80350fd64504246831b0eea1a5403080511a4d018641b828f0f420bdc3b681248033017400c405f80be0182023c0110cd201a2014c04700ce01b40048071053a00a400140718076064c4c782370b9205b434d8b9c80db011c036803b0326263c875897080db0044014800310c20182014c669005101ae08a8c430ce2000a023c06b0cd2011c001406b80520182023c5a300d6007c61086f9008e28fa035c067003219a4001801f09da18c446f816c80cf019c523406990c2000a033c51f0222450c0b64061803229c202fc0290032431452a4055801a04fc194805e805300640b6806113d60024014898f058e0032014c01900de00a402a86f9147e018e18e800c80c300a400c817900dd017e37c800b0069013600f86f8805312cc00cc019085a070c09885c9003a003431b804d0052134a026c0090f1d006600c8167046e000c2e481670e3610fc25240198386013411b8019069a0184088869b00bd018602482370dc61724975871b0fd21fb436188190e4a018406180fb00ea00240d4406186fe027a02ac04902e642b403a80d50a45006602a800d0c6e00640a28be2803300640b6405fa40e05b202ac193001a0ca4360816c809b07644f48101046e05b431a84f70b92033a01bd0ad0016200a00ac3d30832007471e80a302aa005400b80030cd2127c68c8d528043034c37c401580fa0c0c71e83db030a14cc0e1400b80220054005804910763fac00f8055033e003400e80170006020433481ed1c1e31a424f8201050a1934041401580220184026800b033e00340318015006e028c0438021076e017c6bb822e802b002c2dd8063003e067c00a827304023bd4326401580c2013400a801f001601540cf8049001a00740a8875f05ba4524748862b08a606e421a842721d2140a031c00b00923fac00f8055033e007400b8003010219a40f6849f050a3db408a4061803e01740304037806e212a030c00b003e) (q (ReplayFast.packedGroup 4 0x74006832900760054024834d080a012c0128164802b000c00b8015001e1724010400f801e001c0048003002e00560328b930031003e00e85c90072001c2e48009000600040068329063a00ec00780370a9e0eba007c00700060024334801d0c8e01ca002c32900510006007801f001a0004163802880030004007801f001a00d40144001800e0014000800f003e016414b807680270034014832900990016003885700ad0006007802f000200c400f802a8003003c018800700ae00bc01e8033001e009c01e801f003a00440008273000a00541988d530aa22822000c03d003e0044006827100820c6c1d98023002614542b988011fb2097417f8001005a0d641e1801a804f001c00f8011001a029c0138c2104e603f418d8040805f1724007801f0041003e0078003002e00bc01f8047006602bc022827e808f00fc0078003005700ac006402f801e00340018637002e004401781ed008b01d4534402b858e00f2010c01d0055003e0038009002e00cc04e80070012005c010800f0066000c006803f046e29a44918075006e03f201fc857002d00d618d86f88063060c014c047000d009e3348026804b00ac01a85c904ee069a010c0db0006215c3748fc10531003e01d80330049001e00e800d000e060c1168021001e0054051827104da) (ReplayFast.packedGroup 3 0x10006007c0048007000a0582003c0090006007c0008031000e095c37c4005800a1be2004c00300260022002c003000a0032004c003003e1be400180310006007c000800d00760c6c01085c90011001e14b80068013001c001801f0002100414b84208007001c007800300020074008800d00120b1c37c803b063a090c0a38373080a41d419881571aa500260038003001e0004006800902fa015401d800b200a04f2005c007048600340058757001e0004004829900060074008831d028e31a401b907521ae077413880430d96055c118806a801f003c37c8007001e000c33480170002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30496 : (runProg 6 (evenMask 217) (s30496,get4 s30496 0) p30496).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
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
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h48 h82 h84 h86 h88 h90 h92 h94 h102 h104 h106 h112 h126
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s30496 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3793,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z728 15),Z5128,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1923,(R Z6248 u92 92),Z1923,Z1923⟩,⟨(R u88 Z2892 88),Z7131,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R Z165 u20 20),(R Z4342 u106 106),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1070 u86 86),(R Z5521 u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2154,Z6668,Z2154,Z2154⟩,⟨Z3109,(R Z7255 u82 82),Z3109,Z3109⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4750 u126 126),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1364,Z5700,Z1364,Z1364⟩,⟨(R u102 Z2383 102),(R Z6851 u44 44),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3321,(R Z7568 u92 92),Z3321,Z3321⟩⟩,⟨⟨Z562,Z4954,Z562,Z562⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5934 u44 44),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2633 113),Z7000,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3582,Z7763,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3858,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z754 79),Z5185,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1967 102),Z6336,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u113 Z2946 113),Z7162,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z4418 u90 90) u126 126),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u88 Z1158 88),(R Z5546 u90 90),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2223,Z6721,Z2223,Z2223⟩,⟨(R u127 Z3162 127),(R (R Z7286 u44 44) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4812 u126 126),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1401,(R (R Z5737 u106 106) u126 126),Z1401,Z1401⟩,⟨(R u49 Z2517 49),(R Z6889 u92 92),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3393,(R Z7618 u44 44),Z3393,Z3393⟩⟩,⟨⟨Z609,(R (R Z4978 u90 90) u126 126),Z609,Z609⟩,⟨Z1783,Z6020,Z1783,Z1783⟩,⟨(R u84 Z2691 84),Z7034,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3632,(R Z7835 u44 44),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3885,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u79 Z789 79),(R Z5447 u106 106),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z6464 u92 92),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨Z2990,(R (R Z7190 u82 82) u92 92),Z2990,Z2990⟩⟩,⟨⟨Z244,(R Z4528 u106 106),Z244,Z244⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5580 u90 90) u126 126),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R (R Z2291 u106 106) u112 112),(R (R Z6752 u82 82) u92 92),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R u63 Z3237 63),Z7387,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z472,Z4846,Z472,Z472⟩,⟨(R u94 Z1480 94),(R Z5787 u126 126),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2536 113),(R Z6914 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3458,(R (R Z7655 u44 44) u92 92),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z656 79),(R Z5011 u126 126),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1847,Z6096,Z1847,Z1847⟩,⟨(R u113 Z2745 113),Z7058,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4062,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z949 84),(R Z5488 u106 106),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2105,Z6572,Z2105,Z2105⟩,⟨(R u127 Z3061 127),(R Z7225 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4662 u106 106),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1287,(R Z5636 u106 106),Z1287,Z1287⟩,⟨Z2342,Z6809,Z2342,Z2342⟩,⟨(R u63 Z3266 63),(R Z7432 u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z4887 u106 106),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5850 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2569 113),Z6969,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3528,(R (R Z7681 u44 44) u92 92),Z3528,Z3528⟩⟩,⟨⟨(R u94 Z703 94),Z5091,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u104 Z1863 104),Z6168,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u127 Z2847 127),Z7101,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3813,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R u15 Z741 15) u47 47),Z5146,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6272,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u104 Z2899 104),Z7135,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u84 Z175 84),Z4360,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u22 Z1082 22),(R (R Z5531 u90 90) u126 126),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R Z2158 u44 44),(R Z6684 u44 44),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z3119 u92 92),(R Z7263 u82 82),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4757,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1382,Z5712,Z1382,Z1382⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6873,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3326,(R Z7575 u92 92),Z3326,Z3326⟩⟩,⟨⟨Z573,(R Z4959 u106 106),Z573,Z573⟩,⟨(R Z1733 u38 38),Z5960,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2647,Z7008,Z2647,Z2647⟩,⟨Z3589,Z7767,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3863,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u15 Z760 15),(R Z5192 u126 126),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1977,Z6412,Z1977,Z1977⟩,⟨(R u113 Z2955 113),(R Z7166 u44 44),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z207 1),Z4430,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u88 Z1165 88),(R Z5561 u90 90),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2235,Z6729,Z2235,Z2235⟩,⟨(R u127 Z3166 127),(R Z7290 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4816 u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1410,Z5750,Z1410,Z1410⟩,⟨(R u49 Z2522 49),Z6897,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3399,(R Z7626 u44 44),Z3399,Z3399⟩⟩,⟨⟨(R Z615 u92 92),(R Z4984 u106 106),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1812,(R Z6036 u82 82),Z1812,Z1812⟩,⟨(R u49 Z2706 49),(R Z7038 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3639,Z7840,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3980,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5454,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u102 Z2069 102) 104),(R Z6480 u92 92),(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R (R Z3015 u90 90) u106 106),(R (R Z7197 u44 44) u82 82),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u22 Z261 22),Z4542,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1256,Z5598,Z1256,Z1256⟩,⟨Z2295,(R Z6761 u82 82),Z2295,Z2295⟩,⟨(R u127 Z3248 127),Z7393,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z481,Z4851,Z481,Z481⟩,⟨Z1493,(R Z5820 u106 106),Z1493,Z1493⟩,⟨Z2541,(R Z6927 u44 44),Z2541,Z2541⟩,⟨Z3464,(R Z7659 u92 92),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z660 79),Z5031,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u104 Z1851 104),Z6112,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u22 Z2768 22),Z7069,(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4080,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z969,(R (R Z5493 u106 106) u126 126),Z969,Z969⟩,⟨(R Z2130 u106 106),Z6592,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3071,(R (R Z7230 u82 82) u92 92),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z340 79),(R Z4726 u126 126),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1296,(R Z5651 u126 126),Z1296,Z1296⟩,⟨Z2347,(R Z6819 u92 92),Z2347,Z2347⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7450,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4897 u126 126),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1606,(R Z5861 u126 126),Z1606,Z1606⟩,⟨(R u113 Z2575 113),(R Z6974 u92 92),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3542,(R Z7687 u92 92),Z3542,Z3542⟩⟩,⟨⟨Z708,Z5100,Z708,Z708⟩,⟨Z1885,(R (R Z6188 u82 82) u92 92),Z1885,Z1885⟩,⟨Z2855,Z7105,Z2855,Z2855⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3829,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z746 79),Z5154,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1958 102),Z6288,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z7142,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z182,(R Z4366 u126 126),Z182,Z182⟩,⟨(R (R (R u22 Z1098 22) u24 24) u30 30),(R Z5536 u90 90),(R (R (R u22 Z1098 22) u24 24) u30 30),(R (R (R u22 Z1098 22) u24 24) u30 30)⟩,⟨Z2203,Z6700,Z2203,Z2203⟩,⟨(R Z3123 u92 92),(R (R Z7278 u44 44) u82 82),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4767 u126 126),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R Z1389 u92 92),(R Z5725 u106 106),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),(R Z6877 u44 44),(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨Z3351,(R Z7592 u44 44),Z3351,Z3351⟩⟩,⟨⟨(R Z588 u44 44),(R Z4966 u90 90),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1737 u38 38),Z5980,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2670 u20 20),Z7026,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3613,(R Z7790 u44 44),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3873,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u15 Z764 15),(R (R Z5424 u90 90) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z6432 u44 44),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨Z2965,Z7170,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z221 65),Z4502,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1174,(R (R Z5566 u90 90) u106 106),Z1174,Z1174⟩,⟨Z2240,(R Z6736 u92 92),Z2240,Z2240⟩,⟨Z3194,Z7331,Z3194,Z3194⟩⟩,⟨⟨(R u65 Z447 65),(R Z4824 u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1418 u20 20),(R Z5768 u106 106),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u113 Z2527 113),(R Z6901 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3420,Z7632,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z621 15),Z4991,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1817,(R Z6056 u92 92),Z1817,Z1817⟩,⟨(R u49 Z2719 49),(R Z7044 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3649,(R Z7845 u44 44),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z88,Z4008,Z88,Z88⟩,⟨(R u113 (R u65 Z856 65) 113),Z5461,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2084,Z6536,Z2084,Z2084⟩,⟨(R u63 Z3024 63),(R (R Z7215 u82 82) u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4552 u126 126),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1273,Z5606,Z1273,Z1273⟩,⟨Z2304,(R Z6781 u92 92),Z2304,Z2304⟩,⟨(R u127 Z3253 127),Z7422,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z485,Z4857,Z485,Z485⟩,⟨(R (R u94 (R (R Z1548 u86 86) u90 90) 94) u126 126),Z5835,(R (R u94 (R (R Z1548 u86 86) u90 90) 94) u126 126),(R (R u94 (R (R Z1548 u86 86) u90 90) 94) u126 126)⟩,⟨(R u49 Z2545 49),Z6937,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3489,(R Z7665 u92 92),Z3489,Z3489⟩⟩,⟨⟨Z684,(R Z5040 u106 106),Z684,Z684⟩,⟨(R u104 Z1855 104),Z6136,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u63 Z2808 63),(R Z7077 u44 44),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4148,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z5508 u126 126),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2135,(R Z6612 u44 44),Z2135,Z2135⟩,⟨Z3086,(R (R Z7235 u82 82) u92 92),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z346 79),(R Z4737 u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1303,(R Z5656 u106 106),Z1303,Z1303⟩,⟨(R u48 Z2352 48),(R Z6825 u92 92),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7459,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4906,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u94 (R u88 Z1646 88) 94),Z5874,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u49 Z2597 49),(R Z6979 u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3560,(R Z7754 u44 44),Z3560,Z3560⟩⟩,⟨⟨(R u94 Z713 94),(R (R Z5108 u90 90) u106 106),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R Z1893 u38 38),(R Z6212 u82 82),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2881 u24 24),(R Z7110 u92 92),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3847,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z750 79),(R Z5173 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6312,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u49 Z2929 49),(R Z7158 u44 44),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u84 Z186 84),(R Z4380 u90 90),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1153 u24 24),(R (R Z5541 u90 90) u126 126),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R Z2214 u44 44) u47 47),Z6713,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R u63 Z3127 63),(R Z7282 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4803,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1395,(R Z5732 u106 106),Z1395,Z1395⟩,⟨(R u49 Z2513 49),Z6882,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3359,Z7602,Z3359,Z3359⟩⟩,⟨⟨Z600,(R Z4973 u90 90),Z600,Z600⟩,⟨(R Z1762 u106 106),Z6000,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u84 Z2682 84),(R Z7030 u44 44),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3617,Z7796,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u48 (R u15 Z768 15) 48),Z5432,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u104 Z2010 104),Z6446,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2981,(R (R Z7176 u82 82) u92 92),Z2981,Z2981⟩⟩,⟨⟨(R u65 Z232 65),Z4516,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R (R Z5571 u90 90) u106 106) u126 126),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2278,Z6745,Z2278,Z2278⟩,⟨(R Z3201 u30 30),(R Z7357 u44 44),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z455,Z4836,Z455,Z455⟩,⟨(R Z1470 u30 30),(R (R Z5773 u106 106) u126 126),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2531 113),(R Z6908 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3437,(R Z7648 u92 92),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z645 79),Z5004,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1828,Z6080,Z1828,Z1828⟩,⟨(R u113 Z2733 113),(R Z7050 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3668,Z7849,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4038,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z939 u20 20),Z5471,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2090,Z6556,Z2090,Z2090⟩,⟨(R u127 Z3049 127),(R Z7221 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4621 u106 106),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1282 u90 90),Z5615,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2327,Z6790,Z2327,Z2327⟩,⟨(R u127 Z3260 127),(R Z7428 u92 92),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z507 u106 106),Z4866,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5842 u106 106) u126 126),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2549 49),Z6945,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3498,(R Z7677 u92 92),Z3498,Z3498⟩⟩,⟨⟨(R Z695 u30 30),Z5054,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1859,Z6156,Z1859,Z1859⟩,⟨(R u63 Z2820 63),Z7081,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3722⟩⟩,⟨⟨⟨Z152,Z4318,Z152,Z152⟩,⟨(R u22 Z1027 22),(R (R Z5514 u90 90) u106 106),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z2144,Z6628,Z2144,Z2144⟩,⟨Z3099,(R Z7251 u82 82),Z3099,Z3099⟩⟩,⟨⟨Z364,(R Z4744 u106 106),Z364,Z364⟩,⟨Z1341,(R Z5688 u106 106),Z1341,Z1341⟩,⟨(R u48 Z2361 48),Z6842,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3317,Z7484,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z551 79),Z4918,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5902,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2622 113),Z6995,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3575,(R Z7759 u44 44),Z3575,Z3575⟩⟩,⟨⟨(R u94 Z717 94),(R (R Z5114 u90 90) u126 126),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u102 Z1900 102),(R Z6228 u82 82),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7115 u92 92),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3794,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z732 15),Z5138,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6256,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z7132 u44 44),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R Z166 u20 20),(R Z4344 u106 106),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1071 u86 86),(R (R Z5525 u90 90) u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2155,Z6672,Z2155,Z2155⟩,⟨Z3111,(R Z7256 u82 82),Z3111,Z3111⟩⟩,⟨⟨Z380,Z4753,Z380,Z380⟩,⟨Z1366,Z5709,Z1366,Z1366⟩,⟨(R (R (R Z2397 u106 106) u112 112) u126 126),Z6854,(R (R (R Z2397 u106 106) u112 112) u126 126),(R (R (R Z2397 u106 106) u112 112) u126 126)⟩,⟨Z3323,(R Z7569 u92 92),Z3323,Z3323⟩⟩,⟨⟨Z565,Z4955,Z565,Z565⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5938,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2634 113),(R Z7004 u44 44),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3585,Z7764,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3860,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u79 Z755 79),(R Z5186 u126 126),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1968 102),Z6340,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2947 113),(R Z7163 u44 44),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4422,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1159 88),(R Z5548 u90 90),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2224,Z6722,Z2224,Z2224⟩,⟨(R u127 Z3163 127),(R Z7287 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4813 u90 90),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1404,Z5740,Z1404,Z1404⟩,⟨(R u49 Z2518 49),Z6891,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3394,Z7622,Z3394,Z3394⟩⟩,⟨⟨(R Z612 u92 92),Z4980,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1788,Z6024,Z1788,Z1788⟩,⟨(R u84 Z2693 84),Z7035,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3633,(R Z7836 u44 44),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3886,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u79 Z790 79),Z5451,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z6472 u92 92),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R (R Z3012 u106 106) u126 126),(R Z7192 u82 82),(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩⟩,⟨⟨Z247,Z4532,Z247,Z247⟩,⟨Z1235,(R Z5584 u90 90),Z1235,Z1235⟩,⟨(R Z2292 u106 106),(R Z6754 u82 82),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u63 Z3238 63),(R Z7389 u44 44),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z475,Z4847,Z475,Z475⟩,⟨(R u94 Z1481 94),(R Z5788 u126 126),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2537 113),(R Z6916 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3460,(R Z7656 u92 92),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z657 79),Z5018,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1848,Z6100,Z1848,Z1848⟩,⟨Z2750,Z7062,Z2750,Z2750⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4070,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z950 84),(R Z5489 u106 106),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2107,Z6580,Z2107,Z2107⟩,⟨(R u127 Z3062 127),(R Z7226 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4664 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1290,(R (R Z5637 u106 106) u126 126),Z1290,Z1290⟩,⟨Z2343,(R Z6813 u44 44),Z2343,Z2343⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7433 u92 92),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨Z512,(R (R Z4888 u106 106) u126 126),Z512,Z512⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5851 u106 106) u126 126),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2570 113),Z6970,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3536,(R Z7683 u92 92),Z3536,Z3536⟩⟩,⟨⟨Z704,Z5092,Z704,Z704⟩,⟨Z1864,(R Z6172 u82 82),Z1864,Z1864⟩,⟨(R u127 Z2849 127),(R Z7102 u44 44),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3823,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z742 79),(R Z5147 u126 126),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1955 102),(R Z6276 u44 44),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u88 Z2900 88),Z7136,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z176,Z4361,Z176,Z176⟩,⟨(R u22 Z1083 22),(R Z5532 u90 90),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R Z2159 u44 44),(R Z6688 u44 44),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3120 u92 92),(R Z7264 u82 82),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z390,(R Z4761 u106 106),Z390,Z390⟩,⟨Z1383,Z5714,Z1383,Z1383⟩,⟨(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),(R Z6874 u44 44),(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48)⟩,⟨Z3327,(R Z7576 u92 92),Z3327,Z3327⟩⟩,⟨⟨Z577,Z4963,Z577,Z577⟩,⟨(R Z1734 u38 38),(R Z5964 u82 82),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2653,Z7013,Z2653,Z2653⟩,⟨Z3591,Z7768,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3864,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u15 Z761 15),(R Z5418 u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1989,Z6416,Z1989,Z1989⟩,⟨(R u113 Z2956 113),Z7167,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z211 1),Z4458,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1167,(R Z5563 u90 90),Z1167,Z1167⟩,⟨Z2236,Z6730,Z2236,Z2236⟩,⟨(R Z3175 u126 126),(R Z7291 u82 82),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4818 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1413,(R Z5751 u126 126),Z1413,Z1413⟩,⟨(R u49 Z2524 49),Z6898,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3412,Z7629,Z3412,Z3412⟩⟩,⟨⟨(R Z616 u92 92),Z4988,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1813,Z6040,Z1813,Z1813⟩,⟨(R u49 Z2707 49),(R Z7040 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3641,Z7841,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3992,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5456,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z6484 u92 92),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R (R (R Z3016 u90 90) u106 106) u126 126),(R Z7198 u82 82),(R (R (R Z3016 u90 90) u106 106) u126 126),(R (R (R Z3016 u90 90) u106 106) u126 126)⟩⟩,⟨⟨(R Z269 u38 38),Z4544,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1259,Z5600,Z1259,Z1259⟩,⟨Z2300,(R Z6762 u82 82),Z2300,Z2300⟩,⟨(R u127 Z3249 127),Z7397,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z482,(R Z4852 u106 106),Z482,Z482⟩,⟨Z1499,(R Z5821 u106 106),Z1499,Z1499⟩,⟨(R u49 Z2542 49),Z6930,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3465,(R (R Z7662 u44 44) u92 92),Z3465,Z3465⟩⟩,⟨⟨Z669,Z5034,Z669,Z669⟩,⟨Z1852,Z6120,Z1852,Z1852⟩,⟨(R Z2774 u38 38),(R Z7070 u92 92),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4093 u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z5498 u126 126),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z2131 u106 106),Z6596,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3073,(R (R Z7232 u82 82) u92 92),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z341 79),(R Z4728 u126 126),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1297,(R Z5652 u126 126),Z1297,Z1297⟩,⟨Z2348,(R Z6820 u92 92),Z2348,Z2348⟩,⟨(R u63 Z3271 63),Z7451,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4901,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1629 u30 30),(R Z5867 u126 126),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R Z2593 u82 82),(R Z6976 u92 92),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3543,(R Z7736 u44 44),Z3543,Z3543⟩⟩,⟨⟨(R u94 Z709 94),(R Z5101 u126 126),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1886,(R Z6196 u82 82),Z1886,Z1886⟩,⟨Z2859,Z7106,Z2859,Z2859⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z747 79),Z5155,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1960 102),Z6292,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2912,Z7144,Z2912,Z2912⟩⟩,⟨⟨(R u84 Z183 84),(R Z4368 u126 126),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R (R u22 Z1102 22) u24 24) u30 30),(R Z5537 u90 90),(R (R (R u22 Z1102 22) u24 24) u30 30),(R (R (R u22 Z1102 22) u24 24) u30 30)⟩,⟨Z2204,Z6704,Z2204,Z2204⟩,⟨Z3124,(R Z7279 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4799 u90 90),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R Z1390 u92 92),Z5729,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),Z6879,(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48)⟩,⟨Z3352,Z7594,Z3352,Z3352⟩⟩,⟨⟨(R Z590 u44 44),(R Z4968 u90 90),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u102 Z1750 102),(R Z5984 u92 92),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2671 u20 20),(R Z7027 u44 44),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3614,Z7793,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3874,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u48 (R u15 Z765 15) 48),(R Z5428 u90 90),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u104 Z2004 104),Z6436,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2971,Z7171,Z2971,Z2971⟩⟩,⟨⟨(R u65 Z225 65),Z4504,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1181,(R (R Z5567 u90 90) u106 106),Z1181,Z1181⟩,⟨Z2241,Z6738,Z2241,Z2241⟩,⟨Z3198,(R (R Z7338 u44 44) u92 92),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4825 u90 90) u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1420 u20 20),(R Z5769 u106 106),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R u113 Z2528 113),(R Z6904 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3432,(R Z7643 u92 92),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z622 15),(R Z4995 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1818,Z6064,Z1818,Z1818⟩,⟨(R u113 Z2727 113),(R Z7047 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3661,(R Z7846 u44 44),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4020,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5462,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2086,Z6540,Z2086,Z2086⟩,⟨(R u63 Z3025 63),(R Z7217 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4562 u106 106),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1274,(R Z5607 u126 126),Z1274,Z1274⟩,⟨Z2313,Z6783,Z2313,Z2313⟩,⟨(R u127 Z3254 127),(R Z7424 u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z486,(R Z4858 u126 126),Z486,Z486⟩,⟨(R (R u94 (R Z1550 u86 86) 94) u126 126),(R Z5837 u126 126),(R (R u94 (R Z1550 u86 86) 94) u126 126),(R (R u94 (R Z1550 u86 86) 94) u126 126)⟩,⟨(R u49 Z2546 49),(R Z6941 u44 44),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3493,(R (R Z7673 u44 44) u92 92),Z3493,Z3493⟩⟩,⟨⟨Z686,(R (R Z5041 u106 106) u126 126),Z686,Z686⟩,⟨(R u104 Z1856 104),Z6140,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u63 Z2811 63),Z7078,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3716⟩⟩,⟨⟨⟨Z139,Z4178,Z139,Z139⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),(R Z5509 u90 90),(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨Z2141,Z6616,Z2141,Z2141⟩,⟨(R Z3092 u44 44),(R (R Z7236 u82 82) u92 92),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z349,Z4738,Z349,Z349⟩,⟨Z1304,(R Z5665 u106 106),Z1304,Z1304⟩,⟨Z2355,(R Z6826 u92 92),Z2355,Z2355⟩,⟨(R u127 Z3295 127),Z7465,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4910,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u94 (R u88 Z1647 88) 94),Z5882,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u49 Z2598 49),(R Z6980 u92 92),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3561,Z7755,Z3561,Z3561⟩⟩,⟨⟨(R u94 Z714 94),(R Z5110 u90 90),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R Z1894 u38 38),(R (R Z6216 u44 44) u82 82),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7112 u92 92),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3848,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z751 79),(R Z5175 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6316,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u49 Z2932 49),Z7159,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u84 Z187 84),(R Z4401 u90 90),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1154 u24 24),(R Z5543 u90 90),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2217,(R Z6714 u82 82),Z2217,Z2217⟩,⟨(R u63 Z3128 63),(R (R Z7283 u44 44) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z406,(R Z4806 u106 106),Z406,Z406⟩,⟨Z1397,(R Z5733 u106 106),Z1397,Z1397⟩,⟨(R u49 Z2514 49),(R Z6884 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3375,Z7604,Z3375,Z3375⟩⟩,⟨⟨Z602,(R Z4974 u90 90),Z602,Z602⟩,⟨Z1765,Z6008,Z1765,Z1765⟩,⟨(R u84 Z2688 84),Z7031,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3618,Z7815,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u79 Z785 79),(R Z5436 u106 106),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 Z2013 104),Z6448,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2984,(R (R Z7183 u44 44) u82 82),Z2984,Z2984⟩⟩,⟨⟨(R u65 Z233 65),Z4522,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5572 u90 90),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2288,Z6747,Z2288,Z2288⟩,⟨(R Z3202 u30 30),Z7361,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨Z459,(R Z4837 u126 126),Z459,Z459⟩,⟨(R Z1471 u30 30),Z5781,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2532 113),(R Z6911 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3439,(R Z7649 u92 92),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z646 79),(R Z5005 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1834,(R Z6084 u44 44),Z1834,Z1834⟩,⟨(R u113 Z2738 113),(R Z7051 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3670,Z7850,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4040,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z940 u20 20),(R Z5472 u126 126),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2095,Z6560,Z2095,Z2095⟩,⟨(R u127 Z3050 127),(R (R Z7222 u44 44) u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4638,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1283 u90 90),Z5630,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2331,Z6791,Z2331,Z2331⟩,⟨(R u127 Z3261 127),(R (R Z7429 u44 44) u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z4867 u126 126),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5844 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2550 49),(R Z6959 u92 92),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3500,(R (R Z7678 u44 44) u92 92),Z3500,Z3500⟩⟩,⟨⟨(R Z696 u30 30),(R Z5055 u126 126),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1860,Z6160,Z1860,Z1860⟩,⟨(R u63 Z2826 63),(R Z7095 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3724⟩⟩,⟨⟨⟨Z159,Z4322,Z159,Z159⟩,⟨Z1063,(R Z5518 u90 90),Z1063,Z1063⟩,⟨Z2145,(R Z6656 u44 44),Z2145,Z2145⟩,⟨Z3100,(R (R Z7252 u44 44) u82 82),Z3100,Z3100⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4746,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1343,(R Z5690 u106 106),Z1343,Z1343⟩,⟨(R u48 Z2364 48),(R Z6843 u44 44),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3318,Z7485,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z555 79),(R Z4920 u126 126),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5918,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2623 113),(R Z6996 u44 44),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3577,(R Z7760 u44 44),Z3577,Z3577⟩⟩,⟨⟨Z719,Z5116,Z719,Z719⟩,⟨(R u102 Z1901 102),(R Z6232 u82 82),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2886,(R Z7116 u92 92),Z2886,Z2886⟩,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3799,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z735 15),Z5140,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6260,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u104 Z2897 104),Z7133,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R Z167 u20 20),Z4350,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R Z1072 u86 86),(R Z5529 u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2156,(R Z6676 u44 44),Z2156,Z2156⟩,⟨Z3114,(R (R Z7260 u44 44) u82 82),Z3114,Z3114⟩⟩,⟨⟨(R u88 Z382 88),(R Z4754 u90 90),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1367,(R Z5710 u106 106),Z1367,Z1367⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6855,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3324,(R (R Z7573 u44 44) u92 92),Z3324,Z3324⟩⟩,⟨⟨Z567,Z4956,Z567,Z567⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5942,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2635 113),Z7006,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3586,Z7765,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u79 Z757 79),Z5190,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1970 102),Z6344,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2952 113),(R Z7164 u44 44),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4426,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 Z1161 88),(R (R Z5550 u90 90) u126 126),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2229,(R Z6726 u44 44),Z2229,Z2229⟩,⟨(R u127 Z3164 127),(R Z7288 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4814 u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1406,Z5741,Z1406,Z1406⟩,⟨(R u49 Z2520 49),Z6895,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3395,(R Z7624 u44 44),Z3395,Z3395⟩⟩,⟨⟨Z613,Z4981,Z613,Z613⟩,⟨Z1789,Z6028,Z1789,Z1789⟩,⟨Z2694,Z7036,Z2694,Z2694⟩,⟨Z3635,Z7837,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3930,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z810 u112 112),Z5452,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R u104 Z2062 104),(R (R Z6474 u44 44) u92 92),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R (R Z3013 u90 90) u126 126),(R Z7193 u82 82),(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩⟩,⟨⟨(R u22 Z250 22),Z4534,(R u22 Z250 22),(R u22 Z250 22)⟩,⟨Z1236,(R (R Z5585 u90 90) u126 126),Z1236,Z1236⟩,⟨(R Z2293 u112 112),(R Z6755 u82 82),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u63 Z3241 63),(R Z7390 u44 44),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z478,(R Z4848 u126 126),Z478,Z478⟩,⟨(R u94 Z1482 94),(R Z5817 u106 106),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2538 113),Z6917,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3462,(R Z7657 u92 92),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z658 79),Z5019,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u104 Z1849 104),(R Z6104 u82 82),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2753,(R Z7063 u44 44),Z2753,Z2753⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4074,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z951 84),(R Z5491 u106 106),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2108,(R Z6584 u44 44),Z2108,Z2108⟩,⟨(R u127 Z3063 127),(R (R Z7228 u82 82) u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4702,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1291,Z5640,Z1291,Z1291⟩,⟨Z2344,Z6815,Z2344,Z2344⟩,⟨(R u63 Z3268 63),Z7444,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4893 u126 126),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5852 u106 106) u126 126),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2572 113),(R Z6972 u92 92),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3538,(R Z7684 u92 92),Z3538,Z3538⟩⟩,⟨⟨(R u94 Z705 94),(R Z5095 u106 106),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1868,(R Z6176 u82 82),Z1868,Z1868⟩,⟨(R u127 Z2850 127),Z7103,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3826,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u79 Z743 79),(R Z5150 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1956 102),Z6280,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z7140 u44 44),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u84 Z177 84),Z4362,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u22 Z1086 22),(R Z5534 u90 90),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R Z2162 u44 44),Z6692,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z3121 u92 92),(R Z7269 u82 82),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u88 Z391 88),Z4765,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1387,Z5715,Z1387,Z1387⟩,⟨(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),(R Z6875 u44 44),(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48)⟩,⟨Z3328,(R Z7577 u92 92),Z3328,Z3328⟩⟩,⟨⟨Z579,Z4964,Z579,Z579⟩,⟨(R Z1735 u38 38),Z5968,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2664,(R Z7022 u44 44),Z2664,Z2664⟩,⟨Z3595,(R Z7788 u44 44),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z35,Z3866,Z35,Z35⟩,⟨(R u48 (R u15 Z762 15) 48),(R Z5420 u90 90),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1990,Z6420,Z1990,Z1990⟩,⟨(R u113 Z2958 113),Z7168,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z212 1),Z4470,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1168,(R Z5564 u90 90),Z1168,Z1168⟩,⟨Z2237,(R Z6731 u82 82),Z2237,Z2237⟩,⟨Z3189,(R Z7292 u82 82),Z3189,Z3189⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4819 u90 90) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1415 u20 20),(R Z5752 u126 126),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u113 Z2525 113),Z6899,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3417,Z7630,Z3417,Z3417⟩⟩,⟨⟨(R Z617 u92 92),Z4989,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1814,Z6044,Z1814,Z1814⟩,⟨(R u49 Z2712 49),(R (R Z7041 u82 82) u92 92),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3642,Z7842,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4002,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5457 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R u104 Z2081 104) u112 112),(R Z6488 u92 92),(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R (R (R Z3017 u90 90) u106 106) u126 126),(R Z7199 u82 82),(R (R (R Z3017 u90 90) u106 106) u126 126),(R (R (R Z3017 u90 90) u106 106) u126 126)⟩⟩,⟨⟨(R u102 Z282 102),Z4548,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1260,(R Z5601 u106 106),Z1260,Z1260⟩,⟨Z2302,(R Z6763 u82 82),Z2302,Z2302⟩,⟨(R u127 Z3250 127),(R Z7411 u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z483,Z4853,Z483,Z483⟩,⟨(R u94 Z1529 94),(R (R Z5822 u106 106) u126 126),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2543 49),(R Z6934 u92 92),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3467,(R Z7663 u92 92),Z3467,Z3467⟩⟩,⟨⟨Z671,(R Z5037 u106 106),Z671,Z671⟩,⟨Z1853,(R Z6124 u92 92),Z1853,Z1853⟩,⟨(R (R Z2801 u86 86) u126 126),Z7072,(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4130,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z5506,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z2133 u106 106),Z6600,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3080,(R (R (R Z7233 u44 44) u82 82) u92 92),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z343 79),Z4733,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1298,Z5653,Z1298,Z1298⟩,⟨(R u48 Z2349 48),(R Z6823 u92 92),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7452,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4902 u126 126),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5868 u126 126),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2594,(R (R Z6977 u44 44) u92 92),Z2594,Z2594⟩,⟨Z3553,Z7739,Z3553,Z3553⟩⟩,⟨⟨Z710,(R Z5104 u90 90),Z710,Z710⟩,⟨Z1887,(R Z6200 u82 82),Z1887,Z1887⟩,⟨Z2870,(R Z7108 u92 92),Z2870,Z2870⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3831,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z748 79),(R Z5156 u126 126),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z6301 u92 92),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u49 Z2920 49),Z7149,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u84 Z184 84),(R Z4377 u90 90),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1129,(R Z5539 u90 90),Z1129,Z1129⟩,⟨(R (R Z2210 u44 44) u47 47),Z6708,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R u63 Z3125 63),(R Z7280 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u104 Z397 104),Z4801,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R Z1392 u92 92),Z5730,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u49 Z2509 49),Z6880,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3353,Z7596,Z3353,Z3353⟩⟩,⟨⟨Z593,(R Z4969 u90 90),Z593,Z593⟩,⟨(R u102 Z1751 102),Z5992,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R Z2672 u20 20),(R Z7028 u44 44),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3615,Z7794,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u15 Z766 15),(R Z5429 u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 Z2006 104),Z6440,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2977,Z7172,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z226 65),Z4506,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z5569 u90 90) u106 106),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2276,Z6739,Z2276,Z2276⟩,⟨(R Z3199 u30 30),(R Z7341 u92 92),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u65 Z450 65),Z4827,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1447,(R Z5771 u106 106),Z1447,Z1447⟩,⟨(R u113 Z2529 113),(R (R Z6905 u82 82) u92 92),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3434,(R Z7646 u92 92),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z633 15),Z4999,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1821,Z6068,Z1821,Z1821⟩,⟨(R u113 Z2731 113),(R (R Z7048 u44 44) u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3665,(R Z7847 u44 44),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4022 u106 106),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z888 u20 20),(R Z5463 u126 126),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z2087,Z6548,Z2087,Z2087⟩,⟨(R u63 Z3037 63),(R Z7218 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z300,Z4581,Z300,Z300⟩,⟨Z1277,(R Z5610 u106 106),Z1277,Z1277⟩,⟨(R Z2318 u47 47),Z6784,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3257 127),(R Z7425 u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z496,Z4863,Z496,Z496⟩,⟨(R (R u94 (R (R Z1551 u86 86) u90 90) 94) u126 126),(R Z5838 u106 106),(R (R u94 (R (R Z1551 u86 86) u90 90) 94) u126 126),(R (R u94 (R (R Z1551 u86 86) u90 90) 94) u126 126)⟩,⟨(R u49 Z2547 49),Z6942,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3495,(R Z7674 u92 92),Z3495,Z3495⟩⟩,⟨⟨Z689,Z5048,Z689,Z689⟩,⟨(R u104 Z1857 104),Z6148,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u63 Z2814 63),Z7079,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3719⟩⟩,⟨⟨⟨Z141,Z4180,Z141,Z141⟩,⟨Z1023,(R Z5510 u90 90),Z1023,Z1023⟩,⟨Z2142,Z6620,Z2142,Z2142⟩,⟨(R Z3094 u44 44),(R (R Z7237 u82 82) u92 92),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z353,Z4739,Z353,Z353⟩,⟨Z1308,Z5669,Z1308,Z1308⟩,⟨Z2358,(R Z6827 u92 92),Z2358,Z2358⟩,⟨(R u127 Z3297 127),(R Z7479 u44 44),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4913,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1659,(R Z5886 u82 82),Z1659,Z1659⟩,⟨(R u49 Z2610 49),(R Z6981 u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3566,Z7756,Z3566,Z3566⟩⟩,⟨⟨Z715,(R Z5112 u90 90),Z715,Z715⟩,⟨(R Z1896 u38 38),(R Z6220 u82 82),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7113 u44 44) u92 92),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3849,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z752 79),(R Z5176 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6320,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u113 Z2940 113),Z7160,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z189,(R Z4410 u90 90),Z189,Z189⟩,⟨Z1155,(R (R Z5544 u90 90) u106 106),Z1155,Z1155⟩,⟨Z2218,Z6716,Z2218,Z2218⟩,⟨(R u63 Z3138 63),(R (R Z7284 u44 44) u82 82),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4810,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1398,(R Z5735 u106 106),Z1398,Z1398⟩,⟨(R u49 Z2515 49),Z6886,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3380,Z7609,Z3380,Z3380⟩⟩,⟨⟨Z604,(R Z4976 u90 90),Z604,Z604⟩,⟨Z1770,(R Z6012 u44 44),Z1770,Z1770⟩,⟨(R u84 Z2689 84),Z7032,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3619,Z7817,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u79 Z786 79),Z5441,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2029,(R Z6456 u92 92),Z2029,Z2029⟩,⟨Z2986,(R Z7186 u82 82),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z237 65),Z4524,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5578 u90 90),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z6749 u82 82),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R Z3203 u30 30),(R Z7365 u44 44),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z463,Z4838,Z463,Z463⟩,⟨(R u94 Z1478 94),(R Z5782 u126 126),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2533 113),(R (R Z6912 u44 44) u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3452,(R Z7650 u92 92),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z647 79),Z5009,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u104 Z1845 104),Z6088,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2739 113),(R Z7052 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3680,Z7851,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4046 u126 126),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z941 u20 20),(R Z5481 u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2096,Z6564,Z2096,Z2096⟩,⟨(R u127 Z3051 127),(R Z7223 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4651 u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1285 u90 90),(R Z5633 u106 106),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2338,(R Z6806 u92 92),Z2338,Z2338⟩,⟨(R u127 Z3263 127),(R Z7430 u92 92),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4884 u106 106),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5845 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2551 49),(R Z6966 u44 44),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3505,(R (R Z7679 u44 44) u92 92),Z3505,Z3505⟩⟩,⟨⟨(R Z697 u30 30),(R Z5056 u126 126),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u104 Z1861 104),Z6164,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u127 Z2840 127),Z7097,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3733⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4326,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1064,(R Z5519 u90 90),Z1064,Z1064⟩,⟨Z2146,Z6660,Z2146,Z2146⟩,⟨Z3105,(R Z7253 u82 82),Z3105,Z3105⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4748,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1344,(R Z5691 u106 106),Z1344,Z1344⟩,⟨Z2367,Z6846,Z2367,Z2367⟩,⟨Z3319,Z7486,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z556 79),(R Z4952 u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5922,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2624 113),Z6998,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3578,(R Z7761 u44 44),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z726 15),Z5124,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u102 Z1905 102),Z6236,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u104 Z2888 104),(R Z7117 u92 92),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3810,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z738 15),(R Z5141 u106 106),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6264,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u88 Z2898 88),Z7134,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z172,Z4358,Z172,Z172⟩,⟨(R Z1074 u86 86),(R Z5530 u90 90),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2157 u44 44),(R Z6680 u44 44),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3118,(R Z7262 u82 82),Z3118,Z3118⟩⟩,⟨⟨(R u104 Z386 104),Z4755,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1381,Z5711,Z1381,Z1381⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6869 u44 44),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3325,(R Z7574 u92 92),Z3325,Z3325⟩⟩,⟨⟨Z568,Z4958,Z568,Z568⟩,⟨Z1712,Z5956,Z1712,Z1712⟩,⟨(R u113 Z2636 113),Z7007,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3587,Z7766,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3862,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u15 Z759 15),(R Z5191 u126 126),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1975 102),(R Z6404 u92 92),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2953 113),(R Z7165 u44 44),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4428,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 Z1162 88),(R (R Z5559 u90 90) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2230,Z6728,Z2230,Z2230⟩,⟨(R u127 Z3165 127),(R Z7289 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4815 u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1407,(R Z5742 u126 126),Z1407,Z1407⟩,⟨(R u49 Z2521 49),(R Z6896 u44 44),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3397,(R Z7625 u44 44),Z3397,Z3397⟩⟩,⟨⟨(R Z614 u92 92),Z4983,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1796,Z6032,Z1796,Z1796⟩,⟨Z2700,(R Z7037 u82 82),Z2700,Z2700⟩,⟨Z3637,Z7839,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3978,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5453 u126 126),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 (R u102 Z2068 102) 104),(R (R Z6476 u44 44) u92 92),(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R (R (R Z3014 u90 90) u106 106) u126 126),(R Z7196 u82 82),(R (R (R Z3014 u90 90) u106 106) u126 126),(R (R (R Z3014 u90 90) u106 106) u126 126)⟩⟩,⟨⟨(R u22 Z259 22),Z4536,(R u22 Z259 22),(R u22 Z259 22)⟩,⟨Z1239,(R (R Z5586 u90 90) u126 126),Z1239,Z1239⟩,⟨(R (R Z2294 u106 106) u112 112),(R (R Z6759 u44 44) u82 82),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7391 u44 44),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z480,Z4849,Z480,Z480⟩,⟨(R u94 Z1483 94),(R Z5818 u106 106),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2540 113),Z6923,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3463,(R Z7658 u92 92),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z659 79),(R Z5029 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u104 Z1850 104),Z6108,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u22 Z2757 22),Z7067,(R u22 Z2757 22),(R u22 Z2757 22)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4078,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z952 84),(R Z5492 u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2128,Z6588,Z2128,Z2128⟩,⟨Z3068,(R (R Z7229 u82 82) u92 92),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z335 79),Z4722,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1292,Z5650,Z1292,Z1292⟩,⟨Z2345,Z6817,Z2345,Z2345⟩,⟨(R u63 Z3269 63),(R Z7448 u44 44),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4896,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5856 u126 126),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2573 113),(R Z6973 u92 92),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3540,(R Z7685 u92 92),Z3540,Z3540⟩⟩,⟨⟨(R u94 Z707 94),Z5099,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1871,(R Z6184 u82 82),Z1871,Z1871⟩,⟨(R u127 Z2852 127),Z7104,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3827,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z744 79),Z5152,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1957 102),Z6284,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z7141,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u84 Z181 84),Z4363,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u22 Z1095 22),(R (R Z5535 u90 90) u106 106),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2189,Z6696,Z2189,Z2189⟩,⟨(R Z3122 u92 92),(R Z7271 u82 82),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u104 Z392 104),Z4766,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R Z1388 u92 92),(R Z5716 u126 126),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),(R Z6876 u44 44),(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,⟨Z3335,Z7588,Z3335,Z3335⟩⟩,⟨⟨(R Z587 u44 44),(R Z4965 u126 126),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1736,Z5972,Z1736,Z1736⟩,⟨(R Z2669 u20 20),Z7024,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3596,(R Z7789 u44 44),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u15 Z763 15),(R Z5421 u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z2001 u40 40) u47 47),Z6428,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨Z2961,Z7169,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z213 1),Z4472,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1171,(R (R Z5565 u90 90) u126 126),Z1171,Z1171⟩,⟨Z2238,Z6735,Z2238,Z2238⟩,⟨Z3191,Z7305,Z3191,Z3191⟩⟩,⟨⟨(R u65 Z446 65),(R Z4823 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1416 u20 20),Z5763,(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R u113 Z2526 113),Z6900,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3418,Z7631,Z3418,Z3418⟩⟩,⟨⟨Z618,(R Z4990 u126 126),Z618,Z618⟩,⟨Z1815,Z6052,Z1815,Z1815⟩,⟨(R u49 Z2717 49),(R Z7043 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3645,(R Z7843 u44 44),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4006,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5458,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2083,(R Z6492 u92 92),Z2083,Z2083⟩,⟨Z3018,(R Z7201 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u102 Z288 102),(R Z4550 u126 126),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1261,Z5605,Z1261,Z1261⟩,⟨Z2303,Z6773,Z2303,Z2303⟩,⟨(R u127 Z3251 127),Z7421,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z484,Z4854,Z484,Z484⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),(R Z5831 u126 126),(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨(R u49 Z2544 49),Z6936,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3488,(R Z7664 u92 92),Z3488,Z3488⟩⟩,⟨⟨Z680,(R Z5039 u106 106),Z680,Z680⟩,⟨Z1854,Z6132,Z1854,Z1854⟩,⟨Z2806,Z7076,Z2806,Z2806⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4138,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1006 84),(R Z5507 u126 126),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z2134 u106 106),Z6608,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3082,(R (R Z7234 u82 82) u92 92),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z344 79),Z4736,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1302,Z5655,Z1302,Z1302⟩,⟨(R u48 Z2351 48),(R (R Z6824 u44 44) u92 92),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u63 Z3273 63),Z7458,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4903 u126 126),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1631 u24 24),(R Z5872 u126 126),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2596 49),(R Z6978 u92 92),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3559,Z7740,Z3559,Z3559⟩⟩,⟨⟨(R u94 Z711 94),(R Z5105 u90 90),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R Z1892 u38 38),(R Z6204 u82 82),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2880 u40 40),(R Z7109 u92 92),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3832,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z749 79),Z5166,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z6304 u92 92),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u49 Z2921 49),Z7151,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z185,(R Z4379 u90 90),Z185,Z185⟩,⟨(R Z1150 u24 24),(R Z5540 u90 90),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R (R Z2212 u44 44) u47 47),Z6712,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u63 Z3126 63),(R Z7281 u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4802,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1393,(R Z5731 u126 126),Z1393,Z1393⟩,⟨(R u49 Z2511 49),Z6881,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3357,(R Z7600 u44 44),Z3357,Z3357⟩⟩,⟨⟨Z595,(R (R Z4972 u90 90) u106 106),Z595,Z595⟩,⟨(R u102 Z1757 102),Z5996,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2673 u20 20),(R Z7029 u44 44),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3616,Z7795,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3878,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u48 (R u15 Z767 15) 48),(R (R Z5430 u90 90) u126 126),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u104 Z2009 104),Z6444,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2978,(R Z7173 u82 82),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z227 65),(R Z4510 u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5570 u90 90) u106 106),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2277,Z6742,Z2277,Z2277⟩,⟨(R Z3200 u30 30),Z7356,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u65 Z452 65),Z4835,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1468 u30 30),(R Z5772 u106 106),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2530 113),(R Z6907 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3436,(R (R Z7647 u44 44) u92 92),Z3436,Z3436⟩⟩,⟨⟨(R u15 Z634 15),Z5002,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1822,Z6072,Z1822,Z1822⟩,⟨(R u113 Z2732 113),(R Z7049 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3666,(R Z7848 u44 44),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4032,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z917,(R Z5466 u106 106),Z917,Z917⟩,⟨Z2089,(R Z6552 u44 44),Z2089,Z2089⟩,⟨(R u127 Z3045 127),(R Z7219 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z302 15),Z4583,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1280,Z5614,Z1280,Z1280⟩,⟨(R Z2319 u47 47),(R Z6788 u44 44),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3258 127),(R Z7426 u92 92),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z506 u90 90),Z4865,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R (R u94 (R (R Z1552 u86 86) u90 90) 94) u126 126),(R Z5840 u106 106),(R (R u94 (R (R Z1552 u86 86) u90 90) 94) u126 126),(R (R u94 (R (R Z1552 u86 86) u90 90) 94) u126 126)⟩,⟨(R u49 Z2548 49),Z6943,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3496,(R Z7676 u92 92),Z3496,Z3496⟩⟩,⟨⟨(R Z694 u30 30),(R Z5050 u126 126),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1858,(R Z6152 u44 44),Z1858,Z1858⟩,⟨(R u63 Z2815 63),Z7080,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3721⟩⟩,⟨⟨⟨Z146,(R Z4314 u90 90),Z146,Z146⟩,⟨(R u22 Z1025 22),(R Z5511 u90 90),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2143,Z6624,Z2143,Z2143⟩,⟨(R Z3096 u44 44),(R Z7248 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z354,Z4740,Z354,Z354⟩,⟨(R Z1313 u30 30),(R Z5680 u106 106),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u48 Z2360 48),(R Z6828 u92 92),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R (R Z3316 u112 112) u126 126),(R Z7481 u44 44),(R (R Z3316 u112 112) u126 126),(R (R Z3316 u112 112) u126 126)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4914 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5890,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2621 113),Z6992,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3572,Z7758,Z3572,Z3572⟩⟩,⟨⟨(R u94 Z716 94),(R Z5113 u90 90),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u102 Z1899 102),(R Z6224 u82 82),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7114 u92 92),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3854,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u79 Z753 79),(R (R Z5177 u106 106) u126 126),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6328,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u113 Z2943 113),Z7161,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z194,(R Z4412 u90 90),Z194,Z194⟩,⟨(R u88 Z1156 88),(R Z5545 u90 90),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2219,(R Z6719 u92 92),Z2219,Z2219⟩,⟨(R u63 Z3140 63),(R (R Z7285 u44 44) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4811,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1400,(R Z5736 u106 106),Z1400,Z1400⟩,⟨(R u49 Z2516 49),Z6888,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3392,Z7611,Z3392,Z3392⟩⟩,⟨⟨Z606,(R Z4977 u90 90),Z606,Z606⟩,⟨Z1782,Z6016,Z1782,Z1782⟩,⟨Z2690,Z7033,Z2690,Z2690⟩,⟨Z3620,(R Z7833 u44 44),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u79 Z787 79),(R Z5442 u126 126),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z6460 u92 92),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨Z2989,(R Z7189 u82 82),Z2989,Z2989⟩⟩,⟨⟨(R u65 Z239 65),(R Z4526 u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5579 u90 90),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z6751 u82 82),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R u63 Z3234 63),Z7374,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z471,(R Z4842 u106 106),Z471,Z471⟩,⟨(R u94 Z1479 94),Z5786,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2534 113),(R Z6913 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3456,(R Z7651 u92 92),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z648 79),Z5010,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1846,Z6092,Z1846,Z1846⟩,⟨(R u113 Z2744 113),(R Z7056 u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3683,Z7852,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4048 u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z948 84),Z5486,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2104,Z6568,Z2104,Z2104⟩,⟨(R u127 Z3057 127),(R Z7224 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4653 u106 106),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1286 u90 90),(R Z5635 u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2340,Z6808,Z2340,Z2340⟩,⟨(R u63 Z3265 63),(R Z7431 u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4886 u106 106),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5846 u106 106) u126 126),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2568 113),Z6968,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3506,(R (R Z7680 u44 44) u92 92),Z3506,Z3506⟩⟩,⟨⟨Z702,(R Z5088 u90 90),Z702,Z702⟩,⟨(R u104 Z1862 104),Z6166,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u127 Z2846 127),Z7098,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3735⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4328,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1069,(R (R Z5520 u90 90) u126 126),Z1069,Z1069⟩,⟨Z2153,Z6664,Z2153,Z2153⟩,⟨Z3108,(R Z7254 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4749,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1350,(R (R Z5692 u106 106) u126 126),Z1350,Z1350⟩,⟨(R Z2373 u38 38),Z6847,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3320,Z7488,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z557 79),Z4953,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5930,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2632 113),Z6999,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3579,(R Z7762 u44 44),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z727 15),Z5125,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 Z1906 102),Z6244,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u88 Z2889 88),Z7128,(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3774⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30496 ok30496)
