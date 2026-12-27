import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s26422 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008913530995081268) (lf 57349) (lf 57349)) (node (lf 92487031301390908245950482) (lf 8265069182209072152622) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 68725987057755) (lf 97862910935090) (lf 68725987057755) (lf 68725987057755)) (node (lf 140754468946164) (lf 9002839861568947552294) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 1171595) (lf 1135030264486920288) (lf 1171595) (lf 1171595)) (node (lf 3825655861) (lf 9298059835337991585850) (lf 3825655861) (lf 3825655861)) (node (lf 7315693605) (lf 127556167467096) (lf 7315693605) (lf 7315693605)) (node (lf 3326229) (lf 127550597431356) (lf 3326229) (lf 3326229))) (node (node (lf 5972877321) (lf 927827290380107804) (lf 5972877321) (lf 5972877321)) (node (lf 12027736550504854519879) (lf 134153237332063) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 7449731119) (lf 909801896486076424) (lf 7449731119) (lf 7449731119)) (lf 3408207)) (node (node (lf 8191210140627507527822) (lf 100059853537320) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15034073288) (lf 81371108990996) (lf 15034073288) (lf 15034073288)) (node (lf 8121147447) (lf 990873289130475540) (lf 8121147447) (lf 8121147447)) (lf 3473789))) (node (node (node (lf 1597575) (lf 927843788759089210) (lf 1597575) (lf 1597575)) (node (lf 33538661834789) (lf 9297996781644673400884) (lf 33538661834789) (lf 33538661834789)) (node (lf 16980386013) (lf 1044936275599810616) (lf 16980386013) (lf 16980386013)) (node (lf 2105583) (lf 9002839868166017318962) (lf 2105583) (lf 2105583))) (node (node (lf 11745222795) (lf 119852807553040) (lf 11745222795) (lf 11745222795)) (node (lf 8120639529) (lf 981897974504865856) (lf 8120639529) (lf 8120639529)) (node (lf 15638257831) (lf 134153237332076) (lf 15638257831) (lf 15638257831)) (node (lf 3178789) (lf 1099005860212736104) (lf 3178789) (lf 3178789))) (node (node (lf 10537361555) (lf 9150395794262824747036) (lf 10537361555) (lf 10537361555)) (node (lf 8486430125394151096454) (lf 105012487749640) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175194345) (lf 990866690986934280) (lf 16175194345) (lf 16175194345)) (lf 3277145)) (node (node (lf 417827) (lf 113254932676648) (lf 417827) (lf 417827)) (node (lf 14832787605) (lf 108858027065380) (lf 14832787605) (lf 14832787605)) (node (lf 66528305946681) (lf 97860561813540) (lf 66528305946681) (lf 66528305946681)) (lf 113260637044752))) (node (node (node (lf 1105927) (lf 123158389325888) (lf 1105927) (lf 1105927)) (node (lf 93091568025198314593337364) (lf 9150512901047276126260) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 106390194929471084095537184) (lf 108864469663814) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658067521) (lf 990893079265771576) (lf 8658067521) (lf 8658067521))) (node (node (lf 10403094675) (lf 100059853537296) (lf 10403094675) (lf 10403094675)) (node (lf 137451705688218) (lf 1117024657037197376) (lf 137451705688218) (lf 137451705688218)) (node (lf 108807456308923179341512744) (lf 891787497707962376) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3309875)) (node (node (lf 10478164982626875818004) (lf 7600959364060951412764) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 15638012041) (lf 1044909887320743944) (lf 15638012041) (lf 15638012041)) (node (lf 16577880275) (lf 1044916484390027284) (lf 16577880275) (lf 16577880275)) (lf 3195235)) (node (node (lf 1035927981531652258) (lf 1080977167783411752) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 999917328870719638) (lf 134153237332004) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1121531563521933496) (lf 5906071588) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 1135014318951071772))) (node (node (node (lf 1140924421) (lf 981902377450422358) (lf 1140924421) (lf 1140924421)) (node (lf 93696104730989123407757334) (lf 900819985864589366) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1925351) (lf 1044957722653294666) (lf 1925351) (lf 1925351)) (node (lf 3195139) (lf 1044936275868319800) (lf 3195139) (lf 3195139))) (node (node (lf 12147925139) (lf 1008916274136809488) (lf 12147925139) (lf 12147925139)) (node (lf 516151) (lf 9150548944137946316878) (lf 516151) (lf 516151)) (node (lf 1117024664621449416) (lf 801715503818424328) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3522881)) (node (node (lf 188431) (lf 837765192095219752) (lf 188431) (lf 188431)) (node (lf 182526178721866) (lf 1004403881905946644) (lf 182526178721866) (lf 182526178721866)) (node (lf 16712114419) (lf 7453313349478921994260) (lf 16712114419) (lf 16712114419)) (lf 3506545)) (node (node (lf 10920940896786378440712) (lf 1135039055815114792) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 104576584825608357357961242) (lf 1044926379995160614) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250203) (lf 120953527566372) (lf 16846250203) (lf 16846250203)) (lf 131952334995496)))) (node (node (node (node (lf 90119) (lf 837769597188259894) (lf 90119) (lf 90119)) (node (lf 133602945179827) (lf 9298167915131978907694) (lf 133602945179827) (lf 133602945179827)) (node (lf 68725718605853) (lf 105015306715186) (lf 68725718605853) (lf 68725718605853)) (node (lf 140754468896988) (lf 1044926379995103270) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 13624369291) (lf 85764591550480) (lf 13624369291) (lf 13624369291)) (node (lf 66524816023607) (lf 9298167921729048674362) (lf 66524816023607) (lf 66524816023607)) (node (lf 16443580645) (lf 14966161496) (lf 16443580645) (lf 16443580645)) (node (lf 3522841) (lf 108858899628102) (lf 3522841) (lf 3522841))) (node (node (lf 5973155849) (lf 1080949679992406044) (lf 5973155849) (lf 5973155849)) (node (lf 12027736550504854511622) (lf 105012487553032) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16040943791) (lf 1044909887320457224) (lf 16040943791) (lf 16040943791)) (lf 3162451)) (node (node (lf 6509830173) (lf 1080963973643681832) (lf 6509830173) (lf 6509830173)) (node (lf 1728595) (lf 105014500835364) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 801731996492808228) (lf 16712130791) (lf 16712130791)) (lf 3383707))) (node (node (node (lf 1597587) (lf 1008913531397734458) (lf 1597587) (lf 1597587)) (node (lf 64324987412517) (lf 981883680853590068) (lf 64324987412517) (lf 64324987412517)) (node (lf 1135030266232520860) (lf 108858027065404) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056431) (lf 1098976173398392882) (lf 2056431) (lf 2056431))) (node (node (lf 13892968591) (lf 138546786926608) (lf 13892968591) (lf 13892968591)) (node (lf 136351858475188) (lf 1135020364117164096) (lf 136351858475188) (lf 136351858475188)) (node (lf 16577781927) (lf 6567707497755597504520) (lf 16577781927) (lf 16577781927)) (lf 3309861)) (node (node (lf 12550627475) (lf 7600896313666168111132) (lf 12550627475) (lf 12550627475)) (node (lf 5973286983) (lf 891787499385962504) (lf 5973286983) (lf 5973286983)) (node (lf 1974505) (lf 8560280116893024223240) (lf 1974505) (lf 1974505)) (lf 3490139)) (node (node (lf 10773348921001831055364) (lf 131948912050216) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14765670548) (lf 115461539381284) (lf 14765670548) (lf 14765670548)) (node (lf 113643749955258445145505848) (lf 1044932977064558628) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 123158389325840))) (node (node (node (lf 9597689991) (lf 136352529055808) (lf 9597689991) (lf 9597689991)) (node (lf 134702591025301) (lf 8855401024664405458996) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101304993) (lf 1044943972181205062) (lf 15101304993) (lf 15101304993)) (node (lf 8657969249) (lf 891813887195267128) (lf 8657969249) (lf 8657969249))) (node (node (lf 14161207443) (lf 1135009369000722448) (lf 14161207443) (lf 14161207443)) (node (lf 33539064504349) (lf 8043744296414825070664) (lf 33539064504349) (lf 33539064504349)) (node (lf 136905372803303) (lf 1044909887320260616) (lf 136905372803303) (lf 136905372803303)) (lf 3408183)) (node (node (lf 10537361557) (lf 9150485866255372320796) (lf 10537361557) (lf 10537361557)) (node (lf 7181393995) (lf 1098953083654496264) (lf 7181393995) (lf 7181393995)) (node (lf 16309182643) (lf 747678906030800916) (lf 16309182643) (lf 16309182643)) (lf 3178857)) (node (node (lf 31338833174565) (lf 1008923970718318632) (lf 31338833174565) (lf 31338833174565)) (node (lf 66526963769431) (lf 860285396503117862) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389615731) (lf 134148203708452) (lf 8389615731) (lf 8389615731)) (lf 4295295011))) (node (node (node (lf 4899282953) (lf 1117010366271782998) (lf 4899282953) (lf 4899282953)) (node (lf 101717107859607) (lf 1135007169977516086) (lf 101717107859607) (lf 101717107859607)) (node (lf 1990891) (lf 1099000918181838922) (lf 1990891) (lf 1990891)) (node (lf 3318163) (lf 111056580591676) (lf 3318163) (lf 3318163))) (node (node (lf 810733704834072708) (lf 1008923970718318608) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564847) (lf 9150566962934502342742) (lf 1564847) (lf 1564847)) (node (lf 7181262891) (lf 7748434226463977652232) (lf 7181262891) (lf 7181262891)) (lf 3260741)) (node (node (lf 1319055) (lf 1116988373152940072) (lf 1319055) (lf 1319055)) (node (lf 12322920488879339913230) (lf 891794096455729172) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104933028069) (lf 828743702544842772) (lf 139104933028069) (lf 139104933028069)) (lf 3277173)) (node (node (lf 10994736881380117200906) (lf 7600869301964008489006) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 121510733439131) (lf 1098969576328912934) (lf 121510733439131) (lf 121510733439131)) (node (lf 2072701) (lf 134148204101668) (lf 2072701) (lf 2072701)) (lf 107214061174830)))) (node (node (node (node (lf 1106053) (lf 900819991971561526) (lf 1106053) (lf 1106053)) (node (lf 8929043885775664726162) (lf 9150404814656219037748) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8389369885) (lf 1099000916571226162) (lf 8389369885) (lf 8389369885)) (node (lf 1056863) (lf 9003056034351061729318) (lf 1056863) (lf 1056863))) (node (node (lf 1171471) (lf 900805692213133328) (lf 1171471) (lf 1171471)) (node (lf 4362543157) (lf 927851479636181056) (lf 4362543157) (lf 4362543157)) (node (lf 7047274567) (lf 120953527591004) (lf 7047274567) (lf 7047274567)) (node (lf 3473693) (lf 1044946171204403274) (lf 3473693) (lf 3473693))) (node (node (lf 10330573028832359645192) (lf 6715425576528734748700) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 127008023060679) (lf 747672311309844488) (lf 127008023060679) (lf 127008023060679)) (node (lf 8855513644349823500462) (lf 8560181037701221892104) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3342675)) (node (node (lf 4362346513) (lf 900822184887795752) (lf 4362346513) (lf 4362346513)) (node (lf 1522279352254488594) (lf 97862910623780) (lf 1522279352254488594) (lf 1522279352254488594)) (node (lf 16577880247) (lf 91265370996772) (lf 16577880247) (lf 16577880247)) (lf 95668450738192))) (node (node (node (lf 2483101701) (lf 109964249595968) (lf 2483101701) (lf 2483101701)) (node (lf 64325524332597) (lf 1135006070465888308) (lf 64325524332597) (lf 64325524332597)) (node (lf 778319) (lf 127556167467068) (lf 778319) (lf 778319)) (node (lf 2023647) (lf 1098976173398622258) (lf 2023647) (lf 2023647))) (node (node (lf 149535729000462) (lf 900818886352863248) (lf 149535729000462) (lf 149535729000462)) (node (lf 33539064487979) (lf 1135024762163740736) (lf 33539064487979) (lf 33539064487979)) (node (lf 66528037642343) (lf 8559955857719852957704) (lf 66528037642343) (lf 66528037642343)) (lf 3309863)) (node (node (lf 14698373275) (lf 9297996768450533867548) (lf 14698373275) (lf 14698373275)) (node (lf 48933166964745) (lf 945860934235734024) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852679219) (lf 1098953083654602760) (lf 7852679219) (lf 7852679219)) (lf 3375457)) (node (node (lf 30239724216359) (lf 963880277192015912) (lf 30239724216359) (lf 30239724216359)) (node (lf 1761367) (lf 6376063012) (lf 1761367) (lf 1761367)) (node (lf 136905775456441) (lf 909828284765110308) (lf 136905775456441) (lf 136905775456441)) (lf 138549404860432))) (node (node (node (lf 11208351879) (lf 1117002671837872200) (lf 11208351879) (lf 11208351879)) (node (lf 1098979476296319124) (lf 9150566944242804670516) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 942183) (lf 945866978798223434) (lf 942183) (lf 942183)) (node (lf 17249050865) (lf 909828287046959160) (lf 17249050865) (lf 17249050865))) (node (node (lf 7748434236364146507923) (lf 119852807749648) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723839311925) (lf 8265123239698251857992) (lf 68723839311925) (lf 68723839311925)) (node (lf 132506789388489) (lf 6789149491433807593480) (lf 132506789388489) (lf 132506789388489)) (lf 3391803)) (node (node (lf 121506840682645) (lf 8265123215508996046876) (lf 121506840682645) (lf 121506840682645)) (node (lf 1053962173398212802) (lf 860278798225293332) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 68727597867061) (lf 801722101559345172) (lf 68727597867061) (lf 68727597867061)) (lf 3244397)) (node (node (lf 57728185999399) (lf 1008926169741606952) (lf 57728185999399) (lf 57728185999399)) (node (lf 8120901719) (lf 1004411579695415334) (lf 8120901719) (lf 8120901719)) (node (lf 8255266907) (lf 990902974870536228) (lf 8255266907) (lf 8255266907)) (lf 109964249595944))) (node (node (node (lf 109960357789828) (lf 1008926176385433690) (lf 109960357789828) (lf 109960357789828)) (node (lf 135801968418967) (lf 927843783054721082) (lf 135801968418967) (lf 135801968418967)) (node (lf 8929278100447367282850) (lf 1044950575089516626) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408145) (lf 1044950569250865212) (lf 3408145) (lf 3408145))) (node (node (lf 5838921751) (lf 1117015860944044048) (lf 5838921751) (lf 5838921751)) (node (lf 11806492703664705601568) (lf 9150666042126304673878) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7584194667) (lf 7453313342881852227592) (lf 7584194667) (lf 7584194667)) (lf 3211591)) (node (node (lf 1269903) (lf 98960341893160) (lf 1269903) (lf 1269903)) (node (lf 16040714439) (lf 945837291984273428) (lf 16040714439) (lf 16040714439)) (node (lf 16712114357) (lf 1044916484390223892) (lf 16712114357) (lf 16712114357)) (lf 3424633)) (node (node (lf 11745419407) (lf 9150404811357684154414) (lf 11745419407) (lf 11745419407)) (node (lf 138003407855819) (lf 127556167467050) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672658419804) (lf 7453286337776762372134) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 1116999921649516590)))) (node (node (node (node (lf 1597573) (lf 1116999922186387510) (lf 1597573) (lf 1597573)) (node (lf 33538930286643) (lf 7600896326860307644468) (lf 33538930286643) (lf 33538930286643)) (node (lf 123709890977949) (lf 909828286174543928) (lf 123709890977949) (lf 123709890977949)) (node (lf 909375) (lf 828760191998033970) (lf 909375) (lf 909375))) (node (node (lf 5301739535) (lf 4295294992) (lf 5301739535) (lf 5301739535)) (node (lf 8120639541) (lf 1080973869248479296) (lf 8120639541) (lf 8120639541)) (node (lf 6912794663) (lf 127556167499880) (lf 6912794663) (lf 6912794663)) (node (lf 3440927) (lf 120953527566424) (lf 3440927) (lf 3440927))) (node (node (lf 3959660571) (lf 7600869292068403839004) (lf 3959660571) (lf 3959660571)) (node (lf 118211393151111) (lf 801715506838388744) (lf 118211393151111) (lf 118211393151111)) (node (lf 1657386792662171752) (lf 8560199052099731406856) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3473751)) (node (node (lf 15033704604) (lf 1080966172666970152) (lf 15033704604) (lf 15033704604)) (node (lf 16309248211) (lf 122607894986788) (lf 16309248211) (lf 16309248211)) (node (lf 9150697582724241866934) (lf 1098969576328445988) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 102265520603152))) (node (node (node (lf 303109) (lf 117660831105088) (lf 303109) (lf 303109)) (node (lf 33538661720085) (lf 9150485879449511854132) (lf 33538661720085) (lf 33538661720085)) (node (lf 1827023) (lf 134155384815676) (lf 1827023) (lf 1827023)) (node (lf 2105473) (lf 891813885987225656) (lf 2105473) (lf 2105473))) (node (node (lf 3422724115) (lf 1008905279020367888) (lf 3422724115) (lf 3422724115)) (node (lf 94905178124558541550665754) (lf 1135026961187029056) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 62129453998121) (lf 74769609555976) (lf 62129453998121) (lf 62129453998121)) (lf 3359023)) (node (node (lf 51131384569883) (lf 1008892084880932892) (lf 51131384569883) (lf 51131384569883)) (node (lf 7047028745) (lf 122604674023432) (lf 7047028745) (lf 7047028745)) (node (lf 16577896691) (lf 81367887282196) (lf 16577896691) (lf 16577896691)) (lf 3490145)) (node (node (lf 100617059360903) (lf 1117002666804314152) (lf 100617059360903) (lf 100617059360903)) (node (lf 135804116164807) (lf 127556167467044) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956185273) (lf 101162317971492) (lf 141303956185273) (lf 141303956185273)) (lf 963877533110681628))) (node (node (node (lf 13356032135) (lf 1008919579315667022) (lf 13356032135) (lf 13356032135)) (node (lf 31339772796967) (lf 9150666023434607001652) (lf 31339772796967) (lf 31339772796967)) (node (lf 1925349) (lf 990902975072010314) (lf 1925349) (lf 1925349)) (node (lf 17248952545) (lf 101162318233656) (lf 17248952545) (lf 17248952545))) (node (node (lf 3557007381) (lf 138546787123216) (lf 3557007381) (lf 3557007381)) (node (lf 11658900734477227950108) (lf 9298239987019668127816) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1117024664621465828) (lf 8117315064743311228936) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3408193)) (node (node (lf 270359) (lf 9150666010240467468316) (lf 270359) (lf 270359)) (node (lf 761931) (lf 801722103908155412) (lf 761931) (lf 761931)) (node (lf 13724918087124272316468) (lf 801722104780570644) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3375473)) (node (node (lf 57727112224777) (lf 1080987063388209192) (lf 57727112224777) (lf 57727112224777)) (node (lf 8120901705) (lf 91265841168422) (lf 8120901705) (lf 8120901705)) (node (lf 16980599003) (lf 120952453791780) (lf 16980599003) (lf 16980599003)) (lf 119857706909736))) (node (node (node (lf 2885804043) (lf 1080987068958376032) (lf 2885804043) (lf 2885804043)) (node (lf 9076653869361651925142) (lf 1116994970222854202) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 860261) (lf 1098993765584724050) (lf 860261) (lf 860261)) (node (lf 3522833) (lf 134148203937852) (lf 3522833) (lf 3522833))) (node (node (lf 14429642887) (lf 819740897712603164) (lf 14429642887) (lf 14429642887)) (node (lf 1728707) (lf 9298276029010826690656) (lf 1728707) (lf 1728707)) (node (lf 7584211051) (lf 8560117987306438590472) (lf 7584211051) (lf 7584211051)) (lf 3162443)) (node (node (lf 1564823) (lf 1008905279020367912) (lf 1564823) (lf 1564823)) (node (lf 16174932169) (lf 990873288258060308) (lf 16174932169) (lf 16174932169)) (node (lf 16443547829) (lf 8560199058696801173524) (lf 16443547829) (lf 16443547829)) (lf 3187075)) (node (node (lf 1966254) (lf 1116988373153087534) (lf 1966254) (lf 1966254)) (node (lf 9224371956933029609626) (lf 122607492366386) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792886373586534460) (lf 828753596807315494) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 98966985769012))))) (node (node (node (node (node (lf 90117) (lf 1116991674574110772) (lf 90117) (lf 90117)) (node (lf 92487031319405306755432466) (lf 8265105211006091182126) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 53332555816989) (lf 990896933328093234) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153060609606975708) (lf 1044926379994873894) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1269899) (lf 1117024662070427760) (lf 1269899) (lf 1269899)) (node (lf 66524279136309) (lf 9298086856935755857978) (lf 66524279136309) (lf 66524279136309)) (node (lf 958565) (lf 127550328922200) (lf 958565) (lf 958565)) (node (lf 3375385) (lf 1099005860212703292) (lf 3375385) (lf 3375385))) (node (node (lf 3825377289) (lf 963856087935942684) (lf 3825377289) (lf 3825377289)) (node (lf 12027664488512367419398) (lf 860268901815189512) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 16175194347) (lf 945830694041911304) (lf 16175194347) (lf 16175194347)) (lf 3457359)) (node (node (lf 270365) (lf 900819985864507432) (lf 270365) (lf 270365)) (node (lf 16107815112) (lf 122605479493652) (lf 16107815112) (lf 16107815112)) (node (lf 7986798679) (lf 9003056024455457079316) (lf 7986798679) (lf 7986798679)) (lf 3506557))) (node (node (node (lf 1204363) (lf 963872585778118714) (lf 1204363) (lf 1204363)) (node (lf 33538661834773) (lf 900818886352961588) (lf 33538661834773) (lf 33538661834773)) (node (lf 15101304989) (lf 1098983324787834936) (lf 15101304989) (lf 15101304989)) (node (lf 2105567) (lf 97862440943666) (lf 2105567) (lf 2105567))) (node (node (lf 13892706443) (lf 123151745089552) (lf 13892706443) (lf 13892706443)) (node (lf 136901614297269) (lf 1008919572671742016) (lf 136901614297269) (lf 136901614297269)) (node (lf 16040911047) (lf 134148204101727) (lf 16040911047) (lf 16040911047)) (lf 3195173)) (node (node (lf 10537361547) (lf 9297969746852769595420) (lf 10537361547) (lf 10537361547)) (node (lf 8486466154191170060422) (lf 74773166522376) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1974511) (lf 1044909887320686600) (lf 1974511) (lf 1974511)) (lf 3359067)) (node (node (lf 1368227) (lf 117653516058664) (lf 1368227) (lf 1368227)) (node (lf 16443400341) (lf 122608834625572) (lf 16443400341) (lf 16443400341)) (node (lf 66527500640313) (lf 909824986230177828) (lf 66527500640313) (lf 66527500640313)) (lf 113262784528400))) (node (node (node (lf 2617319431) (lf 131952334995520) (lf 2617319431) (lf 2617319431)) (node (lf 101716973740181) (lf 9298086853637220974644) (lf 101716973740181) (lf 101716973740181)) (node (lf 12987084341976450695200) (lf 108858027212870) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658034801) (lf 1044936275599523896) (lf 8658034801) (lf 8658034801))) (node (node (lf 12013707411) (lf 1116992771199516688) (lf 12013707411) (lf 12013707411)) (node (lf 35738222026805) (lf 1135039055815114816) (lf 35738222026805) (lf 35738222026805)) (node (lf 108807751456828358694338600) (lf 909801896485879816) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3326259)) (node (node (lf 85837127663781805736280084) (lf 7896107269240841109532) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 127556839325832) (lf 105012488142856) (lf 127556839325832) (lf 127556839325832)) (node (lf 16577880243) (lf 81371108507668) (lf 16577880243) (lf 16577880243)) (lf 3260771)) (node (node (lf 1035923583015338118) (lf 1117005965339246632) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1108007568553951382) (lf 134148203995172) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153058410315186360) (lf 120952453562404) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 95668450738216))) (node (node (node (lf 2751602697) (lf 981902379597906006) (lf 2751602697) (lf 2751602697)) (node (lf 101717107957927) (lf 1008906378532094006) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990887) (lf 111057922941002) (lf 1990887) (lf 1990887)) (node (lf 3219847) (lf 1098979471933669432) (lf 3219847) (lf 3219847))) (node (node (lf 10537312389) (lf 1080973869248479248) (lf 10537312389) (lf 10537312389)) (node (lf 516143) (lf 9298167932724164952142) (lf 516143) (lf 516143)) (node (lf 1925227) (lf 1044909887320309768) (lf 1925227) (lf 1925227)) (lf 3547567)) (node (node (lf 86441664369572614215221262) (lf 95661806960680) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1695823) (lf 105013293056020) (lf 1695823) (lf 1695823)) (node (lf 16980549875) (lf 828743701202665492) (lf 16980549875) (lf 16980549875)) (lf 3539313)) (node (node (lf 10920940896786378424328) (lf 1135043453861691432) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 104576584825608357357895706) (lf 105014501408806) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250171) (lf 1098999263142838308) (lf 16846250171) (lf 16846250171)) (lf 131954482479144)))) (node (node (node (node (lf 155655) (lf 878304194132918326) (lf 155655) (lf 155655)) (node (lf 102816619585683) (lf 6863008549512073887796) (lf 102816619585683) (lf 102816619585683)) (node (lf 8389402717) (lf 1098976173398417458) (lf 8389402717) (lf 8389402717)) (node (lf 1056891) (lf 91266713583654) (lf 1056891) (lf 1056891))) (node (node (lf 1286283) (lf 810733698323546128) (lf 1286283) (lf 1286283)) (node (lf 3825655849) (lf 9150666026733141884986) (lf 3825655849) (lf 3825655849)) (node (lf 16376463589) (lf 134153237332056) (lf 16376463589) (lf 16376463589)) (node (lf 3375389) (lf 990900776921169990) (lf 3375389) (lf 3375389))) (node (node (lf 10330428900450144256008) (lf 1116978477548240924) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 118211393167559) (lf 74773166325768) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040911055) (lf 74774038937608) (lf 16040911055) (lf 16040911055)) (lf 3195219)) (node (node (lf 270353) (lf 1116992771199516712) (lf 270353) (lf 270353)) (node (lf 1522279352254513235) (lf 122606686879780) (lf 1522279352254513235) (lf 1522279352254513235)) (node (lf 16712130775) (lf 828753594659684388) (lf 16712130775) (lf 16712130775)) (lf 3506559))) (node (node (node (lf 7158066364012550996100) (lf 1080966176089964602) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 64324987412501) (lf 1008905279020466228) (lf 64324987412501) (lf 64324987412501)) (node (lf 794719) (lf 12818513980) (lf 794719) (lf 794719)) (node (lf 2056415) (lf 9002902918560800620594) (lf 2056415) (lf 2056415))) (node (node (lf 927837190347636870) (lf 900815587817930768) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 16644513974) (lf 1008923970718318656) (lf 16644513974) (lf 16644513974)) (node (lf 15503777959) (lf 6789068426640514777096) (lf 15503777959) (lf 15503777959)) (lf 3326245)) (node (node (lf 14698111123) (lf 8264979100320919928860) (lf 14698111123) (lf 14698111123)) (node (lf 7047028807) (lf 1004411577682149384) (lf 7047028807) (lf 7047028807)) (node (lf 2105585) (lf 990866692060708872) (lf 2105585) (lf 2105585)) (lf 3539291)) (node (node (lf 88255274414891845003001860) (lf 136347495432232) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 134155184259220) (lf 115455096930340) (lf 134155184259220) (lf 134155184259220)) (node (lf 113643749955257345633878072) (lf 97863783039012) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 131952334995472))) (node (node (node (lf 10134560903) (lf 138549404860480) (lf 10134560903) (lf 10134560903)) (node (lf 101167217918100) (lf 9150548929844295155764) (lf 101167217918100) (lf 101167217918100)) (node (lf 1153045214564941984) (lf 108864469827654) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8657969217) (lf 8560181064089500958776) (lf 8657969217) (lf 8657969217))) (node (node (lf 12013756563) (lf 109955995140112) (lf 12013756563) (lf 12013756563)) (node (lf 68723570860085) (lf 8265105225299742343240) (lf 68723570860085) (lf 68723570860085)) (node (lf 132506789404873) (lf 74774038741000) (lf 132506789404873) (lf 132506789404873)) (lf 3424567)) (node (node (lf 121506572230805) (lf 9298059818845317169180) (lf 121506572230805) (lf 121506572230805)) (node (lf 12175328519692063694858) (lf 105013292859412) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 9224480056519836713138) (lf 8560036929110215540756) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3211625)) (node (node (lf 22542605918217) (lf 1080981565829988392) (lf 22542605918217) (lf 22542605918217)) (node (lf 6510288983) (lf 860288695038050342) (lf 6510288983) (lf 6510288983)) (node (lf 8389615707) (lf 1044943972181000228) (lf 8389615707) (lf 8389615707)) (lf 10939269160))) (node (node (node (lf 79791760605864921497911300) (lf 1117010368419266646) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 135802102669479) (lf 8265042165009354391606) (lf 135802102669479) (lf 135802102669479)) (node (lf 1925283) (lf 115461539430482) (lf 1925283) (lf 1925283)) (node (lf 3211529) (lf 990902974870536252) (lf 3211529) (lf 3211529))) (node (node (lf 1237015) (lf 1117010363385823248) (lf 1237015) (lf 1237015)) (node (lf 11806208975238779568160) (lf 8855446079352376918102) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040943819) (lf 9002812823478508863496) (lf 16040943819) (lf 16040943819)) (lf 3293509)) (node (node (lf 1564833) (lf 1135002771930857512) (lf 1564833) (lf 1564833)) (node (lf 13893198023) (lf 909808494965243924) (lf 13893198023) (lf 13893198023)) (node (lf 16980582645) (lf 9002839851673342902292) (lf 16980582645) (lf 16980582645)) (lf 3309941)) (node (node (lf 1433647) (lf 8264952088618760306734) (lf 1433647) (lf 1433647)) (node (lf 138003542139083) (lf 108864469516330) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329366077) (lf 909818389160345638) (lf 68727329366077) (lf 68727329366077)) (lf 981880387217866798)))) (node (node (node (node (lf 1138821) (lf 1008906383028650038) (lf 1138821) (lf 1138821)) (node (lf 8929061900174174208146) (lf 9297978767246163886132) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12839492374438441861148) (lf 105015708975160) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1056831) (lf 1098969576329019430) (lf 1056831) (lf 1056831))) (node (node (lf 1140973579) (lf 1008892084880637968) (lf 1140973579) (lf 1140973579)) (node (lf 66524816023605) (lf 963880277192015936) (lf 66524816023605) (lf 66524816023605)) (node (lf 7047274535) (lf 122610311331932) (lf 7047274535) (lf 7047274535)) (node (lf 3490077) (lf 111057922883658) (lf 3490077) (lf 3490077))) (node (node (lf 10330573028833030750216) (lf 6862999529118679597084) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 118210990497927) (lf 1004393985495842824) (lf 118210990497927) (lf 118210990497927)) (node (lf 1974385) (lf 891787500258377736) (lf 1974385) (lf 1974385)) (lf 3359063)) (node (node (lf 6509830161) (lf 927843783054671912) (lf 6509830161) (lf 6509830161)) (node (lf 14698602707) (lf 122607492284452) (lf 14698602707) (lf 14698602707)) (node (lf 16577781975) (lf 990883183660941348) (lf 16577781975) (lf 16577781975)) (lf 107214061027344))) (node (node (node (lf 73733) (lf 113260637044800) (lf 73733) (lf 73733)) (node (lf 31339638464533) (lf 7896107282434980642868) (lf 31339638464533) (lf 31339638464533)) (node (lf 1843423) (lf 7248535612) (lf 1843423) (lf 1843423)) (node (lf 2023615) (lf 9003001997752602951730) (lf 2023615) (lf 2023615))) (node (node (lf 1224996691971784712) (lf 927840484519739408) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 33539064487963) (lf 1008926169741606976) (lf 33539064487963) (lf 33539064487963)) (node (lf 66528037642341) (lf 666607518889443336) (lf 66528037642341) (lf 66528037642341)) (lf 3424553)) (node (node (lf 8043618171440365453450) (lf 900805692213428252) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 57729259986953) (lf 945830694914506760) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986896947) (lf 747678904554389524) (lf 7986896947) (lf 7986896947)) (lf 3408225)) (node (node (lf 30239724199943) (lf 981894675969933352) (lf 30239724199943) (lf 30239724199943)) (node (lf 48934106587207) (lf 14965997604) (lf 48934106587207) (lf 48934106587207)) (node (lf 141303956283625) (lf 101160975794212) (lf 141303956283625) (lf 141303956283625)) (lf 89620666974236))) (node (node (node (lf 13355835527) (lf 1135017068199903304) (lf 13355835527) (lf 13355835527)) (node (lf 134152566751380) (lf 8855446060660679245876) (lf 134152566751380) (lf 134152566751380)) (node (lf 942187) (lf 111063492919370) (lf 942187) (lf 942187)) (node (lf 17249050849) (lf 945857082723811384) (lf 17249050849) (lf 17249050849))) (node (node (lf 1220629) (lf 123151745286160) (lf 1220629) (lf 1220629)) (node (lf 68723839311901) (lf 9150593976835685220424) (lf 68723839311901) (lf 68723839311901)) (node (lf 136904835899593) (lf 747672308961034248) (lf 136904835899593) (lf 136904835899593)) (lf 3277117)) (node (node (lf 14832378013) (lf 9298140883638609985564) (lf 14832378013) (lf 14832378013)) (node (lf 981897982089117834) (lf 747678908379611156) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 68727329300533) (lf 7453286327881157722132) (lf 68727329300533) (lf 68727329300533)) (lf 3260781)) (node (node (lf 57727112241161) (lf 1080983764853276712) (lf 57727112241161) (lf 57727112241161)) (node (lf 66526963769417) (lf 1004413778718703654) (lf 66526963769417) (lf 66526963769417)) (node (lf 8255135803) (lf 1044946171204288548) (lf 8255135803) (lf 8255135803)) (lf 113260637044776))) (node (node (node (lf 13422895238) (lf 1117012567442522202) (lf 13422895238) (lf 13422895238)) (node (lf 135801968320663) (lf 981886979388473402) (lf 135801968320663) (lf 135801968320663)) (node (lf 1876069) (lf 1044950569250971730) (lf 1876069) (lf 1876069)) (node (lf 3440913) (lf 120952453791804) (lf 3440913) (lf 3440913))) (node (node (lf 12282159251) (lf 1135030259721961488) (lf 12282159251) (lf 12282159251)) (node (lf 11806492703664705568800) (lf 9298276023513268551766) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8389533805) (lf 7748461248061741924360) (lf 8389533805) (lf 8389533805)) (lf 3260743)) (node (node (lf 1564827) (lf 900818886352863272) (lf 1564827) (lf 1564827)) (node (lf 13893165199) (lf 1004418175557320724) (lf 13893165199) (lf 13893165199)) (node (lf 16980549861) (lf 81371108704276) (lf 16980549861) (lf 16980549861)) (lf 3449251)) (node (node (lf 16040452263) (lf 837765192497971246) (lf 16040452263) (lf 16040452263)) (node (lf 9224371956933029675210) (lf 134153237332010) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658419772) (lf 801732000385220646) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 1135002774548742190)))) (node (node (node (node (lf 1138823) (lf 102258876825635) (lf 1138823) (lf 1138823)) (node (lf 31339638579237) (lf 8264979113515059462196) (lf 31339638579237) (lf 31339638579237)) (node (lf 16980353243) (lf 105015709204536) (lf 16980353243) (lf 16980353243)) (node (lf 115457138689183988937637950) (lf 828760193877082162) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3154239499) (lf 109955994943504) (lf 3154239499) (lf 3154239499)) (node (lf 4362543145) (lf 1117002666804314176) (lf 4362543145) (lf 4362543145)) (node (lf 16040927463) (lf 127550597431391) (lf 16040927463) (lf 16040927463)) (node (lf 3473695) (lf 127550597431384) (lf 3473695) (lf 3473695))) (node (node (lf 6107144219) (lf 8043591149838238384156) (lf 6107144219) (lf 6107144219)) (node (lf 127007486173319) (lf 860288693024784392) (lf 127007486173319) (lf 127007486173319)) (node (lf 1657395039200723052) (lf 945830694444744712) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3490135)) (node (node (lf 303139) (lf 1116994970222805032) (lf 303139) (lf 303139)) (node (lf 14698569875) (lf 12818284580) (lf 14698569875) (lf 14698569875)) (node (lf 2039929) (lf 5905924132) (lf 2039929) (lf 2039929)) (lf 10939269136))) (node (node (node (lf 1122437) (lf 119857706909760) (lf 1122437) (lf 1122437)) (node (lf 64325524299813) (lf 9298059832039456702516) (lf 64325524299813) (lf 64325524299813)) (node (lf 1843297) (lf 909835982755938374) (lf 1843297) (lf 1843297)) (node (lf 8658067577) (lf 909828284765143096) (lf 8658067577) (lf 8658067577))) (node (node (lf 5570207763) (lf 1080962874132037648) (lf 5570207763) (lf 5570207763)) (node (lf 104466155454618) (lf 1080987063388209216) (lf 104466155454618) (lf 104466155454618)) (node (lf 66527500509225) (lf 801715503818375176) (lf 66527500509225) (lf 66527500509225)) (lf 3506479)) (node (node (lf 33537319477269) (lf 1080949679992602652) (lf 33537319477269) (lf 33537319477269)) (node (lf 57730333745161) (lf 990896930509520904) (lf 57730333745161) (lf 57730333745161)) (node (lf 16846332147) (lf 909808493555646484) (lf 16846332147) (lf 16846332147)) (lf 3514795)) (node (node (lf 127005875364007) (lf 1135017065582231592) (lf 127005875364007) (lf 127005875364007)) (node (lf 118211661586583) (lf 127550328922148) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410315284712) (lf 1098979471933243428) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 981891931620196380))) (node (node (node (lf 7305658333200028598407) (lf 1080977171206242382) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 65424767508519) (lf 9298239976024551850036) (lf 65424767508519) (lf 65424767508519)) (node (lf 1990885) (lf 1004423676739420234) (lf 1990885) (lf 1990885)) (node (lf 1157563659344281824) (lf 1098979471933505592) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 10182836931262867980292) (lf 927851479636181008) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1564735) (lf 9298276015816687157320) (lf 1564735) (lf 1564735)) (node (lf 1080992019110461640) (lf 8560036922513145774088) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3440961)) (node (node (lf 270351) (lf 9298239962830412316700) (lf 270351) (lf 270351)) (node (lf 893003) (lf 1004400583371014164) (lf 893003) (lf 893003)) (node (lf 13724936101522781798452) (lf 9002812830075578630164) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3408241)) (node (node (lf 57728185999369) (lf 1117015860944044072) (lf 57728185999369) (lf 57728185999369)) (node (lf 12691900407449987498056) (lf 990896932522786854) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16980598971) (lf 127550328864804) (lf 16980598971) (lf 16980598971)) (lf 123151745089571))) (node (node (node (lf 5033287691) (lf 1117015863829921888) (lf 5033287691) (lf 5033287691)) (node (lf 9076653869361651826838) (lf 1135009369000771642) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7047258149) (lf 1099000918718709842) (lf 7047258149) (lf 7047258149)) (node (lf 3195157) (lf 1044956066809086012) (lf 3195157) (lf 3195157))) (node (node (lf 14429905047) (lf 837755296490520604) (lf 14429905047) (lf 14429905047)) (node (lf 178127595175940) (lf 9298276037806919712880) (lf 178127595175940) (lf 178127595175940)) (node (lf 7584211047) (lf 828737105475076104) (lf 7584211047) (lf 7584211047)) (lf 3391821)) (node (node (lf 1826967) (lf 1080962874132037672) (lf 1826967) (lf 1826967)) (node (lf 16175079631) (lf 1044940126843371540) (lf 16175079631) (lf 16175079631)) (node (lf 9298276040563618513076) (lf 909808495837659156) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3219847)) (node (node (lf 1466419) (lf 1135002771931004974) (lf 1466419) (lf 1466419)) (node (lf 9224371956382669815962) (lf 891817741525762098) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067245789) (lf 8117396146029278461990) (lf 139105067245789) (lf 139105067245789)) (lf 107214463828020))))) (node (node (node (node (node (lf 155653) (lf 1116999922052169780) (lf 155653) (lf 155653)) (node (lf 102816619602099) (lf 9150548926545760272430) (lf 102816619602099) (lf 102816619602099)) (node (lf 8389369947) (lf 1044940128856637490) (lf 8389369947) (lf 8389369947)) (node (lf 140754468946140) (lf 91266713354278) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 1663115) (lf 1135039058432458864) (lf 1663115) (lf 1663115)) (node (lf 35737953558569) (lf 9150548933142830039098) (lf 35737953558569) (lf 35737953558569)) (node (lf 7852564517) (lf 12818677848) (lf 7852564517) (lf 7852564517)) (node (lf 3424537) (lf 134148204101692) (lf 3424537) (lf 3424537))) (node (node (lf 5972860937) (lf 981870486713860124) (lf 5972860937) (lf 5972860937)) (node (lf 12027736546106405347334) (lf 666607518017028104) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16175194343) (lf 74772696760328) (lf 16175194343) (lf 16175194343)) (lf 3490127)) (node (node (lf 2214830097) (lf 981884780365135912) (lf 2214830097) (lf 2214830097)) (node (lf 16107962574) (lf 1098983322371915796) (lf 16107962574) (lf 16107962574)) (node (lf 7986667575) (lf 1098959680724369428) (lf 7986667575) (lf 7986667575)) (lf 3539325))) (node (node (node (lf 1335435) (lf 981886984287633466) (lf 1335435) (lf 1335435)) (node (lf 64325524299827) (lf 927840484519837748) (lf 64325524299827) (lf 64325524299827)) (node (lf 139103322218653) (lf 1098979471933562936) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105535) (lf 990889780730888242) (lf 2105535) (lf 2105535))) (node (node (lf 11745222791) (lf 131948911853584) (lf 11745222791) (lf 11745222791)) (node (lf 12416630964) (lf 1080977167783411776) (lf 12416630964) (lf 12416630964)) (node (lf 16040911015) (lf 666607514057605128) (lf 16040911015) (lf 16040911015)) (lf 3227941)) (node (node (lf 12550643867) (lf 837755296893321244) (lf 12550643867) (lf 12550643867)) (node (lf 8486466157489704943750) (lf 122604673794056) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 17248952553) (lf 74774039166984) (lf 17248952553) (lf 17248952553)) (lf 3391835)) (node (node (lf 1466531) (lf 119852807749672) (lf 1466531) (lf 1466531)) (node (lf 16443482261) (lf 111063492804644) (lf 16443482261) (lf 16443482261)) (node (lf 113643749955258445950812216) (lf 97862440861732) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 119857706909712))) (node (node (node (lf 4764803079) (lf 131954482479168) (lf 4764803079) (lf 4764803079)) (node (lf 134702591025331) (lf 8043744285419708792884) (lf 134702591025331) (lf 134702591025331)) (node (lf 12987084341976450662432) (lf 990900776048754758) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8658034785) (lf 101162318004280) (lf 8658034785) (lf 8658034785))) (node (node (lf 14161191059) (lf 102258876825616) (lf 14161191059) (lf 14161191059)) (node (lf 35738222026781) (lf 1135043453861691456) (lf 35738222026781) (lf 35738222026781)) (node (lf 108807751488355205487591464) (lf 74772696563720) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3391797)) (node (node (lf 10478164998020239958042) (lf 8265042150715703230492) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1663051) (lf 74774039224328) (lf 1663051) (lf 1663051)) (node (lf 16846315731) (lf 1098959680723779604) (lf 16846315731) (lf 16846315731)) (lf 3309923)) (node (node (lf 1035927981061849222) (lf 1135020364117164072) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1108007568553853078) (lf 134155384815652) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153058410180968632) (lf 127550328635428) (lf 1153058410180968632) (lf 1153058410180968632)) (lf 100066497314856))) (node (node (node (lf 4899086345) (lf 1008923975214694486) (lf 4899086345) (lf 4899086345)) (node (lf 101717107957911) (lf 1080963973643763766) (lf 101717107957911) (lf 101717107957911)) (node (lf 1892547) (lf 122609103372362) (lf 1892547) (lf 1892547)) (node (lf 3285391) (lf 108857557303356) (lf 3285391) (lf 3285391))) (node (node (lf 12147990677) (lf 1117002666804314128) (lf 12147990677) (lf 12147990677)) (node (lf 1564859) (lf 8265123247394833252438) (lf 1564859) (lf 1564859)) (node (lf 7315742763) (lf 6789203534629336137736) (lf 7315742763) (lf 7315742763)) (lf 3178821)) (node (node (lf 1319067) (lf 900815587817930792) (lf 1319067) (lf 1319067)) (node (lf 12322848423038629232654) (lf 122605479100436) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 139104664576181) (lf 8117396136133673811988) (lf 139104664576181) (lf 139104664576181)) (lf 3178869)) (node (node (lf 10994736881380318601250) (lf 6862999539014284247086) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 121510733439179) (lf 122606687453222) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846119099) (lf 127550597431332) (lf 16846119099) (lf 16846119099)) (lf 138549404860456)))) (node (node (node (node (lf 155659) (lf 100066497396790) (lf 155659) (lf 155659)) (node (lf 6863008549520194945170) (lf 819754092523339828) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6510321693) (lf 1098983324385181746) (lf 6510321693) (lf 6510321693)) (node (lf 1056887) (lf 8560280133385698639910) (lf 1056887) (lf 1056887))) (node (node (lf 1286277) (lf 837755296490422288) (lf 1286277) (lf 1286277)) (node (lf 8120639543) (lf 9298239979323086733370) (lf 8120639543) (lf 8120639543)) (node (lf 1892455) (lf 134148203995224) (lf 1892455) (lf 1892455)) (node (lf 3391773) (lf 9003056051943247773766) (lf 3391773) (lf 3391773))) (node (node (lf 10330573015638220111880) (lf 1134992876326158364) (lf 10330573015638220111880) (lf 10330573015638220111880)) (node (lf 127007486189767) (lf 122604673597448) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040911023) (lf 1098953083654209544) (lf 16040911023) (lf 16040911023)) (lf 3277139)) (node (node (lf 532513) (lf 1135007169977434152) (lf 532513) (lf 532513)) (node (lf 1522266157846519826) (lf 12818137124) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 16712130743) (lf 91263491948580) (lf 16712130743) (lf 16712130743)) (lf 10939072528))) (node (node (node (lf 1089541) (lf 1116994973108994106) (lf 1089541) (lf 1089541)) (node (lf 33538930286629) (lf 1080962874132135988) (lf 33538930286629) (lf 33538930286629)) (node (lf 778331) (lf 14965997628) (lf 778331) (lf 778331)) (node (lf 2056383) (lf 8560199075189475590194) (lf 2056383) (lf 2056383))) (node (node (lf 1224996691971784712) (lf 837768490630152208) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 16644513972) (lf 1080981565829988416) (lf 16644513972) (lf 16644513972)) (node (lf 9076870068535266164902) (lf 666607515668217864) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162407)) (node (node (lf 12550627467) (lf 8855274910680699322396) (lf 12550627467) (lf 12550627467)) (node (lf 4899528713) (lf 909832137216704520) (lf 4899528713) (lf 4899528713)) (node (lf 1990771) (lf 1044909887589253128) (lf 1990771) (lf 1990771)) (lf 3342685)) (node (node (lf 10773348927598900822020) (lf 138546787123240) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 16376283284) (lf 122609640030244) (lf 16376283284) (lf 16376283284)) (node (lf 136905775554793) (lf 1098976173398310948) (lf 136905775554793) (lf 136905775554793)) (lf 131954482479120))) (node (node (node (lf 11208302727) (lf 138551552344128) (lf 11208302727) (lf 11208302727)) (node (lf 134152768102578) (lf 8265123228703135580212) (lf 134152768102578) (lf 134152768102578)) (node (lf 843877) (lf 122608834936902) (lf 843877) (lf 843877)) (node (lf 8657838145) (lf 909828285704781880) (lf 8657838145) (lf 8657838145))) (node (node (lf 14161240211) (lf 113254932676624) (lf 14161240211) (lf 14161240211)) (node (lf 68723570860061) (lf 9150548940839411433544) (lf 68723570860061) (lf 68723570860061)) (node (lf 136904835915977) (lf 1098953083654012936) (lf 136904835915977) (lf 136904835915977)) (lf 3506487)) (node (node (lf 14832345243) (lf 9298086840443081441308) (lf 14832345243) (lf 14832345243)) (node (lf 129207314800843) (lf 81370236092436) (lf 129207314800843) (lf 129207314800843)) (node (lf 2007157) (lf 9002758786880050085908) (lf 2007157) (lf 2007157)) (lf 3309929)) (node (node (lf 57727112241189) (lf 1117010363385823272) (lf 57727112241189) (lf 57727112241189)) (node (lf 66526426882121) (lf 105014501015590) (lf 66526426882121) (lf 66526426882121)) (node (lf 8389615675) (lf 108858899480612) (lf 8389615675) (lf 8389615675)) (lf 13086752808))) (node (node (node (lf 9195012228) (lf 1135024766928781398) (lf 9195012228) (lf 9195012228)) (node (lf 100617327796375) (lf 9150666024534118629430) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990851) (lf 115455096979538) (lf 1990851) (lf 1990851)) (node (lf 3293449) (lf 1044946171204288572) (lf 3293449) (lf 3293449))) (node (node (lf 450583) (lf 1008926169741606928) (lf 450583) (lf 450583)) (node (lf 11806492703664705601592) (lf 9150593984532266614870) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16846250187) (lf 828737102253850632) (lf 16846250187) (lf 16846250187)) (lf 3342661)) (node (node (lf 1826977) (lf 819754091852234792) (lf 1826977) (lf 1826977)) (node (lf 16040714443) (lf 1004413777510744084) (lf 16040714443) (lf 16040714443)) (node (lf 139104933028021) (lf 891794094777925652) (lf 139104933028021) (lf 139104933028021)) (lf 3342709)) (node (node (lf 11142328850567594852366) (lf 9150395804158429397038) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 121510733373595) (lf 115461539381290) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727329235005) (lf 1044926379994726438) (lf 68727329235005) (lf 68727329235005)) (lf 1008901984982138926)))) (node (node (node (node (lf 1204357) (lf 1008913531129298998) (lf 1204357) (lf 1204357)) (node (lf 8929061901273685835922) (lf 837768491032854580) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15101305051) (lf 122607895019576) (lf 15101305051) (lf 15101305051)) (node (lf 1007727) (lf 1098976173398310954) (lf 1007727) (lf 1007727))) (node (node (lf 1140973575) (lf 1134992876326060048) (lf 1140973575) (lf 1140973575)) (node (lf 3825639465) (lf 981894675969933376) (lf 3825639465) (lf 3825639465)) (node (lf 7449927751) (lf 1098999268176199772) (lf 7449927751) (lf 7449927751)) (node (lf 3522845) (lf 8560280153176907939914) (lf 3522845) (lf 3522845))) (node (node (lf 10330573028833030733832) (lf 810733699129049116) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 127007083520135) (lf 105012487602184) (lf 127007083520135) (lf 127007083520135)) (node (lf 62129856946281) (lf 9002902895471056437256) (lf 62129856946281) (lf 62129856946281)) (lf 3408215)) (node (node (lf 6510092321) (lf 981886979388424232) (lf 6510092321) (lf 6510092321)) (node (lf 16309215443) (lf 105015708942372) (lf 16309215443) (lf 16309215443)) (node (lf 16577781943) (lf 1044926379994693668) (lf 16577781943) (lf 16577781943)) (lf 98966985670672))) (node (node (node (lf 2483200005) (lf 113262784528448) (lf 2483200005) (lf 2483200005)) (node (lf 64325255864357) (lf 8265042163909842763828) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827035) (lf 134153237332028) (lf 1827035) (lf 1827035)) (node (lf 1958079) (lf 9003056040948131495986) (lf 1958079) (lf 1958079))) (node (node (lf 149535729000456) (lf 963869282075574288) (lf 149535729000456) (lf 149535729000456)) (node (lf 33539064422427) (lf 1080983764853276736) (lf 33539064422427) (lf 33539064422427)) (node (lf 66528037642313) (lf 9002677715489687502856) (lf 66528037642313) (lf 66528037642313)) (lf 3162411)) (node (node (lf 1286173) (lf 927827290380304412) (lf 1286173) (lf 1286173)) (node (lf 7047159881) (lf 105012487979016) (lf 7047159881) (lf 7047159881)) (node (lf 8255332403) (lf 801722100888141844) (lf 8255332403) (lf 8255332403)) (lf 3440993)) (node (node (lf 88859811084653856798556166) (lf 1008916274136809512) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 103367511432038939215151126) (lf 120959097602084) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303956283577) (lf 990893079265738788) (lf 141303956283577) (lf 141303956283577)) (lf 89620667170844))) (node (node (node (lf 11208417415) (lf 963883583041880142) (lf 11208417415) (lf 11208417415)) (node (lf 134152768102548) (lf 9150593965840568942644) (lf 134152768102548) (lf 134152768102548)) (node (lf 13060808272824844976162) (lf 111057050468426) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 17249018097) (lf 990893079266000952) (lf 17249018097) (lf 17249018097))) (node (node (lf 1946329107) (lf 131948912050192) (lf 1946329107) (lf 1946329107)) (node (lf 68723570810909) (lf 9298167929425630068808) (lf 68723570810909) (lf 68723570810909)) (node (lf 136905372803273) (lf 7453232278088559411208) (lf 136905372803273) (lf 136905372803273)) (lf 3350935)) (node (node (lf 14832345237) (lf 9150593952646429409308) (lf 14832345237) (lf 14832345237)) (node (lf 1053955576127045770) (lf 105013292908564) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13724936103172250681444) (lf 801722103438393364) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3309933)) (node (node (lf 31338833158153) (lf 1117012562409111592) (lf 31338833158153) (lf 31338833158153)) (node (lf 6510288969) (lf 945860936248999974) (lf 6510288969) (lf 6510288969)) (node (lf 16980599027) (lf 111057922768932) (lf 16980599027) (lf 16980599027)) (lf 113262784528424))) (node (node (node (lf 13422895236) (lf 1135026963804553306) (lf 13422895236) (lf 13422895236)) (node (lf 7010591510958326464662) (lf 1008908577555349562) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7315726437) (lf 115455969452114) (lf 7315726437) (lf 7315726437)) (node (lf 3457297) (lf 127550328864828) (lf 3457297) (lf 3457297))) (node (node (lf 14429642899) (lf 1135043453861691408) (lf 14429642899) (lf 14429642899)) (node (lf 1630403) (lf 9298167939321234718810) (lf 1630403) (lf 1630403)) (node (lf 13429788193594314408036) (lf 828737104132898824) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3293511)) (node (node (lf 1826971) (lf 927840484519739432) (lf 1826971) (lf 1826971)) (node (lf 8781650092016033906830) (lf 105013293285396) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104664461493) (lf 1098959680723976212) (lf 139104664461493) (lf 139104664461493)) (lf 3506553)) (node (node (lf 1071961176664227982) (lf 900815587818078254) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8191345281055680184474) (lf 860288695843356722) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658288700) (lf 9002812839971183280166) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 819754099167117364)))) (node (node (node (node (lf 1204359) (lf 102265520652346) (lf 1204359) (lf 1204359)) (node (lf 31339638579221) (lf 8855274923874838855732) (lf 31339638579221) (lf 31339638579221)) (node (lf 14832853149) (lf 122607895248952) (lf 14832853149) (lf 14832853149)) (node (lf 2105595) (lf 8117396152626348228658) (lf 2105595) (lf 2105595))) (node (node (lf 3154239495) (lf 113254932480016) (lf 3154239495) (lf 3154239495)) (node (lf 66524816023593) (lf 1135017065582231616) (lf 66524816023593) (lf 66524816023593)) (node (lf 16577798375) (lf 127558314983528) (lf 16577798375) (lf 16577798375)) (node (lf 3490079) (lf 134148204101720) (lf 3490079) (lf 3490079))) (node (node (lf 3959644179) (lf 8264952078723155656732) (lf 3959644179) (lf 3959644179)) (node (lf 8486466157489772093634) (lf 828737104602660872) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1657395039200723048) (lf 945830695786921992) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3178841)) (node (node (lf 319523) (lf 1135009369000722472) (lf 319523) (lf 319523)) (node (lf 8929206034056095482002) (lf 14965768228) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306077785) (lf 127550328487972) (lf 66528306077785) (lf 66528306077785)) (lf 13086752784))) (node (node (node (lf 10000343173) (lf 119859854393408) (lf 10000343173) (lf 10000343173)) (node (lf 64325524299797) (lf 7896134304032744914996) (lf 64325524299797) (lf 64325524299797)) (node (lf 12987084341976450695256) (lf 1004413780866187334) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 8658067569) (lf 945857082320977976) (lf 8658067569) (lf 8658067569))) (node (node (lf 5570453523) (lf 1116991671687872528) (lf 5570453523) (lf 5570453523)) (node (lf 137451705688242) (lf 1117015860944044096) (lf 137451705688242) (lf 137451705688242)) (node (lf 108807751488355205487820872) (lf 828737101985251336) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3162419)) (node (node (lf 51131384569877) (lf 1116978477548437532) (lf 51131384569877) (lf 51131384569877)) (node (lf 15638012103) (lf 990866691188293640) (lf 15638012103) (lf 15638012103)) (node (lf 16443662547) (lf 81369766330388) (lf 16443662547) (lf 16443662547)) (lf 3539297)) (node (node (lf 127005875298439) (lf 981897974504865832) (lf 127005875298439) (lf 127005875298439)) (node (lf 135804116066455) (lf 12818677796) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445854497302812360888) (lf 111055640952868) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 1008913529384468508))) (node (node (node (lf 1122313) (lf 1117005970372755534) (lf 1122313) (lf 1122313)) (node (lf 30239992635415) (lf 9298276004821570879540) (lf 30239992635415) (lf 30239992635415)) (node (lf 1876163) (lf 1044946177043005514) (lf 1876163) (lf 1876163)) (node (lf 3162371) (lf 8560280143281303289912) (lf 3162371) (lf 3162371))) (node (node (lf 99516339626131) (lf 963880277192015888) (lf 99516339626131) (lf 99516339626131)) (node (lf 532543) (lf 8043744299713359953998) (lf 532543) (lf 532543)) (node (lf 1117020816129425608) (lf 747672312182259720) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3473729)) (node (node (lf 221207) (lf 9298275991627431346204) (lf 221207) (lf 221207)) (node (lf 7315628107) (lf 860288693830090772) (lf 7315628107) (lf 7315628107)) (node (lf 13724936103172250566708) (lf 828743699323617300) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 3457393)) (node (node (lf 10920724715757726105608) (lf 1135030259721961512) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1794139) (lf 990883183862710310) (lf 1794139) (lf 1794139)) (node (lf 16846315739) (lf 7248478244) (lf 16846315739) (lf 16846315739)) (lf 123156241842216))) (node (node (node (lf 2885902347) (lf 1117015865977405536) (lf 2885902347) (lf 2885902347)) (node (lf 9076653868811560468630) (lf 7896107285733515526202) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7852630117) (lf 120959097602136) (lf 7852630117) (lf 7852630117)) (node (lf 3277077) (lf 120953527566396) (lf 3277077) (lf 3277077))) (node (node (lf 963870385950048390) (lf 85766202261532) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1630279) (lf 105014501302310) (lf 1630279) (lf 1630279)) (node (lf 7584211023) (lf 9002839845076273135624) (lf 7584211023) (lf 7584211023)) (lf 3457357)) (node (node (lf 1564815) (lf 1116991671687872552) (lf 1564815) (lf 1564815)) (node (lf 16175079625) (lf 1044916484390510612) (lf 16175079625) (lf 16175079625)) (node (lf 2023543) (lf 81371108933652) (lf 2023543) (lf 2023543)) (lf 3391869)) (node (node (lf 32439284441139) (lf 7600959373956556062766) (lf 32439284441139) (lf 32439284441139)) (node (lf 1810525) (lf 945860937054306354) (lf 1810525) (lf 1810525)) (node (lf 141304224719069) (lf 8560118003799113007142) (lf 141304224719069) (lf 141304224719069)) (lf 963877534721294388))))) (node (node (node (node (node (lf 286725) (lf 1135006073083625524) (lf 286725) (lf 286725)) (node (lf 100617462112403) (lf 9150593962542034059310) (lf 100617462112403) (lf 100617462112403)) (node (lf 6241869853) (lf 1044932977064927282) (lf 6241869853) (lf 6241869853)) (node (lf 139105000128732) (lf 1098969576328626214) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 13624270987) (lf 1135043458626453624) (lf 13624270987) (lf 13624270987)) (node (lf 4362543159) (lf 9298122885732774887482) (lf 4362543159) (lf 4362543159)) (node (lf 827429) (lf 7248535640) (lf 827429) (lf 827429)) (node (lf 3490073) (lf 1044943972181147718) (lf 3490073) (lf 3490073))) (node (node (lf 5973155861) (lf 1008892084880736284) (lf 5973155861) (lf 5973155861)) (node (lf 12027736550504451858438) (lf 1004384089891045384) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16040943823) (lf 990866690986704904) (lf 16040943823) (lf 16040943823)) (lf 3539279)) (node (node (lf 4362346525) (lf 1008906378532012072) (lf 4362346525) (lf 4362346525)) (node (lf 16107962568) (lf 1099000914557960212) (lf 16107962568) (lf 16107962568)) (node (lf 16712130803) (lf 91262283989028) (lf 16712130803) (lf 16712130803)) (lf 3359103))) (node (node (node (lf 1597579) (lf 1008908582051905594) (lf 1597579) (lf 1597579)) (node (lf 29140480991253) (lf 963869282075672628) (lf 29140480991253) (lf 29140480991253)) (node (lf 16980353181) (lf 1099000916973879352) (lf 16980353181) (lf 16980353181)) (node (lf 2056439) (lf 1044932977064640562) (lf 2056439) (lf 2056439))) (node (node (lf 13892706439) (lf 136347495235600) (lf 13892706439) (lf 13892706439)) (node (lf 136351858475188) (lf 1117005965339246656) (lf 136351858475188) (lf 136351858475188)) (node (lf 16577781959) (lf 6124985639985762959368) (lf 16577781959) (lf 16577781959)) (lf 3260709)) (node (node (lf 14698127515) (lf 7379535384781250838556) (lf 14698127515) (lf 14698127515)) (node (lf 1646665) (lf 891817738707189768) (lf 1646665) (lf 1646665)) (node (lf 17248952553) (lf 1098953083654438920) (lf 17248952553) (lf 17248952553)) (lf 3473755)) (node (node (lf 10773348927599102173218) (lf 123151745286184) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 16376365266) (lf 122609103093796) (lf 16376365266) (lf 16376365266)) (node (lf 113643491687329514818043960) (lf 990889780730806308) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 123156241842192))) (node (node (node (lf 4765048839) (lf 136350381572160) (lf 4765048839) (lf 4765048839)) (node (lf 134702322573461) (lf 8265105214304626065460) (lf 134702322573461) (lf 134702322573461)) (node (lf 17248821469) (lf 1044943978019749958) (lf 17248821469) (lf 17248821469)) (node (lf 8658034753) (lf 1098979471933276216) (lf 8658034753) (lf 8658034753))) (node (node (lf 12013723795) (lf 900822184887795728) (lf 12013723795) (lf 12013723795)) (node (lf 68723839311931) (lf 9150512912042392404040) (lf 68723839311931) (lf 68723839311931)) (node (lf 108807751488355205353373736) (lf 990866690986508296) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3359031)) (node (node (lf 10478164998020239958036) (lf 8855337961075482624028) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 6107553867) (lf 1098983321566609416) (lf 6107553867) (lf 6107553867)) (node (lf 16846315699) (lf 6789149498030877360148) (lf 16846315699) (lf 16846315699)) (lf 3342691)) (node (node (lf 8486322024707295297670) (lf 981902372551442472) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9076798001593970114710) (lf 105014500868134) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056315) (lf 7248248868) (lf 2056315) (lf 2056315)) (lf 102265520603176))) (node (node (node (lf 40134926016521) (lf 1008923977362178134) (lf 40134926016521) (lf 40134926016521)) (node (lf 135802102669491) (lf 1116992771199598646) (lf 135802102669491) (lf 135802102669491)) (node (lf 1892515) (lf 1098989367538212938) (lf 1892515) (lf 1892515)) (node (lf 3293443) (lf 1044943972181000252) (lf 3293443) (lf 3293443))) (node (node (lf 12147925125) (lf 1135017065582231568) (lf 12147925125) (lf 12147925125)) (node (lf 1564855) (lf 8855419057754612645974) (lf 1564855) (lf 1564855)) (node (lf 8255266891) (lf 801715504489578504) (lf 8255266891) (lf 8255266891)) (lf 3195205)) (node (node (lf 1319063) (lf 1008901980485435432) (lf 1319063) (lf 1319063)) (node (lf 12322920488879339945998) (lf 891817739512496148) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16443662517) (lf 8560117993903508357140) (lf 16443662517) (lf 16443662517)) (lf 3228021)) (node (node (lf 10994736874783047434250) (lf 810743594733699118) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 138003542139091) (lf 1098983323579875366) (lf 138003542139091) (lf 138003542139091)) (node (lf 9298289549712696230074) (lf 1099005860212703268) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 95668450885678)))) (node (node (node (node (lf 9518673074317735018500) (lf 107214598045750) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 8929061901273753084066) (lf 8855256909476329340980) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 68725987057693) (lf 1098976173398679602) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056879) (lf 1044926380263669798) (lf 1056879) (lf 1056879))) (node (node (lf 10470113412) (lf 85766202163216) (lf 10470113412) (lf 10470113412)) (node (lf 35737953542185) (lf 9298276008120105762874) (lf 35737953542185) (lf 35737953542185)) (node (lf 7986815079) (lf 1044956066809110620) (lf 7986815079) (lf 7986815079)) (node (lf 3440925) (lf 990902974870650954) (lf 3440925) (lf 3440925))) (node (node (lf 10330573028833030750228) (lf 8264925057125391384604) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 113812943986823) (lf 860278797419986952) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040714415) (lf 891787498916200456) (lf 16040714415) (lf 16040714415)) (lf 3293523)) (node (node (lf 794657) (lf 102258876825640) (lf 794657) (lf 794657)) (node (lf 1522279351986053138) (lf 105015306240036) (lf 1522279351986053138) (lf 1522279351986053138)) (node (lf 16577880279) (lf 909818389160312868) (lf 16577880279) (lf 16577880279)) (lf 13086556176))) (node (node (node (lf 1409359877) (lf 1116999922454822970) (lf 1409359877) (lf 1409359877)) (node (lf 33538930286613) (lf 1116991671687970868) (lf 33538930286613) (lf 33538930286613)) (node (lf 778327) (lf 120952655151164) (lf 778327) (lf 778327)) (node (lf 2023663) (lf 9002920932959310135346) (lf 2023663) (lf 2023663))) (node (node (lf 149534722342920) (lf 98960341893136) (lf 149534722342920) (lf 149534722342920)) (node (lf 1531963) (lf 1117010363385823296) (lf 1531963) (lf 1531963)) (node (lf 1908841) (lf 7748299118475156291592) (lf 1908841) (lf 1908841)) (lf 3211559)) (node (node (lf 14698111115) (lf 9150422815860589019164) (lf 14698111115) (lf 14698111115)) (node (lf 57730333745223) (lf 909801897895477256) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852679251) (lf 9003056017858387312648) (lf 7852679251) (lf 7852679251)) (lf 3318163)) (node (node (lf 1368103) (lf 927851479636181032) (lf 1368103) (lf 1368103)) (node (lf 16376365204) (lf 12818513956) (lf 16376365204) (lf 16376365204)) (node (lf 136905775554745) (lf 101159096746020) (lf 136905775554745) (lf 136905775554745)) (lf 136352529055760))) (node (node (node (lf 13355786375) (lf 1008916280780783688) (lf 13355786375) (lf 13355786375)) (node (lf 1098979476296319124) (lf 8855419039062914973748) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 942181) (lf 1098987173548294214) (lf 942181) (lf 942181)) (node (lf 17249050873) (lf 8117477220718175928376) (lf 17249050873) (lf 17249050873))) (node (node (lf 14161436819) (lf 117653516058640) (lf 14161436819) (lf 14161436819)) (node (lf 35738221977629) (lf 9298122893429356281928) (lf 35738221977629) (lf 35738221977629)) (node (lf 136905372803301) (lf 747672307753074696) (lf 136905372803301) (lf 136905372803301)) (lf 3359035)) (node (node (lf 10805813397) (lf 9150548916650155622428) (lf 10805813397) (lf 10805813397)) (node (lf 120410416439435) (lf 122605478903828) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727329415221) (lf 1098959680723828756) (lf 68727329415221) (lf 68727329415221)) (lf 3342697)) (node (node (lf 31338833174537) (lf 1135024762163740712) (lf 31338833174537) (lf 31338833174537)) (node (lf 5973401673) (lf 891817740720455718) (lf 5973401673) (lf 5973401673)) (node (lf 8255332443) (lf 111056580591652) (lf 8255332443) (lf 8255332443)) (lf 109955994943523))) (node (node (node (lf 109960357789828) (lf 1008926174237950042) (lf 109960357789828) (lf 109960357789828)) (node (lf 135801968418983) (lf 900822184887844922) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990819) (lf 990907373118521426) (lf 1990819) (lf 1990819)) (node (lf 3375377) (lf 111057922768956) (lf 3375377) (lf 3375377))) (node (node (lf 712727) (lf 1135026961187029008) (lf 712727) (lf 712727)) (node (lf 96718788228421268288241696) (lf 9298167937122211463254) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 137454927306954) (lf 7305739390291907379208) (lf 137454927306954) (lf 137454927306954)) (lf 3162439)) (node (node (lf 1269911) (lf 837768490630152232) (lf 1269911) (lf 1269911)) (node (lf 13893197967) (lf 945860935041040404) (lf 13893197967) (lf 13893197967)) (node (lf 16712114405) (lf 81369766526996) (lf 16712114405) (lf 16712114405)) (lf 3252619)) (node (node (lf 11142328850567594819598) (lf 819750793988456494) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 138003542139035) (lf 12818513962) (lf 138003542139035) (lf 138003542139035)) (node (lf 68726792364093) (lf 91266713206822) (lf 68726792364093) (lf 68726792364093)) (lf 1008913530592428078)))) (node (node (node (node (lf 1335429) (lf 1116992774085738550) (lf 1335429) (lf 1335429)) (node (lf 1482805) (lf 7379535397975390371892) (lf 1482805) (lf 1482805)) (node (lf 139103322218715) (lf 891813887665029176) (lf 139103322218715) (lf 139103322218715)) (node (lf 974959) (lf 101160975794218) (lf 974959) (lf 974959))) (node (node (lf 3154255887) (lf 98959536488464) (lf 3154255887) (lf 3154255887)) (node (lf 66524279119913) (lf 1008916274136809536) (lf 66524279119913) (lf 66524279119913)) (node (lf 7986798631) (lf 1098999263142862940) (lf 7986798631) (lf 7986798631)) (node (lf 3359007) (lf 990902975944425546) (lf 3359007) (lf 3359007))) (node (node (lf 1269787) (lf 7379508363183486566428) (lf 1269787) (lf 1269787)) (node (lf 127008023109831) (lf 860285394489851912) (lf 127008023109831) (lf 127008023109831)) (node (lf 13577380161132323242088) (lf 909801897425715208) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3424599)) (node (node (lf 15100813469) (lf 1008908577555300392) (lf 15100813469) (lf 15100813469)) (node (lf 14430134419) (lf 101161445556260) (lf 14430134419) (lf 14430134419)) (node (lf 16577650871) (lf 91266713174052) (lf 16577650871) (lf 16577650871)) (lf 100066497314832))) (node (node (node (lf 172037) (lf 117658683621440) (lf 172037) (lf 172037)) (node (lf 64325255864341) (lf 8855337974269622157364) (lf 64325255864341) (lf 64325255864341)) (node (lf 1827031) (lf 134148203995196) (lf 1827031) (lf 1827031)) (node (lf 9445859000902036996286) (lf 1098976173398786098) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1204243) (lf 981883680853491728) (lf 1204243) (lf 1204243)) (node (lf 67623924949035) (lf 1117012562409111616) (lf 67623924949035) (lf 67623924949035)) (node (lf 66528037642281) (lf 747672307484622856) (lf 66528037642281) (lf 66528037642281)) (lf 3244331)) (node (node (lf 33537051025429) (lf 981870486714056732) (lf 33537051025429) (lf 33537051025429)) (node (lf 5973286921) (lf 74773166751752) (lf 5973286921) (lf 5973286921)) (node (lf 7718199347) (lf 828743699055018004) (lf 7718199347) (lf 7718199347)) (lf 3473761)) (node (node (lf 88859811120682653817520134) (lf 1080973869248479272) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 103367511432038939215052822) (lf 120952655151140) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905641238713) (lf 1044936275599491108) (lf 136905641238713) (lf 136905641238713)) (lf 107212853215260))) (node (node (node (lf 13355901063) (lf 1008919577168183374) (lf 13355901063) (lf 13355901063)) (node (lf 1499191) (lf 9298167918430513791028) (lf 1499191) (lf 1499191)) (node (lf 1892581) (lf 122609103208522) (lf 1892581) (lf 1892581)) (node (lf 17249018081) (lf 1044936275599753272) (lf 17249018081) (lf 17249018081))) (node (node (lf 3556941843) (lf 136347495432208) (lf 3556941843) (lf 3556941843)) (node (lf 11658630518499585720348) (lf 9150666034429723279432) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 9150666052579048063176) (lf 747672310840082440) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3375425)) (node (node (lf 990879889489084564) (lf 9298167905236374257692) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1053962173196812426) (lf 860285395295158292) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13724936103172250681396) (lf 8560090972305744085012) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3285391)) (node (node (lf 57728185999397) (lf 1135026961187029032) (lf 57728185999397) (lf 57728185999397)) (node (lf 8120967257) (lf 105014501244966) (lf 8120967257) (lf 8120967257)) (node (lf 16980599019) (lf 115454627168292) (lf 16980599019) (lf 16980599019)) (lf 117658683621416))) (node (node (node (lf 1138699) (lf 1135026965952036954) (lf 1138699) (lf 1138699)) (node (lf 9076653869361651925158) (lf 1080966172667019322) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7852597349) (lf 1098993770618060882) (lf 7852597349) (lf 7852597349)) (node (lf 3490065) (lf 7248478268) (lf 3490065) (lf 3490065))) (node (node (lf 12282159239) (lf 810733698323644444) (lf 12282159239) (lf 12282159239)) (node (lf 1663171) (lf 9150666047623862812768) (lf 1663171) (lf 1663171)) (node (lf 1957999) (lf 8117396129536604045320) (lf 1957999) (lf 1957999)) (lf 3342663)) (node (node (lf 1237135) (lf 981883680853491752) (lf 1237135) (lf 1237135)) (node (lf 15101190345) (lf 81370236518420) (lf 15101190345) (lf 15101190345)) (node (lf 16980549813) (lf 8117477200926966628372) (lf 16980549813) (lf 16980549813)) (lf 3539321)) (node (node (lf 1974447) (lf 1008901980485582894) (lf 1974447) (lf 1974447)) (node (lf 9224371956933029675162) (lf 105015306321970) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672121417788) (lf 828753594928267302) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 837768497676632116)))) (node (node (node (node (lf 1335431) (lf 900822190994817082) (lf 1335431) (lf 1335431)) (node (lf 64325255864371) (lf 9150422829054728552500) (lf 64325255864371) (lf 64325255864371)) (node (lf 139103053766813) (lf 1044940129259290680) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105591) (lf 8560118010396182773810) (lf 2105591) (lf 2105591))) (node (node (lf 5301985295) (lf 117653515862032) (lf 5301985295) (lf 5301985295)) (node (lf 8120705081) (lf 963883575726948416) (lf 8120705081) (lf 8120705081)) (node (lf 15638257863) (lf 1099005865245966440) (lf 15638257863) (lf 15638257863)) (node (lf 3522847) (lf 1098999263142969436) (lf 3522847) (lf 3522847))) (node (node (lf 6107389979) (lf 8855247889082935050268) (lf 6107389979) (lf 6107389979)) (node (lf 7896134315035445444742) (lf 1004403881100640264) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1657395039200706664) (lf 9002956938666584981512) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3211609)) (node (node (lf 352291) (lf 109955995140136) (lf 352291) (lf 352291)) (node (lf 16443482323) (lf 108864469516324) (lf 16443482323) (lf 16443482323)) (node (lf 66528306077753) (lf 828760191729549348) (lf 66528306077753) (lf 66528306077753)) (lf 109964249595920))) (node (node (node (lf 1220741) (lf 123156241842240) (lf 1220741) (lf 1220741)) (node (lf 64324987297813) (lf 8855364995867386429492) (lf 64324987297813) (lf 64324987297813)) (node (lf 12986944728738600517664) (lf 945864779774967878) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 8658067553) (lf 101160975827000) (lf 8658067553) (lf 8658067553))) (node (node (lf 10134659219) (lf 1135006070465789968) (lf 10134659219) (lf 10134659219)) (node (lf 1126004372998078618) (lf 1135030259721961536) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 108807751488355205487820840) (lf 74770817515528) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3227955)) (node (node (lf 10478020867438799962132) (lf 1134992876326354972) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 13490512009) (lf 1044940126038065160) (lf 13490512009) (lf 13490512009)) (node (lf 16443662515) (lf 990873288056274964) (lf 16443662515) (lf 16443662515)) (lf 3162467)) (node (node (lf 819750800901554310) (lf 1008919572671741992) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1108007568553951430) (lf 7248535588) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153058410315284664) (lf 115454224334884) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 1116999920441557020))) (node (node (node (lf 1140924423) (lf 1135020366734786638) (lf 1140924423) (lf 1140924423)) (node (lf 93696104730989123407855638) (lf 7379535399074901999670) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1876131) (lf 1044946171204460618) (lf 1876131) (lf 1876131)) (node (lf 3187075) (lf 990893080339775544) (lf 3187075) (lf 3187075))) (node (node (lf 10537312403) (lf 981894675969933328) (lf 10537312403) (lf 10537312403)) (node (lf 516155) (lf 8265105228598277226574) (lf 516155) (lf 516155)) (node (lf 1117024664621465800) (lf 9002758780282980319240) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3506497)) (node (node (lf 221199) (lf 810743593928343592) (lf 221199) (lf 221199)) (node (lf 893021) (lf 828743701672427540) (lf 893021) (lf 893021)) (node (lf 139104933028083) (lf 7305739396888977145876) (lf 139104933028083) (lf 139104933028083)) (lf 3482023)) (node (node (lf 10920940896786378440740) (lf 1117024657037197352) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 50033349713947) (lf 1044940128051331110) (lf 50033349713947) (lf 50033349713947)) (node (lf 16846315707) (lf 1044956066809085988) (lf 16846315707) (lf 16846315707)) (lf 123158389325864))) (node (node (node (lf 5033517067) (lf 1135030262339436640) (lf 5033517067) (lf 5033517067)) (node (lf 1515577) (lf 9150485882748046737466) (lf 1515577) (lf 1515577)) (node (lf 893029) (lf 120952655151192) (lf 893029) (lf 893029)) (node (lf 3293461) (lf 1098999263142838332) (lf 3293461) (lf 3293461))) (node (node (lf 5972877333) (lf 900805692213231644) (lf 5972877333) (lf 5972877333)) (node (lf 47834058006599) (lf 127556167467103) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584210991) (lf 891787497708158984) (lf 7584210991) (lf 7584210991)) (lf 3359055)) (node (node (lf 1826959) (lf 1135006070465789992) (lf 1826959) (lf 1826959)) (node (lf 131956429406408) (lf 105013293449236) (lf 131956429406408) (lf 131956429406408)) (node (lf 8121147479) (lf 1098959680724205588) (lf 8121147479) (lf 8121147479)) (lf 3416479)) (node (node (lf 92484965266054652776169490) (lf 8265042160611307880494) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 6510321755) (lf 105015306551346) (lf 6510321755) (lf 6510321755)) (node (lf 1153060609606975708) (lf 828753598149492774) (lf 1153060609606975708) (lf 1153060609606975708)) (lf 981883685752750132))))))
set_option maxRecDepth 524288 in
private def p26422 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf1621b83c4878710dc1e1427585ce09d213cc2e704f108560d28214841f06941074213834a084a192c2f506490c8617a8320863b0bd418e431f85ea0c7a1aac2f706a90d5e17b8356877f10dc1df43c1886e0f02225c43308950fee21a83fa87ef10d41fb43f5886a0fd21fcc43507f13dfe17a8f7e9db310dc76c4ef7834a3bda768c1a31da13e4601e8f5d01d13e3e244857a9f1b043c7c5c7350d0b1dcc3424f899d6207142508342838712ac0e14a4b8796292a7c3c03705f53dae7b580da9f0b118c2bd46b38ee61aca38dc73b0e351b2e3b986ca9f07156417d86eb0ed53e06026805906853dfe02c84ab06493df605280a100553dee215864d08812986210844a9307298414d828713052986530828b133d1a5637186949ebf06547af4f798bb60af2222c42b08893dde25084dc8a07141428184709eeb1cd43b8c7730ee13dce150829f051a26027b8c4a109b13dbe0268eec9edb187c31385fe9ed71a0417d4f6985f20eb27b3c6510c013d9621b859306220f127b1c06311c92a1655782c515093d861a1836b06493d7e215864d08823c1c17842bf85ca0afa533ca6705360a1c4c54a6793560a2c5334021803200840364f5d803a01b27adc04d03893d6625484a50c6d08060d082009eaf176c15f4f018ca23c02336c72f0cd93d563ea829b10693d4e0d184a1038107be04b81ee85830b941604f5185ca176c1604f4f88f2130a7a6c50d0a1211c21b8c34306e20c92743c339065a3a1a7a5c3d915953d261e883cb079e2b4a7a3c3391e8b11e417d4eaf9d5e3d14506829f14213d16143828d145d3d0e313861d0b853d06172853b0a7e0af203fc19f00fe07a2375c72f0dd519fe397867e9e7f149c29086368d031bb436a86808bcf118423185e69d6312ac7584f3d8c5a18a431381bb04fa05dc0fa4f3b812e19d639b875f0cea02c279cc63d0b9613cc20285f70a361df43bf875a9e6f19041774f3588561924221460981161824028802a9e673b243504f319e3e193c31b4f2f8b6216e431b4f2d80fe079a35ec7790d793cae067839c84bf0b8412f4f0585ba3c12794c2f500a602a419241c3834601640f981c29e4f098c7584f25810a0d4a35cc7890d713c8e215844302823c86399868d8efe1a32765cecb0dfd3c7e2eb85d508e13c760d181c29e3702141aa4eb183463ac278cc4ed06aa0d4401285dd08e13c5e244856b09b13c5624485b709b13c4e0af80b09e23176420f86049e1f046c1f14f0d810a0d5a785c5dd07320fda784c42b032a3c142218f078dbe1ce639d87389e0b06541794f0385ca178c780c5030c6d3bfe219842308953bf621a82e50bca18da77dc4cd0b753be62b586029def152406782109dd708ac05c80da8cd711ec0d546658932011c183465f80d61a8c3bd866a88e70d04038400388e6000c72b84891b66396c01c865f1c7e1a9c33287690006395c2448e5b1cb236cc239845d08b20d6c775835f1c9a39541ab8ef307ca14bc7294eef8076023a001c00319ea0ce401984731dde3bd635486698cd21bac17d4ee58dca0bea2e2c5db0c6d17062e2861f0b813b1632885fe8edf076475346b58dde1b92001c0031cb1197e0d48e3e80073bac7728e5b000636cc35a865e834f066c0d346b588be117411f82291ac6386c01e80c30055197e01d865f0d5219a43758db30072000c23986ad85f60c9c037465f9b6600e40cd8473035906a60cd823b0359000e72c8e3f1c2e06a40278e49092201346fc8041003a36cc2728003033a3b9472d847308be116c0e6823b034e1a8432f86ad0d6a1af40db81e91d8a095c15782151c3506a677a81a91b651d463b78750835301346fc819d08e607340d44ef5809e392435486690dd611cc19582fa9de708ec778c5eb0ab53b9672c8ee51ddf36cc01c819b08e606b475381cd03b237e467a804d1dda358c11c8e3e9ddb00f40364eeb86b602147264ee9808a0c12772c6a90cd21bac7728ee786b63932772cdb30072122472b847308ba115c17d832706560ce47248cf506d6013c1904ee38cca1da42ad4ee18036004c0374edf8a8e17941094edd8176036a76dc485047e06b276cc59701f60f0a33ec7570cf93b5e2d685b30c6d3b56077857f022616a4769c6870e761dd203ac5d907ed01ce03a801100e53b46250826900aa0712766cecf01d1001e00380051d993b3e06080bf03013a9621c850f06e918260a4814f0116060405f8ea48c0f181c30e86089d4b068c047802b0292053c7524ead834a091c7564ecd8a62080237ac72f0de93b2e3c487588df31de437c46ef8cbe1bba762c007000a089476246fd8ebe1bf2764c7790d693b1e003800309ca079a386c6650e191d2e24883048cc7198c3a54ec5856214c410146f18cc61bc2357c77b0d5d3b0e29484da8d7f1de435646b78d7e1dbc35b4ec1831e10ac03184431d7f02d475ec7371d771d7c33a4eb981ea03e40154eb781ee03cc0154eb58bb2049c1fb4eb3812e02ca758c05903890bc616e82f09d5f0a64148828114cd3ab6061853f04213aae3128623029605440c04d0f86560ce419a8d0e9d53098c1544ea7833606a2710ce211d4e3aa46e4821b1c5138867108231043208b46d64ea9843e08d46d04ea79d4e388671082250476367a710cdbb04423882753cdaf1c3208a47234ea580aa0602751c19505dd) (q (ReplayFast.packedGroup 6 0x96e52c89210e7222f45178fb504b51d0e75d869a84b713fc04b82e3100a200c046808b1e3202c4279866f1d76297435c86dd0ca63c4430281ef05e6294431385c7035e09fc216874304b63fec508501594ba194c2254fdd9e3202c4279866f202a2972380c7250e013ed639c84231241295637f87590a351ce639c88bd14aa064c49081f7145e25f44f6864d012e40ec17087870e621cdc35c8ebb0166019c0e78a3903de0de47ee4f8b8242037c0ab4a4b888a3e2c08a473994aa296432488bd032624847da8a5d12fa28bc1c2843905360bcc3c386df07fe1ce452884451d6a0e4c52550418c3e189c3024fb594aa2964324840b12fa3ed4517503f8ca6176c302503d8c820b1c7f6503b88160ffc52e8a510ca23c4281cc58f0c6d40de1a390358a020d9a2a1c5430c6d07b628081eca067130c818c6630d4540be36f90238e7211127d1c04f00dd3e262f182c0924322f449090231f1214ac1bd8a411f46061404c80b11d761b7433786ff0a020d9c1a38a51145e3f5452e902d8bb2105c3024f8994b2408c45e8921145e192c0c2897d1f123f8e75d86dd05360bca7c4c185016a3e247f1502b81623c6433b84fd0ec2290428c8377097228e2814c4210c091dfe329877ea04f025c27f8f189fab0b4c7ea50259f4a02c2811c8bd1242061452a840d204a2964517864d05c21cdc0fb9022a04b10340c286491f2a3afc39b8ebb0162057c5308a2f02061e1a811c9ed1d76408604b80b0a03f18bc0fa501d881e18fc1704fe185a63f8280dc64120330bc42fb90178e8e1b6280ac6ff06ce0d141a38a510bb23f4a809c065016540460ca8f60a01f3ebc28d500d888a3e2c0894fe98c963fa2805c6850ce540260af8feca00f1aac376500580ca0f5405a90039d7a1112800c5d31fff0d1c1f14ffd85de1a1c0894ffb9d6e09ea7fcc09f06d13f860c38fe09fef06bc1304ff58b0a3fce07883b69f7b13f47de4ff1812e3fb27f7c03f011d3fb61788feb9f8202c27f4cfc71f62146a7f3c5f70d2b1a543c24691828a1a440584fe59e163c327f1c06714713f862078f609fbf047c1f14fdd8a0229027edcf9b05c13c4e78981449fb3128478e4fd781de044a7eac64105e13f4e09383f89fa313f41b34fcf89560c8a7e6c11b08123f2e2e583e29f9304c42f283f88e5718bc1e2451f8d121caa28cc51f0c1e14627e3c1871f8b192c1784fc38bee185428d4fc18cee1b7a7dfcf2102893d863268f609f7b02641b34fbb9d7602ca7dcc7570a393ede0a28f2105c13ed614d87869f6717641fc4f8986ee3e240584fb18dc21d8a7d7cfa708893eb60cb844a8d0f1a1c36f4fab89fa14727d4c2e11f4f1ce43b04fa58dfe19ba7d1c1f713d93e860598f0f0a393e7e0a280b50d233aec3484f9d8e1a1ba27cdc5f71f331d1c3994f979d7a02ca7c4c09914813e0e7a382ee9ec30bc47a3c6df0e720b8279bc6eb0d393cb633387309e47012402581809d7f3afc7ca4f198162146c787c6790ec53c2600d806c9e03120c7c14efb86160f12779c5cb0ed13bae04c80b29db71d5c28d4ed5819e152410945f98e8e17e2304c03f0c113ace2418ee49d470bdc7b04a6783463e22530c1891e451e2e1e88ed48f131214779478785ba3c223bfc43314c11df60198f468ef7175c78041ef85c607ba15ec2e905791de67b98a668ee70b7479b44e989d23cb23b4c42d1e1d1d7e01a8eda835312140d4466b833619aa3aec2f71e311cee01b8eea8e5f162477d4473807611ca394c64f1df107fe0d081fe85e70b7417941ed85c607b20f2c19f03c907a60cf81e883cf067c0f3444383223aca170c42b088509861708260836f06740db41b5833a06d20d5c19b035506b60cd81ac8407068410146e385ba3a8a177c2dd05dd0bb616e82ec85d70b7417543e3885a0f8a1b3c43106cd1a6637186988dc31b8c37046898dc61a2233cc6e30cf1058e39d81628d271cec34947058e761c1236ac73b0e5119de39d86768d0f1cec34346ab8daa1aaa361c6d50d85003e397800e8e1f1cbc38747578ebe1d72381c75f0e051c5e3b987168e8f1dfc3be47258efe1c9237dc77f0df51b463bf86d08d8b1dfc36247438f121d0a333c7890ccd1c8e3c487228e271e2438946ff8f121bfa367c7890d9d1b1e3c486c68e8b1d5c3b447218eae1c82369c7570da51c7e3bd871e8e7f1de439f465d8ef21972384c7790e11186e3c5861a8e871e1c30d44558e8611523a0c74108a91cfe39f84548d3f1d1c22a469d8e8a11520b1c69d02c51a6e34d81628d331a7c0b146978d32058a333c69702c5003e333800e8cc31984007465d8cba003a15cc2df05710f8621683e0876b10bc1da43b7885e0eda1b2c43106c90da62188368888310ac220443d885610f221fc42b087d3dee0ca8f7a9ef30b947bc4075886a01d27adc1a31eb53d5e1728f569e4f12ac7934f9583263cd2782c64d1e0901fe274807e9e4b0bdc7924f2b8a923caa786c2f71e193bfe0cb8efe9dbf069476f4f1b85ee3c6a785c4351e153ad620f8eb483eb0ba40fa437588720dd21f9c43507e50d4e17b835286a30bdc1a8427785ce09da13dc2e704f509f6173827c9f270b9415e42bb85ca0aea0e2c1a3038907060d181c0838f068c0e3420d834a0832108c1a504210e7617c839c837f068c0df432385ea0c8a1e3c437078d) (ReplayFast.packedGroup 6 0x27ee5c490c1006a420410b867f13f5027604e8bcc93f727ec06d42d78b3a156204ec09d179242b457e9081013a2f245e38be7171242945ef847b042e00d40d686a70da61a8435e90c104060b5c29b813d17aa0e7c5ed409da1722e248528bdf08f6420410b8afd006a06b4354867f2182036c5e38be7171242945ef847b2102085c57e8035035a1aa4166809ca1730b945e38be7171242945ef9081048a2f2c0eb898e978f2e248528bdf08f6420410b8afd006a06b4353874521761e245f14afda1022d4457e824904862f245e68bc7056242e24f7c28d13dd2bf657e8b89214a2f7c5e581d705ca263a57ed08115fa091c5e490ad17992bf65c490a517be2f2c0eb86250c662f9c2de859f135527ee09e8bcc813b19fc8408217171200d486080db0306066c57e82e505b60b9c17485710aee2b1453d8a6913f641cc08c80ed0d9a058c04e809b001d42ee29890bb1791430605d80b917aa2f2485fc2e505ce42f60678549042942ee17282e70a5a14bc10a80cf17a942e65f18bcd0c5a0b943128be70c0217ac53d50b795820a3453250b58a7e083a859c2c5144142c619b82faa15f0c9c17d4913922a244c1638922a1330ccc2488045060d425e01c9078a12b14dc05e838ea1030b9c84c909717924204506896d0536425284bcb8905ce425c84c8bcd05ce0b9450590ad85622f1a84dd09b054d42ae2438b88a1330b9c1529098a153121429890a78ab21db63b686ab0359429617490a38a5207e284cd099213e2f2a850cebd20fd427e145828712e1427617382a4a137189431985baa1332e248408bc905ce425e10d9095854a2f2a840c2e505ce083c823853f16a22f9c11f8b88a0f70b9c174804d037d40d627f851aa03b0f4483d500785a21dca7f6cfed14460b1c50b4fed85960b4453746c78d8e1b5a539c64b03223fb2530d0071d4d150e2a385428bef17342fb49f3830a051240dc5630ae63d323c0c44b0c3e0f12273c54d2102249484b8a7909ce29d4462842114f6105453985cb07fa1e0453b89f30ed2206c39349f3868e0dec538481b9d7606144f94781884229ec20a8a730b9618ec1fe84f30be21e0c3c086d50eae1da41a38a7106ee29bc25a851889cf139c46245c9813e40d2273d081124a425c53c839f0a9a407453b84e70836425453944e7924a06241fe864505c21cdc3ab87330e8e1bec21d881b14f610a427985f106c2171c30a84e70b920d1428b83fb096a12cc25881170e7e29843728f86a12f15ac2b88a7b05aa285280ed081124a062484a8a73083629ec80e87371d7606244f9c0b1012e27ca84ac43b124a0ff41ee811b085215dc2b58a1514f203643228a6093e707dc4f95081884e29ec20e8a730b96108c53a863f07fa15340c788c521021cc439987370e461d1c75d85f109e629dc0c7909514de425c1bc8a70a12f02640568063131d42560c78065015a0d6c0af83e2a093064c04c90490889424e0c7810f0d0a1cd42225091826217941fb508f8c9e15ac2df4f998c7e3e62846c6570b7d422e21190898cae3eb2843cfc105e5421608c82b98b9a0ae2841c59504f9420631f840105c141fe0c98444a0fb16140788260a0f703bc2bf83b49fcf10447f35079890e0bea7f3c2cd1fcd41de1eb83cb15e541d627e851a9f7f062408d84031f7e1102066c28d019941ce14680ed0b0209827a5cf4b1cc216847504f4b8b3a168c7314f499e923d2c5764acd87aa2b32838c4b513c53eae25b8faaa0df03ec1e3500d831e4032836c5cb1fb52b361e583d7159941ae2bf85a4819b03b483340c9819a03240c04953881610341ff8952a0d30e4c1df50678c8a063c1eb900ca0cb0634168864105220bba831c2e5024a0602830c12505811ce60328738a0bf085c8238e208da31b4436c505d8ba63f7a7abc1251ead3b6e20884f30c7a062480e8edb1fb522f60c284e18c7a22f226fc4df08ae1382789c1850cee1a4c789505b8132061433a901ca0b304947a846fd8dfa1c9a3a1c743016103fe0c9842b016619bc75d86670e6e03fc222505787260f0a82ac043036d414e0328112a0a303640c18142a09f062480e504d8b9617da825c03d00dd41261b387030e6d411e061820ca08b03ec1e24f9988823e642fa4fdb8c7e3f6a821c2f905ee0fd281dc3cb15d140ae00e80e89f4b3e9405950278d2a05127f3c1190b9a3f9c0a24edb8e6e185476d50258cc61d0280cc3931db1405631686049fc700f4791802a9fbb00f47dacf2300d93cee34286db05e53816253832294bb0e241d64a599a1638140e58dc694a31c5c39a4a41a04a0d9a51ccf3b05c128be3928732943f062c03180b294230bc44f6c14512fb1a4c36f4921813202c245ec4f3204d201638987310889048e090812300551ce6076811284b7248439c825b0c7314ac77f425b917a096c0c88a2e84b71ce412d86391242065c52c863d14ba1094225425b94b2248439c8197117a25f412d8805013229041bb8a390972019c80a84f30a321d8433b80b4900b28bc4be8739117a20141bb8a3900ce3f8c059480584b6296449088bd148213f47ee425b84b627b451782e914b2248439c819708660ff420c842514a2297427985cb20320b1c50f812505760b0431485df100a02440c081f5018e09b410848058e7224842128a5d14b213cc4be902b1179200e0c0826d03e9))) (q (q (ReplayFast.packedGroup 6 0x85c01c876d05ce0b948238243042e1bdc22d84631d5a07ec14184f10b3602740d48c130b4230aa0d4c52d0b3600e40d487890d521bac17d832708b6118c26e8c98813b00e40208c9f013a07240d586a90dd60d2417d44f185ce3ab401c82e5208e085c37b852d0082147c0e481ab0d521bac17d8559064e00fc64583291f46313a141c2e705ca411c12182170dee116c29684631d5a13c4141803909e206ac35486eb05f615641938ec3193d147e17382e5208e090c10b86f70a5a07ec2ac809c89e301040e481cb163512fe2798f1886930c9c26e428385ce0b948238217007206ac35486eb04861bdc22d846305f60c9c2cd84dd0e32307a0dbc041033a0b9417381cd092600e40db8ead0dee411c2968217048619ac35086a70d461cfc3a28663095e2f340208493097e15642788ca0836f0d2401c804109260734173851f1606010c19c877d0dca1bb437386bf0d56198c0db866b1e9e0a0c10b859b05522d7228fc0390082073417282e70076147c5c2853f042a083c00e82170cd61aa437586ac8a3f42fc5b780390082124c0ce852f16aa147c759873f09ca2dfa28fc33516e90d2601c80410926073485f819d181219ac35086a90d4e19fc375874516621df417d833518d61c2405d852f1dba1cfc1c783910ab2156c0c180ef0692172c20387690b3e147c0894b31807201040e6866b0d5219fc59890bf05ca0b9c5f68bf3017614fc06d8c4b04292cc601c8041039a19ac354867f17f62cc405b80db189704d46234bfb8d5219fc020849305ca0b9c05d80db026a2fec10a8c47802a008c0474bfb8a5a14fc5fd4c098072010424981cd05ca0b9c10b823f041e14b429f8bf31d4e2fee020819d0d421cfc2728ca097e300ec0374beb85d207e25e5c4e517e102761738c231d5a2fd2020c09d179601025eac0bb16630b9417390bf042a14fc63b4b178dde3b924b6cee30de51c661738f728083010423c848717711c0e38187188083010404e46f785ca0b9c37ac0c3042919b6077906b1da6043a29ac5710b7914ce84f896c8a2b11a42bd430784322e6a0e3c2e7213501061838041042e071c28a8bb90452301228ac217038e15341738515171e087c84d8b948a2b085c0e38bd505ce0ba41148b1717f501061838bd5166214c437b8533173e01040ec851480832f54625804109ca2faa299c6f70a6a2ef433680390656076429982fa8a6b1bdc19584910a62068417382e9181241ec5848045037e070400d8461171a13941ad869d174a1bd429a8354981314c460481d920f601042728b1496632cc46238c049663311c5984b2780722c9a623c2e505ce0ba462381be981300e41958b279dea06aa183c2e505ce0ba41838b2716623024623c01d042a118c0e04c0985ce0ba40df4b3197aa0b9c1748bfb171e2c5e60481bf0072013458b81d9165b01ac75341c785ca0b9c174820f041a118c00e81c6964f0b941738bb9193e301401c853f041e08541238217002a02dc0118b7b035a1aa433f8a6181b604d40474307860e1bde5dc8c9920f62cfc37b835b18b91bde5ea8c47065a011401c8bd5188e0b9c17481c10e821bdc35581ad044230c23a0c461091a3c6c29ac36306090c1e18385350cdb41ec5a145358cda139429a466d86b61d0402085370cd91d0683d8b2c8cdb0b9c17481bf038241ec00d846116620d5c1f2835f167501061ad866d03421d043788bd505ce0ba40df81c120f6010400d8461164e2cb41aa832b06c61d2a336cbd505ce0ba42468491038e01345934535a0f62c52183c1a117aa0b9c174830703b206fc0e08b9f17822ef4020801b08c2123419c8b8d09ca0d6c5d2835506c61d2c378866d0e810c1e5ea83070a6a14545cf4a4180723bd475345358a2a2ef424881a1171a139429a869d0cdb14dc5d4866986be186e1cf8bb48a6b00cc199866880d700cc1ad806a8a6700c45304515806229843be406b89220ccc02286a10d521a8c377866d0cc61d2c03584c10316026428a8a40860f0b6c6278b011782328401c833917e6124402281a109ca3a9c35086a30dde1cfc331874b060e14dc29a85330982130c27e901d0c861c6c30d5025a04a130a856c67f01b542ae10b82a4a103166c1548bf4a067197435081aaa04711841aa4be7a0461b325f1c70d0de52f7e23d90330cd523a61e883d711d123c647583cb11e12f5e31282e70c662f5a5edc431013e058a5ebc2ab054a15c42dd4bd585ce0ba45e7c4ab00b2071a5e6cbcd179e322c2cf8c80979f168c2d08c9e979b306c60f859d18452f2e17382e91ea52e2626a85ba96a301bc587c01b011d027604e8bdb06be2f8a04ecb892102085c2438039035a1aa4375809d179e2e2401c848717ae0ca417d409d813a2f2c5ef849f067a2c3a1bfc52906fd2c3e5c49081042e05e43198bd707862d44191804f161d2d460188487066e2d425e5cb892102085c5eb8bc988f600e419a8b519dea06b204ec09d07422d425e3c49106012bf61f28f0c93f7013c191409da1822bf435387452102085c5c480350d5219fc06d90ab013a27ec5f3409d813a420410b90bb0ab60b4c5e649fb971200d48609081042e27ec5ed8afd0d5219fc06d86a10d7a02745eb8107179609145e68bc9058a080c29b839f17a92bf65c480352102085c24381ac93f72e2401a9081042e121c4fd86a90359) (ReplayFast.packedGroup 6 0x10947d647118822061431e82d320122842387c57f01de191c14f82f30db61a1438b877102260edc19985a88def179409882c0800f120c3b2876b0d7a1bac00382fa8da701647e746c18caa170a2e2c6510b891abe47488f085af11dc16b438f8e1e0f441c746ad89420b6234fc49f06411a6638786c088e7118c0e24307a0623a9a16dc49106663ba216cc26303890976249905484b31abc330416b84c6084209ec59720dd04ee00d8354826f04b415d409d817a088410187670359026e03d806f013604dc04e8221044e2d8a04ec137090e00e404e8b63035a02e4354867f0dd6036c17d8135064e30ac19b876d1641027609b84870072010417381ad0d5219fc37582fb064e04ec04e8259027a02e406d813512220aa42db816b19021df43b68b3482d70c9c19a83370e3104f602082e505d22d54158869e827700e424381ad0d521bac17d867f0d4204dc09d8b75066a0cdc1948b7b16062d9c0278472827702e406d8135027a04ec63e8327066e1c4209dc5710d7a05e4319839f078604ec635853704060ac45f7413b85ca0f641e78a84826f121c01c81790c662d5c5fb8239035a1aa4353867f0dd61b4c17d81370ae215dc09d816b027a0b341628c03158a0e7c1e18bff079a2ac20b5cb570c4a05ac0b980db01762ff41cf815717fe112c0d9c3d507b2255209dcbf716ae0b94312816b02e604ec06d82d901762ff41cf81571806112c205892a827705e41728633027a300c1cf84e707862ffc16983cf150d04de1738a6b17ea1bdc154409d85ca05ac0b982e7026d026e243803905ca05ac0b982e704a61d4c04d8bf7181a06b435486a70dd61d1417d809d026f0c1c5058a0d02ae109c1638a12813b04dc5fb8b57013a04f416682c518061574518842117fe0f4c515409d97ee05ac0b9809d122a055c2118a2b07aa2ffa04ec2e7058e027209bc04105ca1ab204ec2872102157204dc4870072010417282db05d202745c28c35160202e40d686a90cfe036c09a813d027604dc1838c9504ba1cec50a89e505a606cc510809b08421a6450d873d0c9a0b8239dc2b117e5027602082e505ce0ba439d8b63013a2d5239dc531090e00e402082e701721cec0d686a10d4e1af43a282010ab209642cd82a918251cee05c8531090e00e40d686a10d521a9c35e867f0e8a080c39d82cd0ab529ae0838bfe94c3121c01c81ac922304d460d8327066e1db458d47898c8e0bbc33585a48ea71d4c5ab823f18191d9e35e86a08eab061c50847538452089c5c241b3890e00e40ce81b1036640ca388c76d16750e4605e853707211bde2db8bff066a3012361c00d040519ae3708776813b0ac44f2866b141501ee037807b013a42745ca46ad85d21a7e4f2866b836225ba04ecb8f013a2d2c3358b8c8cfb1d143a9466b972a09245e08483042e2e6c33580bd175219f40728b9b05622e54124862d05ca18940b583a1176a180c2258931081a2a2233ec5ed07422ed2335c2b10a62080c35e87650ab617ac5de409d971e034c04e82528cd3080c361869e8c37191c2d287770dc20bca2aac64705e502762aa8537013a2ea22aacb9b042e02e45c682b1006e080c36086c30cfe155406d8ba9027a186a2aac711071e0e441ee8bbd06b62e94792836b175e0ecc5cf445586d602141f28352860f0b941738a0b141a0b14488407b971e01ec5a5830704fe1894173863308aa16fc1268eae88ab010412c862502d60b9c1d183a517522ebc2258537017a04241008b090d821c3c1c783cf07660f2c5cf833f14d50d2604b81b7832240f204ec669177901be17282e700de02740db821706922f04123853f169608543358015004600745a5803714c219f437482fb064e11540388b0888ab0cdc5d7434980de2ef403790bf175202740db821706921bdc5a582e505ce085405b801d08aa0a0c5cd4455806e14bc3b2876b0e8a1c24375838f05f60ec419384550d5a2ef222ac041033a138c2308455064612645cf4349977a2e3422d8463217e2ea42978217008206742728349000a2e6c2f5855b0aaa1d943b386eb0e7e1d4417d849909ea0d6c1938b9f0a262e941b58382869311a45c684e508b6118c85f8ba90a5e2e6c2f583490aa91ab62978348836f42fc17282e7041a411c10780b70a7e06da2aac041033a1d543b5869d09ea155424c84930a26166c5cf8bb909e30cf426b43498e1e0e441ee835b1e1a2e920dbcbc117522d2c5cd8349036e2ef21a4c62d0c4a18020dbc03705ca08f42f58283144228c43b582c521590276241806f05ca0b9c5e0853f041e091c5a58349172a01ee0838bae80df121c0db809d007242fc020819d0d5a429457f8c7100de08fc03d81c909e101ee11f80bb15fe00e40d5807b0d5219fc37580db05f6040c09a83270e331db459f406f8072010417282e7193e14fc1a48215183e1c6400a801d039206ac35486eb05f6040c193806f167d1dd6231845b09b91db601d8b508e330b9417382170466083c29f8c228d5b42945bd466b816e2f5228fc42f071d01ee11f807b035513c603d875e86930b94173853f048a083a03dc52f017601040ce82db0d421aa435387090cfe1d141c783911dba15642ad83d10afe03bc2e584090236060c31d85a90f161dd402186d502c6197403d83e2850714bc778409d836e02720d4c4e509e9027617382e5208e)) (q (ReplayFast.packedGroup 6 0x24c616182cf05a224c2876c18312712ea60778ba892fb14fc87f437186e2128c1a14147859e43b44be81468a231164288510b859e0b444ad510989d60d52883c08301020602882c3a9075e14f42bd510385f20e9a880d0d5074d43fe86a83ac9bab0be46ea50fd853e0f5c20686e2a1f703ac13e50f98e361b7a87bc04b01f90e6620e8398a1eb106c09950f3851a203a878c4270e5143be38286dea1db061c16782eea1d709e413b80f71e3943a61ca83c280eb05bc03a50e787124072872c30b077d438e01f80e8a1c3081415f50df8346069413b50dd9eea169a24dc49b09b1197e24d84d68a1700c432f876e8a0f142c28350db8a9a0eb21ccc39919012ea60c68ba8a1b318a431783950ace152a5d4c0d9059e2ea286bc2f905ea0efa86ac1a505f215242384dcb9db20aaa2e9c5d3023e0f8269dc32d1b9534ce0828d328c1b3ae41e245ab9a760d6c6a145a78b5618342d350d3872a0efa868c3951db12fde31f8bf6a19f02ac0c04f83832a0b3c7c14bf7881610f234acbf7087d17d67728701013d050e2e5811b0bea1a540a14ffd81de3ff27f8c29f1fe117e631d906505a215442fc4f478c9a06342058f4720c9433620f8fd2a19719142224f8d9f1a10fa864c0fb04f903c607883b4913f188431785ba8cdb19b444f4f218c8a277a5fbcf2117ed431e1e589cca18b081412950c382ca0fda7ffc11b1ffd29b614f828714d9430621083ae992b03b464a4f83881a3e0a85fc64d1f052f9e3228be6a17715fc1db4be7831e2f9a85cc64908893a1e324843c97cf41cc1eb8be69a1f3a1c68750ad9d9e03f2852c3d507ae2a6a84fc579091517e62fc86d886131264184433380621dbc19980450cbd427607d827aa1370f5483f5085830e0b4c3b9504d8e4a1b62813c11b204e4132689d0851a4a0ca46895085865a0cdc7444115806a3a9a088c11502b20442840caf707962bc283dc05503893ff60c68ffca0df3b5413e506d92e6036447f4fd593be0f444e54de18c8a3f526eac397005537466e88dd506b2378282ac0591e39408602a9020a08f0bbc33585a89a1f343c6915045831e0f5c2c080ed0c8a111439a86850d961dc464a810f0456169281ec3d717a540de1cf83bea0670134025827ca06319140c783d70889408613481c4a0130d6c661500587a23f5a7f8c18d1fe1400617f83b69fe30f5c7f84f7b81860842371cf7b1e0e1b8a7f8c64d205e1b8a74ec59f1d393f561e98b3f967e11126e8c35b06be37427e7c34100e53efe7ba84449f731cdc3ab85169ee70db478d4f618a623c027a7c04f06410b6622d845704c60b6400e82148c13068c304409d8a6e0272336c3d10cd9292e0c78a4a8e1f062c80243cd879a1c3a141c23d050501ae23f806a9e571004836473983161ce2778c1911fe130d60c98c34900b0f244024bed88f22fb22e2c2e50b893ba6124909c97b70b8c5ed409f813e40da772c11f20013b8e0c890209da7064c7b0425d83a6097275fc2cd21091d7e0c38fd489d3067c274419b83361d7a371c64d0dc53ad621a8eb49cd7120c8584d5587ca0d5a650c5972089327624d849d0c6d322620e8c88992b160412f4c898726320609383f698ef015c18f4c7180a606021b2c09906c931866308d55044234f2630c2390446369262bc2a30381307e02081cd0392307a627c543042531360c6810e97eb068c17a84ab1e3d21ee1e48bf490d321a41e5887a98970d7c1ad8e6a987b0b0c162891c848307f412045078a0e11c261ac0970cea3e523c3c64d0f0d308e04c84fd06d1302631086290bfd301632785ba98070ffc7ca4bfd8ae217025fdc18902852fde0c4814497eb191483548058c8a063c402901c97e708fc1158b9297db0cac7c34be59912291c1ad8c5697ab09141084b8b8a7a0e7225ec3d109792d9e5c58bbd16cd12f625e8513086610e41c24b6796260bf4257834316cd1a0629f857a81b71a0406d4bd38c8a3efa5e8cbd1172608e45fc4bd1844e088c5ce400180020bea5c5ca4717a60d6c5f24b1396262e2a5e0c2c501b52e2e21b843917152c4e5e08b13179b00c43be8bcd0dd91dbe018876e979b1aac3b74bc197821cee19f873a97832f445dec04d16a12e367bf83429707098c108801d05b12dbe5b78b8c962710dc21c8b2b1efe2c4a5b7c43508720d6c7928b6e8e7710dc21c873a8ecf0f5c3b34b6d97060d6c5238b6c976b064c75f4ba9821e1a1c1774ba58a5e15625c6c4370872124c2488b8c973f008c0744b9b809a01b25c7c0c301d12d5e5ab86e68087124c02181d303691dbe23d876e971b31347bf8be496bb08ec5ae4b8b97163dfc5d14b7f832a19341798f071ef52dee33086f105b52dbe21b8439092612445e98f7f18792d9e219843907012d8e061821296bb08a45fc4b578cc612f25aac53f0186091c1094b03960632725a8c03b00d92d2e023849906092b861eb8ae0967f3dd42d44b3b85421e2a59ac33f0e752cc6234839c96370e943004b098a7e084a581ca4706b63182580d0170be52bfe21b84350ea52a162bb860283db027c0f64a6b83122844170471f8e3e1b9a523c43508723c92510c64b09fa06444f2c9e505e528467d3851c9417192c17649e59f721b72488d0170be923c6062839c91d3098c152476787a2291a3a9c2f91e5506ae11f81aa8e77013c18f47198ca6) (ReplayFast.packedGroup 6 0x42fa8f5c55f0ad2141a69dc2e70b1a18da59dc18b00c62cea267c05923d5132626784c908e1330666083391a7547be0328896a3db018c45851eb89560c82660ccc9065633028f4c5930789429e24290a6a3cf018c47f4d7b9b020d646bd45418a8a150431b43c78b1e18dc2a283c6a3cb12840e251e38a7614e431b506b8322191c83582f2a3c33e2478651df8536477632591ca983b037c0718f7c9837307460d8180a3b319348ec51db8c2e16a28ecc195205d475e2c4858708e1475617981610db61a14829473983220a1c79d8738a10f064484351d38322026432584fd1f4147462bf83d10b51473e2c585baa39b135436051cb8322018c843d087016542ee07783d12175414e0c590528d0f1a1c8b451c9899a472283fc64920fd47262698f1ea38f0cfc7d151c58c2e14728e1c29f1e0947060128356a37f162c1e251bd894e18da8ddcc9d09ad46c67f691b0a373195c22551b7896a25ea8dac1a303e9407e80f827c97170ebc5c583a8a367064417851b1953a0b0c54051278c86449a8d7d087016146b627e9186a3570b44320891120c946a62768350a34f187431385bea34b15ac8d1c4270c0d134626584d11e3d41be07d8ca11db23dcc83751a18aee181a8cfc56d0c0d46762b58c048d77133c2648f1e83db07b42e487050d75466e5b38b0294d719245354517868e13f431e84f3080a172c28b87610daa1c141f1919982be0d9a8bfc2c711f5455e47e89ad059a263a4adc2c712b5446e8ab911aa2b3192431f8ac2a27b12e428c428388fa0a0a895c48722fd4436322912aa1d3062c89e50d38b1e43a285bc643216d43362ea910c992b0a3464a4ff98b1e434a280c5011ff139ae0198e6a873317741cc509d8bb2433282ac59721393dce25590548cd313ac7b941a1834219a21c7c0bb071d200e174880286e345641b851978aee09528b7d16f2171364e0e881d71b2537ee6fd8e5d039a36d2434c86907ae0f4443241e183c2465635986daa32713ac1a8519193b60f444e45181861632826f6c16f07ed36766ce8dec99b333648c081d903963832531c28b14c5459e8b38abc9f5319247d4851aa31f267c14f89b8a18f0f5c8635165a2ca45a28c6c2051ef13ee63248fb905c1462e4cf8787136946266918cd7039a331266eccdd1c1e37940e58d2c99bb462466581cd19b946260ec8dfc9f1b063c7c65113a22a444a8c3d1651f8946160348112879b06341e651659f62459266cccd9198e07346944e0183aa072c7005183839e36628c0cddf03a6364a7b0ca611deb121c01c8ef49e0306e41554cdb99b60aaa6c7cdd303a6363a6fecd9703a637926cac0331ec1336e1318252996f362c66d8cc9196e074465e4cdb9b2a075c0e48cda9b2b3c0467c4d8b9b16076c0e781d51b29362e6fe8d8b03a636da6fec1d9039637f28bfc47f08f23792252c4a51e393c060e68cd099d300cc7804ce38a5e14c46744ccf99c60734667517d8a5e156a701ce031a1232fc0e68cd29c07380c6e281d31b19380e0e581d91c0545ee4cc82c5121145e667a8db3039637e28b6c2c522d945de4d38907058a265a8bacdf91cae074c67a4ded93720f5c4da4d9d87aa0f644ed4d879b3a074c0ec8d869b3b36740e58dec901734f40818db2851320bc414880b05121e1a8b9c575091545c60c690eca2df1924508469583121a528b6c1190ea945ae0c6829f22d143b60c790eca24f12d428e50f3a1e6449a5fdc11b08062fea8b4c64b05e5459e1e88aaaa1e70a7c87951658c96146a743ce871f4f3e9c28c502fa05e3c128b1c0e504a9403e324900ea2c30f5c1ec8a96a2bf04146ae515d8ada16f28adc3d71289456617a8342a2af455c16382d31255455e54482c512ad455606783aca2a7172c08d840907c12a3e1618a8e92bb415c214492f92ba0b1c169892e92bb25741628a8e9f7f102c170487b8c8a0f247df887aa2a3223446c514f883617fa7dbc1931f6d169e2a885a720c93ede2068fb68cd70f6468745a78cd6169a8a6c3d90e71452e46c82d5115d2ea61e88ba8911b223444782cd1189452627985f6a28f059c22551458842180a8a1c2c9059624fa7e9c4191fa54506722835b1c7544fe16882cb14f144ae323912a9403026404b8a00828f03640a3488d858e0b4c44650078aa218ec0c88293200e41ae335906aa27b06340c1888ea277100449b51399aba38641138daea26f065422251358e8e17c27c1c64d1f052cfe322857f07922cfa184c30905220a6446b430984b60a7c4574047808e0c22461c8c3053e0a3446048c391ae0a1c4615133a2660b44169888aa267225416788be940b0f2c5024a0387ae0f4450140c5818a0e9a898ced516aa0ea2897c017004a023a02dc30f00b52c3e0088b0ea25b08242a5469582321a52895c63b157d44a6724832b1cad449e4248287103144961648a78a2470b245375121840a04da88fcb091daa0eb288ec64705dd446e49c8a75059a2afa541c2c515054206163892695d742041eb83d115d53cae2798f2a9fb713cc7ed51198a7e084285bc6450c8e2aea823c647208d29b653690b6a22f0e5c1e15115866a0cdc68451139cea0ce4682511189460c72288c4570a21443e561893b059a29da7a4c93f08062ae2566cacd1e9144362b28f668c1b435c30647fb8ff643fe148829f04b51fee3fd82991091)))) (q (q (ReplayFast.packedGroup 6 0xa6c8b443df89ee0bdc17c87a903161e4c30886130c9618f43e688810fde1f7c04b8a1f00c6205475d8d1b1a2e1a6c08b83df0f6e21c23c9c4f70f521e4c3d482f5068614a40fc87df2482216404c91de8f270bd41a184af0f9a1fbc27f80970fbe14743b08677143d13de32484f7226e1e7227bc64905ea0d0c25785290e6e3aec3ab851d09ee13fc17a82f7070a49041ba879301221f023fdc6270c011fa61ff85f48f3b1f343ce81f88f6f0bdc17c92028f3b1edc426879d004e006404784270c0e15342b5857724922104424880f0f6e213417b909d107a064c1ff864507ae0b8439a87710ff616923e0c19301611ede3f4883110821f043db83fd0802491a3f4c831108218fc3e687e90f3a20d604b8675832619d417048318f821edc21187c10f6e20e442284f30f821edc881883d080a1f343f482f71d2e0d1c41a837b06ee21143ce88310c7a40d474592428f8304d43ddc0270032023a39fc7bb10ee1f0238ac73f0e293e863218fa0a49f3aec39b82e09f2f3e5c1704fa1813213f425b8fa0a49b09ac0e2485d83263ea242ac3d70796217491e8854a01b03bc1e5900c902b0bd417c80ed01de205409e8866a497337466c85ef1c054916236845d05f20ea492283a690ef21dc4404fd18052006417c83a9074e15c40744877880621da414c643096e2cea0a1c87110520b340a147bb8f76102420788708f771ef420087ba8e033f443808768a493009c00c808f107319647d6480f85ea0be42c0857f101e04f441c4f2d9e5a10fa3e6c1f70f993a2e17a832d1d15491e821883ca48b03942bd51038832410a3e6d1030f9948f62c590d6a207490441a879d220648f4422884d0c7a13cc83a92438ec219dc05745f7859a17da881d24105ee0be4881883d0bb20fcc20b8384a2071e7491e8845248220d427e80992206210432983471fa21c1c33c80b3030a3bfc3db5103832619240598ebb0cee1cdc3b08f950a3a0ff425b88490ad6440a920c50f05ea0bdc0548374a47f05bc0b38156a47b1e7403187cca087049c8214ea581523a9291dc20504b148e626a9200a46f13cc7d450b385a60682742c1a1126242ca6b9cd731b8e08fc7425235a46a08ec38a5235a46a35141128d34a46b088c11e8daca46708141565217858e17da4fdc4a70b1627ea140c29105022602867d107219d464614c89709483121c52044e7a286139a88bc9ab13360b1c4f1510f84920ab2546c58d211d256e32785c2925b443c4ad892d05a62a324adc2c512b5145622c8514941f283c14382811459432e1198b26991703d46454087810e13ba864c58b222d431e31786210b8515a62af856908e13a7674e8e9aa04f277c14c897a9fe70b5453d4fc1920e0f5c4854d5ba18e4642532c0f50785283e507829114c93546253858b06491b0e17a831121a211c20f4c2b10d8607a2593c487164d036e05c80da9917162c1e1433382360cca642c00309b2395a63ed20d239d31ae0c990ca98a7165c8644c418bc60afa615d2171efd2ffe0fa81f887d713b41f5835697df0dac2674baf810e0dbc1a94b7587d646a2517c52909bd24962508ec292270dac190473f845208ec11f8d508e2b1c5411382391c511c566ba82211ab512667e080ae892f0464166814487c3102481343338312100c79a8a2f07c10ade0ec83328343244c498914312490276642809d00de2ffa04ecbaf17de11fc01c809b034202746454283810a023a04ecc2b05620e8c04e8c6a83432fbc0d0835b06be314c63e8201807e02140aa808e83432dd4272847f008201bc5ff8531017208ac1ad835f034231ac1008765050630aa100c19d0d7a1c2439f820104060e4484a8499092e0adc7ef87151fe5068611580b90a62139423f804106b60d7c6298c7d010a0f941a9836b188212640d082b1185540e621b9038a463150c10a522f8c7a12fa6aac3af1aaa0eb2095c12b07360fd2916c1f11e39056e1de8324815f02bc0ad80b4a38b190c36d86dd0ee21d5c8e285a8a45705bc15f47558c82046c2048754a45302645394fa587fe0d1c1f14c2381323e9461152278b2209ec13e820905590f8e1708a2f07c548960e781d30b51452631e91489f4f3e9c7ca52238b1a170a508c649142241fa910c46108d2084c8754f3b831a3cea90fc0bd040142b68568180a43b0a6c560521b88c2116426c521988ce117c26c52179db23ac290acca11ee6415212cc58d04f106d612c81b49927124c2604c5b886a10e47928c5b06b6324a78ac5291e29484e48480d912f53e6620781891f313c1e83f8f0722d1484609381970832055a392c58b077d1c563928714a41f14a42e1520d8ade15842385205893e0c72097c12f240947e601d91f88f0b1e142f9520b8bba11c41a683f8a41304c42f282be8f0b1e1437082f0828f0a440a34efb8b163bea29cd1e30a7a14e4903c17907854816095802aa383470423852038bb20fea628c3a118a117762ee85e108e13e762418f9ca40319548e751ff8cae473a8fecc7507422e028fdc41d06ad1c7e38f82fa9d672f1c3778eb28e3f1c7c1ed4f9d85f63e74297842d085e0e2a8fcc08500551bce39086f2978f10c42178bc6a3ef10b421780bb071947d60228302a3e7085c7b0411d9d9201f40f4811d0cb9080629b820094a31aac3b743b7a17229441db51f18bd611f427a50bf832a) (q (ReplayFast.packedGroup 6 0x3bc43d848539086214c205885190a202d242ac0e50559214e42180b52022214641383490f4d213e09a912e9087069415d8125225d1f0e00f80170f851fb60e78d90836f06940d18c53036e0a8c43441b7834a068c629820310d102d60db80b50fda0e140fb80b4905f04647db481f907e0f2c41b48158132421a3f5cdff1cc207346dc47e19bf2073472b47ab832245a20dbc0b503ee06da22ec0670ab106de3f6912f103e1c6422e87ab10b6210c4158885013206da22ed12f034a1174417912f0fc2108c0cb815702e21faa3f0c27f032e10cc3f682e908be119c0aa81491fba20543f0908909b11f860d1924b0fc213f43e948158f62217c42587e50ff302648ee47e1834613cc31e924b0fa61e343e5809903223c6222ed12f034a1f843fc845d1c42201e84582ac88bb11bc22f845c8ff31fe440382c70fed1f863f687e1225e007c0d18017102a117c233908b09b11f863e9878d0f961f84424484d8b9a10141a38fde909306448d64839858e46ca3f9c29b23951fb6054850f23691fae8da86211f591c061a387008f870df403840b5816a44ba088c0d900c6044205ac1f90f861fb405a87e787fa20e23e1c0b507fa07e420583ff0fe61fac3c8c6510bb2181205ac1f90f2218e43f687e70322193417087371d7607e40d18787016a1f0c13f85291b15211673f8dc304523892301c5d90c0520be072824a903f06943ef4819881a404240ac06d1c05042e0c580630215203e07282529003381c6e481cb1a191c4e28481f48ab3191c84343698d9a17042c682a485ff0bfc37f871306d2185c80040078a62001c2ac47fd803215ac31391c918091fc60428fee8fc31f8427987e48fdf162425642ed8c82244417647cd88522e2a3dfc40f0f0d1ef600c85df0bc613223ddc7c70f32019c40f47b999c633ac29b8d1e8f5f1f943d8806710a51e8e1668a308f3b06240c3818511a51e4e196832b1a111d2e0c6868718991cfe24182fa8d9b19545c446c999de0cac67c46c5865a0ce472544918c9e4572236c58d04f50fce2ed8f6687bf312c73783591cf90be60c6916885ef03645fd42f588f22fb42488f3685131d948be424188ee25b43a541fd85321a143b8810f047a16920a1c2950542096a09ec205049500a638286d5068e46647e540278cde02b2010d1350e6500661ef802900320bd417b82f90042009c09e90d7078248f430f862702ce112c1f98877074e0ea4069814301d2085c2bb82490e7e43cc7b08db482870be40108027075248f40729245004e48f417a82f9027a0084236802904220e9c7ab854d1d5e050c17a82f9004e0f040b3802121ae187c225862f05ee05dc1ba87ef0c4e0fcc075857d247a04f4144881910e6096c417818f023e07f412f86cd0d922f6c36287f104820b0c3e6428987ae050e17a82f9004e0f040b3802121ae187c225862702861814440414380420be401382f50782059c86b861f089648f443e83a7027a0ea475680d30a9a0bdc31383f302de17a431d92450e7e1ef40c182bf0285009e01080270512219c3c98719211249123c9c021004e0a243ce802900320bdc17c87b9074e0ea47e880e910d615dc124829f10da0b4c71d83591c810a2601082891fa20a2401082f91d2e1e4c1d383a90aee1e8a3c9c79d07a20f3c42888870f7e0df444187110f5d0a2601082891d2e1c6492242898f3a008482182f9074e422c422854d0ad621c440088810b961e4c8d540278796008417c83a70a9a0f5c4358fd10ad615c4821886d0ffa218c200880f0f390086144884d079600843dd8289109e2132010c289109a0f2c144884d0f760084013801910f20f4468b808f084e107442488811e722052010c7bb0512213401083cb1d2d1fbe42a885880430bd426a80208f77108c3dd475585a61d52144c7bb08460bd417c83c1027a435c91e87bb0c5e0bdc0bb862702de0fec87982f505ee0dd41fe83850f3a07dc830878705121fbc43885f510b12136426879c804300841a1484d909a1eec0aa8ec307fa211420e8f690ffa15344074ec3884e1eea426c86b07ae219c2108423109a21b203fc53700fd3afe1699010909b1ee4426886a9d2f0f4443e4e8b8c82421a427c3cf109d3a1617f85009a37192c28e4d1789fa13fc42c92410fdd287e04c81931f2d279627e8fb890ef48f41ea83d910f92136169818707fa0f5c14f8867210a105436f88630d26046c0a2484990fa2204422880105a21e72422c0e50ae23da2420c6c704bd20f613f878690630d1c7794815879621c2407c86310da172c8d547e383aa2c9a368c6d11d7d080e2c6827680ff02f415882030d6e01fa3efc12505751f56732832b1ce91e4e440840510e111968598e8488bb422c2bd43df80420f7c22e846505ea1e4c7618d0e8fa3081413b82750c4e48aa3dbce090396376a3d4c1d903a636423cfce9106b63a6a3c9c3df0f261f44031879e8f4700a400c80e88f1f08d45934487890e3a9a1efc79d0f520f7c1bb82f5068612bc3db878f0f46018c3c947a38c961e8c27e818d13c91e3e3ea8a210f1d1ede17a83430f52192c1ef8377095e3d5427e851d0ec219dc14d878f032224823d6cdcf06b637723d4c2f5068614a43d6879300c61f8a3c9c2f70c27345c1ad8d2487bf1e7417a83430a520f7c43c87e30c23193489b873d0dc20a6c78244f7831a) (ReplayFast.packedGroup 6 0x20462058f3489ab1cf437091c286d313541b4422b9b9208ac6d0480f814e00aa406c08d01161e5a03ac39320ae106c03a4809a11e46742b58c091e5d1ffe08d818907c51fde1df8ca10b1e0842014c40509fa00a2013c09901de019417f80268ad31054225816720ad131e2059236898b131c22684c48947128c8de4019803215a23fac01918f91f9600c920c8fbb00648fc47d98032482a2eec0190bb904be00c812e8faf006460e41238032048a3e9c01923911aee00c86ba8f9700648eb47c780323fea3e2c01923d5134600c84d08993006426445078032141a3e1c01910351e9e00c8f4c8f4b00647f145038032140a304c0190c111e8600c8f308f37006478f479980323ada3cbc0191d7100ae00c802a88e3006423847958b1a41ba3b3c76704b515162a283e707391e366b381cd1a6d1ae66c38ccf1971183e0208bb903a22e522fac4d50b161b020f7c45b03dd14e60c882f28a17190441c4487880a20c2237c641242d11ae27f8d1a88bb10dc29c43498bb2453a171c1951e0d07b632381ec856b00e424342b3854648ea0adc4a702b50a16326915883fb00640f580b51ef907be231897c83db0a7c5d44147831a051a0dbc1d90a1506c61619142823f0a348a6405b814e016a038c2992089007e69581051b01005e0388869023e0dec3ee8017003e068c294837917e2380a038c34910d219448978f11002e07bc1ff807120221e6a038c3ff10d201c400b80b5034a068c04b8193202206dc3e58c5303da06c4406411f802e44bc1a4802508d60d5484e811f03de01c400b80b50fd20ffc808883283df02d441d87a50c9a3bc208fc869069244bc235802506aa427400b81a303de047c3ec886d10dd07be434801703461f4c4368856823f44bc1a48347084e005c6258e6e80e306941a48f790f32005c038881d0f8e06443e182851d7620b436e829d223901c60d283491ef202d43cc8097002e20ac539881c802f02d417181fd00e2025c00b81ef03220acc216811f0e8606940d180ed01de1f1462987d68567005c1a488690ca244bc78887d883df005c3e541b7823e06dc41b883f085602d4171881f01de3cb20dbc3490ca23bfc897401780e20d244348651225e02d40db8017101a06c4788883b03da1c6441f41ed816a025c0c983ff016220d4337860f0d7207ba00bc1a50346314c0db8837085e07b405a8071012e07f4897834905c6007c00b806d0316018c07782b30cce1a0c0898719103d0ace0d282b505663382212c427208107b613f81a503460a2c150880d0406211a0dbc29b00e202d40db87b51e0906de0fe82c300e202d443481b703da06c477181910cde3aec35c86dd03de183c17941ed816a025c897834910261fd4212837d233e204422e8816836f21a40fe82c300e244bc1a4802508d607b40cb842506f60d5484e81b7022e047c0ab80e50ffd07b61a48651225e3c440db811f10dd06de0d281a318a617d40c880b5012e0b8c0db8743034a068c62980ef10c906de05a8097225e0d2417181a50346109482090fb0e8501c600c81fd069221a4328912f016a11bc22f846b08ce1e6c16187951e2247043d2878d0fca06c43cb829b036e1e9c1bd80710f420ac41a381ec836f10ec1ff81b716fd01c63c681a50a5201c43d083471c5a07346d140718f1a007c0d1801706f60de43d3807107fe20f465b47e5834a068c3f282b11be60d6c6f847e5834637ac1ad8dee83fb06941a48f7903fa20b43cc8869103a0a1605a83490ca244bc0d28f790f863c443378ebb104a1bfc36e87c7050a3c14413837b013e2082142c1a5034609fc142820310111f0e77180b483fb06941a48f7903fa191c40e41fd8fca06941a48f790f321f0c0fe88088fcb06941a48f79053e20720fec1a506923de40d18c53104615fc07787e5225e07f43fb881d20d6153440741fd8fca062c0d283491ef207f436d82f310391f0e2cd828d0f851f9689781a506923de41eb8719104d1f0e12b81a506923de43cc80b5003e068c00b87c700da018c0d882ab19a11eee329902c8f6b1b7c33b8ee28f6316348ce47af845242a22fac42f085a21821a4c843016a17d41a487ca8beb1ebc2fa87b1109620ec2028347106602d40f581f906f6216441f47b1908602d40f581f90f5e17d43da87bb10ea0d1c42f837b0f611eee05a8641058e21c43cc47b5816a07ac0fc81a310da1ec23d7c843016a1ebc3da83498fca1f1c1a4878c8f6b21a429487af0bea068c3d887c306b633723d8c8430f7621fc3d887b48f77214420587b590d640423d7c7cb109621a443180250346005c3e18529011e106492545f5908602d40f581a3109e214c3d787cb10961ed440e81f90f8617d420c8529249517d605a883b080a0dec2fa88328f5f216c05a81eb004a11ac0fc87af06f60d523d7c7c310ce0df429488730f760b1c3d748738346330c66a81cd1a31216e42d80b503d6068c3f281f910db1f0c2948e0290b702d40f581f90c821f0c05a81a30a523bc4701878c90a7210c429885b10da21fc163882690db216c433886d0f63193405a840b0f6221c604b87f290db216c435c64d032a02d443582c714721e62435c0b514721ec2434c0b503d607e2433c7e5058e1f1a431c83f0c7e102c41a485390a6216e425883f0816212c42cc63f106b02d441a879a90a7214c43f864d016a))) (q (q (ReplayFast.packedGroup 6 0x2c36733833919fd2c1e723823f1ab92c0e6e28339197d08de11b8dc895ff030c01545ff8f3617fa576c0c701f906ae242803503552ba624084851b091bce37983da95cf1c841ed4ae18fca10ca56fc543042107860f082f28f7b0b943de8434959f3b547e48752959704b452ec1290055291e1de8e04948b34141968e6489ab1354818422b8e2a08ac69c4a3d8c3e112a51cc1fd03e928ce02a80510301282e2418f8693cb17341668f9892fb08fc7b0481d8b16170a405c80b103a04240828d36903b32f40838ca49017202c662416d82da20724b6c16d1f6920ee0b6883a894705b4251480982da2022488c16d219d221e0b690ac910b05b491843c782da0f1a441c16d189d21f60b691ba90ef05b4883454182da150243ac16d23c5213e0b68d3a908705b464e480382da3cfa2e2c16d0b89150e0b685428f4b05b483140c982da03223d0c16d0f491dee0b688028e7705b479146e782da1dea332c16d1eb118260b686088c6f05b4797463182da1e82311c16d1dad12f60b68f02887305b4766443782da3b3a21ac16d0c6d06060b6818088671f2c2df421f82da0524766417b82da2074190416d82da2f920bac0d314b905b60b68fcf02f605d4194884318b62c0c21983a116da2fb43738663043d10ce0bd817507660ca44428bac843f11e45b784bc82f705ec5818335162610cc10f8ba288671cec0b6421f843e0734593417b887205b41a08433070105d60b68433086e0ca40bd843502ea2b2c1a08a4716060ca44218c5b0c46466c33286ef0dca2fb443a46239606188c21984370c6216ec634859d15d905d60bd8435086610dc42781751606291c6ad8ba7039a2d9a0bac4370866213c0ba8acc909f0ca40b6821f0c4610dc318884f0b7e170c1a08571146521a60268fd8909f087c21b884f144e09fc421878682f7087c4218623086610dc3188439147a2b7c0bd85710b7e09fc3c38a9e886b0ca421a484f82da188c31885711f9e16ea21ac437086a0d6c1a38ac9109e2ba421b843508662b9410f8a451086188c318818f0ae216ec36684af13ca2b9a427c437086a10cc1eb8ae482f710cc21b843902f62b7a423c327145d0dfe231845b09b505ee21b84390d7905d61a0816d82da0dfc59c416d82ea05ec0b6884703aa087c593417582da211c0ea821f02ea2c9a423cb0d02da04245d9462b8672220a0b6c16d02f62ce45d980310c561aa437590788c57087c530417b967205ec19c8b0282db05b41bf417b864e05ea1bfc37f0652211a1bfc885161905b60b6862b02ea0dfc434821f020a213c10f8f61169d213e124884e90d3087c21984370ecd213e7b08bc48c5705b41bf821f086610dc3b3884f01ca10cc2a6884318b618ac311843510ed213e86d854d1086316c1d08aff04a514c622d84d886ff166c0ba837f0b6e22140ba821f178a14c4674437f8c4618c443e85ba82ff0f2c549417b886610e41bf4175886610e4193833b06fe2c0a0b6c869109e05d40bf817b02da306a442c21f1ec1220e0ec8b2690d32d844218c5b1732087c1d2886911030c9c7b0486982fe05ec3118433086e05b40ba86310b7e21a243fc5291ee121de300842890bf3f640fb8f7090a71d4c1d64847864e0cd45818853066e2caa114c1cd1481087e4218c5b10be08a410f823910e9087e10f919b160608a40e68c2d066a2902114c85f10fe087c581919b045210dc21c8bad10ee2ecc01b833508f20bec37286ef108e2cd45d1487f90be210c62d887f164a2c3411c83a5160d21fe42f884318b621fc1d28c2d176608e45b6487f90be21f64218c5b074a04145b6421f90be087c2db886b842e0ab2433c3371481217e4358bc5187208e442f8c1110ce2e1a43cc33710db0764520486b90d6217c5fc8b9d047e2d94433c0c3042e210c4338c5a90d7217c10b884318b608ec11e8b9310da2d3a433c15521c508a64218c5b07120e7c1d08228843f087c4338c27182a08ec5cc486790d6219a42fc85f044a088c1108bc510ef210c62d8875874a2db242fc1fb17a2217a439c5b7055921c6198886490bf07ec42f486f802240aa42fc86f10be2e72437c86b16c9087e13f886710d6087c10b886f046a08b461c486f9086316c5c9886d807e05545c7486b90860e9462d4869959a306a433c86710d22d841168b6490d308cc11c8c1490cf2e645a7822f1739087e10f821b178921961d9884717c64252431c2950522267a430c03d01d1217e5ae8c390442304242dc4a109b521464288ad490b316dc5174853886e10e4902484787661992114c435086e08a43a9884716e514c6297853110a62eb242bc59b145d214e57f8b928b0b16144a5485187960f54567484f820a041c58f484b81de424a423cc7b047e2eb2114c847170e2d3c1148b5a908f2fcc60882271789210e1ac8a4706be3192013c18b004d20fe20587868b4f0a642d3460f983e183a2c2d081126503c62c280f0907b004c784483b80763ed241cc6410822051a41bcf7319411af61e58ae083d314c423e85eb09ca156c3b28ec90d7a07a241ac6f704291fde3fb80f5078120ce320916c9063102c808482d8c7a13cc81a482b8b1616fa413c3d11ff9209627991649047061420884969043103461a481f8736037c1d4481d80ae31c240dc4d3099a11c240bc63d0aa20a4c2f990171415204e09885e521c1) (ReplayFast.packedGroup 6 0x338e06580c719c6083a76bc25b1dae25cc25b8a369daf12ec8db43e987d20e72755cb6506ad30e67758f0f20e9152601e806d0092012c79888611ede005c1528bd70b1a40cc2a4856f0ac2141c3418c3916c115268df848b113e16ec3f783751d560e9c2a4839d069a4352275c4eb09da18dc90d4b6589d62d92183c47b060d218e76b88630536288a7d5c14321fe46444d54bc5978a0a925d6c84f17593e6e06191549f33227c32b85c10a62213c152472b97ae2d821e3c72b078d392e19a83291c953e5e206894a9e7f12ec79f8ac09f0f3cfc4d44f838c2a406a7a7c36b20463d3a5edc2e717b53df6884835506a617845b04bb9977229a27aacf7d1eaa26a27bec2a124393de6230845909b514c6313861d0b75118e23185309ed30b1c4cb4f5d8a8a18da7acc2d314dd1a0e00b806d0d0611c27abcea507093d5614f89de9e9b31f48c74f3f897212d44d54f398c4e336a112c64704493cde5c387c69e6300547ae4e27875e0eb420a839c9aaf389c11c82211aad389e71382271ae13cbe32088149bb73d846ed4b5788f22d5c17d4835875a094c06788350739212e05c819c904f0f2c42547ff88061ffa112c29f104d07a611281e89e5b03944034bf382f22fca5eac53f1069207e20e881e83df11a40f749318a7e2f5207ac0f52191056e02b815a89cf005c23841b59262139a0cec19d036904760cf811c9e47190c7d54f1f8286409a78cc153029a20ea72ece5d081a102c14d890c9e130a8446b4f07847208ec6b54d878156361a281c0170a053c0e1288ef7a17a0eb2779c3ad075e10741ce4ecf82324142766cecd1d9e0b44169891c9b4f08ec1128da69de33bc45158295134d3bc6148829b12f11a661c88699243d1b8e7798ef08d2b1a545d9467d81b224ca27ac67d09e91a564bb8ef70dc6263c34a88fc9def25dc68d4ef385360a8455e4ef1934e0a7c4ed4ed790c625ca767ca2b05aa24e2766c957157e0b3c52b4ec388520fa41d647c7a1be1f1a75cca411b65393e1ad8e4e9bab356c30683c30626375275bc0cb030137ae6f589b5217e267a74ec95319d13a5e47f89bb05a6267a711c97311fe26d47c1899e987b3a5c711492b925630f451582c914e930f661e82cf143524ae49c8c3d12553a5e8ab82d3058a2672711c90d22fe23f2580cc611ade37041138e228ee7190458087729d270f3c555454b88520e842ee854a9cff449412d43ef87de10a23d1c7a3142906c60d88ff29cfb28c42438a289cf31e5c1e14a81858a2a02281c5031859391e2058e469cdf1aec2db8f6681930ea40648b8a8a8b15141d74e65922e288c1698a3a9cbb102c206893e9c8f18fc7cd8bf6804318fc01082e097472e8c21a4e3b8d7618da716c6510c09022604483529c4b0a3c14e825a9c0f15ac8ce86271ecd363631486048f6f099c12947a9a3121ea43db4683809a1fba17fc0ef02260bfc3414cd399a607540e78d8c99a732fc0e48cd29c0b38147038dc503aa3422703c1d703b632fa702ce431b5e07646764dff995a35240e58d389be734241978cfe9be336cc72b81d919e937be0ea81c919ad19960d781c1008219925f2c4a317c91ef632a85210b621ef241bc83718a517ce32085f3202e41926f5c9bb136a103c47f4da387fe10344824d8fa176268a4bbc40b12ed04a6160812915be3e4a6c3c2e70f3200ac0c080cb04f936061558215049529a64d6828b14d135f667b8e5d03b236d269dc9a7050e261a613cc27134d347e4e783cb13b92c4e39d8b129a37269c4ed8997120e345e323916c99d32744203890692ef104448347e992de25d44bc895f0fd225da1e3c3c723d211c25ccc5931731338e17281808033005c00c860099c310dc06483ac99b709ec919827c999f1e641554cc39b1e330a1f6c08507da0d4a64ec313005531f6150829b153531ee4da83cb136131c690a8acc98d3133c18e8c772105319662984cf19412b8e6ed81db1989282607d8597040a09f22a2c5450759172657185c91411316e8b08abc989f222403288fe9897229c03289b8987313b41ba4c2d89de11c2613c3cb1345177e2f185df1035281e5018a06983f12845198b348b53190c2d44b95857e177c5ca4c1d891221d42bd4c1b9e4a13ba60ac08506e9150643a8541075930461ac8e92981318bc31085be974f0b9421a84bd174d3016319817907892fe63138bf897f7103c89d4bf989de2e1a5f9c0c715bd2f960b6832297c7041467d4bdb970e10d25e8cd2506723a6a248c58d054612425e2c64f109d2ee6143898c976724344d689e321fa27725d6c665038906260c4818511452ea613584348fef3bdc3fb40d181a200aa5cecb9d157d2e9e2ef8470974740e42c98470973b0f2c5584b99862212b25cac5e308e12d9e5b38cb3020e34925c9cf4b1d392e262518320970f16542c8847096e704bc1fc4b6589da10d25b0c5af0b6a10d20bfc17f152d291e5b2810916c1168e02b8a468b3f2dcc2cf8e830b4239d22cfc59f0b4639e24f8c28713e12c3619483351ccd1e4e3c98b0c96e7391c721859d1c7d2dbe0ad834296db12a49264b678212040c6be4b65995a041c6824b61820635ba5aecced22be38fa5adc2a30b812d3e2b68b398c9e180259ac1c502461e640c04b2b82e205a40ab43c993560f244d14b2582a605340c04b1f99b60ab2589c0fd0301)) (q (ReplayFast.packedGroup 6 0x3eac3bc821704ae48546ad8ddb034e13042498cd70c5636420d3c7490e9e1afc35581a71b22097466243959f561b8c2a68577187a39747af8bb311fa27944c741798a5205e465b8d9d06e3395c67a8db3067229020dac335066e33e20bcc529064e07dc0bc92151ff905e60da81790a5214ac2918327196e0e541b88e20872b2cc475c437180de3e6c56f41b582f214a4193837108b215cc0018cb71662356c0da8a411b720d7c6da41b586f214ac29181f7073e0e941a18313002e3c6c04d9141072a189c1e1816f17e6203415d81b4872b005c21a8b6f072a11740a98123122111760cc83b990ee023a1cac015011a44647c981b486e305e4294852b0a460d0c1b88395062232dc6ad8fb4872b14a465b839508ba21d21cac0170af61e6c3024371874a05e429483790a56148c1a18cb70a0615ec1ca85fb06220c541dc83708a07150422ec45d0773356c04e4395802e15ec20d879b1e4a140a0bcc5290772122c2948343064e4004189801702f20ee41d780e101ce00ac1d383950a462e6423883951edd0ee62bb81790a52148c193900117320d0c189852b002e32dc1dc80e101ce091c072802b026e30f404283de8773159c2bc801707520e5c1dc8ba71b0105e62948ffb09163fec2948523064e40045cc8343062614ac00b825501c2039c072802b202e163c86990cd0a9605e42a1501788e23dbe7b785e30de93fee2948523064e40045cc85790ace15dc1cf8ffaa00314a47feccb71ab63ae27fdc529064e32dc7fd8eb91ab618cc9034ffb802e11c429483790a56148c1a18327196e3ae46ad83131ff63ff421a83c30bc220342144ffd8c4e2dbc0fb891107da140a7fdc15303313fce4dc83d113613f2e4d988ff133e1d544dd4f0985363c227cccf6f011d1bd612686f504a93dbe04284ee9eb70e541d645338ae20a0614582810a652ee600b82e5174e189c28185431f2524be88d83d706db24bc1b64a6994d20a6c5dc44a7899e129a78cc4210c0d16662bb8faa86e30dc42cc83429d1f13f42634df1814e3f6263bc84308e11fb63f69178970f2e1c13d44a7a0aa0c7463b84a704f5073e8ba81cf1be2335a704c50f1e31073e0e881cf1a4537c60ed81cf1c11316e1ad8e8e95c737c457181d718b53c6605481f49e07229c14f889884a3094478182070a8931ee63d83d5079e27222ccc43509461662779cb8704ed3bb68758f529bdf00cc01b8caa9b9b122426c4dab99422a1a6a1c17103e934fe031818b1f412b9e374859d15cd2be657c83d115dd15760e58df68aaf15742278556821702bc805810a98b707546914b3184b60f5c4bc428b852a0a6c1458a0c8fdb37bc3f64b079c0236ea57bcfd9003a4882543ceb120f646fa52bc6d309533b6475883bf078212a483d4a1f866e0ca46774a1b8b1a1b02500d215037e3dcc0e080f923d11fb63f68cc48197032c160496d960e36ba4a5c0c70425218637b8f0c8f6f429462d46bd987a24b450f84b706d91a0e8b482f3216e2bda2a4c3cb150d12f650d82c714ad0fa62ef8f9286db3f2c53c82cd15890ba68908a5d057507764a58a9d05aa24ca06dc0db05ce0a94155857101b60b9c155863305d201cc36681f881b701cc1b682ab055a0fa42bc80db06fa25b206dc36d055a0fa42bb8579048a443c03982ab04fe25b4289837903ee085c039833f19420c9c41e805d00763c6404781351ec212f43578d5b015e19cc35981dd03c6124c06d835f1a7e1af401b910d16ad036e6a18dcd1b5600dc06d8bec897b37741af8dd887d30db4156883d16260db41568073067e0aac6508f3107d2389c0f7825287d301cc19f836d055632847988545055a20f41f485230a561edc21a43e9966207e21b6cf3107d2422c25e85af0ae20a94430836c897b01cc1be81f90cae3cc47e78f99239e16ec2c38f6f1c4d0fa6039833f1e623f3c1f485af0b6a15c42b0856f054a152401e8eed140240cc0fc8b090a4612f4341454987d216bc2b882a506db01cc19f8ca11e6220f47e7803b1e3201b41b6903287d301cc19f8f31107a3f3c1f482a506d232840fc83850a922cc21f4c83d05460fa4589c0e51fdd0fa67e780730a62227c19f8f31107a3d6c0fc83790a5648047b3854107d23bcc0cc8b130e7602aa7adc1f7070a02a47528f5b1aa915b62b68531169d3c6641e803b1e32023a7b7cf311f9e00f41248f6f03fa227c0fa4991953612dc54c48519376267c163899085db0bb4428494b85a20b3c4a54fed9586100455a4ec3953a2a5c2008a9496270eb47dc84291d862c4a7f1ca7505962afa7efcfed236228ea50fcc3d125a12dc4974a0180da013479881fd02a3005c0a846bd9402459c50f86bc94031e1c500908692db2ef40fc8f31107a005c01d879903fa489c0a8c7a703e9052e01e8151029625b27adc4611eb61c4a541c2d315053f7612181ee845748d41154fd19aae37127e5c92f12790fa61d783e907592c4e1c98b129f7315c41d74ed5847229821b6c3a9075e2e2c5678ed50bca0db27c2c62f17f13dae22b8f849d6f00dc7b540c7818e3ada7dbcb990f353ed672a835f1cb13e1e32b92229efb16342dd45bd8c6618942de4f3f9e7e3e1a725ce4b22510a0614a8280916b22e41e588b49eaf294c1e58a4896632cc47ab472b96ca0d421b6cbd70e560db47be4b31875a0ebc6aa83e51661) (ReplayFast.packedGroup 6 0x74c74d4e1d9ec236561ad8cc29aef0d7c1ad8d7695bf008c1cb8e788fef32843fb454585ce10d42a280f31b29254e205895287f70fec56f4a5da412099c77e45f38aa217ca4abce411b6a088470e44cb92362472056c18b015912b630f84ac8247132c255834281a3048c068495387fe2ae2332c66512f125464bb8e5112192326464895312ae10144a848f3857604dc52e48ef91de23b420288f298273abc6094e51881a27726cdc0df046d23be20583ff11dd34a66568d7103b234e2663c06311192b86701892f0f51298e6ad8d9a8f970a6c53141db83b634a40eb8cc68b871f2c2e184cd15c1379e0d091389bab25bc4bf82c712e1087e1188b631c4105ce0b9821e9b3b417c11847dd961e1f72464c40d11912bfe19f8f4e804f0f3c01348958b262252128c41d04a1207632b881c814302840fa41a5834a2bfa60fcdd51b392cd60d18c1e902f068c59a42ff879e0bfa348c1850d21087e0b2821e89070b4440b40078906001a00cc64f003117ce16885f2972709fc5c94dbb93aa100c4ed4b9f84622e3c71049f184623dec710496d93e227e2009c013173d182607180df0055032e10880cb041d04860ab8121024e0e72301c0c31ef6151c10643bd877a060220bc653228908f632984170c0508de0d780410c1108c611e8de7046208dc69c4231846208bc6a2423d92da3c1c6dd823d1a6d393e19e83749c2310345da4daf9ec236ba6f5ca411b5d379e119822d046a35d26f1c27704ea376e30f91469baf07f40fc4a05853e28b2464c4111409225618883be911b454444688c9058a2252586cf291efe07d241cc1691071246e1ff840d1235028e051838495eb2bd416647d5961a1f521fdc2e5041904be09783fa9b9f025c2ac47dd802e311c3ee4dc3840a3ce47c940c5874e03141ce4af587b20db2503c933080e2a52502c40715e9280e5038a031409031606283ae9b7f05c41ba4da98c2a3ea2207c9e313b6103c4854da79ec2331a2d2c6450b4936967b08dc09b37290403fc07f1b8134f65208d3c9b3327744d684d513c51a5661e8d5b0d292f3e0458a17811a00aa060c03f21c62e3c06082ba922f285c51182c5122d23ee3698ed9179d0b0e16188fa9b2b3e6c13e4a818dee04dc1ab45858c762cea166c58515023d6415782cd0b09364654c8ad905a6251a6c4c2d312e1360669781cb1c2133a60ec81cd19bd2e365c68dc499c73d84653ccbf1b9236546d04b8d9b8216746e4480f9ec237123d1c3771719119616582c3173906c60e68ca683431e8c0d0846503611ed63da81dd1c051e8e23287a30341028e1ba80a3101d249e161892699af031c4424c7b9b4633a2256c62109592f6e6d48d8903a632ea0e1ceb103862f6a2a3c54720c131c63cc827c982b471417c4bf98c523eda5f9d0f921752f965208dc2976741c44f04a8195022a725d1ca1f03f12a2676f8c80897b12f47f182d105862a22596cb2d22d12c8630f8b20897b12f45154b9993ba3da44d34b6f896e1462590c6270c5e2e8a422cb2110892d1e6668de703a63662598c4fd245d2cb67d8851880ff375c6cd8dcf00fe36921c8cdbf07223682590cda71bc608847194a6599c6084250fce091d623a92276c4ed1e35280612d829f144927960a9814d1221076e0ea81db1bbd25964b788f7058a25c21fdc5dd07f520e60b8817d17c91ed674b8dea8d931e6c300417b82da06040bd80a300550c767fa89a2840714fc101413b863a0c7c230813a8d8b1b1436447859e123c0a29cca1f0a7233d2335c5771d8919964d382d113b9090629782408c5719043c2459596422d1c2f58b428af7020460a454b86b633c22a1c1551fdd14e61968e488a6744cc8a5888e83bb0774732439b87360d7c72745038c4e12b21cdce5f06b23942128c39b190105fe4b8898f059626b20bcc17f07aa3a4a09ec50302f214a40fb8f730a6604f41288d0f1e99094609e852902f207dc2998f731402140c7a6866b079e2abc14d89cc827b05e40fb8f730a5204f472b8cf51cb23924019847f15c62cb46d9413d8a5205e40fb85331402140c56686591dfe14e4291813d06e23bfc50081af008215046238b0f1c4e3c747b584210f762e2a09eca011ee6392c5668eff035e01042a58435027a2b341ca8fef0fe24504890858506da0f4454982c514f904f677f8a01027a09442bb857b0bce150a2bdc217082a0ea41f88f611ba1152e77f85950a872c3c78e4539961e06fa299c655218e3d0c42786648a0705e429483430a0307dc7b94371988e438a0e7c899217e228a0dac215217a29920bcc1b502f2195429490c71e86213c29985c0836b05e429481f706e232dc29481b50b82073c1be899f211615c42b588ff12e620e44dd41cf8caa14a42e1858b0b8231ec613834306f215ac17e8d1f107e19044518967137e14e4877850082f3073c294817906fa1de47a685031a1e0dec2534503839e1de4294817906fa196477f8cb71e9a3eac3e89115187a0e5621091a0839f05e4294837d03ee32dc0e78371996e0dc20e7c1b51372267c44d89650c8e069e3da853882f314a40fb8179034e073c00b86e31f561de47a68d9d1e06343c0c984a70a4614ac1b587d12226427c5fc845d072a30f41a48da3087e1cdc75d8065015d1176046808b0f8d073e0e78c710ef1069e294832702f207dc289912b196e))))) (q (q (q (ReplayFast.packedGroup 6 0x16f46ce824d1baa304a0d4cbfb0082124c35286a30ea2198c260833916862c542ca81a882fb05f4774842482fb3ba402081af0c6a05f409e8bfe895b2f2c64c4425807e00f404ecb0f00d900f600b803d00da20f40258155029e052441d862517d6112c3198fcf0c1e1b0460f809c883f3f7c51d8a23106228d21dec3ff080a27721cbc3bd086909c60c082c104e210d21b4cacb1ea10ade5fe897e856b1e9c0504259912e25e44bd8c3512bd06de1a38fbd1d963c8a08ec3d91a4504065a7856c80fb2c841df407994a21bb203bc13d09bd00260048df51b5a01dc0e581cd00f233aa03bce3700fa004401d8ceb020236b401c8e37090201dc35486eb05f60ce41968e35122638aa03ece3700fa04061ad8e2e80fb38dc6d68039090201dc35486eb010a023c3ef835f1c6642bc714808504020fac115825300fa3d9c6ea407d80ee1a8437780091bea0e0c1b1836b1c6238ac1948b4a80ef0ad46d6404d809a2fc2004cdad1c6e120403e8ceb006200248588e308013002471a811d1c6e01f46758dad00623854272848103d6303437286ed1d921aac27481e7035a38bc03b822b007e1fc40a78149166901f600480799f9e38d2004cdad177a33ac08e8e1503d6303c605876f0d4238dc76484e503ce002403e8079067206dc0c58743020238c208ec3691b5a096471a876f0d421bbc0188c0f181638dc70a84e51ee638ac02282b705b6426408e818b013203bc3a14369977a33aa12cc259042e12841268c57108e3d846d642599ee638ac7ec8055003a21a467584a10382068c12c852909be0c9c1b4823710dd0da66d6833184563d8212ccc0d04b238c41988e2903f2148471d83690f7a3f7a1abc86f009200440b9814f0e750bd66cd90e2833f067c16a8d88833f23dc16888fc809f399475a91a3009e028c72b8e59013a022c1af835b1caa393420f85fd029a054c0aa839f175e19a41a9835706d621d48f0894b1ac6394c70b84e31c92386c29b819f05e909461938386809f1c64046808b04a2109c00b90410c1a39e41cb802b009e0c4c09e838684a3109404591a31d6a028c38c895b159a1abc21385731c820e6c7e8837906d63eec575805d1fc6459c1288c7717690946213808b011a028c00b85d9024e3c44128854100563e042564fe389321eaa7e8c3850dce0d527ddc36b06853ede2eb84ee9d6b39948d1856b1f55316e62d8e989ccb109c8d04c9d802e203263bc3ff07ae40ea3f4d1d9032639923e9ccb70fd11f1681883d721b9181605887c114c504863068adf1939028e0468605002e1c648d18489024205546c6856b2436136424f80df07463ad478680a2824318148d18beb0e32048400b85ad0c9e0e1c1c287d30f8a10d2090c60523462fac24480172436118c24d84d91ee231dc24e849f011a005c045860d1f6e04841d44fb782d22ffa3fdc61f0ff53ca600b8f28966b07c459a4b4f802e1f4c5a74c778bfa17ec43a8c769f6307dc7ec4faf9b620d6c6dc4605884e194400b86050d7613445174dfb82a6053441d813c9be701cc09e4d7b9be63a926bbcd771af5354e1ad8d529b27092415444c9899214c2570cdfb1b262b827becf7d054909c61388cd69707116c22b8b829f530cfc1c34aa19a7e2a827c2c3810c720e0a7bdc3471f793dd639b81611f753dbe07783cf20a53da60c683d10afe0a7c30d42ff81320bfa7afc0ef079e46127aec63d09e641d2412c4fd1049305614f8c149eb3062c03283d90c8e0a7c8ea90869e9f02640c58feb22d53d263248faf1e453c867a486491e413d264ec864313b53ce60aa83708d3f0cf434f4277a1be09dc29f84709e531f4c59c46d18da21d7a784c577069136363108d8c8feb134c3fa4f079d7a02ba489c49f067a244a781c4191f5915a620a83930ad2112c31390c2815701240554e8d809e412a6dfc81f179d2a065408dbf0575344619b8d10929f0f3c4a74d1186523442699c18502810c7618e89809a2b074c6994b7f93522dfc4ec433b9d1a0cbc19d8d149d8b456c4a44e8d9d1a0cc46974e9b89722bea13ecf8504f93a5e66481051a81250e4a483d1128533861d783ad19c210745928797073928de51d84f3146d3a4e31086290c01399e2ed84169ca3128c191492798a6420c1924917922e394416789269b7736ec4854e6590f626aa6becf750b51076e0ed8d7c975307cc5d44e5d86323282407cfd1101d394689189329c83189480a4c1186be304270ed009199538363fe8b389637187c3138b1b208137ce36981f51c1244426efc5b71eb92b865708dfa97f711ec23b84751bd1246e516878714a5132e48d84ca97f312d48e249919e7e26425ebc9b709e626ea570cddf03923832526cdf306760cc473344cb8996101c5264a63831a062c469483593b213cc4ee426784ce1712364c971202225e20adc15b06d20ab234ac52716c9151646888d3080223622a0c3990fb1140e5fd8f4887df180428186c882b70fbc07380e50486085c13f8327002e0df41bc81f70a52066406d8bd7068614043f88b0f077223cc0ad86cd055620dc2a08545074246822a2ca631c3a33722a0cae10d290fbe294848b0a4614ac1bc837d03ee0ebc00b80db17ae0d0c2a0850104a620d41338265086a15145fc83ef062627921f7c199161e0fbc4884835855648e441a467b8de219ea705cd251c16) (q (ReplayFast.packedGroup 6 0x3152037c06f190e005c01d8009065e2ddc01b8f9d06b631b43798c54865f00ec0aa8c4701d247cc5d8406f807600240378155188e03a43b6821706820cfc7b08ba1065e2eea037cba5170201bc1ad8b6a80df005c01d87dd00de0eb25d2c009002e00ec06980371f3a12141738341193631cc1ad8c5f0de701bc3ee4047886210bc023432f885e10ac19786f295cf01cc5a246f38b3a1bcc5e34485885e10ac242473f86563aca35ac6b5178d121619a8ae70e7d0da6242836896930ca463f472d8d561cb2415c65710551a861958bc680130024651460388fe0bea004cbc30d42002419b8c8c80133bd40044031886210bc022832d06050026350803109023a9c53081cb03aa085c5f48c25186e3b54110835b055e002463387f104c6180a350cb490076005c1ad8c67010a1f741af8c970a8601bc61b82af18f23b54350870923ed27960a9814d0e7627925c4c0651322402c08641d19f9e07425c2c341070d07460fc827f164a07441af8ae096cb0a6c54e46379d5207cc31b4b61832246ba5a7cd0f066a344204dc88f013622ba089c06503161cd439b86851d76044c0b0899086ff15348ff417d86fe161c0be448f891e09825a5c63d1fcd2d0e1648ece966b0f644a14469935647644ed41d183a207240eb8e0e83a337940e88d9680df01bc234427180de09c21cbc06f072d12b603784ac85cf01bc17349e580de2792592c06f1bf501f6037807c964301bc7284b1580de2ea257bc06f1bbd0ee603783b895d301bc66b4adf80de2c920bdc06f02f5052e037814a959701bc75540c780de031a275c06f09d529960378b648e5701bc3954a6380de2eb2064c06f019129660378c1c94a301bc5c44a4580de2d82519c06f1465205e037881682db01bc0b6483b80de20ea251c06f094520260378808922301bc488488780de221a442c06f1109220e037888290fb01bc43e487780de21da43ac06f10e9210e0378842900701bc40147a180de1e8239dc06f0e751b9e03786e68c6f01bc31b463180de18c2311c06f0c4510e60378438886f01bc21b443580de10d20c0c06f0301070e5fa81c29477415c1c98dec942f07ec2a680d304a526460c5901292b70cd4865494b832202647f587aa925322f4388896290f33cdc3bc4871a31626ec20589b490d3264479f899e90cf20f4777484794b229046e347f7853e44722bac5650aea11c23ecceff07091ef60cb84678846022c7c58a168647162c82b40c58e5215ac2ec85d5018900ae1918467005504ee1b5813a86632914194833719fd08a61988cad177a352469c87bd0fb208a46b847d986623f3c65647bd864e1ef46b68331195a1f5601d8fa28f7b0ca46b743319a720cc402e8d2910ce35ba198c05d1ade0cdc43381d51bfe35742508f1509420cc47b082630d5a085c0e0801d170607dc0f983fb0b723dc2380c1f31fb108be2b89162843308b410c822f1a691a1e0c5868720a51446203870082cb183c6f2412d8706068431482c102e205bc0b28f930c5e04b422d84d30a2229940f98cda825b068437b8629058204b47c9801703f23fbc3d38f41067a1fdc429478d834201ea2d2cf3b189906ce0d98ec48b0316042d2409b85922312037c06f01351d462508eec8e831e346a346a586d63c6a351c38102b60e1234ac74109b111a60a9808507ca2bf45d7846919c11a0e5d989ba8cc7253416389288c6b341469385eb1a490d767398e7706ba39a22adc3271f461f5227ad1e7112111f623e84f50ab518ce2b58e0c819b40c439a877107ae19145f38581244a0332236c2a308d9183e1ad860e8c5b322c76c82108c4b148c1c3460f86be3a543168e910c4a35e401b847f0c1e0bec37686ab1af2374c76a8e6c8c5b0d7c74a86251af231740a681531d22041441d8d188c4b05541b882171d22183c7b08dd28c1f0c9c19b876d1a310e3e825876d01ca0d5a1b4c6a70e8a1aa411f852f071e2e9215ac01706d1009601282b486af01bc1ab4605815235ea300c01515bd16462c8912c82e705c40b945bf80a248b22dec18f14c50f1e782868285cb2bdc7a941c38346070a094c2e502510a5660283c682230a5408843e9802e0fa22cac5db21e10d9e04c811b068e34cc34586ff0e460d9c30a87688a833dd48334527833e26b44bf82cf1219129e2538ca08a4314843228647152d1486569864d153513a60c990030c09138e85087c0855f138c6a28fcf196a0abc6bf833709d1138e6c18d7f066a138c65a84e91a8a07345de8d4c89d329046a244e39a8a21e46bf42af839607546a682af1ad5130678587d885b300ec8e342afa14607dc5c281f31a9e138c15782d909820022271cd8503f23f3c65a8b8503d607cc2718d4f09ca35140188ae903ca3b2435081ad042e13a45c1822a89d312840d184d909b6177c31b44e39a9e07cc0f58b8505b23f3c65a8d4500621c546c28ae909ca06b479981e485b3098c35682d9003a22142dc85271ee113061588d74895b1a542754425884a10442058944884b3e5c56a42e797e21db4024804b164901060d78041161e014402a8b24838f14247db41a99ee2486c779417d8caa16fa03dce3f1c3233b46fb8e3d10e238e2037cbeb0a52144c0be862d0c4a1804037807b05ce071c10b8a610d4a1d4406d81a9193e30c425691f1193106a602081cd03510b9e17282e70c1e) (ReplayFast.packedGroup 6 0x7dc045808d1b0e0a9208ac37d06f20cfc19385230a5219542cd8513161e311c2808d512256381c20984350d9a15c42b7842f06221f341ee86f71dbe06847018229108e0f7c30783e7098a1d243a787090d5604541c8442f802e2ee42ee81a1085223247018be4885b0b341ef442b8d8227ec09e441394ca1a921f2c337066a34b21c7c6270b162c82099c133030105ee21a85dd159504ee09d891306d6004400e80f907020fb4224817a836b3b640da438d9aa635621c5c10717c50b262088d2081ff064c322806307ae0a848b79067149618640b0815d01fd0b0e4b282c311fa0b244c742c3859e0b0a1acc65320510d5e244884309b50d2e75e907e860315ac1808329855a013a181c09709d1069e45c81a713d50c06122804e85b307ac05a87a684bb459c1e583d7155d00060008742834b000434b416380021a6a097c00102c504260008666817b37446bb823907bd01be58a82aa8063304462d400b9fbe1f7c0ee400995be2c3a002c48910ea11c2000c001000a0cf424f80090912136c2948005801600146418bcd1761002e0028b3705b200060028001188500160378005001600c40838b1c8063002c05e806f006200245a0833d10b102f60378005006e0f9437681050d562c2c76a8b2280df0b64018c00100162ca401883351f9e3122018c001000a2e8484b86ed0d563b54614400b820a0016004800507460014004839f17020d7c5bc4005800200145b482d9000a2dc40008b69085e10ac2758b0500160cdc5be8031067a215c1ed400b800a2c145b8800b02122d7a005c009085a10bc3be86e50d7e1c241c680bd016e2d64498825704c6002a023c489093e13c2002c01700120014244804702120cdc037803f000210b4217842b212e1b9437486f90e121c841ed859b04ba30fc24f833d034a135c489869f025e0dec568425d800210c4216842f071a0e2c00680b708a614b41a5825d182e306424f833d034a244a12ec0090492438c0518f8e800b011c084833700de001401f8009086210b42178c73184209241d2909702e61b9437c8709071a0e2c05e800d016e114c60390e306962d5454491e118bd011e0028001060209740238c4884bb0c04002834104b90c06002800116822ca419e825d80020e3c5a08b29093e0694489876d165d069600d80171fde015e02b801d007e05240a7817a80df00241d28484806310b4217871d0e421c24374838b089e0bea002c005006200045d08047867e3a32018c031042e2f22018c005007e0d5c0364005866a00240188b331616425c3728709017a001458c4031866a11e401982fb0dca1c24084886d001210b42178bab172e0e3405e80b717222d5429b893080030bf40008031008e2d3c03786ef0dca0694599877d18e50696209804709d600c417e8b4f00de1bbc37282fb08f2320c5be81051681011e01880010012011c0d28c7307462df20d2c6a10dde1b940d283290002097484b8baa84bb069419486a10dde1b9402380090746425c5a641a5808e00040048c6d07462dda023c031008e0d64641404780620d645dd8359065200c484b86e50dde011c5de8be080630c040188ae70062321c12e81a4860306940188341190e2d1412ec413020a2e020d2c031000231d2018c001006206941a0835f05ce31ba0d2c031068201340008009073e11fc1af830118fe2f7401b8329162e011a018c47f06be0694000800904ba13ac17d86e50dde00c4599839f16790c0612e800916e20e7c5bc425d80120e941d18c6e834b0cb41948b36801709745a940059d5a14dc5aa4001886210b421781a5065200041c6838b000a002a000c431085e1c2c38686f10dd20c04181844d000106960d286e50dde1ad20d2c42d085e1bcc8fb80bd071a0e2c002844f05f60c9c196800916ee2cdc600803f1dc2091c1ab81a48de71c2c37886b58062011c3508b3717b2320c1a0804c8017002c2278b170605147e2b4861f0a3d16861df8ddb078114de0048431085a10bc21583a50746424476c8ae515ba0ddc564451f8c3a28ea22ac37708320d4a037cbc700de2d02209c3a3001102f629b80bd0a3d0f9619a8f4486b30cac35a8bec865f2dd4223843480df10c421791f4801301bc22a8485065e0d7c004835918c50026004842d08561fc409a8c330bda08ec209872d14c10cbe037832f090a0024617823b1ec20cdc1f28c7e890b2edc1af8bbe88ab01bc1d7432f802e01bc1978c91167a11545bc835b18b202143f88149029e037c3d0445580de3244004803706b631640428aff188a1cfc6478341009a2f7402386ef0dca2d24505432f865e0f961af8c86865f00241af8b45177e00e42428fcf193501be004806f08aa2cdc01986f316ee0cbc2d08f9d141631b437283e50dde3c94018836b18851686193832d0672310c2d08c828de7321c1ad820118a913ae019803716091156004806f174a11545978201160a00dc2428b4109d60c9c1948b290b430dac48983ed070211240b644eb801200dc2428b41085e10ac5058f9d0dca1ba459986ef0e420f9457e83db1e4a11642cd85a106d62c74594804716223ddc1bc84ea88ab00240198e6b066e04143728f9d0dde00c43798ba916d611545b84ba9840231425d2c0090eda00cc19b810506b63e748fe476d86b62d12379cc3b04022da2037c06f064e0b9a197cc8706b6))) (q (q (ReplayFast.packedGroup 6 0x5c429e839f0776112c30e8621036a15e412590d5010e0d220dac31b06ee0aa20b8c07d06ee005c188831f06360ea422381b50c4e18bc2c7833b02e202241908129069315e4616432195d20c8219dc1b50c5e189c1d48447063e311c16088850643092c0d041b58752111c03e801706220c7c1e18601036a05bc16086290a76178c238857907f60aea0dac1a10ace06d412540878eba02241a99193010e060203ec34906fa0c6c1bb807d06a622543928dcd107a0d0a03ec349002e0c842bc807d077e18bc31384ee86430d242d0833b02de0c7c41d832086930e7c8dc8ca106360ddc3bc82ab06550cee1e083c5073e28f219bc6210c3a005c2b8857906360ddc1558ca118361b0a190c39f1ff21c947c78342863f0c7c19042a99d5e0aa4195cf2507350c7e1ca877f02ce3d9400b871910de0c7c3bf81671eca005c210865306ee17fc7b683c50d3e122a190c77f02ce3d9400b90c1063f15cc3cd83588637105428f43178c9a1c3a18ac64f06910bb6323864115f50b5e59a894f12850a6603491ee84fb040c0828e54842307dc455400b877a002c4eb420b841a151c10840c784aa094c06382650429070611c823b055d06fe5e282ac80f3210c2518342809b35a40268cab037e359c03c8d36837f082c1ad8d61010a0fac0268cab0a5234dc0df83871ac6111c19b8f6106ae08c20dfc20b1a6e14a41ad8d61010a0fac334804d1bde32ac193833d0c063d846af86e50462011437784890c461a52026c20b009a359c1a082e6809b00ec5cd84af0382359c01d91c7009a357c19581be841735941af8d68839f15341d541c1864e06fe69b8741148101e619c803300f2180a0dec5ad14ca00120d5c299154d05ee150829f135905ae3e58d3a82b717ec2fe8434822b25b414f89ee814f115c22c87f480db0f645fc40518b3a00d411f81ab17be1a9c228874505ad0106334817a807b06443c4402d9e0e31aa005c40b13a1002632a81150a5200f47be803d0a52002400580db0685002e01e8523148a195443a85290ad607dc08a80090b36144c028848d0fde01345a7800b070213b47c28041188e0dc40ee81bf02d6203c13483df08920ee40168b56801714a4004803d0a4601443f7804d169e04542b58a450a9a07dc1bd800b037a0a92005c4610b8e09fc00b81bf1942098c540800b0bce107c6df8371084a08a458082ed0cf9014601e85af0a5215ac13f852303ee04540048655002e01b41bd857b00a2029c5f88b4f0f6a21c40468bcf054a380c638820b1fbd029e2bd85af002e029c1ba856f02f501462bd85af002e3c740e0856f00a101b60fb838100da010478e406d8a5200240398b4f070215ac08a908b06e207741148e0320d900f601e837d1be500f629486c10b0e3d0c08a858d0196148c32a81290b1207dc2e0856b0b16002400b8df3064e0de40368343007600f47cc87e4807b0704592803d0502056c89c8957097a1194205854882b736bc6ea8ae106be1faa036c343007601b479890f705022c3c4f28fb4808301048448b0e826f0dd47528df0822b14a42b885c1022a14a432a8571239e0a8c12981370dee214a09bc89f0caa3e6c44241158a5219542b891cf03ee036c15182170012005c289803f01ca090c0708b0f0fe23fbc0df80fd026e0ee40cc856d0b7614c41be84490b0e2dcc47881150f52380c66e924b0d72331c16684e50f7211f419d41159f9630f4526835c80a301440de817b06e903a63238b6080a71914271402b80120cfc19e837906fa00ac074827f00a6311c28082ad055604542bb86a2822b073c6cc897702b604520e7c7a91c0624bc0adc81314121f3208acc3d1a36073c80888fd1342416c4d64053811a022c19f80e904fe00ac1be8379067a002400b815b05560ab4667850103ee1ea408a825318a6249c357825d1406014c84f8577012e3b8c56f827d16c219bc92583450c9a1bfc2e44115801203a408a82ac82b703a4046808b06fa002400b815b0556333c6ad8597183d056e0748315022a056a18ac0e900120ab20adc37d0b7a023404580e904fe00ac004801704a6153428081f708d20aac41b8c710afa186c4d188990fd2269a091cb270b550456122815a81d30cfc09e402b867e04f402b83710492056a004c009007e00ac1bc8115161e311c6a886cd239a092407441158012015e0a7814902da005c0458608805714a432a80090056005c2dd86c104920e941b8814f029242240b6838106e610dc5e7402b802e16241c78057161d002608a85290caa10ac01586270b1616bc1c785a3107200241d7402b8a4614a470381150a0210ac3ea8655002e104c2dd85710ade00ac5d38efd02462c3c6238315063e0a9476c839f07be149c66e835f19b10c561bd83170f99048e00b8f850fbe0c6c152820b179d00ae29486550b7615bc2b88523086a104c70381150a0210ac3ea827f002e00ac2f381231f0a022c0468373054a31c43cc8adf2261048e58781a10642380c889837b1c4500ae00b85dd0056068470191131c461054216402b9f0a022c046881f06360c5c01541158a02048c08a86550a460df41bc833f002e04f435185af0ae215bc5d381f701160234152879518e20c9400e88828247045432a8379067e005c22b846102461cbc18883150b861a942b8839107522b3c91f892705490e462c48153002e) (ReplayFast.packedGroup 6 0x1fda188c01707dd06a690c81a8860f076468a42e9840a0ba2172c40706cd0a6600b88f284df085c4f8415784de0c4414c815713560b944ed818d13be278c279864b222e0b4412d83771386209483a87790ec2204c01489d485330b944ed8719121609bc4d582cf072a096a137c9ab05ca276c0ab831113be229c91483771385055e0ab831705ca276c0ab87191216194c4d582cf058a096c4cd85db150a0c1c0abc31113560b944ed89e3053209bc88b82d104b6108c17289db024a065c0ab808b16250c867c19186862f26ac18889df05ca276c38c890b1f8e1b7c33b88a7189602ba137c9b913560c444ef864b13c60a640c682f10dba1d5c279851904de229a188c2e513b60df44d583111386229c17289db0cb226e40fb89691dc619bc37f8e85013e27342b489d486230b941bd89da860f0b9421089da85cb0b9421d8307081e278c4858ebf13550c1e172890b08760c1c4d586f71b761e1c80882cf04b646343bc4307933626ac172890b058a2062173c40b1fb50b9617289e3135620fc418911705a2096c119877885cb013c21382bfa3420ab2154c63f1f7d043e39a87330d0a1a34087815d02810a664ef89e31356242c0c3c2d3030e09ce20884f31f063fa2137c4b504de3cfc38c8683066a192c03980650e72262c13990ff04661c6488b8d0484e7019474581610d0d09be25a89db062e3cfa127c8a500ca26da11ac29923da25ca119c125040a0aea10ec37d00e5086e16c84a482db0dac1c083ed16ea1124223816d14a108262798b4a83a708cc1168228836b062c27f809709c202c433b876108d614743218ac482e7179c03c4165933e25cc4dd85f31371054e2608b8a8277350c1604123959a000a089c3d50226426a07dc229227208cc10e8da0817f2e0c7b840b799a6075413f8e050942005c07d84890246085c119821b0452339c29f8b551d5a09bc05f84710bc6200c05b41238a521224440885a81f7075413f8e051a1a08d429480fb1102137c2cd8d0b1a1a00e4853835f0a5e341c1d08d0281f7343401c82291a1603ec2948a2f1ef2166c853835f06b614bc6838d0115fa340a07dc32712f902de2508489002e14fc2388dcd0c4634142f18b55016d02fe2508489002e14fc238827f0c5e0b6438082e5002234147c48173016f041c114408999a615746764087a486146203ec20904a5015630f86270c5e418444140039b66000c67a803b1cb2120402a851300fa471c2948e4b177a395c6d98df90fc20c1c649407d807236ca02ac0551cb2000c67a835b06be393472a80850fba11541734055802e000c67a8b851f520e1472b8e4b08f239641ad835f0076393472a836f010a1f74100814d02a62b7c09a804d1c7e1cec3cb879901fa2bb405b8e1b04463ada001c0551cae01f472c801700060cb4724849f1f6a04ec773400380aa395c03e80030a5239646d9835b06be021c1c38e4d1caa137432f8447010a0fac24e843480fb015472b8db300ba000c1938e5900fa1fb42948f71010f015472b835b06be393472a80850cd208041f5804d0c4625f472d407d864e3ae2035c09901de000202ac4af00aa0c9c02e8ae31d71015672c80551bf212bc02e8db315c61dbc035835b1c922fbc726402b80560d0a02ac33903a63ae2002ced1000a128402a81c504e602fc846808704da093c7ec81f700fa05bc0d18387064e134c07d8a8d172a1e64045808881f702fc0438ed1000a128402a81c504da093c03e816f03460c9c2698a8d172a023404440bf810e00142508055038a03cc07d8fd903ee118c7138ed100aa01f47ec81f70942071407d826d010e001412784af0ece3212002c05523ca0154380848900aa00142d9885e800b00140d180f300aa2f3a002c4890346128413984350f3600140b7826d1882021c03e80551da23f640fb885b064e092c044c1a11b5d021e25080551fb202fc0bb8167034607dc0438dcd007e2f3c2b88438810f015425081a302ce05dc76880bf038a09b401f8bcf049a10e203fc377065d01f60d184a100aa0714136816f1da203cc10b8e2109122e5403e8f17179e438c6f3407d80aa3ec201bd2111e4900ce18d837708760ec4193807d0626021c2cd91b90cae15c42b0839f074a048c19f869f1db218b475880890066318403f4033a2560f6c01b871d0e120e340199095195d0226895808916023692044c229006f00dc38f4087810e059404483a3045102260b28087011205c61d28228806700cc0da40899db20ea46c980891db21de41cd4089810e01f418f831b06ee0c9c8d4808923260d445d783970a2a0604223821701f60eec1d482490ef236ba0b2c07d06360ddc0698165235202248c98baf072e060422383bb0751059603e831306ee1a7c19f832702ca05c408281070a960e2a0b8cae314821eb20b2c08707be0e7c6e5412396ea02248c98baf072d01fe0918f6100fe041470e412382e23d8409181651a2a32920dac7210dd20bea0b8c7a91a79021e0b882ab010d05c676c839f0896021c19b82ac810f01f41898377002e0c4404380fb21a23b6482a839f089618743108171030207c4488417186360ddc193808906920cac6e881431481021e03e80170626119c00b807d06220c7c04383a507463ab4225861f0c3a18841e1816f057e06842bc856701ce3e64238408780fa005c188831b06ee)) (q (ReplayFast.packedGroup 6 0x24248bd82d3055627842bb90c484b306345f9855484a3004400d81b90f8d090627e8649209108f61e98053812e014a112c0731bd208f41128e62847b09fc1a08ea1069217040eb8156844b2ef470983411d4207341938225055e2c9c11c8d72844b0d0475081cd064e2c9c10b80411f21087e2e081568413291c5ae41ed8dea083a0e7c217043d06962088f128313493c057417b868e0d920a7c577082d04e66c08b468017061410440018002002c1fe91a101e34694194400b80020ff40bd80e51f7203c4205814f0016228c4da81571eb2269a005c00107fa03c4205814f001604e44d3864111461b8c1bc89bf01322d820bdc14f01e2102c33283fd0002002c09c89a70c82228c8d986df0cee07dc77189668273269c32088a303221f6c41a89d9027225e433291b3230e1b7430a84f909f61d5c241862b0a32153c2a98251204904e609c86f7173104e64ec88a3106a039409c81570ae205ec37b899682f7228c4d389d90c8246cc36b86cf01ca094c0fd8a7302be0ae209cc59b134e064437182f922ca1b6c30a8717027242445cc81cf0ee5053e07884050002422c0a7817b02ca269418d803d02ae268c1e88183855a000a0b2c17b2116055c31d8189055a06940c6818301a605944508897063615443364165831a13cc84581571eb2252c8b28615090605941bb89748307422c0d284f302ae07b44508f591296060a0f6c04d032e049c41d838b000506960ab88a513a625ec18d89cb1faa401a0c4c0e5031248444e9418981ca062490888a0831305ec4a5908b02ae3d6401e818393660ddc4de417ba1163eac0728157053e48444d2414f8fce0002078c001115203c48458157135a05ec0a7863913c1053e84581571eb2252c4dd812f86ee2712078c00100160ff445489dd135a03c44f08183029e04bc4ee8d1f07aa0f5c80c89bb02ae0a942fa414f93ba03940a78d1f07ae0e4c0ab85710755060e0c189ac829f053c0c1c27f053e14a414882b702ad053e454812f8326193481740f193ba26b44548d9901e20b8c13f8291045e25fa078c9ad13ba347c1ea83932032162c4dd8a6921ca252c4e240c587b2305201ec0e52421000600080c5121a101401e8904818b0004208840713ae00f60008951007a23f406280f105220a1c47b815911f103c6444819107ba0d9c078890905f2252c36d89010d0a0ddc7b788fe81e30f741b3888906fa0dec47f8c4f05fe2402062c3dd06ce22240ab80ad12120df41e688fe815b0a7c7ac894b11fe0ddc480403d80022544208803d12fe149c4d683dd06ba22a414880f1138a009c91489bb06fa278201ec001082225444d688a9030a0f741ae83fd018a00f405681190dee267201ec9ad042e22a404c89c5025e00f40ac8156807b025404c829f062e15fc1e882250db61b7c01e904700ca1c5c0a78241217504be53480f181de26b4454837706f626ec4f083cf0d0d02b607782dd030a04bc08481a50dbe19bc3458717062e04fc0ab80d30ae205641d580ad131a0e2408280f0818b1bdc61e400187fa0dbc062800118f6060c37b91768307269c45181890f2227645398fc702be1b7c349813f01b246844bc413987120e4c80e89c880030ff40628407000204e418d836f030617a411e8375136e226c3e789b10c9603bc19b815704b23d348b5857f03da3da460a8fe316c2169436f84b300c2017c04980d5029e19741444375818a00041fe836f080e060c09c823d066e055c14f83d90ca6000c78482ac866f1764394423d8bb21ca44cf831b1346226403289a921d2055c43486430f163eac2bb823c830704e40c18899133e0c6c4d1802706f626820c1c1390bb2194c77c8157053e060c00183d904b1060e33582ac827322844d9813906f6274c4d280651eb23f8c0ab827f050e2a344c24139914226cc0328017137a0e0c04c8027015a271c75d86dd134a04e418b81570ad620ac737920082730b1481f89948003101c3dd818306fa0c7c4e989a5138e0ddc45082dd01de26f404c922902720002062c36f120e03140ab833711fe22247ac88fc866f0df41bb890911fa22247a78900818b0dbc48387b3018a23fc3fe8336818b0dbc48383fd11fa22242b587b300ca0314481882b23fe162c13f88090d763f8c48440c5876203121b7c3fd087610346d185d90e523f040c78e2d121242e439e86e10e52055c8b588fc86cf240c18d890486bb275c18d89ce84b326d47f9831b136507f637385db0b8a141400c41598b1a15c4151908c82ab055c1eb805a829f1c6c33b83b502c20564058410b9d362b6a06ec411210a0b4c4f6405b8ef20aac001405784b644fc12d8a8f1589010642a8041029e052441d8057068605548448009070d010602d80dd011605542dc85b10012422400b838709a61334020803080b700fc045801701ba16c40aa908900120e1c19e860d0b6e3ca426684d3064e16e40a781491076034c13f80e5074e182451983850082016c75284c1159e03ac085884504b2369c03188b48217002c477806302150376045814f0292005c01f82ad199e03740c081fd21450d5e1c29181070d09864298252833b06741304351832a064c46b43499e962e4c001433b83e228cc40b433788421ca2197c5e309dd029e22f80a681ff12dc07f432d83ae256a195c0170c650bb632582ec862b15ac18a4317831a) (ReplayFast.packedGroup 6 0x14a42a18387070a0cf42bd407b8082438a038c06900d5016e2798b66808f06d424480b50a523dc4023905500b63f3c03883a30ef2054a038c0b50a52011c13b81a2808f01c40d1832723e6016c05a80470d5e09747e781b521fe00140318d5a808f016c7e781b501460e940a980470146111c20a84210346005c7e78489016a14a47b881b503021f440b98dcc808f068c051844706ee02d403f83a508420e7c02384890d02085c4408070808f3f3c05a8529008e12247b881b504963abc52c812d00f5028e03f8489016a14a47b881b5095e028c0648de306e2159c2bb87f11fde009408a839a8193091c81f8b548147028c1d4807f0192311c5c540c9816a1eec37b8202814702d429480c902d212247b88167036a09ec31780a281930ea424480b50a523dc40da877f0896441430f86210496033c3a980a302ee09ec5ea40a3816a14a4244827080ff028c0cb842300fe2cac90880c880ff122405a85291ee2028c2118719002e06d4072814900fe06041cd40a3816a14a42448385034207e2038c0710a5202d424484d902ca028c0728f6a82cb14a40fc81b5016a122424d8071002e3dc401f80a10fe206f47d7415384f20012038cfcf036a202a02dcfcf036a016c03883a5101501c60d183271f9e06d4001805b00e2054c11687e282a733141168f6080e33414081817080b7016c73b835f1ce5016e0da8003016a16640da8003091202d402d82470351016e0da8489016a14a47b88003002e060403887d100b501c624481b5016a000c00b85291ee206040d183271f9e12bc3f6824b0752033c85e90550ea601c491f9211024e2e1c2308153070901c6001892d06da34f460a8b6700e205942f7893e84ef22546e6421380c601aa101c1b50a7a0e8c85e824b1f1d06063408515030106f629480b5036a122490d8f7110f106a629480b5036a12240d48778834702d451741a19ee2382205ac52901690596083827d1a4102d60fc85ad036a12240b281a1016a216c0d1827a816b12240da8165016a068616c81f3040502d60b281b50b5a094424481eb016a133410981bd041215c431181b505722d442d981a0841302a472741a18fb20dc40d08208837b07ac05a85ad0b6606d424481bd14ca07cc13b416583d602d40da82dd05c6177c0b242e39f9e0b8a0b2c1650c450b8e17191e5036a15c41408003000a09e46cd886e85c70b740da84890b5a07ac05a84cd042616cc2b887e502ca0a0485a8e090e26000c002816902ee0b8c58682ff04f21f5c3c642ff873e112c1c242e3867a46fa16ec48910b638241c14279820a0132138cf7117fd09b62688e2c848f091c34042138abe0b6431841b58a5212242db8f7110e607e41558dcd0936091484181a382ee07d20c0cef31d5d04de04c84e8822b230c53681b5022901fe7c785151fc9001609b8cfb0a9a12bc001833d19de0d7c1ad8cf719e2021433483eb0c460e7c67980050766060403f84350a4a17f457584f315e61f14577418199f60d6c678866906be33dc04283eb0c46127409e8dcc800b04dc0018cfb06be33dc1ad8cf1073e33cc334808507d60cf46778327206e187c1e0816f02ce05dc0028cd110ca09c4672413799f60d7c1ad8cf7026e33c20aac16d0a7104de29484890cd202141c383eb088e188c43e40198c0e3a4c00c845b0942028c2df81370302093437a825504da14a40aa87f1007e0ee47278449070904de0c0845b0032028c09b8c47042504de3fd80a30ea207dc0aa8327026e2c3c8f241818c0e028c0c08449033106067688019094216fc0518c4710ee060487a8606826f116c22c81a304f20014431881b1f55006625085db08b200641f984df1d26399c19e8459070a218409b415582aa137a099c253018e081c43b81328573177c7a142b780521d8483a42af881a19d2144d0e71901093e30586150a39060e04b8e8a82f7408456f4155a34e2ce2086c3cf0219043e23a84c280a725e444b805312bd01c640580d9164d01ae087806b13b205ec038815482f7043c0ab89a9053e01ac4ec83d7030501c6087815713520a7c03589d907ae01c44f0817b1332204c4e9840116fd05ee1638ff082cb1424604850d0fc9043e03889e1114a01ac4ec819305521cf4370810f12121d7c4d4410f935201ac4ec807113c2005c0b28f4712f603940bd810f101a03d48df8313179d05ee072841d1f7105960358386821f15c4130407180d601c42b580171c1a0e1a038c06b070e01ac0ab89d9021e25ec0388989114a0f5c63587310dfe05944e59019194246044e982fd02f627020b2c10f1e3e229403589d902ae3c840c9882710f6484c2a691a2821f229403589d902ae0f5c63580010326085c0b2827f070e0c9c5938dd9084e106c48489d3207a0a24087416580d627640ab83d71eaa000a035c001114a0ae415b824f135201ac48487191dfe278430e837702ca270483089991dca4134285406b85720adc12789a905ba22940c582af0f760c7c1bb89d31396270408d806a8573108c21082b8856f229415b807313520b8c484871921163d541768377102a2702171c83d026a3bba15cc2af12110ade15b8909055e468481f82c31a0d0ade0fc801721163d5467b8f2d05563bfc59587bd037218845ff42af93c20adc15789d2856f26a43aa89e0855f26a441986f713310a2690980d31352)))) (q (q (q (ReplayFast.packedGroup 6 0x341204dc0471a1901de031811080a714a4029803b01620272029c02b00ee10840588b0f17e2014c04d813d00ee02c42bb83f3219a194400486250702048c0fb82ab033203ac58f813306e6027a075c27f07fa034c01f824307420ee48898b4f106e23ec0758acd0f523e348bb409b883601da029cbf100ee106c004812303ee02c403b83fd0136014c0a290ed02e20a5c4d38179113105c655e817911ad0516147829302ad014e12d8145053a25e41e980528137002409181f7016201dc1fe809b04b605143c38647034d05168768a2b02f222ba04dc0090c4a048c0fb80b100ee0ff40a290ed02e2068c44c88d111a6235c25d83d317a6378404d857d0b89068e0588123001201dc1fe81f7028a05c4876862502f227dc4d38ab3157a025c033811b09761a4467c8cc912560a9c1b882671aad05e60bc8157047a258a0bcc067015e3aec39b87b7087d05c649e88fd1272223c1e9802d80ce00b20a2c787028a241c487889312aa019c6e741458f0e1e7416782eb0dbe1a4c7898145023623b2091c0b1161e2fc403a8009055604f2058c42700ed027e245831080ef027c0278b0f16a22c3c03b802b161e027c5f8813c80ef027c716801704da1aec5f88076813f002415f4075816201d41bd8a91133e232c0318099031602cc3378df30ce21a3439186ff0cb2148c0918a9d03ee27d404f8a9514ba29bc4118f031265048e38c8933024605c40df82e50bb22a52091c6590aee3c241f98a95140e3b945374075843a02c403a88cb03162a5c4cf806302222a6c8d28a9d0c7e4034549812301663aec39b82e120323b0a091c1a9119504462a0903080eb02c4465899f00c602bc0588933152e232c4cf86730ce23aec342868d0e6e413c8188a9d153616342948491144607f408882f702f201d454a40b1836602c413f812321d2068c4da88e1128a018c0578ebb0dba0bac17982cf0a420a8c51a41a3824643a4058827f06f606ac0e881a31d761b74175855503ba0a8c10a41d183560dec09190e9016209fc0e8858d054607f417586df0cee068e0d180ae83fb07f448b41d181620e5415641ab86f6048c87480b104fe224446d81ab03a223942aa86df0e0a1eec46f809f0421074613f858d054622c416782eb0dbe1a4c29181bf0b8a176446388df080e2d0a0d5c8910cb2095c473875f08221b7c3aa869311be06ac2c682a311622d0c46385231df906ae46f889111ce1d7c36d8717055a239410b8569082a237480e83890d3242440d54123836618e44da88e100c602c413f8123055a469456a81d11d15048e0d98639136a238403180b104fe0a8c56981d10ab102c60d981230c8e02c431c89b511c21fcc0e8c097042502c6091859b1e9a06cc87485550dbe19dc05889b511c2018c22182128347248403189ae81630dec091859b1e9a43a42aa86df0cee000c25381f70162087a091c12303a2068c47241d1824606cc0e881a315a507460e8837b0e32422c10acf4d043107460c88123036608547a68ad312920dec0e882190a463aec2e286dd14fe0b1417542158246068e32a920e824716347a685970c3e048c1bd82150432191c0d180031dfe43a416b855505a61b7c0d2821f87a2237210cc15711ca2b6c7b18f2f158d08562c68f4d0b1a165c091862706b106ce10a821f0432013c0d9421f842a087c29487b0843f08743c383fd057e08520d9c21d23b21e1c21d840d0365087613f8f4d043314a450d42158c9a068c10a8f4d107d085632a858d042a09fc43185290a690856326883f0347068c473421383ee27fa0e8c921158d068e4dd819116ca018c24c82f28163068c0584183808e20720a5c38711c6052c56b8a99031a3d342aa86df0cee084c057414ba1162a640a9814b15b1054e2b58f188297251c0c686410bd2364417886df034a238a083ce75020e390c0a581d10452054c0828d0882a7041c721814b03a208a4740835f1cf6060c741839f1ce202ec334808507d6291423f8eef0076156c0a98301101d060e0a581071c86074411482150076156c0c14215820e390c0a581d1045239d488a818283a301043f8414b8c1e3a02083c14b0452041c73a41c9864e2fbc3c9414b829609fc7408e0503920e941af8e7a8297219c0a581d08407041411441d19cf60d7c74041c98b3e087a0c1c97d1b89054e09a8eb7042e14548fd40ab8012060c039834103a20724027821d00ba20f40fb80ab02a6080c1a983550bc23222101c0170736203456f41d18a4614ac7d582811e86213a0e4c37900e5060e5de80e504aa011c5fe81f7009e072482a87d1043a01740a981d103061e120e4c255049614fc02381f71e62013c039821d002e01743bc8215024a3e240e4861f067e054c64e909f052907263bc81f7009e01cc10e805d067e054c64e83c483071b8c6ad80010391054e00186af04ba054c0c18a0283930724326863f1359072621e87370e7a3aec37081930166025c4b589630a1625820dec3d9212d06ae47388c70da222420d4c09703ee27d20d1c097013227f20d0c8bf1172100445b4181850e41f207dc0fb0432013411c82231b3d05ce0e48cde804336a401041718cfa288a0b2c4f31589054e83b8af8829301ac27988350f0e26b2096c4b50972055a08acf870b1a011c84640cf89e60c82064c89900ca267a05ac1ab1401028e8c18b0680ff) (ReplayFast.packedGroup 6 0x15cc2b18047161203ec00d81230196086c3e9401b8bfa17ec0a9815b0312164c03c801a8103008c0098427161e0ad41fe801502a6089c04081690107054c7d540818012005474980230026109c0478081050609541d08387070a15ec1868e4f22e602d40c485911745008e0048013084e023c0418081161e005401183a516360e8474981990772069c44383bf070e0c2c0aa41a7801209a45ff40238026109c00a815300460ab42bb825282d300248b88027078e1e1c36f892b123a3c4c45c402382a606641dc82650555004e0a991a1055a004a00dc009159a2c0411a8ed71a45004e04e804f002a181c02391a102a605a400d80230106021400982b51f662c2407d825b0996076c47b896f1a2e25c20b4c04f011d02760b48427013905a600481f91b1a2ef40508a3917fe023c0b48f8a802b10840a98f19072a40fc0e18015007600fc58482ad034e05a43bf41c39e32108481f83950e32054c623808f06e22c24040883d055a069e0048f19008e0d642eb8573084236341ca865302a603ec7d58bff000a070c1a18234831302d427784e682ab00241c240b1816209d209ec9070f0e23f209cce9d02a901d65a38ce9027101660338d2280a701a444c404b881a0622004c0090096036c004c529001100ae4658a9d153616145494009827a00240158053055601d45a7911303ee0dec1b9836b034e099c02c8c53159a1e7c19c861280b3016425586d316da408456f895c84cf2d3c0188acd0a02314a0d3c02b001204f41558075169e014c88981f706e60ab4131824304ca091410281a704832b7c1d741f7855a0aac26781f7040a3e140d341f798ca31a20e6cd950c1e07640e6835b19a9069e57a87a9187905b601c81d9020d055629386c8815722fc031897e80930014024804b8156219a024c049000a0e145de82188093001441e8b51177a3bbc0258049032e2b7c5ff86210895001667d800506be33da002c54b040201340aa8cbd000a33f44be835b064e33c45f78538800b001467c8cbd000600e411c8bc882ab32f40b6800519fa01344be835f064e0d6c67b815519e105b665e8cb706be29041ad8cf7064e1b140b68cf0823f26ec47f8711133d009e45781a7122a061408f8363004e28b413881f704ce097451841f7834e2454457811f004e28b404c8a2b0c920aba0d3c11f06c6009c0d3908b0709069e08f8363004e096c1388241034e047c0138a2d115e3bfc30e8fd319020d140fb87031f79090608f8363004e107413841a7915e009c516811f145640c439a871707ae09041a2836304e2049c0fb83f4823f289408f827b06ee069c515840b004e28b445786491d8225c213dca23004e28b413d84b912e109ee4578a2300ca009c51688af02a628c413cc4f3010d047e7d5825b004e28b4457811f145603fc4b8411f944a0ddc08f4277942242e430b8d7c823f096c0138a2d115e288c059c4b50c860f6405987630eee476c89340b38cf21a244c8816120a5009e01380b3144a0de408f40b3915e062c0138a2b04ee28c415487371d76026413c80b284ef054c457827704f3018c4b84277804e28ac12d90310e6e3aec457818b1dd507de1c48393203a289a08fc1f71445009e457818b06fa288c032837b0a4614a451280271dd6289c33786710e461a3408f815323fe01445188a450c72245473e8411092e179450a411f915e0df4511806503160dec5128eeb0cde1c8c3398685004e289c291865904b6047c5068597086a18e42e3891504ee0c6c5144277880e3ffa138c8af145a28a45128f7b0dfe1d641388f5d146109c64578a29145a28947bd86ff0e62300c51587070cf21c64125891484db13cc202836084bb026459841f794560974457909b0e6e3aec4c888af012e07dc4f3426784ce054c12d4267915e0c6c5138a2d105225c212ec6450c7e096c0d3ca3102a70cac2b58b390baa175c0a981a7070d096614887868253213c094424b830a2482123c29f04b108262878208800b06d40024225844a34c20b3c43b0605031e0b380c6847b062c5c44227842e2e7a111c2b31b8505f60be8774843f02642e58510843b0d2c3e042199c1207e210ac1bb03f1084e0af86748267162c0994211a0621cd43b886cb07ae191414680ed192a160450b9092841f14ec2f184e683fb0834107801d08e503464dd806311cd005e00b80d08243005c09041d1802e0ae20e4c0170ae906ce00b84328357005c5e741a9802e1ef20d3c0170991068e00b82e88307005c6674173802e177a0b8c017103504ce00b860c8247005c28340cb802e1f0a05ac0170f3502c600b879881471bdc166409f94020a4405a4019808e006204dccb7008e026c67e81731999026e70080a280a3060c41540399a160d6c680803906be341a01cc039020e341419a8cbf040202141f58229013e01446768d0d1ec2290410b82271c06339c29f82630195014665f8039020e08fc05880508073026c01c8327197e06d4686897d1ec208a405bc21701d5026e01c833d197e33b405b8123013500e60238d0d197e00e451785290b36342c0998ced0b7216c43d78ce702e2085c11f822902f3010401f8b8e82e33d841ad833108263402099c0b702460d6c1c1836b1a01048e198878e81d701041b840b1997e380c685810708f600e4530835b0d52340437581c905f5027e0838229065a)) (q (ReplayFast.packedGroup 6 0x226483f87370eae1cd4365827f0c92424c0c782a31302010c06a80b911fa097c8d28617022502ee44c827f0c92424c064805f00c21f240c7843b0b360aac10e813704ee024c4d09181134615fc40283b701762dea089c4c71359010e3e4827f055626042cd805f00c219240898193043a059c049800f0d621d3409c916f0a3611d4021848f098504e630b84fb033902c608280b080e3166c038413187ca2f42095c24d1c42009a08bc0e5004d0426129802681eb12e466440dd8462036612a8026814b382c0bd8e98813f06943b087831f8502460148760811f32740cb842303521e041898319017d020e05281aa80db092c7878f22804f009c04f80910c9601b40478083002a46cc27b8526813f1b7c33b806d011e03640418015013e248c12580dc813f036404186dd0eae024404780f51eba027a07ac0910e2201b206ec3771485027e1bb89188123023c0368083002a056c13382d30ebe069436f408f81b2020c1bb808e808b064417986db0ee21c5c34283d101de40148e88247203a1d2c022806109620c1433d8edc811f020c00a808f022e290a047c0f5011e086c279809e811f0244036808f09e62122047c0910c8201b40c8808301ea096c15482ef0dbe1b5436d871701ba0994426808f0832020c77f831b0c3a0a240ed40f58c820244041806d21120ff407a809902121fcc035410980da064406740f580da0644067821a8123020c0cb80d900da0054084821b1486192c1638a19024a13cc04f82ed01ea27a483082bb0c520a944ba877b01221fca04fc06d0436064412d809f165a12dc4ba41098212045e041801502b601b47a7894b04b609fc143811514250426163864100da026406e87f312dd03d60e8906081bb020c77f861d20c1036608b80dd01b201b407a871111ed03d608480f504b5045e06c8083002a25fa084c06d1eb203644b940dd80d6036603681910106005406c815b02961904084829b0fe6057c06e908b04cd04260368f5904b503660368083002a064406c825b052638945968f5905ad036603680d9046a3f8a07ad08b0105036613f8083022a0a2a036c08300da009c0c681f9002a22fc845888b0a6609ca036c309004e096c0fc82f900da22c4041818d002a22fc0fc8377104a22ca041c1170106036407a888a81b3009c06c8109010603647f08153117d03d604191a5004e04ac07a88ac8257020c06c86f703421e1c14d889681eb020c06c8027032a469445f80f5058e173417340ab80c63842041c11702a6009c07a808301b204ac7f1840b015504ae013829b0001045e01380d90213135412d408381ea03647ca873d0dc2009c3d58fab01b203d40138ed31f2a1cf437080830f5609fc08486f7021a418427b8138821b3d0c02391a68213009c07a84f71ba9020e06c80f51f2a1cf4370802701061eaa07cc4b109f629aa07ac02701b203d4147861100d503d6086825b01b203d40848315064640640ad80f905021efc0d582668213036404783ff0211043626a80d882130ae414d806a81b33bc445c81a712f2009c0318fe2816341cc64a8c150926212a038c4bb00e1015e0588ac511ae070c02b893d00161bdc53c405781622b1402b8abd06a2070c0b2840b10221ccc39b86fb0eae20b44fc841d00f205541b0834502563a9418781aa8163015c55e80b101b224f408481311ea104260e1864911ae29e473f882e81b302c42ec8f11009e18840df40b18836468202bc8d703861bdc53c8057127a002c56285d9029e015c49e86f71cfe009c53c88d7030a045c16f831b155e03bc06c813f0d1e1a2c342810901322a9c1bb8a9b00ca043202bc6f703861c640b2803d00ae049c20c8f0b032e48447c5807b007e022c11b8b631c8a02c475741178dee29e408c893d02ba057c46b831b155e045c553837715360f3c90880d30479045e0e186f714f2046449e8719158a18f40b28419022e235c1b184fd059a18741fc834514aa3ef217bc05d009108067d7835f040236d2178c5ef0bda0892162c1051fc5042e17482c50976042a176c1eb00450ba61748a9d01a2239c7f1814a85d710ec03c42e996ca26ea172c06b09fa18f444c88fd0132061425f4071825a01aa004c00900e108560048214829700240a5414980120522035c00900d5042e004810a85c700246eb42e180122f5a16ec00905d90b5e0048a36859b00243ec42c580121a0a15fc00910d10ae6004891a856b002441a42a980122812153c00917450a7600483c6852f002435e429580123fb2149c0091dad0a3e0048f56851b0024885428580123d52141c00908c50a060048a0e84fb0024142427b801224b213ac009216d09c6004865a84cf002448f426580122872113c0091515086e0048a3e8433002455241fd801223520fcc009117507de004893a83b7002452441c380122b020d3c00914a506660048aba8313002453b416980122ad20adc00914b5048e0048af081f7002455640cb8012256205fc009070502d60048ac2813b002457d408f8012293a040c009043100ee00480be804700240fc401b84c607f2009c013007e00ec0a9801b08364684156802280f300241c3401b802600fc01d801b232e054c011cfab000a013408280028037004c01f80150012054c15682ab0aee0d5c13040138046004c2138b0f056a311c141841b013a005404083a50aee) (ReplayFast.packedGroup 6 0x19c00a80b5211601cc0fb83cf059100a60fe8003001e052c033818b004a422c0fb811b002a02d420481fd015e3e7c337867105aa1c8c346802722a605042b88174804b07f400780730006052c03381c3145e0afc08e400f86ee00cc012800f002a000c01481fd043205a40c5828500c6012415582ad016a07f4775866f0e4608cc4268188805300940078015000600f40278015001e009401e800309e62dbc3b08043119a00a44684043802a003c012803d00062a8400a800f004a00f40018643096e00cc0db8b3b011e2a7a01ecac502ca2adc553863d056d00ce012800f002a000c1bb803d0066010c5628ab711ae087c5534043896e010c2798b6f0ec21b540288063010d0146466848711a100f60fe81f7016a08640b484870e4e3aec125402586ee422c5878b51000600948458051007a1534587809b022a299a01ecb0f10ce06d41a187a3007a3372028c0252116003c7928327161e311c03d821702b209847b080fd1fde01446e8407b988e009c8718853045501462248876806707dc49f8935012224da012c00f0006008c02880250066134c266833d194246fc3928dab054a05dc38981f502e2435486c403381b60ddc8ff834319ba30ac1d18032804b014406d80230b16003c32b83770e56000c01281972112022c0468c9d029a04cc7b2833b067a0732012cb0f188e014406d80230cae01f47f7807b014e05642b88a6723fe0cf47fc802480fb0144011800f0067162c32b83770e5601f42b88033004e112405e407d8cae029c2c583770e5647fc7ad817105b20cbc19e8ca1237e0a940bb80c6801f0c6c007406d89a605c416c84ee809f02d446c8d3f1551010e46c806d1551003e007804303ee005405a81fd06ee086412586710d1a208c37b81888087003c87480150006010c46c893f1562018c07780af0cde3aec37f8415009e0ddc554404f91b202647de83451f9229ec16f811902c5010e00790e90006010c02783771199013e447841109e618f427e851b0eb61d1c2fb86f71189010e279863d00c6010c61c83771269010e005825d06ee1bdc538403d864a3dfc2308f1b039900be58f8254801f10648448057002a000c1cc831b007a003c05a88d910522ac2007c00302860ab4024800f09e6018c0fe400f82860ab417b8049002a003c25787a31b15003e0138143055a15447318f8f1cc1000e0358003001e269c00a89ad000200bc02789a509e600f4021404f801e269c0178197000200544d680bb000601ac279804f07a2268c21183770066268474f859d0a2d013e035800f134e00544d684f3005e00042118e988087166c1568fab0846397a017c00f134e00544d680d70175003e0008003001e26b401783d700d622647ca87350e2e02ec02784f32176268c1858e88801f003c02188fc809f0bf4017806b11323e5439b87570e661bec4d684f3105a258c752834506c100be21d8154801f01ac44c8f950e6e3aec007824b1341003e007898f023201ac44c8f950e661a3469980d31042258c09a802f134a013c1618c3d0e6a1c5c0018095069a0d3c03e8211130101f603e80a90192011c6aa40c9a2e6139c0dd815080fb159403e40958176000c2cd81c71d4a082417e830b061a45cc1e4831d039201f4273402f80d602ec44c882112c6003c4c78f950e621c8c82e83450e6e3aec39a87170006092c4d08ea505fa0c2c6c7400f80d622647ca87370eae3aec399868d0e6a1c5c00186430f9230d437b8963134a03e408d824b1c220abc69989a1012a024c704800f0ffe0ccc1a283891d4a12a417e8d8e801f00bc2e785d1049e12cc34e80d5001d013e0358899009e263c37b89a501923e54399868d020223f408d89f2820301ac44c804f131e1bdc4d2819320b23cac4d640c9809e263c37b89a50806100447e90591359013e03580030c8622640808899032601ac0008f350e661d1c8a489ad008701ac44c819300063ad402783d70222010c0b0821c8177267c00183d90006166c15f8a2f019202ea001c10500f222640c5806b000204144d38f350e621c8c08189ad09e63e9c01084770a9a12bc001898f0b9a0b9c0bf84c709f613e400588fd02ae1f2419390250a5e174c0728bfd134a094c29882a3083a049c85e83f6820b01ac08189ad1132000c4c7800b11fa422c0ab410382a6055a080c82f11f9000e37b8003134902460488f5c8007055c44c806b0006268408089a7002a422c4d6821f11f9040603580031342226404c864902020abc47e410180d6226400189a109fa062c0ab85950225000e44c818b02ae01ac0008101134e000c47e8595135a13cc7d38021095e15342989060800722640c5806b00023cd4399868d0c92046c70882af1a66040c0b081050086000a080c89900d600040c58157002a422c4d688fd0c7a13cc49483e1033e056450f834506c21bf47e640d786ee0b944d040bb80e6348a021c0c91132063c324843b00860f5c61381570b1602ec06b80010ce9035e21d8c27113209fc04c89a123020a9400081010292217205dc8990c92185427f84fd12c62684872830b07263a944d283450002084c1f1404391320194064805f00c21f240c7827f0c9210ec84980bb043a04dc04989a10086009c15280d72302003c33089a30e9a1bc408783b705b60c1424a8a10821f185c2c1916f021e403a021c0bb02ae))) (q (q (ReplayFast.packedGroup 6 0x10e0a98e6505560004001815302ae005401184d51a36176c10282bc807b0a6c0024031850e060436387aa805b35046a581cb196100960728011008e037c013828304de388402a8d9b08b9004602384d3006204346048025005a195c0d98a6300223e62016c031005a1334269810d008e30243f8807f025613bc88040359506198a012c047181200940188fef005900ce09d8022806300cc0168047021a302483080250256030c018820d0b1a038c3e340339b3600b2018c0e5005b011c06e402b854e02fa012c0a10045008625b8f62803f002444d400f8356082c02a82508013003c001806902ae002409680c50011003e0108157003e0c9c039800f002a000c14d800505560094096810b00720b4c16380cb0466089a012c32700e600840ab8003001e0a6c00282ab003e063400a82dd145e07840d7802d0056027401288f4805b0a6c0c682f30db61a147af88eb004a048a015cd2d18a6091401c85eb1a5d009614d8fe2804301c41938073145e047200fc01f064e01cc7d582ad0009007e013800f002a0024034812d02ae000c1ec80650b4e22a2007c32700f1002e70481548007000c0058021006a00b2001c00b0042064c01a801f004a003c001802b016a2e742c5906900c60bf41758c2306162aa2015c27d08163b02010c01f001600841e588ce80430094005801f004223441ea88cb006a2364007858b03fa41a418585bd1d1e2332010c01f001600841ea88ca80430084447803511b207f4005827d003e0094279802b056e2332015c3cb0096233a010c03511b2172c005840103fa09f4012800f026a1e7408d8edb1f4a13cc3ff8533119a00841a280230a9a01e41048b5b143d007e01a800b0006007c0158503007a00c40b48063176900c601980b5001609f4007802b22e2007c28184410e621c8c0fb8fcd068a10a401840338066000c005802b127e02ac01ec8d903fa00ce005800f0056007c281842909e63a62015c00b04fa003c00f80330a8a10f439b87570e661d1c37d88d911a2172c015803d004a000c279851b1d0e17c401184fd095e15344668043068a09b2021c0a91d4a1704186833f014900ce00f800b005b254c001800b04fa3b02015c01f001609f414a800b03fa3b04001401f803e002c001802b005a07f420584f31d0e07646ee402d803e018c001402b803e000c03188d8803f002c00f802b016a3c1c5fb402b8016007c783907e803f007c46c888f00161bdc46285cd03fa13cc72382cb005a009a00fc01f11b207f409a800b1db61bdc446401f801609f4015400b803e04d4007819911a6002c01a8abf1d9a00ca01ac153004900ce31e84f30822027a005c00f11a6000c031800b00660122005c00f003e04d40128153157e066446980db09e610440058d2b14ea1bdc2144033804a003c0a98abf0332234c13f8bfd095e09e200fc00f0332234c01280031272018c8d28abf006a007c02480e517fa3f3c02d401f8086003c49c8035007a00cc01291a5157e234c00180630332036c01c804f0ae2039412982f109e6007c6598ccb044a10740cd875306d23472027c0250097327477d4043801e24e40cc8025234a2afc31e88d30316000c0318042806b003c0cc80251272469455f863d11a6062c0018063006a010e55184f3187100d600788d30006018c7788049054a036c0128939234a00d4011403d801e01e201ac039097a049401e4033801e009449c91a511a6000c03180331de2012406d82a5007212f40928035004600f615d82631c1100d6469818b03322a8c7758c230ce60bf43428ca11fae2aaa019c00f004a24e4469800300c6469455f802d804a15c401680db0c6900b61178024805303cc07b81aa804b000c0078029005a009401985bd07ae03fc7a488cc8067234c69f8aa2804b00b40148025001e000c01988d30dc6018c4148049155646041554033805a003c2de8029004a000c25b82a101fe033459f88c12302233a016c00f0052000c46b806300ae2adc55e88d707fe2ed200cc01910fd00ae0c9804a8053003c0e18199000607f40c982a100ed009600787b7000600940fe8199029600b40e14025801e01cc3db82bf145e000c01288d700b22a6a012c00f004a234c37180b3152d009600782750b7a01cc3db82bf145e11148b787350c2e1dc42d48f4d0052348a007c025001e000c0148063119500a6001806700a500960158025001e00540018029095e12e446582e9031618f42798c391522422c49980af117a1044338867713ea1bec3a3876106c2146c1a286150c0a0dfc2f84029801e009400a8029119609e41744029801e009400a8033006a09e404380af06be0d6c337867700e61c8c3b0824f0ed22ae420a831b0052348201ac033001e009400a88d909e600d40398130806b005446c8411004a13cc0078003227a1d8436a8fcf1a56344c05f84150046234470491530712295a019c02b0066422c447403380560094001908b002a24fc2799243227900ae012800f002a0afc0158ac504f2235a015c00f00e6003c51782bf1a4600d4012801500060a841ec8005006600ac15582ad1cba3cb4073803903462bd201ac00f057e28bc0018cb1054200141568d2d1992085c2408035035a1aa437581bd1a4500ce465818b15363e845484029879e2ac2012c025005205a418d80fb082a07f4001800f0296) (ReplayFast.packedGroup 6 0x90c01340398546009a01bc0051b6d00ce0738026806300140f1402f800a36e2012c00503bd007e003801f05ee005600a8000803f001c0008003053600140008cb71b720d0c7c084ab06b636c47dd8ea31e4a0c6c0aa4017810a005a007c1450005001e06d801f00f2003c8458005001e054c0038025160600140018001009a03d41464025800a003c0a9801f000e085c0a581dd05d213cc6e3401f81b6009400f8007042e201c0408154804b007c0208007042e008c152808d011607c410a826b04d206e40908adf1d4602f200fc0230006007c003821704fe003c0a980011c060b44167828d226638243fc894c803f001c10b801f1e720014003821704fe000c007815311d208ac58085b50b5e0d0c2098017051a44cc16285aa803f001c10b800f054a098c2c6834306e208ac2da84130179005e0028dc706b636f2007c86b000d0036102804b0445001e00080db000d002e77b8252800f0014013800b0492090c0038cdd1c061ae45ed81e900e9001e002800b004e0104124824304fe008c003859b0546054c2988eb1057a3304653800f0005001e0058027007e0104124824300120aac02b82570532001c009800c800f00145c68dc9000e3682007ccc7111a3f8c13d400d800a331c14b8cc88017009c0068571000a009c0068245004607ac00d82ab04ae002c6658cbb194a32e405c82b109ca079435b81fe801709142bb82ab0046003c046808b0052007c005800504e2008c0f8805716da01bc56f80171ba20fc4565401f800a008c0cb801f1bfa38241ad80371985007e155802303e2015c10a8816801f331c15e8f3d213e083a006c00f001a00e2007c02704a6003c1518032801f0014013802f001e3a5c3d4401b800a006c6e0400d800a332c6648cc5194a333465c859d0bd6155c3b2876b1d9219fc17684e503ce0794763800d1782000a007c02f060e1ea2002c025003e003c00280471c4100160008025003e003c002803d0076041a012c027009e007c007812a803f00940138001008a008c00f8e0900aa3d8200fc00302a6008c151827f001e007c0d78eb100b20104046808b0fbe094c09981b5169e014c1a1814b05d20b1c52f88c7006229f202cc003003e2c3c87481c523ca299c2308053169e052c17480a305a620947868a1f1281010e0118e0900850116012804480af3c040114043998e010a01ac88d144200d202ac327017d0096000821701d6003c38a8025036a07646ab403b83aa00ea002c01f03ae0764002404d80d2000201ec01f007208b4002403b8442387a012c00f003e00e411c82211951007616e82f28037080c01c400f803a009c00780470002006c5178283007a00ec06e80250182073a01ec03d0001006e00e800f004600f400d800f003a011c06e80c305e900f600e800f004e011c01e8179003e0704114823f100100f600f80890476026a00dcb83003618dc0b98924803b00f402682ab042e220401e804d001e090c011805103e612848f28a87003a2bda028c0231c1202fa026c04d007b085c440803d0002007c001800f008e085c517817d02a604340f6906100a2260c174800509ea0b4c6d7403d842e22041028001003e000c007804704aa085c517815300aa00f40ea8069198e36ba02ac0c3046e00a42364051800600b600f80690079003e028800f005a0002029c01f02d900b6013801f054a098c701823902f2007c016405180a2003c12282ab006714c444f8243048a3e6c1d681ef217a1bdc1608033073a05bc79391be80a3003c026c21705460112007c02300a20134061800f21c5014602785c1001247ca016c02d03b206c2026c01f004e074c002804d0472041c19c8e051bd5013e10b85710089007e00f8000808b00247b040438006223413d8035052e474a00fc01500ba036c02440158536000a000c043003e422c0228003031a0054035804f1f8a1b7c000805112190006001818d009e01ac00080ce809f008c00f8003031a00540358527187a013c02982d311f213cc14380ed22ca45a441286170db624043658ff71c11014e00f80150a4e30f402780450086000c0358a6912963f8c4e2806506ee0342028c0011e25011600a8045111201ac00181871151011600f908b0085007e022801f008a0054454800302ae0a7c021818d00d620941bb889c808b0144021842300d6010c001815700a2011400a8fad0c3a0ddc83080531e9e2712029c00300d645ac36c874700023d3c279846f13250116028815700d6000c7ac80151376010c0cb813522d61b743ab829f031a192c17090750002008c4d783210bf202a442880450f4a32744d8405180d6055c0018f59002a047c00a80030086055c03580511e9e04ba028c0030086055c028871100d50146056806a809f0814159804b82de0aea021c04b0086009c001818d009e09fc14f815700f200445fe404f80d6000479a873d0dc245a4001404b8086009c001818d002a01ac15a89dd114600043888321120e2e640928233057605ac4c381fb22ca1eac07686171081010e001818d002a01ac10b800100860ad44ee86650641010e12c8002802b0054021802701e2000c148806b0c9600040a3813c80873994001801500d6054c0ab829f0002010c024804b1146241c8b5805f00c203a468d86db0dbe057c04b8093231a1b2c3498d330162261a025c4d50005)) (q (ReplayFast.packedGroup 4 0x52c00380150015000e0008003000e00b2005c4f3005d001e00380b70015001e0038005001642ac023822b04c60142005c00b022e002c0038005145e00e43f8802a8017001403c8007000a28bc2dc8eff000e011c084800500a2001c58786ac800b002c002800e8017007c023800b0006000414d800c801f007c023800b01b90016005801f0022003c002802e801b00bc00280d88017007c1a0800b0082003405b800a801b007c0da800d1e52166c001800b04fe12bc193803b002602041f48ce3006a09ea009c039161e299a006c86b0032002c155800d000200ec01e803305c6004c0218045002e060a00cc01f000609fc25781af003243a4000801d232a0092005c01f036a002c115886b0b72009a005c00b003e06d400d8109055600fc01480570481006e00f81b5004616e400d822b004f007c26981ef1f360154027817300a5008e435801b8036002e00f81b5021200e426984cd0b620eb4005804d21aa05cc256802280370aac00f81b5021200fc025800121d2000c13f84af004e0a7436d86b30062006c0098cc6804f0a0c713833d1941003600680268017002c013402380da008a002c0050401015e041802280ab085c88f4053842e04a2027c2d9004501367ee8026809743140134045a03e008a01fc207004d00f607080268077) (ReplayFast.packedGroup 1 0x200140038003001231f40a58a2f000201240108036800700140a9800305d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26422 : (runProg 6 (evenMask 217) (s26422,get4 s26422 0) p26422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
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
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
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
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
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
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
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
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h34 h38 h70 h76 h84 h86 h88 h94 h96 h98 h102 h104 h106 h108
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u104 (R u88 (R u70 Z395 70) 88) 104)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u70 Z1105 70) 86) 88)
  have u82 := (R u88 (R u86 (R u70 Z1114 70) 86) 88)
  have u118 := (R u88 (R u86 (R u70 Z1118 70) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s26422 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4408,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1259,Z5484,Z1259,Z1259⟩,⟨Z2351,(R Z6431 u108 108),Z2351,Z2351⟩,⟨(R (R Z3225 u94 94) u118 118),Z7342,(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4720,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u12 Z1397 12),Z5671,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u49 Z2548 49),(R Z6678 u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3420,(R (R Z7730 u94 94) u118 118),Z3420,Z3420⟩⟩,⟨⟨(R u12 Z574 12),(R Z5065 u84 84),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R Z1786 u33 33),Z5951,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u63 Z2826 63),(R Z6831 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3682⟩,⟨⟨(R u79 Z757 79),(R (R Z5236 u84 84) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 (R (R Z2078 u72 72) u102 102) 104),(R Z6163 u118 118),(R u104 (R (R Z2078 u72 72) u102 102) 104),(R u104 (R (R Z2078 u72 72) u102 102) 104)⟩,⟨(R u63 Z3025 63),(R Z7168 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4482,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1293,Z5531,Z1293,Z1293⟩,⟨(R u106 Z2386 106),Z6483,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3250 127),Z7577,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4779 u72 72) u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u12 Z1414 12),(R Z5727 u96 96),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u113 Z2624 113),(R Z6710 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3488,(R Z7852 u118 118),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z645 79),Z5113,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1814,(R Z5986 u94 94),Z1814,Z1814⟩,⟨(R u88 Z2892 88),(R Z6874 u108 108),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3729⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5260 u84 84) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u106 Z2169 106),(R Z6199 u82 82),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3087,(R (R Z7216 u82 82) u94 94),Z3087,Z3087⟩,(R Z4018 u72 72)⟩⟩,⟨⟨⟨Z88,(R Z4540 u96 96),Z88,Z88⟩,⟨Z1311,Z5564,Z1311,Z1311⟩,⟨Z2477,(R Z6582 u108 108),Z2477,Z2477⟩,⟨(R u63 Z3268 63),(R Z7639 u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4827 u72 72) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z5750 u96 96),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨Z2670,(R Z6755 u82 82),Z2670,Z2670⟩,Z3560⟩,⟨⟨(R Z693 u6 6),Z5149,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u104 Z1863 104),Z6019,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u113 Z2952 113),(R Z7050 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3767⟩,⟨⟨(R Z965 u84 84),(R Z5289 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2237 u108 108),(R Z6230 u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3121 u108 108),(R (R (R Z7243 u82 82) u94 94) u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩,Z4188⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4674,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1366,(R Z5598 u96 96),Z1366,Z1366⟩,⟨(R u113 Z2530 113),Z6620,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3319,(R Z7685 u118 118),Z3319,Z3319⟩⟩,⟨⟨(R u106 Z495 106),(R Z4864 u72 72),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5826,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2699 u84 84),(R Z6780 u85 85),(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3619⟩,⟨⟨(R u15 Z735 15),(R Z5210 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R u38 (R Z1948 u6 6) 38) u40 40),Z6124,(R (R u38 (R Z1948 u6 6) 38) u40 40),(R (R u38 (R Z1948 u6 6) 38) u40 40)⟩,⟨(R u106 Z2994 106),Z7110,(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3831⟩,⟨⟨(R Z995 u24 24),(R Z5311 u84 84),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2318,Z6283,Z2318,Z2318⟩,⟨(R u127 Z3164 127),(R (R Z7288 u82 82) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4242 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4422,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1265,Z5505,Z1265,Z1265⟩,⟨Z2358,(R Z6442 u118 118),Z2358,Z2358⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z7389 u108 108),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4751 u72 72) u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1401,Z5704,Z1401,Z1401⟩,⟨(R u113 Z2569 113),(R (R Z6684 u108 108) u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3439,(R (R Z7789 u108 108) u118 118),Z3439,Z3439⟩⟩,⟨⟨(R u12 Z585 12),(R Z5070 u84 84),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R Z1791 u33 33),(R Z5962 u82 82),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u127 Z2847 127),(R Z6836 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3697⟩,⟨⟨(R u15 Z762 15),(R Z5244 u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2083,(R Z6170 u82 82),Z2083,Z2083⟩,⟨(R u127 Z3049 127),(R Z7175 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4500,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1297,(R Z5537 u96 96),Z1297,Z1297⟩,⟨(R Z2398 u102 102),(R Z6499 u94 94),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3254 127),(R Z7587 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4783 u72 72) u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z5731 u96 96),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u113 Z2635 113),Z6735,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3495⟩,⟨⟨(R u79 Z656 79),Z5130,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u34 Z1820 34),Z5995,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6878,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3739⟩,⟨⟨(R Z887 u22 22),(R (R Z5265 u84 84) u96 96),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),(R Z6210 u82 82),(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨Z3096,(R Z7224 u82 82),Z3096,Z3096⟩,(R Z4036 u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4548 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1330,Z5574,Z1330,Z1330⟩,⟨(R u104 Z2495 104),Z6591,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3272 63),(R Z7655 u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4848 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1506,Z5774,Z1506,Z1506⟩,⟨Z2678,(R Z6761 u82 82),Z2678,Z2678⟩,Z3574⟩,⟨⟨(R u70 Z702 70),Z5155,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u38 Z1879 38),Z6027,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u113 Z2958 113),(R Z7057 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3793⟩,⟨⟨Z972,(R Z5299 u84 84),Z972,Z972⟩,⟨Z2248,Z6242,Z2248,Z2248⟩,⟨(R u63 Z3125 63),(R (R Z7247 u82 82) u94 94),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R (R Z4209 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4686,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1375,(R Z5607 u96 96),Z1375,Z1375⟩,⟨(R u113 Z2534 113),Z6628,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3326,(R (R Z7707 u94 94) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R Z506 u76 76),(R Z4890 u72 72),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5855,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2719 49),Z6812,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3637⟩,⟨⟨(R u79 Z744 79),(R Z5220 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z2002 u40 40),Z6135,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3002,(R Z7116 u118 118),Z3002,Z3002⟩,Z3847⟩,⟨⟨(R Z1048 u22 22),Z5423,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2328,Z6291,Z2328,Z2328⟩,⟨Z3177,(R (R Z7292 u82 82) u118 118),Z3177,Z3177⟩,(R Z4328 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4430,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1285,Z5519,Z1285,Z1285⟩,⟨(R u38 Z2368 38),Z6448,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3235 63),Z7396,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z300,(R Z4758 u72 72),Z300,Z300⟩,⟨(R u12 Z1406 12),(R Z5709 u96 96),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R u49 Z2597 49),(R Z6695 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3455,(R Z7809 u108 108),Z3455,Z3455⟩⟩,⟨⟨(R u12 Z589 12),Z5102,(R u12 Z589 12),(R u12 Z589 12)⟩,⟨Z1799,Z5967,Z1799,Z1799⟩,⟨Z2855,Z6853,Z2855,Z2855⟩,Z3706⟩,⟨⟨(R u15 Z766 15),(R Z5248 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z2108 u33 33) u42 42),(R Z6183 u82 82),(R (R Z2108 u33 33) u42 42),(R (R Z2108 u33 33) u42 42)⟩,⟨(R u127 Z3057 127),(R (R Z7183 u82 82) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z3990 u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4516 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1301,(R Z5541 u96 96),Z1301,Z1301⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6522 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3258 127),(R Z7626 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R (R Z377 u6 6) u24 24) u40 40),(R Z4816 u72 72),(R (R (R Z377 u6 6) u24 24) u40 40),(R (R (R Z377 u6 6) u24 24) u40 40)⟩,⟨Z1452,(R Z5742 u96 96),Z1452,Z1452⟩,⟨Z2652,Z6745,Z2652,Z2652⟩,Z3505⟩,⟨⟨(R u79 Z660 79),Z5137,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1827,Z6006,Z1827,Z1827⟩,⟨(R u49 Z2921 49),(R Z6883 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3758⟩,⟨⟨Z922,(R Z5271 u84 84),Z922,Z922⟩,⟨Z2189,(R (R Z6215 u82 82) u108 108),Z2189,Z2189⟩,⟨Z3106,(R Z7230 u82 82),Z3106,Z3106⟩,(R Z4046 u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4584,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1338 u82 82),Z5579,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u49 Z2515 49),Z6607,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3292 127),(R Z7665 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z455,(R (R Z4854 u72 72) u96 96),Z455,Z455⟩,⟨Z1513,Z5779,Z1513,Z1513⟩,⟨Z2685,Z6767,Z2685,Z2685⟩,Z3591⟩,⟨⟨Z710,Z5183,Z710,Z710⟩,⟨(R Z1918 u102 102),Z6106,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2978,(R Z7096 u94 94),Z2978,Z2978⟩,Z3813⟩,⟨⟨Z979,(R Z5303 u84 84),Z979,Z979⟩,⟨(R u12 Z2252 12),Z6260,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u63 Z3138 63),(R Z7268 u82 82),(R u63 Z3138 63),(R u63 Z3138 63)⟩,(R Z4216 u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z4696,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1383,(R Z5655 u96 96),Z1383,Z1383⟩,⟨(R u113 Z2540 113),Z6662,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3393,(R Z7720 u94 94),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z531 15),(R Z4899 u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1630 u24 24),Z5860,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u38 Z2756 38),Z6821,(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3644⟩,⟨⟨(R u79 Z748 79),(R (R Z5224 u84 84) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z2009 104),Z6147,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u106 Z3007 106),(R Z7125 u94 94),(R u106 Z3007 106),(R u106 Z3007 106)⟩,Z3860⟩,⟨⟨(R u88 Z1161 88),Z5441,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2338,(R Z6338 u85 85),Z2338,Z2338⟩,⟨Z3198,Z7324,Z3198,Z3198⟩,Z4364⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4464,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1289,Z5524,Z1289,Z1289⟩,⟨Z2378,Z6463,Z2378,Z2378⟩,⟨(R u63 Z3245 63),(R Z7567 u94 94),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4773 u72 72) u84 84) u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u12 Z1410 12),(R Z5714 u96 96),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u49 Z2610 49),(R Z6702 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3463,(R (R Z7844 u108 108) u118 118),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z621 15),Z5107,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1809,Z5979,Z1809,Z1809⟩,⟨(R (R Z2882 u24 24) u40 40),Z6860,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3721⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u96 96),(R Z5255 u84 84),(R (R (R Z810 u72 72) u76 76) u96 96),(R (R (R Z810 u72 72) u76 76) u96 96)⟩,⟨(R u106 Z2115 106),(R Z6188 u82 82),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3068,(R Z7187 u82 82),Z3068,Z3068⟩,(R Z4002 u72 72)⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R Z4532 u96 96),(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1305,Z5549,Z1305,Z1305⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6532 u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3264,(R Z7634 u94 94),Z3264,Z3264⟩⟩,⟨⟨(R u1 Z414 1),(R Z4822 u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1470,(R Z5746 u96 96),Z1470,Z1470⟩,⟨Z2666,(R (R Z6749 u82 82) u85 85),Z2666,Z2666⟩,Z3536⟩,⟨⟨Z681,(R Z5144 u96 96),Z681,Z681⟩,⟨(R u34 Z1834 34),(R Z6012 u108 108),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u113 Z2940 113),(R (R Z7042 u82 82) u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3762⟩,⟨⟨Z960,(R Z5275 u84 84),Z960,Z960⟩,⟨Z2229,(R Z6222 u82 82),Z2229,Z2229⟩,⟨Z3115,(R (R Z7236 u82 82) u118 118),Z3115,Z3115⟩,Z4168⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4636,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1343,Z5584,Z1343,Z1343⟩,⟨(R u113 Z2526 113),Z6615,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3298 127),(R (R Z7680 u108 108) u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4858 u72 72) u96 96),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R Z1525 u22 22),Z5787,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R Z2695 u84 84),Z6775,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3615⟩,⟨⟨(R u15 Z727 15),Z5190,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u38 (R u34 Z1929 34) 38),Z6119,(R u38 (R u34 Z1929 34) 38),(R u38 (R u34 Z1929 34) 38)⟩,⟨(R Z2989 u42 42),(R Z7105 u118 118),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3826⟩,⟨⟨Z986,(R Z5307 u84 84),Z986,Z986⟩,⟨(R u12 Z2262 12),(R Z6275 u108 108),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u127 Z3153 127),(R (R Z7283 u82 82) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4234 u84 84)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4712,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1390,(R Z5661 u96 96),Z1390,Z1390⟩,⟨(R u49 (R u34 Z2544 34) 49),Z6671,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨Z3399,(R (R Z7726 u94 94) u108 108),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z556 79),(R Z5060 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5871,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2808 63),Z6826,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3661⟩,⟨⟨(R u79 Z752 79),(R Z5231 u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 Z2062 104),Z6155,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u106 Z3011 106),Z7149,(R u106 Z3011 106),(R u106 Z3011 106)⟩,Z3866⟩,⟨⟨(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u96 96),(R Z5462 u96 96),(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u96 96),(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u96 96)⟩,⟨Z2345,(R Z6408 u94 94),Z2345,Z2345⟩,⟨Z3203,(R Z7338 u108 108),Z3203,Z3203⟩,(R Z4378 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4414,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1260,Z5495,Z1260,Z1260⟩,⟨Z2352,Z6434,Z2352,Z2352⟩,⟨(R Z3226 u94 94),(R Z7350 u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4724,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1398,Z5686,Z1398,Z1398⟩,⟨(R u49 (R u34 Z2549 34) 49),(R Z6679 u108 108),(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨Z3432,(R Z7731 u94 94),Z3432,Z3432⟩⟩,⟨⟨(R u12 Z579 12),(R Z5067 u84 84),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R Z1787 u33 33),Z5958,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u127 Z2834 127),(R Z6833 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3684⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R Z5237 u84 84),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R u104 (R (R Z2079 u72 72) u102 102) 104),(R Z6164 u118 118),(R u104 (R (R Z2079 u72 72) u102 102) 104),(R u104 (R (R Z2079 u72 72) u102 102) 104)⟩,⟨(R u63 Z3035 63),Z7171,(R u63 Z3035 63),(R u63 Z3035 63)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4490,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1294,(R Z5532 u96 96),Z1294,Z1294⟩,⟨(R u106 Z2387 106),Z6490,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3251 127),(R (R Z7583 u94 94) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4780 u72 72) u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1424,(R Z5728 u96 96),Z1424,Z1424⟩,⟨(R u113 Z2632 113),(R Z6711 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3489⟩,⟨⟨(R u79 Z646 79),Z5114,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1815,(R Z5987 u94 94),Z1815,Z1815⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6875 u108 108),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3733⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5262 u84 84) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u106 Z2172 106),(R Z6200 u82 82),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3091,(R Z7219 u82 82),Z3091,Z3091⟩,(R Z4020 u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4542 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1317,Z5565,Z1317,Z1317⟩,⟨(R Z2478 u40 40),(R Z6583 u108 108),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3269 63),(R Z7640 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4836 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1501,(R Z5751 u96 96),Z1501,Z1501⟩,⟨Z2671,(R Z6756 u82 82),Z2671,Z2671⟩,Z3561⟩,⟨⟨Z694,Z5151,Z694,Z694⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z6022 u118 118),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u113 Z2953 113),(R (R Z7051 u82 82) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3771⟩,⟨⟨(R Z966 u84 84),(R Z5290 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2238 u108 108),(R Z6231 u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3122 u108 108),(R (R Z7244 u82 82) u94 94),(R Z3122 u108 108),(R Z3122 u108 108)⟩,(R Z4194 u84 84)⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4676,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1369,(R Z5604 u96 96),Z1369,Z1369⟩,⟨(R u113 Z2531 113),(R Z6623 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3320,(R Z7687 u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u106 Z503 106),(R Z4865 u72 72),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5834,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2700,(R Z6790 u85 85),Z2700,Z2700⟩,Z3620⟩,⟨⟨(R u15 Z741 15),(R (R Z5211 u84 84) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1977,(R Z6126 u94 94),Z1977,Z1977⟩,⟨(R u106 Z2997 106),(R Z7113 u108 108),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3832⟩,⟨⟨(R Z996 u24 24),(R Z5312 u84 84),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2319,(R Z6286 u118 118),Z2319,Z2319⟩,⟨(R u127 Z3165 127),(R Z7289 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4244 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4424,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1273,Z5509,Z1273,Z1273⟩,⟨(R u38 Z2362 38),Z6445,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3232 63),(R (R Z7390 u108 108) u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u86 (R u70 Z281 70) 86),(R Z4754 u72 72),(R u86 (R u70 Z281 70) 86),(R u86 (R u70 Z281 70) 86)⟩,⟨(R u12 Z1402 12),Z5705,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R (R (R Z2593 u82 82) u98 98) u118 118),(R Z6686 u108 108),(R (R (R Z2593 u82 82) u98 98) u118 118),(R (R (R Z2593 u82 82) u98 98) u118 118)⟩,⟨Z3451,(R Z7792 u118 118),Z3451,Z3451⟩⟩,⟨⟨(R u12 Z586 12),(R Z5071 u84 84),(R u12 Z586 12),(R u12 Z586 12)⟩,⟨Z1796,(R Z5963 u82 82),Z1796,Z1796⟩,⟨(R u127 Z2849 127),(R (R Z6837 u94 94) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3699⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R Z5245 u84 84),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R (R Z2104 u33 33) u42 42),(R Z6172 u82 82),(R (R Z2104 u33 33) u42 42),(R (R Z2104 u33 33) u42 42)⟩,⟨(R u127 Z3050 127),(R Z7176 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4502,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1298,(R Z5538 u96 96),Z1298,Z1298⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6514 u94 94) u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3255 127),Z7604,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z349 u72 72),(R Z4803 u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5739 u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2636 113),Z6736,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3496⟩,⟨⟨(R u79 Z657 79),Z5134,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u34 Z1821 34),Z5996,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6879 u118 118),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3741⟩,⟨⟨Z888,(R (R Z5266 u84 84) u96 96),Z888,Z888⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z6211 u82 82),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨Z3097,(R (R Z7225 u82 82) u118 118),Z3097,Z3097⟩,(R Z4038 u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4550 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1335 u82 82) u94 94),Z5575,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R Z2503 u108 108),(R Z6594 u118 118),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3273 63),Z7657,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4849 u72 72) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1507,Z5775,Z1507,Z1507⟩,⟨Z2679,(R (R Z6762 u82 82) u118 118),Z2679,Z2679⟩,Z3575⟩,⟨⟨Z704,Z5156,Z704,Z704⟩,⟨(R Z1897 u33 33),(R Z6102 u82 82),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2961,Z7065,Z2961,Z2961⟩,Z3794⟩,⟨⟨Z973,(R Z5300 u84 84),Z973,Z973⟩,⟨(R u12 Z2249 12),Z6246,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u63 Z3127 63),(R Z7262 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R Z4210 u84 84) u96 96)⟩⟩,⟨⟨⟨Z164,Z4688,Z164,Z164⟩,⟨Z1376,Z5613,Z1376,Z1376⟩,⟨(R u113 Z2536 113),(R Z6654 u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3352,(R Z7708 u94 94),Z3352,Z3352⟩⟩,⟨⟨Z512,(R Z4892 u72 72),Z512,Z512⟩,⟨(R Z1627 u24 24),Z5857,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2738 113),Z6817,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3639⟩,⟨⟨(R u79 Z745 79),(R Z5221 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 Z2004 104),Z6139,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u106 Z3003 106),Z7117,(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3848⟩,⟨⟨Z1129,Z5427,Z1129,Z1129⟩,⟨Z2329,(R Z6314 u85 85),Z2329,Z2329⟩,⟨Z3195,(R Z7299 u85 85),Z3195,Z3195⟩,Z4350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4454,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1286,Z5520,Z1286,Z1286⟩,⟨(R Z2371 u42 42),(R Z6450 u94 94),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u63 Z3236 63),(R Z7397 u118 118),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4764 u72 72),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1407,(R Z5711 u96 96),Z1407,Z1407⟩,⟨(R u49 Z2598 49),(R Z6696 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3456,(R (R Z7810 u108 108) u118 118),Z3456,Z3456⟩⟩,⟨⟨(R u12 Z590 12),Z5103,(R u12 Z590 12),(R u12 Z590 12)⟩,⟨Z1800,Z5968,Z1800,Z1800⟩,⟨Z2859,(R Z6854 u118 118),Z2859,Z2859⟩,Z3716⟩,⟨⟨(R u15 Z767 15),(R Z5250 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u106 Z2110 106),(R Z6184 u82 82),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3061 127),(R Z7184 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z3992 u72 72)⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R Z4522 u96 96),(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1302,Z5545,Z1302,Z1302⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6527 u94 94) u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3259 127),Z7629,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4818 u72 72),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1453,(R Z5743 u96 96),Z1453,Z1453⟩,⟨Z2658,(R Z6746 u118 118),Z2658,Z2658⟩,Z3510⟩,⟨⟨Z669,(R Z5138 u96 96),Z669,Z669⟩,⟨Z1828,Z6007,Z1828,Z1828⟩,⟨(R u49 Z2927 49),(R Z7037 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3759⟩,⟨⟨Z934,(R Z5272 u84 84),Z934,Z934⟩,⟨Z2191,(R (R Z6216 u82 82) u108 108),Z2191,Z2191⟩,⟨Z3108,(R (R Z7233 u82 82) u108 108),Z3108,Z3108⟩,(R Z4122 u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4586,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1339 u82 82) u94 94),Z5581,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u49 Z2518 49),(R Z6610 u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3293 127),(R Z7673 u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z459,(R (R Z4855 u72 72) u96 96),Z459,Z459⟩,⟨Z1516,Z5784,Z1516,Z1516⟩,⟨Z2687,(R Z6768 u94 94),Z2687,Z2687⟩,Z3602⟩,⟨⟨(R u70 Z712 70),Z5186,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R Z1919 u102 102),Z6107,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2983,Z7099,Z2983,Z2983⟩,Z3814⟩,⟨⟨Z980,(R Z5304 u84 84),Z980,Z980⟩,⟨Z2259,Z6264,Z2259,Z2259⟩,⟨(R u63 Z3140 63),(R Z7269 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4222 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z4704,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1387,(R Z5658 u96 96),Z1387,Z1387⟩,⟨Z2541,Z6663,Z2541,Z2541⟩,⟨Z3394,(R (R Z7723 u94 94) u108 108),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z550 79),(R Z4900 u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1631 u24 24),Z5862,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u38 Z2767 38),Z6823,(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3647⟩,⟨⟨(R u79 Z749 79),(R Z5225 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 Z2010 104),Z6148,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u106 Z3008 106),(R (R Z7126 u94 94) u118 118),(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z3861⟩,⟨⟨(R u88 Z1162 88),(R Z5443 u96 96),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2342,(R Z6346 u85 85),Z2342,Z2342⟩,⟨Z3199,(R Z7330 u118 118),Z3199,Z3199⟩,Z4366⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4469 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1290,Z5528,Z1290,Z1290⟩,⟨(R u106 Z2380 106),(R Z6474 u108 108),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3247 63),(R Z7573 u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4774 u72 72) u84 84),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u12 Z1411 12),(R Z5715 u96 96),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R u113 Z2621 113),(R Z6703 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3464,(R (R Z7846 u108 108) u118 118),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z622 15),Z5110,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1810,Z5982,Z1810,Z1810⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6869 u108 108),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3722⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5256 u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u106 Z2116 106),(R (R Z6190 u82 82) u94 94),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3071,(R (R (R Z7197 u82 82) u85 85) u108 108),Z3071,Z3071⟩,(R (R Z4006 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4534 u96 96),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1306,Z5550,Z1306,Z1306⟩,⟨Z2454,Z6571,Z2454,Z2454⟩,⟨(R u63 Z3265 63),(R Z7635 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4823 u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z5747 u96 96),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2667,(R Z6751 u82 82),Z2667,Z2667⟩,Z3542⟩,⟨⟨Z683,(R Z5145 u96 96),Z683,Z683⟩,⟨Z1838,Z6014,Z1838,Z1838⟩,⟨(R u113 Z2943 113),(R Z7045 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3763⟩,⟨⟨Z961,(R Z5276 u84 84),Z961,Z961⟩,⟨Z2230,(R Z6223 u82 82),Z2230,Z2230⟩,⟨(R Z3118 u108 108),(R Z7237 u82 82),(R Z3118 u108 108),(R Z3118 u108 108)⟩,Z4172⟩⟩,⟨⟨⟨Z139,Z4638,Z139,Z139⟩,⟨Z1350,Z5585,Z1350,Z1350⟩,⟨(R u113 Z2527 113),Z6616,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R Z3316 u96 96),(R Z7681 u108 108),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4860 u72 72),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1553,Z5788,Z1553,Z1553⟩,⟨(R Z2696 u84 84),Z6776,(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3616⟩,⟨⟨(R u15 Z728 15),Z5191,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u38 (R u34 Z1930 34) 38),Z6120,(R u38 (R u34 Z1930 34) 38),(R u38 (R u34 Z1930 34) 38)⟩,⟨(R Z2990 u42 42),Z7106,(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3827⟩,⟨⟨Z990,(R Z5308 u84 84),Z990,Z990⟩,⟨(R Z2263 u42 42),Z6278,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u127 Z3154 127),(R (R Z7284 u82 82) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4237 u84 84)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4714,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1392,(R Z5662 u96 96),Z1392,Z1392⟩,⟨(R u49 Z2545 49),Z6672,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3413,(R Z7727 u94 94),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z557 79),(R Z5061 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u42 42),Z5872,(R (R u34 (R Z1736 u33 33) 34) u42 42),(R (R u34 (R Z1736 u33 33) 34) u42 42)⟩,⟨(R u63 Z2811 63),(R Z6827 u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3672⟩,⟨⟨(R u79 Z753 79),(R Z5232 u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 Z2064 104),Z6158,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z3013,(R Z7150 u118 118),Z3013,Z3013⟩,Z3868⟩,⟨⟨Z1235,(R Z5463 u96 96),Z1235,Z1235⟩,⟨Z2347,Z6414,Z2347,Z2347⟩,⟨Z3209,Z7339,Z3209,Z3209⟩,(R Z4380 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4416,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1262,Z5497,Z1262,Z1262⟩,⟨(R u38 Z2356 38),Z6438,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R (R Z3227 u94 94) u118 118),(R (R Z7351 u94 94) u118 118),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4726,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1399,Z5696,Z1399,Z1399⟩,⟨(R u49 Z2550 49),(R (R Z6682 u108 108) u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3434,(R (R Z7732 u94 94) u118 118),Z3434,Z3434⟩⟩,⟨⟨(R u12 Z580 12),(R Z5068 u84 84),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R Z1788 u33 33),Z5959,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u127 Z2837 127),(R (R Z6834 u94 94) u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3686⟩,⟨⟨(R u15 Z760 15),(R Z5242 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 (R (R Z2080 u72 72) u102 102) 104),Z6166,(R u104 (R (R Z2080 u72 72) u102 102) 104),(R u104 (R (R Z2080 u72 72) u102 102) 104)⟩,⟨(R u63 Z3037 63),(R Z7172 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4494,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1295,(R Z5534 u96 96),Z1295,Z1295⟩,⟨Z2390,Z6491,Z2390,Z2390⟩,⟨(R u127 Z3252 127),(R Z7584 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4781 u72 72) u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z5729 u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2633 113),(R Z6731 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3491⟩,⟨⟨(R u79 Z647 79),(R Z5127 u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1817,(R Z5988 u94 94),Z1817,Z1817⟩,⟨(R u104 Z2902 104),(R (R Z6876 u108 108) u118 118),(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z3735⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5263 u84 84) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u106 Z2181 106),(R Z6202 u82 82),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3094,(R (R Z7222 u82 82) u108 108),Z3094,Z3094⟩,(R Z4030 u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4544 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1318,Z5572,Z1318,Z1318⟩,⟨(R Z2479 u40 40),Z6587,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3270 63),(R (R Z7641 u94 94) u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4838 u72 72) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1503,(R Z5752 u96 96),Z1503,Z1503⟩,⟨Z2672,(R (R Z6759 u82 82) u108 108),Z2672,Z2672⟩,Z3564⟩,⟨⟨(R Z695 u6 6),Z5153,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1871,(R Z6023 u118 118),Z1871,Z1871⟩,⟨(R u113 Z2955 113),(R Z7052 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3773⟩,⟨⟨(R Z967 u84 84),(R Z5291 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2240 u108 108),(R Z6232 u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3123 u108 108),(R (R Z7245 u82 82) u94 94),(R Z3123 u108 108),(R Z3123 u108 108)⟩,(R Z4202 u84 84)⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4678,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1370,(R Z5605 u96 96),Z1370,Z1370⟩,⟨(R u113 Z2532 113),(R Z6624 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3324,(R (R Z7700 u94 94) u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u106 Z504 106),(R Z4866 u72 72),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5853,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2707 49),Z6806,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3632⟩,⟨⟨(R u79 Z742 79),(R Z5212 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1999 u40 40),(R Z6128 u94 94),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2998,Z7114,Z2998,Z2998⟩,Z3842⟩,⟨⟨(R Z1045 u22 22),Z5419,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2326,(R Z6288 u118 118),Z2326,Z2326⟩,⟨(R u127 Z3166 127),(R (R Z7290 u82 82) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4250 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4426 u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1282,(R Z5510 u96 96),Z1282,Z1282⟩,⟨(R u38 Z2363 38),Z6446,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3233 63),Z7392,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u86 (R u70 Z290 70) 86),(R Z4756 u72 72),(R u86 (R u70 Z290 70) 86),(R u86 (R u70 Z290 70) 86)⟩,⟨(R u12 Z1404 12),Z5706,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2594,(R Z6687 u108 108),Z2594,Z2594⟩,⟨Z3452,Z7795,Z3452,Z3452⟩⟩,⟨⟨(R u12 Z587 12),(R Z5072 u84 84),(R u12 Z587 12),(R u12 Z587 12)⟩,⟨Z1797,(R Z5964 u82 82),Z1797,Z1797⟩,⟨(R u127 Z2850 127),(R Z6838 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3703⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R Z5246 u84 84),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨(R (R Z2105 u33 33) u42 42),(R (R Z6174 u82 82) u85 85),(R (R Z2105 u33 33) u42 42),(R (R Z2105 u33 33) u42 42)⟩,⟨(R u127 Z3051 127),(R (R Z7177 u82 82) u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R Z3982 u72 72) u84 84)⟩⟩,⟨⟨⟨Z35,Z4506,Z35,Z35⟩,⟨Z1299,(R Z5539 u96 96),Z1299,Z1299⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6516 u94 94) u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3256 127),Z7609,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z375 u6 6) u40 40),(R Z4814 u72 72),(R (R Z375 u6 6) u40 40),(R (R Z375 u6 6) u40 40)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R Z5740 u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨Z2645,(R Z6737 u94 94),Z2645,Z2645⟩,Z3498⟩,⟨⟨(R u79 Z658 79),Z5135,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u34 Z1822 34),Z5998,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨Z2912,(R Z6881 u118 118),Z2912,Z2912⟩,Z3749⟩,⟨⟨(R Z889 u22 22),(R (R Z5267 u84 84) u96 96),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),(R Z6212 u82 82),(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨Z3099,(R Z7226 u82 82),Z3099,Z3099⟩,(R Z4040 u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4552 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1336 u82 82) u94 94),Z5577,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u49 Z2509 49),(R Z6596 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3274 63),(R Z7662 u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4851 u72 72) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1510,Z5777,Z1510,Z1510⟩,⟨Z2681,(R Z6763 u82 82),Z2681,Z2681⟩,Z3578⟩,⟨⟨(R u70 Z706 70),Z5171,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1911,(R Z6103 u82 82),Z1911,Z1911⟩,⟨Z2965,Z7067,Z2965,Z2965⟩,Z3799⟩,⟨⟨Z974,(R Z5301 u84 84),Z974,Z974⟩,⟨Z2250,(R Z6250 u94 94),Z2250,Z2250⟩,⟨(R u63 Z3128 63),(R (R Z7263 u82 82) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R (R Z4212 u84 84) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z4692,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1381,Z5650,Z1381,Z1381⟩,⟨(R u113 Z2537 113),(R Z6655 u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3357,(R Z7709 u94 94),Z3357,Z3357⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R Z4894 u72 72),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R Z1628 u24 24),Z5858,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2743 113),(R Z6818 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3641⟩,⟨⟨(R u79 Z746 79),(R Z5222 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 Z2006 104),Z6140,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z3004,(R Z7119 u94 94),Z3004,Z3004⟩,Z3849⟩,⟨⟨(R Z1153 u24 24),Z5429,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2330,(R Z6326 u85 85),Z2330,Z2330⟩,⟨Z3196,(R Z7304 u85 85),Z3196,Z3196⟩,Z4354⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4456,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1287,(R Z5521 u96 96),Z1287,Z1287⟩,⟨(R u106 Z2375 106),(R Z6452 u94 94),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3238 63),(R Z7422 u85 85),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4767 u72 72),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u12 Z1408 12),(R Z5712 u96 96),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨(R u49 Z2606 49),Z6698,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3458,Z7812,Z3458,Z3458⟩⟩,⟨⟨(R u12 Z591 12),(R Z5104 u96 96),(R u12 Z591 12),(R u12 Z591 12)⟩,⟨Z1801,(R Z5970 u85 85),Z1801,Z1801⟩,⟨Z2860,Z6855,Z2860,Z2860⟩,Z3718⟩,⟨⟨(R u15 Z768 15),(R Z5253 u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u106 Z2112 106),(R Z6186 u82 82),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3062 127),(R Z7185 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z3994 u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4524 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1303,Z5547,Z1303,Z1303⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6530 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3261 127),Z7631,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R (R Z379 u6 6) u24 24) u40 40),(R Z4820 u72 72),(R (R (R Z379 u6 6) u24 24) u40 40),(R (R (R Z379 u6 6) u24 24) u40 40)⟩,⟨Z1455,(R Z5744 u96 96),Z1455,Z1455⟩,⟨Z2664,Z6747,Z2664,Z2664⟩,Z3517⟩,⟨⟨Z671,(R Z5140 u96 96),Z671,Z671⟩,⟨(R u34 Z1832 34),(R Z6010 u108 108),(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u49 Z2930 49),(R Z7040 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3760⟩,⟨⟨Z940,(R Z5273 u84 84),Z940,Z940⟩,⟨Z2212,(R Z6218 u82 82),Z2212,Z2212⟩,⟨Z3110,(R Z7234 u82 82),Z3110,Z3110⟩,(R Z4146 u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4628,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1340 u82 82) u94 94),Z5582,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u49 (R Z2524 u33 33) 49),(R Z6611 u108 108),(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨(R u127 Z3295 127),(R Z7678 u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z4856 u72 72) u96 96),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1519,Z5785,Z1519,Z1519⟩,⟨Z2690,Z6771,Z2690,Z2690⟩,Z3613⟩,⟨⟨(R u70 Z715 70),Z5188,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R Z1920 u102 102),(R Z6110 u85 85),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2986 u42 42),(R Z7102 u108 108),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3816⟩,⟨⟨Z984,(R Z5305 u84 84),Z984,Z984⟩,⟨(R u12 Z2260 12),Z6270,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u127 Z3151 127),(R (R Z7270 u82 82) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4224 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z4706,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1388,(R Z5659 u96 96),Z1388,Z1388⟩,⟨(R u49 Z2542 49),(R Z6667 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3395,(R (R Z7724 u94 94) u108 108),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z551 79),(R Z4903 u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5865,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2775 u22 22),(R Z6824 u108 108),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3649⟩,⟨⟨(R u79 Z750 79),(R Z5227 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2029,(R Z6150 u108 108),Z2029,Z2029⟩,⟨Z3009,(R Z7127 u94 94),Z3009,Z3009⟩,Z3863⟩,⟨⟨(R Z1181 u85 85),(R Z5454 u96 96),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2343,Z6402,Z2343,Z2343⟩,⟨Z3200,Z7331,Z3200,Z3200⟩,Z4370⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4470 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1291,Z5529,Z1291,Z1291⟩,⟨(R u106 Z2381 106),(R Z6476 u108 108),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3248 127),Z7574,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4776 u72 72) u84 84),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1412,(R Z5716 u96 96),Z1412,Z1412⟩,⟨(R u113 Z2622 113),(R Z6704 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3465,(R (R Z7848 u108 108) u118 118),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z630 15),Z5111,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1812,Z5983,Z1812,Z1812⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6872 u118 118),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3725⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5257 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2135,(R (R Z6192 u82 82) u94 94),Z2135,Z2135⟩,⟨Z3085,(R (R Z7199 u82 82) u85 85),Z3085,Z3085⟩,(R (R Z4008 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4536 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1307,Z5560,Z1307,Z1307⟩,⟨(R Z2475 u40 40),Z6572,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3266 63),(R Z7637 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4824 u72 72),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5748 u96 96),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2668,(R Z6752 u82 82),Z2668,Z2668⟩,Z3553⟩,⟨⟨Z690,(R Z5146 u96 96),Z690,Z690⟩,⟨(R u104 Z1850 104),Z6015,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2946 113),(R (R Z7048 u82 82) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3764⟩,⟨⟨Z963,(R Z5287 u84 84),Z963,Z963⟩,⟨Z2235,(R (R Z6226 u82 82) u118 118),Z2235,Z2235⟩,⟨Z3119,(R (R Z7240 u82 82) u94 94),Z3119,Z3119⟩,Z4176⟩⟩,⟨⟨⟨Z141,Z4644,Z141,Z141⟩,⟨Z1355,Z5586,Z1355,Z1355⟩,⟨(R u113 Z2528 113),Z6618,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3317,Z7682,Z3317,Z3317⟩⟩,⟨⟨Z491,(R Z4862 u72 72),Z491,Z491⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5823,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2697 u84 84),(R Z6777 u118 118),(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3617⟩,⟨⟨(R u15 Z731 15),Z5192,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z1932 38),Z6122,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R Z2991 u42 42),(R Z7107 u94 94),(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z3829⟩,⟨⟨(R Z991 u24 24),(R Z5309 u84 84),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨Z2295,Z6279,Z2295,Z2295⟩,⟨(R u127 Z3162 127),(R (R (R Z7285 u82 82) u108 108) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4238 u84 84)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4716,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1393,Z5666,Z1393,Z1393⟩,⟨(R u49 Z2546 49),(R Z6674 u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3417,(R (R Z7728 u94 94) u118 118),Z3417,Z3417⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5062 u84 84) u96 96),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1765,Z5891,Z1765,Z1765⟩,⟨(R u63 Z2814 63),Z6828,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3675⟩,⟨⟨(R u79 Z754 79),(R Z5233 u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 Z2073 104),Z6159,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z3018,(R (R Z7165 u108 108) u118 118),Z3018,Z3018⟩,Z3874⟩,⟨⟨Z1236,Z5465,Z1236,Z1236⟩,⟨Z2348,Z6426,Z2348,Z2348⟩,⟨Z3215,Z7340,Z3215,Z3215⟩,Z4400⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4418,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1264,Z5504,Z1264,Z1264⟩,⟨(R u38 Z2357 38),Z6439,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R (R Z3228 u94 94) u118 118),(R Z7352 u94 94),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u65 Z233 65),Z4732,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u12 Z1400 12),Z5697,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u49 (R u34 Z2551 34) 49),(R (R Z6683 u108 108) u118 118),(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨Z3437,(R Z7788 u108 108),Z3437,Z3437⟩⟩,⟨⟨(R u12 Z581 12),(R Z5069 u84 84),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R Z1789 u33 33),Z5960,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u127 Z2846 127),(R Z6835 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3688⟩,⟨⟨(R u15 Z761 15),(R Z5243 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 (R (R Z2082 u72 72) u102 102) 104),Z6168,(R u104 (R (R Z2082 u72 72) u102 102) 104),(R u104 (R (R Z2082 u72 72) u102 102) 104)⟩,⟨(R u127 Z3045 127),(R (R Z7173 u82 82) u85 85),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4498,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1296,(R Z5536 u96 96),Z1296,Z1296⟩,⟨(R u106 Z2393 106),Z6492,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3253 127),(R Z7585 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4782 u72 72) u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5730 u96 96),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u113 Z2634 113),Z6732,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3493⟩,⟨⟨(R u79 Z648 79),Z5128,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1818,Z5994,Z1818,Z1818⟩,⟨(R u88 Z2903 88),(R Z6877 u108 108),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3738⟩,⟨⟨(R Z886 u22 22),(R (R Z5264 u84 84) u96 96),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),(R Z6204 u82 82),(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨Z3095,(R Z7223 u82 82),Z3095,Z3095⟩,(R Z4034 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4546 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1324,Z5573,Z1324,Z1324⟩,⟨(R u104 Z2494 104),Z6590,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3271 63),(R Z7642 u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4839 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1504,Z5766,Z1504,Z1504⟩,⟨Z2673,(R Z6760 u82 82),Z2673,Z2673⟩,Z3572⟩,⟨⟨(R Z697 u6 6),Z5154,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u38 Z1873 38),Z6026,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2956 113),Z7056,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3774⟩,⟨⟨Z969,(R Z5298 u84 84),Z969,Z969⟩,⟨Z2241,(R Z6234 u85 85),Z2241,Z2241⟩,⟨Z3124,(R (R (R Z7246 u82 82) u94 94) u118 118),Z3124,Z3124⟩,(R Z4206 u84 84)⟩⟩,⟨⟨⟨Z160,Z4680,Z160,Z160⟩,⟨Z1371,(R Z5606 u96 96),Z1371,Z1371⟩,⟨(R u113 Z2533 113),Z6627,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3325,(R Z7702 u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u106 Z505 106),(R Z4867 u72 72),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5854,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2717 49),(R Z6807 u94 94),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3633⟩,⟨⟨(R u79 Z743 79),(R Z5218 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2001 u40 40),Z6134,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u106 Z3001 106),Z7115,(R u106 Z3001 106),(R u106 Z3001 106)⟩,Z3845⟩,⟨⟨(R Z1046 u22 22),(R Z5420 u96 96),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2327,Z6290,Z2327,Z2327⟩,⟨Z3175,(R Z7291 u82 82),Z3175,Z3175⟩,(R Z4326 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R Z4428 u96 96),(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z1283,Z5518,Z1283,Z1283⟩,⟨Z2364,Z6447,Z2364,Z2364⟩,⟨(R u63 Z3234 63),(R Z7395 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R (R u70 Z295 70) u72 72) u102 102),(R (R Z4757 u72 72) u96 96),(R (R (R u70 Z295 70) u72 72) u102 102),(R (R (R u70 Z295 70) u72 72) u102 102)⟩,⟨Z1405,Z5707,Z1405,Z1405⟩,⟨(R u49 Z2596 49),Z6691,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3454,(R Z7808 u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u12 Z588 12),Z5098,(R u12 Z588 12),(R u12 Z588 12)⟩,⟨Z1798,Z5966,Z1798,Z1798⟩,⟨(R u127 Z2852 127),(R Z6851 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3704⟩,⟨⟨(R u15 (R u12 Z765 12) 15),(R (R Z5247 u84 84) u96 96),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R (R Z2107 u33 33) u42 42),(R Z6182 u82 82),(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,⟨(R u127 Z3056 127),(R Z7180 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z3984 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4508,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1300,(R Z5540 u96 96),Z1300,Z1300⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6519 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3257 127),Z7611,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R (R Z376 u6 6) u24 24) u40 40),(R (R Z4815 u72 72) u96 96),(R (R (R Z376 u6 6) u24 24) u40 40),(R (R (R Z376 u6 6) u24 24) u40 40)⟩,⟨Z1447,(R Z5741 u96 96),Z1447,Z1447⟩,⟨Z2647,Z6742,Z2647,Z2647⟩,Z3500⟩,⟨⟨(R u79 Z659 79),Z5136,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1826,Z5999,Z1826,Z1826⟩,⟨(R u49 Z2920 49),Z6882,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3756⟩,⟨⟨Z917,(R Z5269 u84 84),Z917,Z917⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R Z6214 u82 82) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨Z3101,(R (R Z7227 u82 82) u94 94),Z3101,Z3101⟩,(R Z4044 u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4576,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1337 u94 94),Z5578,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u49 Z2511 49),Z6598,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3291 127),Z7663,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4853 u72 72) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1512,Z5778,Z1512,Z1512⟩,⟨Z2684,(R Z6764 u85 85),Z2684,Z2684⟩,Z3589⟩,⟨⟨(R u70 Z708 70),Z5181,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1912,(R Z6104 u82 82),Z1912,Z1912⟩,⟨Z2972,(R Z7081 u85 85),Z2972,Z2972⟩,Z3800⟩,⟨⟨Z978,(R Z5302 u84 84),Z978,Z978⟩,⟨(R u12 Z2251 12),Z6258,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u63 Z3136 63),(R (R Z7267 u82 82) u108 108),(R u63 Z3136 63),(R u63 Z3136 63)⟩,(R Z4213 u84 84)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4694,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1382,(R Z5653 u96 96),Z1382,Z1382⟩,⟨(R u113 Z2538 113),Z6659,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3392,(R (R Z7710 u94 94) u118 118),Z3392,Z3392⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R Z4897 u72 72),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1629,Z5859,Z1629,Z1629⟩,⟨(R (R Z2750 u85 85) u118 118),Z6820,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,Z3642⟩,⟨⟨(R u79 Z747 79),(R Z5223 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z2007 104),Z6146,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u106 Z3005 106),(R (R Z7123 u94 94) u108 108),(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z3854⟩,⟨⟨(R Z1154 u24 24),(R Z5432 u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2331,(R (R Z6330 u85 85) u108 108),Z2331,Z2331⟩,⟨Z3197,(R (R Z7305 u85 85) u118 118),Z3197,Z3197⟩,Z4356⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4462,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1288,Z5522,Z1288,Z1288⟩,⟨Z2377,Z6459,Z2377,Z2377⟩,⟨(R u63 Z3241 63),(R (R Z7429 u85 85) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4770 u72 72) u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1409,(R Z5713 u96 96),Z1409,Z1409⟩,⟨(R u49 Z2609 49),Z6699,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3460,(R Z7813 u118 118),Z3460,Z3460⟩⟩,⟨⟨Z618,Z5105,Z618,Z618⟩,⟨Z1808,Z5978,Z1808,Z1808⟩,⟨(R Z2880 u40 40),(R Z6858 u108 108),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3719⟩,⟨⟨(R u79 Z788 79),(R Z5254 u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u106 Z2113 106),(R Z6187 u82 82),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3063 127),(R (R Z7186 u82 82) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z3998 u72 72)⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R Z4530 u96 96),(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1304,Z5548,Z1304,Z1304⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6531 u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3263 127),(R Z7632 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z406,(R Z4821 u72 72),Z406,Z406⟩,⟨Z1465,(R Z5745 u96 96),Z1465,Z1465⟩,⟨Z2665,(R Z6748 u82 82),Z2665,Z2665⟩,Z3521⟩,⟨⟨Z677,(R Z5143 u96 96),Z677,Z677⟩,⟨(R u34 Z1833 34),(R Z6011 u108 108),(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u49 Z2932 49),(R Z7041 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3761⟩,⟨⟨Z941,(R Z5274 u84 84),Z941,Z941⟩,⟨Z2214,(R Z6219 u82 82),Z2214,Z2214⟩,⟨Z3112,(R Z7235 u82 82),Z3112,Z3112⟩,(R Z4148 u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4634,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1341,Z5583,Z1341,Z1341⟩,⟨(R u113 Z2525 113),(R Z6612 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3296 127),(R Z7679 u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u12 Z462 12),(R (R Z4857 u72 72) u96 96),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R Z1521 u22 22),Z5786,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2694,(R Z6774 u108 108),Z2694,Z2694⟩,Z3614⟩,⟨⟨(R Z720 u94 94),Z5189,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1922 u102 102),Z6118,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2988 u42 42),Z7104,(R Z2988 u42 42),(R Z2988 u42 42)⟩,Z3823⟩,⟨⟨Z985,(R Z5306 u84 84),Z985,Z985⟩,⟨(R u12 Z2261 12),(R Z6274 u108 108),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u127 Z3152 127),(R (R Z7278 u82 82) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4230 u84 84)⟩⟩,⟨⟨⟨Z194,Z4708,Z194,Z194⟩,⟨Z1389,(R Z5660 u96 96),Z1389,Z1389⟩,⟨(R u49 Z2543 49),Z6670,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3397,(R (R (R Z7725 u94 94) u108 108) u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z555 79),(R Z5059 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5869,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2806,Z6825,Z2806,Z2806⟩,Z3651⟩,⟨⟨(R u79 Z751 79),(R Z5230 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z2061 104),(R Z6151 u108 108),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u106 Z3010 106),Z7148,(R u106 Z3010 106),(R u106 Z3010 106)⟩,Z3864⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),(R Z5460 u96 96),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2344,(R Z6406 u94 94),Z2344,Z2344⟩,⟨Z3201,(R Z7332 u94 94),Z3201,Z3201⟩,Z4374⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4474,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1292,Z5530,Z1292,Z1292⟩,⟨Z2384,Z6482,Z2384,Z2384⟩,⟨(R u127 Z3249 127),Z7575,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4778 u72 72) u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u12 Z1413 12),(R Z5726 u96 96),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u113 Z2623 113),Z6706,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3467,(R Z7851 u118 118),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z634 15),Z5112,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1813,Z5984,Z1813,Z1813⟩,⟨(R (R Z2885 u24 24) u40 40),Z6873,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3726⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5258 u84 84) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u106 Z2168 106),(R Z6198 u82 82),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3086,(R Z7215 u82 82),Z3086,Z3086⟩,(R Z4012 u72 72)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4538 u96 96),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1308,Z5563,Z1308,Z1308⟩,⟨(R Z2476 u40 40),Z6579,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3267 63),(R (R Z7638 u94 94) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4825 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1496 u94 94),(R Z5749 u96 96),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2669,(R (R Z6753 u82 82) u94 94),Z2669,Z2669⟩,Z3557⟩,⟨⟨(R Z692 u6 6),(R Z5147 u96 96),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R u104 Z1851 104),Z6018,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2947 113),(R Z7049 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3765⟩,⟨⟨(R Z964 u84 84),(R Z5288 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2236 u108 108),(R (R Z6227 u82 82) u118 118),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3120 u108 108),(R (R Z7242 u82 82) u94 94),(R Z3120 u108 108),(R Z3120 u108 108)⟩,Z4184⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4646,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1364,Z5588,Z1364,Z1364⟩,⟨(R u113 Z2529 113),Z6619,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3318,(R Z7683 u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u106 Z492 106),(R Z4863 u72 72),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5824,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2698 u84 84),Z6778,(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3618⟩,⟨⟨(R u15 Z732 15),(R Z5208 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 (R u34 Z1941 34) 38),Z6123,(R u38 (R u34 Z1941 34) 38),(R u38 (R u34 Z1941 34) 38)⟩,⟨Z2992,Z7109,Z2992,Z2992⟩,Z3830⟩,⟨⟨(R Z992 u24 24),(R Z5310 u84 84),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z2313,Z6282,Z2313,Z2313⟩,⟨(R u127 Z3163 127),(R Z7287 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4240 u84 84)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4718,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1394,Z5670,Z1394,Z1394⟩,⟨(R u49 (R u34 Z2547 34) 49),(R Z6675 u108 108),(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨Z3418,(R Z7729 u94 94),Z3418,Z3418⟩⟩,⟨⟨(R u12 Z569 12),(R Z5063 u84 84),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1770,Z5943,Z1770,Z1770⟩,⟨(R u63 Z2815 63),(R Z6830 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3680⟩,⟨⟨(R u79 Z755 79),(R Z5234 u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 (R Z2077 u102 102) 104),(R Z6162 u118 118),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u63 Z3024 63),(R Z7166 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3875⟩,⟨⟨Z1256,Z5469,Z1256,Z1256⟩,⟨(R u38 Z2350 38),(R Z6430 u108 108),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R Z3224 u118 118),(R Z7341 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩,Z4402⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26422 ok26422)
